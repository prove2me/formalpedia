-- Prove2me | solution 1 for Formalism.L2.Col.card_submodulePairs_symm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:35:41.237856+00:00
-- url     : https://prove2.me/submissions/87b692b8-0c18-4c1a-a5e7-5c214f47ce0e

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_b7.hex_6e.Def_Formalism_LocalToGlobal_Columns_CardPathsEqSubmodulePairs
import Theorems.hex_c6.hex_53.Thm_Formalism_L2_Col_one_lt_card_residue
import Theorems.hex_65.hex_8a.Thm_Formalism_L2_Col_card_eq_card_quotient_pow_of_ideal_smul_eq_zero
import Theorems.hex_07.hex_f3.Thm_Formalism_L2_Col_card_submodules_complement
import Theorems.hex_c2.hex_20.Thm_Formalism_L2_Col_card_comap_mkQ
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3a.hex_39.Thm_Formalism_L2_Col_wmp_exists_unif
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] (Q : HeightOneSpectrum (𝓞 E))
namespace Formalism.L2.Col
theorem _root_.solution {X : Type} [AddCommGroup X] [Module (𝓞 E) X] [Finite X] {i j : ℕ}
    (hY : (submoduleChainSet Q X i j).Nonempty) : Nat.card (submoduleChainSet Q X i j) = Nat.card (submoduleChainSet Q X j i) := by
  classical
  obtain ⟨Y₀, h1, h2, h3, h4⟩ := hY
  have hq := one_lt_card_residue Q
  have hq0 : 0 < Nat.card (𝓞 E ⧸ Q.asIdeal) := by omega
  have hX : Nat.card X = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ (i + j) := by
    rw [Submodule.card_eq_card_quotient_mul_card Y₀, h4, h3, pow_add, mul_comm]

  have hsq : ∀ p ∈ Q.asIdeal, ∀ p' ∈ Q.asIdeal, ∀ x : X, p • p' • x = 0 := by
    intro p hp p' hp' x
    have hx : p' • x ∈ Y₀ := h1 (Submodule.smul_mem_smul hp' Submodule.mem_top)
    have h5 : p • (p' • x) ∈ Q.asIdeal • Y₀ := Submodule.smul_mem_smul hp hx
    rw [h2] at h5
    exact (Submodule.mem_bot _).1 h5
  obtain ⟨a, ha, c, hcQ, hc⟩ := wmp_exists_unif Q
  obtain ⟨s, r, hr, hsr⟩ := Q.isMaximal.exists_inv hcQ
  have key : ∀ p ∈ Q.asIdeal, ∃ t : 𝓞 E, ∀ x : X, p • x = (s * t) • (a • x) := by
    intro p hp
    obtain ⟨t, ht⟩ := hc p hp
    refine ⟨t, fun x => ?_⟩
    calc p • x = ((s * c + r) * p) • x := by rw [hsr, one_mul]
      _ = (s * (c * p)) • x + r • p • x := by rw [add_mul, add_smul, mul_assoc, mul_smul r p x]
      _ = (s * t) • (a • x) := by
        rw [hsq r hr p hp x, add_zero, ht, ← mul_smul]
        congr 1
        ring
  let φ : X →ₗ[𝓞 E] X := a • LinearMap.id
  have hφ : ∀ x, φ x = a • x := fun x => rfl
  set K := LinearMap.ker φ with hK
  set R := Q.asIdeal • (⊤ : Submodule (𝓞 E) X) with hR
  have hRrange : R = LinearMap.range φ := by
    refine le_antisymm (Submodule.smul_le.2 fun p hp x _ => ?_) ?_
    · obtain ⟨t, ht⟩ := key p hp
      exact ⟨(s * t) • x, by rw [hφ, ht, smul_comm]⟩
    · rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem_smul ha Submodule.mem_top
  have hkill : ∀ Y : Submodule (𝓞 E) X, Q.asIdeal • Y = ⊥ ↔ Y ≤ K := by
    intro Y
    constructor
    · intro h y hy
      have h5 : a • y ∈ Q.asIdeal • Y := Submodule.smul_mem_smul ha hy
      rw [h] at h5
      exact LinearMap.mem_ker.2 ((Submodule.mem_bot _).1 h5)
    · intro h
      rw [eq_bot_iff, Submodule.smul_le]
      intro p hp y hy
      obtain ⟨t, ht⟩ := key p hp
      have h0 : a • y = 0 := LinearMap.mem_ker.1 (h hy)
      rw [ht, h0, smul_zero]
      exact Submodule.zero_mem _
  have hRK : R ≤ K := by
    intro y hy
    rw [hRrange] at hy
    obtain ⟨x, rfl⟩ := hy
    exact LinearMap.mem_ker.2 (hsq a ha a ha x)
  have hXKR : Nat.card X = Nat.card K * Nat.card R := by
    rw [Submodule.card_eq_card_quotient_mul_card K, Nat.card_congr φ.quotKerEquivRange.toEquiv, ← hRrange]
  set R' := R.comap K.subtype with hR'
  have hR'card : Nat.card R' = Nat.card R := Nat.card_congr (Submodule.comapSubtypeEquivOfLe hRK).toEquiv
  have : Finite (K ⧸ R') := Finite.of_surjective _ (Submodule.mkQ_surjective R')
  have hUkill : ∀ p ∈ Q.asIdeal, ∀ u : K ⧸ R', p • u = 0 := by
    intro p hp u
    induction u using Submodule.Quotient.induction_on with
    | _ y =>
      rw [← Submodule.Quotient.mk_smul]
      have h5 : p • (y : X) ∈ Q.asIdeal • K := Submodule.smul_mem_smul hp y.2
      rw [(hkill K).2 le_rfl] at h5
      have h6 : p • y = 0 := Subtype.ext ((Submodule.mem_bot _).1 h5)
      rw [h6, Submodule.Quotient.mk_zero]
  have hRkill : ∀ p ∈ Q.asIdeal, ∀ x : R, p • x = 0 := by
    intro p hp x
    have h5 : p • (x : X) ∈ Q.asIdeal • R := Submodule.smul_mem_smul hp x.2
    rw [(hkill R).2 hRK] at h5
    exact Subtype.ext ((Submodule.mem_bot _).1 h5)
  obtain ⟨γ, hγ⟩ := card_eq_card_quotient_pow_of_ideal_smul_eq_zero Q hRkill
  obtain ⟨u, hu⟩ := card_eq_card_quotient_pow_of_ideal_smul_eq_zero Q hUkill
  have hKcard : Nat.card K = Nat.card R * Nat.card (K ⧸ R') := by
    rw [Submodule.card_eq_card_quotient_mul_card R', hR'card]
  have hsum : i + j = 2 * γ + u := by
    have e : Nat.card (𝓞 E ⧸ Q.asIdeal) ^ (i + j) = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ (2 * γ + u) := by
      rw [← hX, hXKR, hKcard, hγ, hu, ← pow_add, ← pow_add]
      congr 1
      ring
    exact Nat.pow_right_injective hq e

  let F : Submodule (𝓞 E) (K ⧸ R') → Submodule (𝓞 E) X := fun W => (W.comap R'.mkQ).map K.subtype
  let G : Submodule (𝓞 E) X → Submodule (𝓞 E) (K ⧸ R') := fun Y => (Y.comap K.subtype).map R'.mkQ
  have hFcard : ∀ W, Nat.card (F W) = Nat.card R * Nat.card W := by
    intro W
    rw [Nat.card_congr (Submodule.equivMapOfInjective K.subtype K.injective_subtype (W.comap R'.mkQ)).symm.toEquiv,
      card_comap_mkQ, hR'card]
  have hFR : ∀ W, R ≤ F W := by
    intro W x hx
    refine ⟨⟨x, hRK hx⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R').2 hx]
    exact W.zero_mem
  have hFK : ∀ W, F W ≤ K := fun W => Submodule.map_subtype_le _ _
  have hGF : ∀ W, G (F W) = W := by
    intro W
    change Submodule.map R'.mkQ (Submodule.comap K.subtype (Submodule.map K.subtype (W.comap R'.mkQ))) = W
    rw [Submodule.comap_map_eq_of_injective K.injective_subtype,
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective R')]
  have hFG : ∀ Y, R ≤ Y → Y ≤ K → F (G Y) = Y := by
    intro Y hRY hYK
    change Submodule.map K.subtype (Submodule.comap R'.mkQ (Submodule.map R'.mkQ (Y.comap K.subtype))) = Y
    rw [Submodule.comap_map_mkQ, sup_eq_right.2 (Submodule.comap_mono hRY), Submodule.map_comap_subtype,
      inf_eq_right.2 hYK]

  have hcount : ∀ i' j', i' + j' = i + j → Nat.card (submoduleChainSet Q X i' j') =
      Nat.card {W : Submodule (𝓞 E) (K ⧸ R') //
        Nat.card R * Nat.card W = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ j'} := by
    intro i' j' hij
    refine Nat.card_congr
      { toFun := fun Y => ⟨G Y.1, ?_⟩
        invFun := fun W => ⟨F W.1, ?_⟩
        left_inv := fun Y => Subtype.ext (hFG Y.1 Y.2.1 ((hkill Y.1).1 Y.2.2.1))
        right_inv := fun W => Subtype.ext (hGF W.1) }
    · rw [← hFcard, hFG Y.1 Y.2.1 ((hkill Y.1).1 Y.2.2.1)]
      exact Y.2.2.2.2
    · refine ⟨hFR W.1, (hkill _).2 (hFK W.1), ?_, by rw [hFcard]; exact W.2⟩
      have e := Submodule.card_eq_card_quotient_mul_card (F W.1)
      rw [hX, ← hij, hFcard, W.2, pow_add, mul_comm] at e
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hq0 _) e.symm

  have hW₀ := hFcard (G Y₀)
  rw [hFG Y₀ h1 ((hkill Y₀).1 h2), h4, hγ] at hW₀
  have hγj : γ ≤ j := by
    by_contra hlt
    have : Nat.card (𝓞 E ⧸ Q.asIdeal) ^ j < Nat.card (𝓞 E ⧸ Q.asIdeal) ^ γ :=
      Nat.pow_lt_pow_right hq (by omega)
    have hpos : 0 < Nat.card (G Y₀) := Nat.card_pos
    nlinarith
  have hWle : Nat.card (G Y₀) ≤ Nat.card (K ⧸ R') := Nat.card_le_card_of_injective _ Subtype.val_injective
  have hγi : γ ≤ i := by
    have e1 : Nat.card (𝓞 E ⧸ Q.asIdeal) ^ j = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ γ * Nat.card (𝓞 E ⧸ Q.asIdeal) ^ (j - γ) := by
      rw [← pow_add, Nat.add_sub_cancel' hγj]
    rw [e1] at hW₀
    have e2 := Nat.eq_of_mul_eq_mul_left (pow_pos hq0 γ) hW₀
    rw [← e2, hu] at hWle
    have := (Nat.pow_le_pow_iff_right hq).1 hWle
    omega
  rw [hcount i j rfl, hcount j i (add_comm j i), hγ]
  have conv : ∀ m, γ ≤ m → Nat.card {W : Submodule (𝓞 E) (K ⧸ R') //
      Nat.card (𝓞 E ⧸ Q.asIdeal) ^ γ * Nat.card W = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ m} =
      Nat.card {W : Submodule (𝓞 E) (K ⧸ R') // Nat.card W = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ (m - γ)} := by
    intro m hm
    refine Nat.card_congr (Equiv.subtypeEquivRight fun W => ?_)
    rw [show Nat.card (𝓞 E ⧸ Q.asIdeal) ^ m = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ γ * Nat.card (𝓞 E ⧸ Q.asIdeal) ^ (m - γ) by
      rw [← pow_add, Nat.add_sub_cancel' hm]]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_left (pow_pos hq0 γ) h, fun h => by rw [h]⟩
  rw [conv j hγj, conv i hγi]
  exact card_submodules_complement Q hUkill (by rw [hu]; congr 1; omega)
end Formalism.L2.Col
