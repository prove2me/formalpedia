-- Prove2me | solution 1 for GlobalTheory.IotaDet.exists_unique_wedge_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:59:48.37016+00:00
-- url     : https://prove2.me/submissions/649bce28-7493-4943-a627-bb38563f63f2

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
import Theorems.hex_33.hex_f4.Thm_GlobalTheory_IotaDet_alt_change
import Theorems.hex_d7.hex_5d.Thm_GlobalTheory_IotaDet_exists_adapted_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet
namespace GlobalTheory.IotaDet
theorem _root_.solution : ∀ (C : Type) [Field C] (V W : Type) [AddCommGroup V] [Module C V] [AddCommGroup W] [Module C W]
    [FiniteDimensional C V] [FiniteDimensional C W] (N : ℕ), Module.finrank C V = N →
    ∀ (α : V →ₗ[C] W) (β : W →ₗ[C] V), LinearMap.ker α = LinearMap.range β →
    LinearMap.ker β = LinearMap.range α → ∀ (a : ℕ), a = Module.finrank C (LinearMap.range β) →
    (∃! ι : ⋀[C]^N V →ₗ[C] ⋀[C]^N W, ∀ (x : Fin N → V) (y : Fin N → W),
        (∀ i : Fin N, (i : ℕ) < a → x i = β (y i)) → (∀ i : Fin N, a ≤ (i : ℕ) → y i = α (x i)) →
        ι (exteriorPower.ιMulti C N x) = exteriorPower.ιMulti C N y) ∧
    ∀ ι : ⋀[C]^N V →ₗ[C] ⋀[C]^N W, (∀ (x : Fin N → V) (y : Fin N → W),
        (∀ i : Fin N, (i : ℕ) < a → x i = β (y i)) → (∀ i : Fin N, a ≤ (i : ℕ) → y i = α (x i)) →
        ι (exteriorPower.ιMulti C N x) = exteriorPower.ιMulti C N y) → Function.Bijective ι := by
  intro C _ V W _ _ _ _ _ _ N hV α β h1 h2 a ha
  classical
  obtain ⟨σ, hσ⟩ := β.rangeRestrict.exists_rightInverse_of_surjective β.range_rangeRestrict
  obtain ⟨π, hπ⟩ := (LinearMap.range β).subtype.exists_leftInverse_of_injective
    (LinearMap.range β).ker_subtype
  have hσ' : ∀ z, β (σ z) = z := fun z => congrArg Subtype.val (LinearMap.congr_fun hσ z)
  have hπ' : ∀ z ∈ LinearMap.range β, (π z : V) = z := fun z hz =>
    congrArg Subtype.val (LinearMap.congr_fun hπ ⟨z, hz⟩)
  have hβα : ∀ x, β (α x) = 0 := fun x => by
    rw [← LinearMap.mem_ker, h2]; exact ⟨x, rfl⟩
  have hαβ : ∀ z ∈ LinearMap.range β, α z = 0 := fun z hz => by
    rw [← LinearMap.mem_ker, h1]; exact hz
  let φ : V →ₗ[C] W := σ ∘ₗ π + α
  have hφ : ∀ x, φ x = σ (π x) + α x := fun x => rfl
  have d1 := α.finrank_range_add_finrank_ker
  have d2 := β.finrank_range_add_finrank_ker
  rw [h1, ← h2, ← ha, hV] at d1
  rw [← ha] at d2
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e := congrArg β hx
    rw [hφ, map_add, hσ', hβα, add_zero, map_zero] at e
    have e' : π x = 0 := Subtype.ext e
    rw [hφ, e', map_zero, zero_add, ← LinearMap.mem_ker, h1] at hx
    rw [← hπ' x hx, e]
  let Φ : V ≃ₗ[C] W := φ.linearEquivOfInjective hinj (by omega)
  have hbij : Function.Bijective (exteriorPower.map N φ) := by
    have e1 : Φ.symm.toLinearMap ∘ₗ φ = LinearMap.id := by
      ext x; exact Φ.symm_apply_apply x
    have e2 : φ ∘ₗ Φ.symm.toLinearMap = LinearMap.id := by
      ext x; exact Φ.apply_symm_apply x
    refine Function.bijective_iff_has_inverse.2 ⟨exteriorPower.map N Φ.symm.toLinearMap, fun z => ?_,
      fun z => ?_⟩
    · rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, e1, exteriorPower.map_id, LinearMap.id_apply]
    · rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, e2, exteriorPower.map_id, LinearMap.id_apply]
  have c1 : (Finset.univ.filter fun i : Fin N => (i : ℕ) < a).card = a := by
    rw [Fin.card_filter_val_lt]; omega
  have c2 : (Finset.univ.filter fun i : Fin N => ¬ (i : ℕ) < a).card = N - a := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin N => (i : ℕ) < a)
    rw [c1, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hex : ∀ (x : Fin N → V) (y : Fin N → W),
      (∀ i : Fin N, (i : ℕ) < a → x i = β (y i)) → (∀ i : Fin N, a ≤ (i : ℕ) → y i = α (x i)) →
      exteriorPower.map N φ (exteriorPower.ιMulti C N x) = exteriorPower.ιMulti C N y := by
    intro x y hx hy
    rw [exteriorPower.map_apply_ιMulti]
    let u : Fin N → W := fun i => if (i : ℕ) < a then σ (π (x i)) else y i
    trans exteriorPower.ιMulti C N u
    · refine alt_change _ (LinearMap.range σ) (Finset.univ.filter fun i : Fin N => (i : ℕ) < a)
        ?_ _ _ ?_ ?_ ?_
      · rw [c1, ha]; exact LinearMap.finrank_range_le σ
      · intro i hi
        have hi := (Finset.mem_filter.1 hi).2
        simp only [Function.comp_apply, u, if_pos hi, hφ]
        rw [hαβ _ ⟨_, (hx i hi).symm⟩, add_zero]
      · intro i hi
        have hi := (Finset.mem_filter.1 hi).2
        simp only [u, if_pos hi]
        exact ⟨_, rfl⟩
      · intro i
        by_cases hi : (i : ℕ) < a
        · simp only [Function.comp_apply, u, if_pos hi, hφ]
          rw [hαβ _ ⟨_, (hx i hi).symm⟩, add_zero, sub_self]
          exact zero_mem _
        · simp only [Function.comp_apply, u, if_neg hi, hφ]
          rw [hy i (not_lt.1 hi), add_sub_cancel_right]
          exact ⟨_, rfl⟩
    · symm
      refine alt_change _ (LinearMap.ker β) (Finset.univ.filter fun i : Fin N => ¬ (i : ℕ) < a)
        ?_ _ _ ?_ ?_ ?_
      · rw [c2]; omega
      · intro i hi
        have hi := (Finset.mem_filter.1 hi).2
        simp only [u, if_neg hi]
      · intro i hi
        have hi := (Finset.mem_filter.1 hi).2
        simp only [u, if_neg hi]
        rw [hy i (not_lt.1 hi)]
        exact hβα _
      · intro i
        by_cases hi : (i : ℕ) < a
        · simp only [u, if_pos hi]
          rw [LinearMap.mem_ker, map_sub, hσ', hπ' _ ⟨_, (hx i hi).symm⟩, ← hx i hi, sub_self]
        · simp only [u, if_neg hi, sub_self]
          exact zero_mem _
  have huniq : ∀ ι : ⋀[C]^N V →ₗ[C] ⋀[C]^N W, (∀ (x : Fin N → V) (y : Fin N → W),
      (∀ i : Fin N, (i : ℕ) < a → x i = β (y i)) → (∀ i : Fin N, a ≤ (i : ℕ) → y i = α (x i)) →
      ι (exteriorPower.ιMulti C N x) = exteriorPower.ιMulti C N y) → ι = exteriorPower.map N φ := by
    intro ι hι
    obtain ⟨x, hx⟩ := exists_adapted_basis (LinearMap.range β) hV
    let y : Fin N → W := fun i => if (i : ℕ) < a then σ (π (x i)) else α (x i)
    have a1 : ∀ i : Fin N, (i : ℕ) < a → x i = β (y i) := fun i hi => by
      simp only [y, if_pos hi]
      rw [hσ', hπ' _ (hx i (ha ▸ hi))]
    have a2 : ∀ i : Fin N, a ≤ (i : ℕ) → y i = α (x i) := fun i hi => by
      simp only [y, if_neg (not_lt.2 hi)]
    have e := (hι x y a1 a2).trans (hex x y a1 a2).symm
    apply exteriorPower.linearMap_ext
    refine x.ext_alternating fun s hs => ?_
    let s' : Equiv.Perm (Fin N) := Equiv.ofBijective s (Finite.injective_iff_bijective.1 hs)
    have e' : (fun j => x (s j)) = x ∘ s' := rfl
    rw [e', AlternatingMap.map_perm, AlternatingMap.map_perm]
    exact congrArg _ e
  exact ⟨⟨_, hex, huniq⟩, fun ι hι => huniq ι hι ▸ hbij⟩
end GlobalTheory.IotaDet
