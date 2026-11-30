-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.cost_bound_kills_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:51:37.675255+00:00
-- url     : https://prove2.me/submissions/ec63fa35-2f71-4457-9ac3-89a0932055e9

import Definitions.hex_a3.hex_f6.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_UnitLemmaCaseALevelZero
import Definitions.hex_da.hex_5b.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SecondDescentFreePartHolds
import Theorems.hex_4d.hex_a3.Thm_Formalism_RepresentationBoundsCohomology_N2_character_value_formula_holds
import Theorems.hex_4a.hex_c5.Thm_Formalism_LIFT_CocyclePolynomialSubmodules_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.N2
open Polynomial
private theorem w3_lemma {ℓ : ℕ} [Fact ℓ.Prime] {z : ℤ_[ℓ]} (hz : z ≠ 0) :
    emultiplicity (ℓ : ℤ_[ℓ]) z = (z.valuation : ℕ∞) := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[ℓ]ˣ, z = (u : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ z.valuation :=
    ⟨_, PadicInt.unitCoeff_spec hz⟩
  generalize z.valuation = v at hu ⊢
  rw [emultiplicity_eq_coe]
  constructor
  · rw [hu]
    exact dvd_mul_left _ _
  · rintro ⟨c, hc⟩
    have hne : (ℓ : ℤ_[ℓ]) ^ v ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero)
    have hcu : (u : ℤ_[ℓ]) = ℓ * c := by
      have h' : (u : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ v = ((ℓ : ℤ_[ℓ]) * c) * (ℓ : ℤ_[ℓ]) ^ v := by
        rw [← hu, hc]
        ring
      exact mul_right_cancel₀ hne h'
    have hU := u.isUnit
    rw [hcu] at hU
    have h1 := PadicInt.isUnit_iff.mp (isUnit_of_mul_isUnit_left hU)
    rw [PadicInt.norm_p] at h1
    have h2 : (ℓ : ℝ) = 1 := inv_eq_one.mp h1
    exact (Fact.out : ℓ.Prime).one_lt.ne' (by exact_mod_cast h2)
private theorem w3_lemma_2 {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A] {G : GBase ℓ A}
    {D : Type} [AddCommGroup D] [Module A D] [Module ℤ_[ℓ] D] [IsScalarTower ℤ_[ℓ] A D]
    (P : GPair G D) {a : A} (b : A) (h : P.Kills a) : P.Kills (b * a) := by
  intro n hn
  rw [mul_smul]
  exact P.N'.smul_mem b (h n hn)
private theorem w3_lemma_3 {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A] (G : GBase ℓ A)
    {D : Type} [AddCommGroup D] [Module A D] [Module ℤ_[ℓ] D] [IsScalarTower ℤ_[ℓ] A D]
    (P : GPair G D) (c : ℤ_[ℓ]) (j : ℕ) (h : P.Kills (algebraMap ℤ_[ℓ] A c * G.X ^ (j + 1))) :
    P.Kills (algebraMap ℤ_[ℓ] A (c * ((G.u : ℤ_[ℓ]) ^ (j + 1) - 1)) * G.X ^ j) := by
  intro n hn
  rw [map_mul, map_sub, map_pow, map_one]
  obtain ⟨t, ht⟩ := G.γX
  have hA : (algebraMap ℤ_[ℓ] A c * G.X ^ (j + 1)) • n ∈ P.N' := h n hn
  have hXy : G.X • ((algebraMap ℤ_[ℓ] A c * G.X ^ j) • n) ∈ P.N' := by
    rw [smul_smul]
    have := h n hn
    rwa [show algebraMap ℤ_[ℓ] A c * G.X ^ (j + 1) = G.X * (algebraMap ℤ_[ℓ] A c * G.X ^ j) by ring] at this
  obtain ⟨z, hz, hzeq⟩ := P.γ_N' _ hXy
  obtain ⟨n', hn', hn'eq⟩ := P.γ_N n hn
  have hγn : P.γ n = n + G.X • n' := by
    rw [← hn'eq]
    abel
  have hγy : P.γ ((algebraMap ℤ_[ℓ] A c * G.X ^ j) • n) =
      (algebraMap ℤ_[ℓ] A c * (G.X * (algebraMap ℤ_[ℓ] A (G.u : ℤ_[ℓ]) + G.X * t)) ^ j) • (n + G.X • n') := by
    rw [P.γ_smul, map_mul, map_pow, ht, hγn, AlgHom.commutes]
  have h1 : G.X • ((algebraMap ℤ_[ℓ] A (G.u : ℤ_[ℓ]) + G.X * t) • P.γ ((algebraMap ℤ_[ℓ] A c * G.X ^ j) • n) -
      (algebraMap ℤ_[ℓ] A c * G.X ^ j) • n - z) = 0 := by
    rw [smul_sub, smul_sub, smul_smul, ← ht, ← P.γ_smul, ← hzeq]
    abel
  have h2 : (algebraMap ℤ_[ℓ] A (G.u : ℤ_[ℓ]) + G.X * t) • P.γ ((algebraMap ℤ_[ℓ] A c * G.X ^ j) • n) -
      (algebraMap ℤ_[ℓ] A c * G.X ^ j) • n = z := by
    have := P.X_inj _ h1
    rwa [sub_eq_zero] at this
  obtain ⟨r, hr⟩ := sub_dvd_pow_sub_pow (algebraMap ℤ_[ℓ] A (G.u : ℤ_[ℓ]) + G.X * t)
    (algebraMap ℤ_[ℓ] A (G.u : ℤ_[ℓ])) (j + 1)
  have hB : (algebraMap ℤ_[ℓ] A c * G.X ^ (j + 1)) • n' ∈ P.N' := h n' hn'
  rw [hγy] at h2
  generalize algebraMap ℤ_[ℓ] A (G.u : ℤ_[ℓ]) = u' at h2 hr ⊢
  generalize algebraMap ℤ_[ℓ] A c = c' at h2 hA hB ⊢
  have hr' : (u' + G.X * t) ^ (j + 1) = u' ^ (j + 1) + G.X * (t * r) := by
    rw [sub_eq_iff_eq_add] at hr
    rw [hr]
    ring
  generalize u' + G.X * t = q at h2 hr'
  have key : (c' * (u' ^ (j + 1) - 1) * G.X ^ j) • n =
      z - (t * r) • ((c' * G.X ^ (j + 1)) • n) - q ^ (j + 1) • ((c' * G.X ^ (j + 1)) • n') := by
    rw [← h2]
    linear_combination (norm := module) (-(c' * G.X ^ j) * hr') • n
  rw [key]
  exact P.N'.sub_mem (P.N'.sub_mem hz (P.N'.smul_mem _ hA)) (P.N'.smul_mem _ hB)
private theorem w3_lemma_4 {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A] {G : GBase ℓ A}
    {D : Type} [AddCommGroup D] [Module A D] [Module ℤ_[ℓ] D] [IsScalarTower ℤ_[ℓ] A D]
    (P : GPair G D) (s j : ℕ) (hjs : j ≤ s) (h : P.Kills (G.X ^ s)) :
    P.Kills (algebraMap ℤ_[ℓ] A (∏ k ∈ Finset.Ioc j s, ((G.u : ℤ_[ℓ]) ^ k - 1)) * G.X ^ j) := by
  have main : ∀ d, d ≤ s - j → P.Kills (algebraMap ℤ_[ℓ] A
      (∏ k ∈ Finset.Ioc (s - d) s, ((G.u : ℤ_[ℓ]) ^ k - 1)) * G.X ^ (s - d)) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using h
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have hsd : s - d = (s - (d + 1)) + 1 := by omega
      rw [hsd] at h1
      have h2 := w3_lemma_3 G P _ (s - (d + 1)) h1
      have hmem : s - (d + 1) + 1 ∈ Finset.Ioc (s - (d + 1)) s := by
        simp only [Finset.mem_Ioc]
        omega
      have hprod : ∏ k ∈ Finset.Ioc (s - (d + 1)) s, ((G.u : ℤ_[ℓ]) ^ k - 1) =
          (∏ k ∈ Finset.Ioc (s - (d + 1) + 1) s, ((G.u : ℤ_[ℓ]) ^ k - 1)) *
            ((G.u : ℤ_[ℓ]) ^ (s - (d + 1) + 1) - 1) := by
        rw [← Finset.mul_prod_erase _ _ hmem, mul_comm]
        congr 1
        apply Finset.prod_congr _ (fun _ _ => rfl)
        ext x
        simp only [Finset.mem_erase, Finset.mem_Ioc]
        omega
      rw [hprod]
      exact h2
  have := main (s - j) le_rfl
  rwa [show s - (s - j) = j by omega] at this
end Formalism.RepresentationBoundsCohomology.N2
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatCostKills := by
  intro ℓ _ hℓ A _ _ G D _ _ _ _ P s j hgen hjs h
  have hd := w3_lemma_4 P s j hjs h
  have hfac : ∀ k ∈ Finset.Ioc j s, ((G.u : ℤ_[ℓ]) ^ k - 1) ≠ 0 ∧
      PadicInt.valuation ((G.u : ℤ_[ℓ]) ^ k - 1) = if (ℓ - 1) ∣ k then 1 + padicValNat ℓ k else 0 := by
    intro k hk
    simp only [Finset.mem_Ioc] at hk
    exact character_value_formula_holds ℓ hℓ G.u hgen k (by omega)
  have hPr0 : ∏ k ∈ Finset.Ioc j s, ((G.u : ℤ_[ℓ]) ^ k - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k hk => (hfac k hk).1)
  have hval : (∏ k ∈ Finset.Ioc j s, ((G.u : ℤ_[ℓ]) ^ k - 1)).valuation = cost ℓ j s := by
    have e := Finset.emultiplicity_prod PadicInt.prime_p (Finset.Ioc j s) (fun k => (G.u : ℤ_[ℓ]) ^ k - 1)
    rw [w3_lemma hPr0, Finset.sum_congr rfl (fun k hk => by rw [w3_lemma (hfac k hk).1, (hfac k hk).2])] at e
    unfold cost
    exact_mod_cast e
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[ℓ]ˣ, ∏ k ∈ Finset.Ioc j s, ((G.u : ℤ_[ℓ]) ^ k - 1) =
      (u : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ cost ℓ j s :=
    ⟨PadicInt.unitCoeff hPr0, by rw [← hval]; exact PadicInt.unitCoeff_spec hPr0⟩
  have heq : (ℓ : A) ^ cost ℓ j s * G.X ^ j = algebraMap ℤ_[ℓ] A ((u⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
      (algebraMap ℤ_[ℓ] A (∏ k ∈ Finset.Ioc j s, ((G.u : ℤ_[ℓ]) ^ k - 1)) * G.X ^ j) := by
    rw [hu, ← mul_assoc, ← map_mul, ← mul_assoc, Units.inv_mul, one_mul, map_pow, map_natCast]
  rw [heq]
  exact w3_lemma_2 P _ hd
end Formalism.RepresentationBoundsCohomology.N2
