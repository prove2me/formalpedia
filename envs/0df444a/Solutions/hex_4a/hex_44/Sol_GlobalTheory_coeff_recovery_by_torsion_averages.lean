-- Prove2me | solution 1 for GlobalTheory.coeff_recovery_by_torsion_averages
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:15:44.638896+00:00
-- url     : https://prove2.me/submissions/09b60c68-1156-4dab-9095-9a414c97bde2

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_17.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FinsuppEqZeroOfSumTorsionCharactersEqZero
import Definitions.hex_84.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CoeffRecoveryByTorsionAverages
import Theorems.hex_9f.hex_c3.Thm_GlobalTheory_TorsRecov_card_tors
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_TorsRecov_sum_tors
import Theorems.hex_80.hex_e4.Thm_GlobalTheory_TorsRecov_eq_zero_of_div
import Theorems.hex_23.hex_b5.Thm_GlobalTheory_TorsRecov_class_mono
import Theorems.hex_e4.hex_de.Thm_GlobalTheory_TorsRecov_val_eq_zero_of_pow
import Theorems.hex_85.hex_04.Thm_GlobalTheory_TorsRecov_val_inv_pow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
namespace GlobalTheory
theorem _root_.solution : ∀ (F : Type) [Field F] [IsAlgClosed F] [CharZero F] (v : AddValuation F (WithTop ℚ)) (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (n : ℕ), 2 ≤ n → v (n : F) = 0 → ∀ a : X → F, NullV v a → ∀ S : (Multiplicative X →* Fˣ) → F, (∀ t : Multiplicative X →* Fˣ, (∃ k, t ^ n ^ k = 1) → SumV v (fun α => (t (Multiplicative.ofAdd α)).val * a α) (S t)) → ∀ c : ℕ → X, (∀ k, ∃ z, c (k + 1) = c k + n ^ k • z) → ∀ (lim : F), ((∃ χ, (∀ k, ∃ z, χ = c k + n ^ k • z) ∧ lim = a χ) ∨ ((¬ ∃ χ, ∀ k, ∃ z, χ = c k + n ^ k • z) ∧ lim = 0)) → ∀ q : ℚ, ∃ k₀, ∀ k ≥ k₀, (q : WithTop ℚ) ≤ v (lim - ((n : F) ^ (k * Module.finrank ℤ X))⁻¹ * ∑ᶠ t : {t : Multiplicative X →* Fˣ // t ^ n ^ k = 1}, ((t.1 (Multiplicative.ofAdd (c k)))⁻¹).val * S t.1) := by
  intro F _ _ _ v X _ _ _ n hn hv a ha S hS c hc lim hlim q
  classical
  have hB : ∀ α : X, ∃ j : ℕ, (¬ ∀ k, ∃ z, α = c k + n ^ k • z) → ¬ ∃ z, α = c j + n ^ j • z := by
    intro α
    by_cases h : ∀ k, ∃ z, α = c k + n ^ k • z
    · exact ⟨0, fun h' => (h' h).elim⟩
    · obtain ⟨j, hj⟩ := not_forall.1 h
      exact ⟨j, fun _ => hj⟩
  choose j hj using hB
  refine ⟨(ha q).toFinset.sup j, fun k hk => ?_⟩
  have hN : 0 < n ^ k := pow_pos (by omega) k
  have hn0 : (n : F) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have key : ∀ α : X, (∃ z, α = c k + n ^ k • z) → (¬ ∀ k, ∃ z, α = c k + n ^ k • z) →
      (q : WithTop ℚ) ≤ v (a α) := by
    intro α h1 h2
    by_contra h3
    have h4 : α ∈ (ha q).toFinset := (ha q).mem_toFinset.2 (not_le.1 h3)
    exact hj α h2 (GlobalTheory.TorsRecov.class_mono X n c hc α _ k ((Finset.le_sup h4).trans hk) h1)
  haveI : Finite {t : Multiplicative X →* Fˣ // t ^ n ^ k = 1} :=
    Nat.finite_of_card_ne_zero (by
      rw [GlobalTheory.TorsRecov.card_tors F X _ hN]; exact pow_ne_zero _ hN.ne')
  letI := Fintype.ofFinite {t : Multiplicative X →* Fˣ // t ^ n ^ k = 1}
  rw [finsum_eq_sum_of_fintype]
  have hS' := fun t : {t : Multiplicative X →* Fˣ // t ^ n ^ k = 1} => hS t.1 ⟨k, t.2⟩ q
  choose S₀ hS₀ using hS'
  have main : ∀ T : Finset X, (∀ t, S₀ t ⊆ T) →
      (q : WithTop ℚ) ≤ v (lim - ∑ α ∈ T.filter (fun α => ∃ z, α = c k + n ^ k • z), a α) →
      (q : WithTop ℚ) ≤ v (lim - ((n : F) ^ (k * Module.finrank ℤ X))⁻¹ *
        ∑ t : {t : Multiplicative X →* Fˣ // t ^ n ^ k = 1},
          ((t.1 (Multiplicative.ofAdd (c k)))⁻¹).val * S t.1) := by
    intro T hT h
    have e1 : ∑ t : {t : Multiplicative X →* Fˣ // t ^ n ^ k = 1},
          ((t.1 (Multiplicative.ofAdd (c k)))⁻¹).val *
            ∑ α ∈ T, (t.1 (Multiplicative.ofAdd α)).val * a α =
        (n : F) ^ (k * Module.finrank ℤ X) *
          ∑ α ∈ T.filter (fun α => ∃ z, α = c k + n ^ k • z), a α := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [← _root_.mul_assoc]
      rw [← Finset.sum_mul, GlobalTheory.TorsRecov.sum_tors F X _ hN]
      split_ifs
      · rw [Nat.cast_pow, ← pow_mul]
      · rw [zero_mul]
    have e2 : lim - ((n : F) ^ (k * Module.finrank ℤ X))⁻¹ *
        ∑ t : {t : Multiplicative X →* Fˣ // t ^ n ^ k = 1},
          ((t.1 (Multiplicative.ofAdd (c k)))⁻¹).val * S t.1 =
        (lim - ∑ α ∈ T.filter (fun α => ∃ z, α = c k + n ^ k • z), a α) -
        ((n : F) ^ (k * Module.finrank ℤ X))⁻¹ *
        ∑ t : {t : Multiplicative X →* Fˣ // t ^ n ^ k = 1},
          ((t.1 (Multiplicative.ofAdd (c k)))⁻¹).val *
            (S t.1 - ∑ α ∈ T, (t.1 (Multiplicative.ofAdd α)).val * a α) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [e1, inv_mul_cancel_left₀ (pow_ne_zero _ hn0)]
      ring
    rw [e2]
    refine v.map_le_sub h ?_
    rw [v.map_mul, GlobalTheory.TorsRecov.val_inv_pow v _ _ hv, zero_add]
    refine v.map_le_sum fun t _ => ?_
    rw [v.map_mul, GlobalTheory.TorsRecov.val_eq_zero_of_pow v _ _ hN, zero_add]
    · exact hS₀ t T (hT t)
    · rw [← Units.val_pow_eq_pow_val, inv_pow, ← MonoidHom.pow_apply, t.2]
      simp
  rcases hlim with ⟨χ, hχ, rfl⟩ | ⟨hno, rfl⟩
  · refine main (insert χ (Finset.univ.biUnion S₀)) (fun t => ?_) ?_
    · exact (Finset.subset_biUnion_of_mem S₀ (Finset.mem_univ t)).trans (Finset.subset_insert _ _)
    · rw [← Finset.add_sum_erase _ a (a := χ)
        (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hχ k⟩), sub_add_cancel_left, v.map_neg]
      refine v.map_le_sum fun α hα => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hα
      refine key α (Finset.mem_filter.1 h2).2 fun h3 => h1 ?_
      rw [← sub_eq_zero]
      refine GlobalTheory.TorsRecov.eq_zero_of_div X n hn _ fun m => ?_
      obtain ⟨z, hz⟩ := h3 m
      obtain ⟨w, hw⟩ := hχ m
      exact ⟨z - w, by rw [hz, hw, smul_sub, add_sub_add_left_eq_sub]⟩
  · refine main (Finset.univ.biUnion S₀)
      (fun t => Finset.subset_biUnion_of_mem S₀ (Finset.mem_univ t)) ?_
    rw [zero_sub, v.map_neg]
    refine v.map_le_sum fun α hα => ?_
    exact key α (Finset.mem_filter.1 hα).2 fun h3 => hno ⟨α, h3⟩
end GlobalTheory
