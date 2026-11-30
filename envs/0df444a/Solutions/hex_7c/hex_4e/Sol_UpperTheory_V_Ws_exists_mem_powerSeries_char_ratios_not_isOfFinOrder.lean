-- Prove2me | solution 1 for UpperTheory.V.Ws.exists_mem_powerSeries_char_ratios_not_isOfFinOrder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:57:55.034137+00:00
-- url     : https://prove2.me/submissions/5c27db33-e9cc-4d91-947e-2b14eac37dbb

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_7a.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CommonFree
import Definitions.hex_7d.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_OneUnitTF
import Definitions.hex_87.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_StabilizerIndexBounds_ExistsMemPowerSeriesCharRatiosNotIsOfFinOrder
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_d9.hex_df.Thm_UpperTheory_V_Pr_T_oneUnitTF
import Theorems.hex_ea.hex_82.Thm_UpperTheory_V_Pr_commonFree
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Polynomial Matrix UpperTheory.V
private lemma power_series_unit_eq_one_of_torsion (l : ℕ) [Fact l.Prime] (K : Type) [Field K] [CharP K l]
    (y : (PowerSeries K)ˣ) (m : ℕ) (hm : m ≠ 0)
    (hc : PowerSeries.constantCoeff (y : PowerSeries K) = 1) (hy : y ^ m = 1) : y = 1 := by
  have : CharP (PowerSeries K) l :=
    charP_of_injective_ringHom (f := PowerSeries.C) PowerSeries.C_injective l
  apply Units.ext
  refine UpperTheory.V.Pr.T.oneUnitTF l (y : PowerSeries K) m hm ?_ ?_
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
    simp [hc]
  · rw [← Units.val_pow_eq_pow_val, hy, Units.val_one]
end

set_option autoImplicit false
open IsLocalRing Polynomial Matrix UpperTheory.V
namespace UpperTheory.V.Ws
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (H K : Type) [Group H] [Field K] [Finite K] [CharP K l] (n : ℕ)
      (ψ : Fin n → H →* (PowerSeries K)ˣ) (N : Subgroup H),
      (∀ i j, i ≠ j → ∃ g ∈ N, PowerSeries.constantCoeff (ψ i g : PowerSeries K) = PowerSeries.constantCoeff (ψ j g : PowerSeries K) ∧
        ψ i g ≠ ψ j g) → ∃ g ∈ N, ∀ i j, i ≠ j → ¬ IsOfFinOrder (ψ i g / ψ j g) := by
  intro l _ H K _ _ _ _ n ψ N h
  classical
  have := Fintype.ofFinite K
  have hpos : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hunit : ∀ y : (PowerSeries K)ˣ, PowerSeries.constantCoeff (y : PowerSeries K) ≠ 0 := fun y =>
    (y.isUnit.map PowerSeries.constantCoeff).ne_zero
  have key := UpperTheory.V.Pr.commonFree N (PowerSeries K)ˣ {p : Fin n × Fin n // p.1 ≠ p.2}
    (fun p => (ψ p.1.1 / ψ p.1.2).comp N.subtype) (Fintype.card K - 1) hpos ?_ ?_
  · obtain ⟨g, hg⟩ := key
    refine ⟨g, g.2, fun i j hij hf => ?_⟩
    obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
    exact hg ⟨(i, j), hij⟩ m hm (by simpa using he)
  · intro p g m hm he
    refine power_series_unit_eq_one_of_torsion l K _ m hm.ne' ?_ ?_
    · rw [Units.val_pow_eq_pow_val, map_pow]
      exact FiniteField.pow_card_sub_one_eq_one _ (hunit _)
    · rw [← pow_mul, mul_comm, pow_mul, he, one_pow]
  · intro p
    obtain ⟨g, hg, hc, hne⟩ := h p.1.1 p.1.2 p.2
    refine ⟨⟨g, hg⟩, fun he => hne ?_⟩
    have h1 : ψ p.1.1 g / ψ p.1.2 g = 1 := by
      refine power_series_unit_eq_one_of_torsion l K _ _ hpos.ne' ?_ (by simpa using he)
      have h2 : (ψ p.1.1 g / ψ p.1.2 g) * ψ p.1.2 g = ψ p.1.1 g := div_mul_cancel _ _
      have h3 := congrArg (fun y : (PowerSeries K)ˣ => PowerSeries.constantCoeff (y : PowerSeries K)) h2
      simp only [Units.val_mul, map_mul] at h3
      rw [hc] at h3
      exact mul_right_cancel₀ (hunit (ψ p.1.2 g)) (h3.trans (one_mul _).symm)
    exact div_eq_one.1 h1
end UpperTheory.V.Ws
