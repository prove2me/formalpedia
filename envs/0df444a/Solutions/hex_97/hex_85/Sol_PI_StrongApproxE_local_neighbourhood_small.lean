-- Prove2me | solution 1 for PI.StrongApproxE.local_neighbourhood_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:22:48.894341+00:00
-- url     : https://prove2.me/submissions/526c7962-6bc6-4cdb-82a1-540132c07cf8

import Mathlib
import Definitions.hex_e2.hex_2d.Def_Formalism_PeriodIntegrals_StrongApproxE
import Definitions.hex_f5.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_LocSmall
import Definitions.hex_1b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_LocalIntegralOfSubstitution
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open PI PI.StrongApproxE
open Formalism.MainNotions.S.Loc
namespace PI.StrongApproxE
theorem _root_.solution : LocSmall := by
  intro F E _ _ _ _ _ sig p L V hV
  have := L.lf
  have hV0 : (V : Set L.Fp) ∈ nhds (0 : L.Fp) := hV.mem_nhds V.zero_mem
  obtain ⟨γ, hγ⟩ := (IsValuativeTopology.mem_nhds_zero_iff _).mp hV0
  obtain ⟨r, hr⟩ := ValuativeRel.valuation_surjective (γ : ValueGroupWithZero L.Fp)
  obtain ⟨r', hr'0, hr'1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation L.Fp)
  set x₀ : L.Fp := r * r' with hx₀
  have hx₀v : valuation L.Fp x₀ < γ := by
    rw [hx₀, map_mul, hr]
    calc (γ : ValueGroupWithZero L.Fp) * valuation L.Fp r'
        < (γ : ValueGroupWithZero L.Fp) * 1 := by
          exact mul_lt_mul_of_pos_left hr'1 (by simp [pos_iff_ne_zero])
      _ = γ := mul_one _
  have hx₀0 : valuation L.Fp x₀ ≠ 0 := by
    rw [hx₀, map_mul, hr]
    exact mul_ne_zero (Units.ne_zero γ) (by simpa using hr'0)
  have hs : {y : L.Fp | valuation L.Fp (y - x₀) < valuation L.Fp x₀} ∈ nhds x₀ :=
    IsValuativeTopology.mem_nhds_iff'.mpr ⟨Units.mk0 _ hx₀0, fun y hy => by simpa using hy⟩
  obtain ⟨_, hy, ⟨c, rfl⟩⟩ := mem_closure_iff_nhds.mp (L.dense x₀) _ hs
  have hyv : valuation L.Fp (L.ιF c) = valuation L.Fp x₀ := Valuation.map_eq_of_sub_lt _ hy
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hyv
    exact hx₀0 hyv.symm
  refine ⟨c, hc0, fun z hz => ?_⟩
  have h1 : L.ιF z ≤ᵥ L.ιF c := (L.val z c).mpr hz
  have h2 : valuation L.Fp (L.ιF z) ≤ valuation L.Fp (L.ιF c) :=
    (Valuation.Compatible.vle_iff_le (v := valuation L.Fp) _ _).mp h1
  exact hγ (show valuation L.Fp (L.ιF z) < γ from lt_of_le_of_lt (h2.trans_eq hyv) hx₀v)
end PI.StrongApproxE
