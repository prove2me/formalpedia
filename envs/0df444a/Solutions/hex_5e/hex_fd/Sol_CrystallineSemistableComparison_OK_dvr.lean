-- Prove2me | solution 1 for CrystallineSemistableComparison.OK_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:20:07.773882+00:00
-- url     : https://prove2.me/submissions/a3347b95-4b70-45e8-8f82-6fdd77d89dff

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Theorems.hex_e8.hex_55.Thm_CrystallineSemistableComparison_OK_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable [FiniteDimensional ℚ_[l] K]
namespace CrystallineSemistableComparison
theorem _root_.solution : IsDiscreteValuationRing (OK l K) := by
  have hded : IsDedekindDomain (OK l K) := by
    rw [OK_eq]
    exact IsIntegralClosure.isDedekindDomain ℤ_[l] ℚ_[l] K (integralClosure ℤ_[l] K)
  have hlm : ((l : ℕ) : OK l K) ∈ IsLocalRing.maximalIdeal (OK l K) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_OK_iff]
    have e : (((((l : ℕ) : OK l K) : K)) : PadicAlgCl l) = algebraMap ℚ_[l] (PadicAlgCl l) (l : ℚ_[l]) := by simp
    rw [e, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one.ne
  have hnf : ¬ IsField (OK l K) := fun hf => by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp hf, Ideal.mem_bot] at hlm
    exact (Fact.out : l.Prime).ne_zero (Nat.cast_injective (R := OK l K) (by simpa using hlm))
  exact ((IsDiscreteValuationRing.TFAE _ hnf).out 0 2).mpr hded
end CrystallineSemistableComparison
