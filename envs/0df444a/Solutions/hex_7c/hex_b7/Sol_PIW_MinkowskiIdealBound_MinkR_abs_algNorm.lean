-- Prove2me | solution 1 for PIW.MinkowskiIdealBound.MinkR.abs_algNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:45:28.670521+00:00
-- url     : https://prove2.me/submissions/d63c9b95-450b-4581-a4b7-f758cc545501

import Mathlib
import Definitions.hex_7e.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_VecNormNonneg
import Definitions.hex_d5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_MinkReal
import Theorems.hex_fc.hex_6d.Thm_PIW_MinkowskiIdealBound_MinkR_algNorm_prod
import Theorems.hex_28.hex_31.Thm_PIW_MinkowskiIdealBound_MinkR_algNorm_pi
import Theorems.hex_3d.hex_cd.Thm_PIW_MinkowskiIdealBound_MinkR_algNorm_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory Module
open scoped Pointwise
noncomputable section
open PIW PIW.MinkowskiIdealBound PIW.MinkowskiIdealBound.MinkR
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
namespace PIW.MinkowskiIdealBound.MinkR
theorem _root_.solution (x : mixedSpace F) : |Algebra.norm ℝ x| = mixedEmbedding.norm x := by
  rw [algNorm_prod, algNorm_pi, algNorm_pi, mixedEmbedding.norm_apply, prod_eq_prod_mul_prod]
  simp only [algNorm_real, Algebra.norm_complex_apply, abs_mul, Finset.abs_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isReal w, pow_one, normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isComplex w, normAtPlace_apply_of_isComplex w.2, Complex.sq_norm,
      abs_of_nonneg (Complex.normSq_nonneg _)]
end PIW.MinkowskiIdealBound.MinkR
