-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_isHaarMeasure_map_realMeas_symm_7ccd6521a475
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:07:51.577226+00:00
-- url     : https://prove2.me/submissions/32d9d965-7151-40b4-811c-aa394df9252f

import Mathlib
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_29.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnfoldingIntegral
import Definitions.hex_75.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDiscreteFundamentalDomain
import Definitions.hex_97.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PScalingLaw
import Definitions.hex_fb.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDualIndexFinite
import Definitions.hex_10.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis
import Definitions.hex_f1.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MeasureInterEqOfIsFundamentalDomain
import Theorems.hex_98.hex_85.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_realMeas_symm_apply_4f1124293c16
import Theorems.hex_87.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_continuous_realEquiv_470cb62d63ac
import Theorems.hex_c6.hex_15.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_continuous_realEquiv_symm_526beb9145e5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
attribute [local instance] archMulAction
variable {F : Type*} {E : Type} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E] [IsCMField E]
variable {W : Type*} [AddCommGroup W] [Module E W] {N : ℕ}
variable (h : HermitianForm F E W) (v : Basis (Fin N) E W)
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
theorem _root_.solution (μ : Measure (IndefiniteRowSideFullHecke.FiniteCovolume.RealPts (divisionPairOfAdelicFormsFaceColumnsData h v)))
    [μ.IsHaarMeasure] : (μ.map (realMeas h v).symm).IsHaarMeasure := by
  rw [show ⇑(realMeas h v).symm = ⇑(realEquiv h v).symm from funext (realMeas_symm_apply h v)]
  exact (realEquiv h v).symm.isHaarMeasure_map μ (continuous_realEquiv_symm h v)
    (continuous_realEquiv h v)
end GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
