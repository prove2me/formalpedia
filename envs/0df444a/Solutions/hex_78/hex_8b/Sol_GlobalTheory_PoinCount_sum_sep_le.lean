-- Prove2me | solution 1 for GlobalTheory.PoinCount.sum_sep_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:20:57.782523+00:00
-- url     : https://prove2.me/submissions/24eb9505-9d75-4c00-8ecd-7fa868b6564b

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_47.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharInfinityEqCoeffMulHalfNormPow
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPow
import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
import Definitions.hex_de.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumProductWeightsLeOfSeparatedGeometricMeanStatement
import Definitions.hex_f4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCommonDenominatorSelfDualLevelStatement
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinitePartDenominatorLeHeightPowStatement
import Definitions.hex_f1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PoincareSeriesUnitaryAbsolutelyConvergentModerat
import Theorems.hex_b9.hex_6e.Thm_GlobalTheory_T_sum_productWeights_le_of_separated_geometricMean
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PoinCount
namespace GlobalTheory.PoinCount
theorem _root_.solution (ι : Type) [Fintype ι] [Nonempty ι] (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ la : ℝ, 0 < la → la ≤ 1 →
    ∀ S : Finset (ι → Matrix (Fin n) (Fin n) ℂ),
      (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → la ^ Fintype.card ι ≤ ∏ v, hsn (s v - s' v)) →
      ∑ s ∈ S, ∏ v, ((1 + hsn (s v)) ^ (2 * n ^ 2 + 1))⁻¹ ≤ C * la⁻¹ ^ (2 * n ^ 2 * Fintype.card ι) :=
  GlobalTheory.T.sum_productWeights_le_of_separated_geometricMean ι n
end GlobalTheory.PoinCount
