-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Tau.blockTransform_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:49:41.718123+00:00
-- url     : https://prove2.me/submissions/3e986435-8253-4cb6-b762-bbbcb609572e

import Definitions.hex_c0.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_EmbeddingLinearIndependent
import Definitions.hex_57.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_PacketConditionsClosed
import Definitions.hex_da.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_BlockDiagonalMulVecApply
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix Module MeasureTheory
open scoped ComplexOrder Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Size Formalism.MainNotions.S
variable (I : AutInst) (j : ℕ)
variable {I j}
namespace Formalism.L2.SG.Pf.Tau
theorem _root_.solution (R : InfinitePlace I.F → Matrix (Fin j) (Fin j) ℂ) (hR : ∀ v, (R v).det ≠ 0) :
    Function.Injective (t8Th R) := by
  intro a b h
  have h1 : t8Rl R (placeCoords I j a) = t8Rl R (placeCoords I j b) := (t8J I j).injective h
  have hdet : (blockDiagonal R).det ≠ 0 := by
    rw [det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.2 fun v _ => hR v
  have hinj : Function.Injective (blockDiagonal R).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))
  have h2 : placeCoords I j a = placeCoords I j b := hinj h1
  funext k
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace I.F))
  exact (I.φ v).injective (congrFun h2 (k, v))
end Formalism.L2.SG.Pf.Tau
