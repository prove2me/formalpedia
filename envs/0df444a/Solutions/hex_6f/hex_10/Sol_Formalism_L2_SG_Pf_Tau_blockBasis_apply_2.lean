-- Prove2me | solution 2 for Formalism.L2.SG.Pf.Tau.blockBasis_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:18.022996+00:00
-- url     : https://prove2.me/submissions/28efd518-3df6-491e-988a-45e2194b3962

import Definitions.hex_c0.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_EmbeddingLinearIndependent
import Definitions.hex_57.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_PacketConditionsClosed
import Definitions.hex_da.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_BlockDiagonalMulVecApply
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
theorem solution (R : InfinitePlace I.F → Matrix (Fin j) (Fin j) ℂ) (hR : ∀ v, (R v).det ≠ 0)
    (p : Σ _ : Fin j, Free.ChooseBasisIndex ℤ (𝓞 I.E)) : blockBasis R hR p = t8T R (t8B0 I j p) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
