-- Prove2me | solution 2 for Formalism.L2.SG.Pf.Tau.integral_covolume_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:11:14.57499+00:00
-- url     : https://prove2.me/submissions/41f0d35a-d612-4505-af7d-d14a1d646ea3

import Definitions.hex_c0.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_EmbeddingLinearIndependent
import Definitions.hex_57.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_PacketConditionsClosed
import Definitions.hex_da.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_BlockDiagonalMulVecApply
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span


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
namespace Formalism.L2.SG.Pf.Tau
theorem _root_.solution : 0 < t8K I j := by
  unfold t8K
  haveI : VAddInvariantMeasure (Submodule.span ℤ (Set.range (t8B0 I j)))
      (EuclideanSpace ℝ (Fin (2 * I.f * j))) volume :=
    ⟨fun c s _ => measure_preimage_add volume (c : EuclideanSpace ℝ (Fin (2 * I.f * j))) s⟩
  refine ENNReal.toReal_pos ?_ ?_
  · exact (ZSpan.isAddFundamentalDomain (t8B0 I j) volume).measure_ne_zero (NeZero.ne volume)
  · exact (ZSpan.fundamentalDomain_isBounded (t8B0 I j)).measure_lt_top.ne
end Formalism.L2.SG.Pf.Tau
