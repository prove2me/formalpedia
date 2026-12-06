-- Prove2me | solution 1 for UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi.aux_statement_11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:31:12.267493+00:00
-- url     : https://prove2.me/submissions/814f29f9-b067-4dc1-91b1-90e7b389bb49

import Definitions.hex_66.hex_c9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ThetaFixedGlobalOfTraceInputs
import Definitions.hex_9d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfCharConjEmbeddingNegOfInvariantPairingStatement
import Definitions.hex_c9.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_Bridge
import Theorems.hex_24.hex_2e.Thm_UpperTheory_V_Z_Tf_GlobalTraceComparison_Pi_map_infOf_true
import Theorems.hex_79.hex_77.Thm_UpperTheory_V_Z_Tf_GlobalTraceComparison_Pi_map_infOf_false
import Theorems.hex_48.hex_d0.Thm_Formalism_DivisionValues_W5_anti
import Theorems.hex_e2.hex_f6.Thm_GlobalTheory_T_infChar_conjEmbedding_neg_of_invariant_pairing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.Desc
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Tf UpperTheory.V.Z.Tf.GlobalTraceComparison UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi
theorem _root_.solution (hG : ThetaFixedGlobalCharacter) (hθ : ThetaFixOf) : ThetaFixedGlobalWeights := by
  intro E _ _ _ n hn π hreg hd lamE hl K h1 h2 h3 h4 _ _ μC _ _ _ μf _ μ _
  refine hG E n hn π hreg (hθ E n hn π hd) (fun w => (lamE w.embedding).w) (fun w => (lamE w.embedding).anti) (fun w => ⟨?_, ?_⟩)
    K h1 h2 h3 h4 μC μf μ
  · rw [map_infOf_true]
    exact hl _
  · rw [map_infOf_false, ← GlobalTheory.T.infChar_conjEmbedding_neg_of_invariant_pairing E n π π hd w.embedding _ _ (hl _) (hl _)]
    exact hl _
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi
