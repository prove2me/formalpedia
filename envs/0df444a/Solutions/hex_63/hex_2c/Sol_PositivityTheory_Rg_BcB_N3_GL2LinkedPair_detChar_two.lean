-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.N3.GL2LinkedPair.detChar_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:12:48.336254+00:00
-- url     : https://prove2.me/submissions/4773d62c-dfeb-4673-9a38-05b2922a7f2f

import Definitions.hex_0f.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_GL2Intertwining
import Definitions.hex_78.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoUnramTwistOfNoInert
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTorusEigenformOfCompactTorusEigenvector
import Definitions.hex_7e.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_GL2LinkedPair
import Theorems.hex_32.hex_aa.Thm_PositivityTheory_Rg_BcB_N3_GL2LinkedPair_det_dg
import Theorems.hex_32.hex_25.Thm_Formalism_L2_Col_detChar_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.GL2LinkedPair
open PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.Pse
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.Rg.BcB.N3.GL2LinkedPair
theorem _root_.solution (χ : kˣ →* ℂˣ) (p : parab k (points (Fin 2))) :
    detChar (Fin 2) χ (p : GL (Fin 2) k) = χ (dg p 0) * χ (dg p 1) := by
  rw [detChar_apply, det_dg, map_mul]
end PositivityTheory.Rg.BcB.N3.GL2LinkedPair
