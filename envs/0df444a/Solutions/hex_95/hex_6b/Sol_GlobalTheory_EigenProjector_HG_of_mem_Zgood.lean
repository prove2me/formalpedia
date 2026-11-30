-- Prove2me | solution 1 for GlobalTheory.EigenProjector.HG_of_mem_Zgood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T18:11:30.186499+00:00
-- url     : https://prove2.me/submissions/9cf807b7-2694-4d5b-b081-1929ebee8606

import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodParIffGoodSig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
noncomputable section
open GlobalTheory GlobalTheory.EigenProjector
namespace GlobalTheory.EigenProjector
theorem _root_.solution (D : D7) (i : D.nd.Loc) (π : D.nd.X i) (hπ : π ∈ D.nd.Zgood i) :
    HG D.nd D.naut i := ⟨π, (D.Zgood_tie i π).1 hπ⟩
end GlobalTheory.EigenProjector
