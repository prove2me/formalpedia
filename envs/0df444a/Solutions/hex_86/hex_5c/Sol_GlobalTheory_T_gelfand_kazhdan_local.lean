-- Prove2me | solution 1 for GlobalTheory.T.gelfand_kazhdan_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:07:38.791336+00:00
-- url     : https://prove2.me/submissions/50575fc2-6f4c-4e4a-91ff-0e1b06fe937f

import Mathlib
import Definitions.hex_9a.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandKazhdanLocal
import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_ac.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandKazhdanLocalStatement
import Theorems.hex_da.hex_b0.Thm_GlobalTheory_CompanionTheory_GenGK_gkLocal_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.IrreducibleAdmissibleGL → Zc.Cos.GKLocal k := by
  first | exact @GlobalTheory.CompanionTheory.GenGK.gkLocal_gen | exact GlobalTheory.CompanionTheory.GenGK.gkLocal_gen | (intros; apply GlobalTheory.CompanionTheory.GenGK.gkLocal_gen <;> assumption)
end _root_.GlobalTheory.T
