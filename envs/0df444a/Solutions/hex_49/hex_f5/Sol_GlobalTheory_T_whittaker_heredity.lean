-- Prove2me | solution 1 for GlobalTheory.T.whittaker_heredity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:17:11.834474+00:00
-- url     : https://prove2.me/submissions/69181a31-8349-454f-9c3f-4b9696a526e5

import Mathlib
import Definitions.hex_fb.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredity
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_e6.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredityStatement
import Theorems.hex_fb.hex_51.Thm_GlobalTheory_CompanionTheory_Rodier_whitHeredity
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], WhitHeredity k := by
  first | exact @GlobalTheory.CompanionTheory.Rodier.whitHeredity | exact GlobalTheory.CompanionTheory.Rodier.whitHeredity | (intros; apply GlobalTheory.CompanionTheory.Rodier.whitHeredity <;> assumption)
end _root_.GlobalTheory.T
