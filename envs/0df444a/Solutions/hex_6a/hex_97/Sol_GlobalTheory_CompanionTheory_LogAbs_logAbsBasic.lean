-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LogAbs.logAbsBasic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:57:51.852731+00:00
-- url     : https://prove2.me/submissions/c5a33c7d-b17d-4663-8733-a0876cb77d8c

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_33.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogAbsBasicFacts
import Theorems.hex_e4.hex_e2.Thm_GlobalTheory_CompanionTheory_LogAbs_support_log_finite
import Theorems.hex_d4.hex_aa.Thm_GlobalTheory_CompanionTheory_LogAbs_logAbs_mul
import Theorems.hex_bf.hex_f8.Thm_GlobalTheory_CompanionTheory_LogAbs_logAbs_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LogAbs
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CompanionTheory.LogAbs
theorem _root_.solution : LogAbsBasic := fun _ _ _ _ =>
  ⟨support_log_finite, logAbs_mul, logAbs_algebraMap⟩
end GlobalTheory.CompanionTheory.LogAbs
