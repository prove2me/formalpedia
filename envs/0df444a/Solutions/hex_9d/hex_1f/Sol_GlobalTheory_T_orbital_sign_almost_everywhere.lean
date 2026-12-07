-- Prove2me | solution 1 for GlobalTheory.T.orbital_sign_almost_everywhere
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:29:07.963077+00:00
-- url     : https://prove2.me/submissions/ce7d13bc-1543-436a-8e22-637a214514da

import Mathlib
import Definitions.hex_79.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitalSignAlmostEverywhere
import Definitions.hex_4a.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_WeylSplitting_WeylSplit
import Definitions.hex_b2.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitalSignAlmostEverywhereStatement
import Theorems.hex_57.hex_bd.Thm_GlobalTheory_CompanionTheory_KapOrbAE_kapOrbAE
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.BCT PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.G2
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : KapOrbAE := by
  first | exact @GlobalTheory.CompanionTheory.KapOrbAE.kapOrbAE | exact GlobalTheory.CompanionTheory.KapOrbAE.kapOrbAE | (intros; apply GlobalTheory.CompanionTheory.KapOrbAE.kapOrbAE <;> assumption)
end _root_.GlobalTheory.T
