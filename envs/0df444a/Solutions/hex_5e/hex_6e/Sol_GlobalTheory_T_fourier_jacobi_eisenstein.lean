-- Prove2me | solution 1 for GlobalTheory.T.fourier_jacobi_eisenstein
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:37:56.776718+00:00
-- url     : https://prove2.me/submissions/3b53b6c1-51d8-4c50-a46e-5abfab2e1617

import Mathlib
import Definitions.hex_a2.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierJacobiEisenstein
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_c0.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierJacobiEisensteinStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_12.hex_23.Thm_GlobalTheory_CompanionTheory_FJE_fjEis
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Rsw
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ZUnfold → ThTwist → FJEis := by
  first | exact @GlobalTheory.CompanionTheory.FJE.fjEis | exact GlobalTheory.CompanionTheory.FJE.fjEis | (intros; apply GlobalTheory.CompanionTheory.FJE.fjEis <;> assumption)
end _root_.GlobalTheory.T
