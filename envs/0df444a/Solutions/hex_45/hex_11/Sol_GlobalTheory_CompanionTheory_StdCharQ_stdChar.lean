-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StdCharQ.stdChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:31.909725+00:00
-- url     : https://prove2.me/submissions/8f61d626-3bf2-4c51-9d37-a945c1673b44

import Mathlib
import Definitions.hex_c2.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GenStable
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Theorems.hex_4a.hex_bc.Thm_GlobalTheory_CompanionTheory_StdCharQ_differentExp_rat
import Theorems.hex_4d.hex_af.Thm_GroundTheory_Global_addCharConductor_localAdelicChar
import Theorems.hex_31.hex_f4.Thm_GroundTheory_Global_continuous_localAdelicChar
import Theorems.hex_2e.hex_d0.Thm_GroundTheory_Global_localAdelicChar_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdCharQ
namespace GlobalTheory.CompanionTheory.StdCharQ
theorem _root_.solution : Ad3.GP.StdChar := by
  intro v
  unfold Ad3.IsStd Ad3.GP.psiF
  refine ⟨continuous_localAdelicChar v, localAdelicChar_ne_one v, ?_⟩
  rw [addCharConductor_localAdelicChar, differentExp_rat, neg_zero]
end GlobalTheory.CompanionTheory.StdCharQ
