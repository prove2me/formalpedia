-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.first_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:36:31.85185+00:00
-- url     : https://prove2.me/submissions/e9d76bcc-afb5-49dc-97a5-d47e7565326c

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
import Theorems.hex_81.hex_24.Thm_Formalism_L2_FormalSeriesBounds_FirstVanishing_coeff_l_mulCv
import Theorems.hex_9b.hex_6a.Thm_Formalism_L2_FormalSeriesBounds_FirstVanishing_coeff_l_mulCv_frob
import Theorems.hex_03.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_GmExArith_mm_sub
import Theorems.hex_2d.hex_0d.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_sub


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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : GoodVectorsMulPrimePowerCoefficientsVanish := by
  intro C _ _ V O _ _ dd Y d _ I _ p hrk Hc hAlt g a hbig w x hG hc0 γ lam hW k
  have hB := FirstVanishing.coeff_l_mulCv Y p hG.1.2.1 hG.2 hW.1 hW.2.2.1 k
  have hA := FirstVanishing.coeff_l_mulCv_frob Y hW.1 k
  have h := MaximalIdealCongruence.mm_sub hB hA
  rwa [sub_sub_cancel] at h
end Formalism.L2.FormalSeriesBounds
