-- Prove2me | solution 1 for Formalism.IndefR.Conj.labOf_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:39:37.067217+00:00
-- url     : https://prove2.me/submissions/634f33a6-9720-46f2-aa6e-7245716126e8

import Definitions.hex_b2.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_IsThPKernelSigBase
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ed.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjLemmas
import Theorems.hex_7e.hex_59.Thm_Formalism_IndefR_Conj_labUnique
import Theorems.hex_8e.hex_b8.Thm_Formalism_IndefR_Conj_isLabOf_labOf
import Theorems.hex_f8.hex_d3.Thm_Formalism_IndefR_Conj_isLabOf_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.FrobeniusOrbits
open Formalism Formalism.IndefR Formalism.IndefR.Conj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Conj
theorem _root_.solution (σ : D.what₂.LL →+* ℂ) :
    labOf ((starRingEnd ℂ).comp σ) = (labOf (D := D) σ).flip :=
  labUnique _ _ _ (isLabOf_labOf _) (isLabOf_conj (isLabOf_labOf σ))
end Formalism.IndefR.Conj
