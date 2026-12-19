-- Prove2me | solution 1 for UpperTheory.V.Af.Smo.twistRed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:39:09.989702+00:00
-- url     : https://prove2.me/submissions/4f5bebd3-5549-4d17-8646-d91e897c013d

import Mathlib
import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb
import Definitions.hex_96.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_TwistRed
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_c1.hex_66.Thm_GlobalTheory_CuspRep_CG_twist_mul
import Theorems.hex_51.hex_a4.Thm_GlobalTheory_CuspRep_CuspSub_twist_mul
import Theorems.hex_9d.hex_03.Thm_GlobalTheory_Mem_UnrAe_finite_ramified
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist
import Theorems.hex_8d.hex_49.Thm_UpperTheory_V_TR_CuspSub_twist_mul
import Theorems.hex_00.hex_16.Thm_UpperTheory_V_TR_CuspSub_twist_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (whittaker)
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin pLoc sFin sLoc)
open UpperTheory.V UpperTheory.V.Af.Smo
open UpperTheory.V.TR (Rinf Lie chart infGL pInf sInf toL lmul oneL invSet CuspSub)
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff Topology
namespace UpperTheory.V.Af.Smo
theorem _root_.solution :
    UpperTheory.V.Af.Smo.TwistRed := by
  intro E _ _ _ n π π' χ
  refine ⟨fun hs => ?_, fun h => ?_⟩
  · filter_upwards [hs, Filter.eventually_cofinite.2 (GlobalTheory.Mem.UnrAe.finite_ramified χ)] with w ⟨B, h1, h2⟩ hu
    exact ⟨_, h1.twist hu, h2.twist hu⟩
  · have h' := h.twist χ⁻¹
    rwa [← CuspSub.twist_mul, ← CuspSub.twist_mul, mul_inv_cancel, CuspSub.twist_one, CuspSub.twist_one] at h'
end UpperTheory.V.Af.Smo
