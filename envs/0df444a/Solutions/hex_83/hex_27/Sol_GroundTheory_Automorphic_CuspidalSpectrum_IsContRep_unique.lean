-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.IsContRep.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:29:15.470478+00:00
-- url     : https://prove2.me/submissions/b8af9675-c211-45da-ae90-0bf6caa5b859

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
import Definitions.hex_61.hex_5d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContRep
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable {μ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
namespace IsContRep
theorem _root_.solution {φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)} {F F' : normOneGL K n → ℂ}
    (h : IsContRep μ φ F) (h' : IsContRep μ φ F') : F = F' :=
  (h.1.ae_eq_iff_eq μ h'.1).1 (h.2.2.symm.trans h'.2.2)
end IsContRep
end GroundTheory.Automorphic.CuspidalSpectrum
