-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.archProj_inv_mul_finOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:08.873733+00:00
-- url     : https://prove2.me/submissions/826d8966-8f3b-41d7-bf45-6a9609a50a24

import Mathlib
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
import Theorems.hex_cd.hex_ba.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archProj_mul_finEmb_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (A : ArchUnits K n) (u : AdelicGLn.integralFiniteGL K n) :
    (archProj K n A)⁻¹ * finOne K n u = finOne K n u * (archProj K n A)⁻¹ := by
  have h : archProj K n A * finOne K n u = finOne K n u * archProj K n A :=
    Subtype.ext (archProj_mul_finEmb_comm A u)
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]
end GroundTheory.Automorphic.CuspidalSpectrum
