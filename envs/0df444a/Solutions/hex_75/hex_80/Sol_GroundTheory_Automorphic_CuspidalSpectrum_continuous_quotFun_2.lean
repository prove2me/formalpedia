-- Prove2me | solution 2 for GroundTheory.Automorphic.CuspidalSpectrum.continuous_quotFun
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:30:44.440252+00:00
-- url     : https://prove2.me/submissions/5ec979e7-5910-45e0-94b6-679e113e3bbc

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
import Definitions.hex_61.hex_5d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContRep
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
theorem solution {F : normOneGL K n → ℂ} (hF : ∀ γ ∈ Γ₁, ∀ y, F (γ * y) = F y)
    (hc : Continuous F) : Continuous (quotFun F hF) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold quotFun; first | fun_prop | continuity | measurability | simp_all | aesop)
