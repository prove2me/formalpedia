-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.twVec_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T13:47:10.218127+00:00
-- url     : https://prove2.me/submissions/422fa0a9-7ee7-4942-834d-0bf49bb772d4

import Mathlib
import Definitions.hex_51.hex_eb.Def_GroundTheory_AutomorphicForms_CuspidalSplittingCoeff
import Definitions.hex_bd.hex_39.Def_GroundTheory_AutomorphicForms_CuspidalSplittingPositivity
import Theorems.hex_aa.hex_49.Thm_GroundTheory_Automorphic_Parabolic_normChar_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Topology ComplexConjugate
open scoped Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
  {ω : GL (Fin n) F → ℂ} {K : Subgroup (GL (Fin n) F)} {f : Module.Dual ℂ V}
variable (hωπ : HasCentralChar π ω) {v : V} (hv : v ≠ 0)
include hωπ hv
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (x : V) (a g : GL (Fin n) F) :
    twVec π ω x (a * g) = ((normChar ω a : ℂ)⁻¹) • π a (twVec π ω x g) := by
  unfold twVec
  rw [map_smul, smul_smul, map_mul, Module.End.mul_apply, normChar_mul hωπ hv]
  push_cast
  rw [mul_inv, mul_comm]
end GroundTheory.Automorphic.Parabolic
