-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.proj_smul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:07:59.92644+00:00
-- url     : https://prove2.me/submissions/7be0ae25-8242-481d-bcc3-aaff83578b67

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
import Theorems.hex_78.hex_bd.Thm_PositivityTheory_HtPt_Rb_inv_mul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : Type} [AddCommGroup N] [Module F N]
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution (χ : MulChar F R) (g : N → C) (hg : g 0 = 0) (a : F) (x : N) :
    proj χ g (a • x) = algebraMap R C (χ a) * proj χ g x := by
  by_cases ha : a = 0
  · subst ha
    simp only [proj, zero_smul, smul_zero, hg, mul_zero, Finset.sum_const_zero, MulChar.map_zero,
      map_zero, zero_mul]
  · obtain ⟨u, rfl⟩ := (Ne.isUnit ha)
    simp only [proj]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun b => ?_
    simp only [Equiv.coe_mulRight, Units.val_mul, mul_smul, map_mul]
    have key : algebraMap R C (χ (u : F)) * algebraMap R C (χ⁻¹ (u : F)) = 1 := by
      rw [← map_mul, mul_comm, inv_mul_apply, map_one]
    linear_combination (-(algebraMap R C (χ⁻¹ (b : F)) * g ((b : F) • (u : F) • x))) * key
end PositivityTheory.HtPt.Rb
