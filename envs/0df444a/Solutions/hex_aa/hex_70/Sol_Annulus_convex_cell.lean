-- Prove2me | solution 1 for Annulus.convex_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:02.227518+00:00
-- url     : https://prove2.me/submissions/c0ba5ac0-ec8b-4055-bbd7-9ec2320f187f

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) (S A : Finset ι) : Convex ℝ (cell P S A) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  refine ⟨?_, fun k hk => ⟨fun hkA => ?_, fun hkA => ?_⟩⟩
  · have := (convex_ball (0 : Plane) 1) (mem_ball_zero_iff.2 hx.1) (mem_ball_zero_iff.2 hy.1)
      ha.le hb.le hab
    exact mem_ball_zero_iff.1 this
  · have h1 := (hx.2 k hk).1 hkA
    have h2 := (hy.2 k hk).1 hkA
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have := add_lt_add (mul_lt_mul_of_pos_left h1 ha) (mul_lt_mul_of_pos_left h2 hb)
    rw [← add_mul, hab, one_mul] at this
    exact this
  · have h1 := (hx.2 k hk).2 hkA
    have h2 := (hy.2 k hk).2 hkA
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    have := add_lt_add (mul_lt_mul_of_pos_left h1 ha) (mul_lt_mul_of_pos_left h2 hb)
    rw [← add_mul, hab, one_mul] at this
    exact this
end Annulus
