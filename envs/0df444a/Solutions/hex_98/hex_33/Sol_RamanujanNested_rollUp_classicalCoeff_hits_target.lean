-- Prove2me | solution 1 for RamanujanNested.rollUp_classicalCoeff_hits_target
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:55:06.272085+00:00
-- url     : https://prove2.me/submissions/2653e5dd-1890-47d0-b5e4-6effab7406d2

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain
public import Mathlib
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Theorems.hex_bc.hex_36.Thm_RamanujanNested_rollUp_succ


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution :
    ∀ (d : ℕ) (N : ℝ), 1 ≤ N → rollUp (classicalCoeff N) (N + (d : ℝ)) d = N := by
  intro d
  induction d with
  | zero =>
    intro N _
    have h0 : rollUp (classicalCoeff N) (N + ((0 : ℕ) : ℝ)) 0 = N + ((0 : ℕ) : ℝ) := rfl
    rw [h0]
    norm_num
  | succ n ih =>
    intro N hN
    have hN1 : (1 : ℝ) ≤ N + 1 := by linarith
    have hshift : (fun k => classicalCoeff N (k + 1)) = classicalCoeff (N + 1) := by
      funext k; unfold classicalCoeff; push_cast; ring
    have ha1 : classicalCoeff N 1 = N - 1 := by
      unfold classicalCoeff; push_cast; ring
    have hcast : N + ((n + 1 : ℕ) : ℝ) = (N + 1) + (n : ℝ) := by push_cast; ring
    rw [hcast, rollUp_succ, hshift]
    have hih := ih (N + 1) hN1
    rw [hih, ha1]
    have hcore : (1 : ℝ) + (N - 1) * (N + 1) = N ^ 2 := by ring
    rw [hcore]
    exact Real.sqrt_sq (by linarith)
end RamanujanNested
