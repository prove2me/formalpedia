-- Prove2me | solution 1 for CryptologyCity.cdh_to_dlog
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T21:04:20.730229+00:00
-- url     : https://prove2.me/submissions/a253aa49-5a81-45a6-a61e-82c4d1e74958

import Mathlib
import Definitions.hex_07.hex_cb.Def_CryptologyCity_DLogGames

set_option autoImplicit false
open CryptologyCity
open scoped ENNReal

theorem solution {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ) [NeZero p]
    (hg : IsCyclicGroupOfOrder g p) (A : DLogAdversary G p) :
    dlogAdv g p A ≤ cdhAdv g p (fun X Y => (A X).map fun x' => Y ^ x'.val) := by
  have hpow : ∀ x y : ZMod p, (g ^ y.val) ^ x.val = g ^ (x * y).val := by
    intro x y
    rw [← pow_mul, pow_eq_pow_iff_modEq, hg.orderOf_eq, ZMod.val_mul, mul_comm]
    exact (Nat.mod_modEq _ _).symm
  unfold dlogAdv cdhAdv dlogGame cdhGame
  rw [PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun x => mul_le_mul_of_nonneg_left ?_ (zero_le)
  have key : ∀ y : ZMod p,
      ((A (g ^ x.val)).bind fun x' => PMF.pure (decide (x' = x))) true ≤
      (((A (g ^ x.val)).map fun x' => (g ^ y.val) ^ x'.val).bind fun Z =>
        PMF.pure (decide (Z = g ^ (x * y).val))) true := by
    intro y
    rw [PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun x' => mul_le_mul_of_nonneg_left ?_ (zero_le)
    by_cases h : x' = x
    · subst h; simp [hpow]
    · simp [h]
  calc ((A (g ^ x.val)).bind fun x' => PMF.pure (decide (x' = x))) true
      = ∑' y, (PMF.uniformOfFintype (ZMod p)) y *
          ((A (g ^ x.val)).bind fun x' => PMF.pure (decide (x' = x))) true := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ ∑' y, (PMF.uniformOfFintype (ZMod p)) y *
          ((((A (g ^ x.val)).map fun x' => (g ^ y.val) ^ x'.val).bind fun Z =>
            PMF.pure (decide (Z = g ^ (x * y).val))) true) :=
        ENNReal.tsum_le_tsum fun y => mul_le_mul_of_nonneg_left (key y) (zero_le)
    _ = _ := (PMF.bind_apply _ _ _).symm
