-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.primal_dynamics
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:55:47.280108+00:00
-- url     : https://prove2.me/submissions/8e64ccf9-3bb0-409c-abd4-482c947c0b45

import Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
import Definitions.hex_ca.hex_35.Def_V7_Proofs_Stage3BelowTwoS3F_PrimalTrajectory
import Theorems.hex_1a.hex_e9.Thm_V7_Stage3BelowTwoS3F_primalState_succ
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_d3.hex_38.Thm_V7_Stage3BelowTwoS3F_increment_formula
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
import Theorems.hex_fa.hex_60.Thm_V7_Stage3BelowTwoS3F_weight_sub_increment_sq
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt



set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (p : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (oracle : PairOracle d) (z : Point d) (fstar : ℝ) :
    BelowPrimalDynamics (primalData p n oracle z fstar) := by
  refine ⟨hn, ?_, ?_, increment_at, ?_, rfl, rfl, rfl, ?_⟩
  · change weight n 0 = 1 / 4
    rw [weight_of_lt hn]
    norm_num
  · change weight n n = weight n (n - 1)
    rw [weight_at, weight_of_lt (show n - 1 < n by omega)]
    have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      push_cast
      ring
    rw [hcast]
  · intro k hk
    exact ⟨weight_of_lt hk, increment_of_lt hk,
      increment_formula hk, weight_sub_increment_sq hk⟩
  · intro k hk
    change
      (primalState p n oracle (k + 1)).s =
          (primalState p n oracle k).s -
            increment n k • oracle.gradient (primalState p n oracle k).x ∧
      (primalState p n oracle (k + 1)).v =
          belowMirrorMap p (primalState p n oracle (k + 1)).s ∧
      (primalState p n oracle (k + 1)).x =
          (weight n k / weight n (k + 1)) • (primalState p n oracle k).x +
          (increment n (k + 1) / weight n (k + 1)) •
            (primalState p n oracle (k + 1)).v +
          (increment n k / weight n (k + 1)) •
            ((primalState p n oracle (k + 1)).v -
              (primalState p n oracle k).v)
    rw [primalState_succ]
    exact ⟨rfl, rfl, rfl⟩
end V7.Stage3BelowTwoS3F
