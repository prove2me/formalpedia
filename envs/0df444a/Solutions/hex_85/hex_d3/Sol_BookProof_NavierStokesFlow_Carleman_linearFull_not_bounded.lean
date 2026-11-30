-- Prove2me | solution 1 for BookProof.NavierStokesFlow.Carleman.linearFull_not_bounded
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T23:23:12.341029+00:00
-- url     : https://prove2.me/submissions/6500733f-d6b1-457b-bad1-1700d0319589

-- Generated from ChapterNavierStokesCarleman.lean — solution of BookProof.NavierStokesFlow.Carleman.linearFull_not_bounded
import Mathlib
import Definitions.hex_55.hex_73.Def_ChapterNavierStokesCarleman
import Theorems.hex_ed.hex_a3.Thm_BookProof_NavierStokesFlow_Carleman_halfLineFullData_hamiltonian
import Theorems.hex_ce.hex_8c.Thm_BookProof_NavierStokesFlow_Carleman_linearFullData_symbol
import Theorems.hex_f6.hex_6f.Thm_BookProof_NavierStokesFlow_Carleman_norm_nsCoupling_linear
import Theorems.hex_32.hex_5d.Thm_BookProof_NavierStokesFlow_Carleman_tridiagOp_not_bounded
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_dd.hex_cc.Def_ChapterNavierStokesFullEsa
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.Carleman



open scoped ENNReal



open LpNat DiagonalEsa FullEsa

set_option maxHeartbeats 1000000 in
theorem solution :
    ¬ ∃ C : ℝ, ∀ f : linearFullData.D, ‖linearFullData.hamiltonian f‖ ≤ C * ‖f‖ := by

  have hham : (halfLineFullData linearMode 1).hamiltonian
      = tridiagOp (nsCoupling (fun m : ℕ => (m : ℝ) + 1)) := by
    rw [halfLineFullData_hamiltonian, linearFullData_symbol]
  have hnb : ¬ ∃ C : ℝ, ∀ f : lpFiniteModes ℕ,
      ‖tridiagOp (nsCoupling (fun m : ℕ => (m : ℝ) + 1)) f‖ ≤ C * ‖f‖ := by
    refine tridiagOp_not_bounded _ fun C => ?_
    refine ⟨⌈|C|⌉₊, ?_⟩
    rw [norm_nsCoupling_linear]
    have hc : C ≤ |C| := le_abs_self C
    have hn : |C| ≤ (⌈|C|⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  rintro ⟨C, hC⟩
  exact hnb ⟨C, fun f => by rw [← hham]; exact hC f⟩
