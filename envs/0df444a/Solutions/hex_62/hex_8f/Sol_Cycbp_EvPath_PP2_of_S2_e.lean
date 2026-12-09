-- Prove2me | solution 1 for Cycbp.EvPath.PP2_of_S2_e
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:43:09.872038+00:00
-- url     : https://prove2.me/submissions/61996006-b1b6-4ac0-86bf-a7ac1a8b04f9

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Theorems.hex_7a.hex_5e.Thm_Cycbp_PP1_adj
import Theorems.hex_71.hex_27.Thm_Cycbp_PP_rev
import Theorems.hex_99.hex_42.Thm_Cycbp_EvPath_path_up_e
import Theorems.hex_25.hex_b2.Thm_Cycbp_EvPath_path_S0_I_e
import Theorems.hex_2b.hex_00.Thm_Cycbp_EvPath_path_S0_II_e

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

open SimpleGraph

theorem PP2_of_kpath {k n : ℕ} {x y : Fin n} (hxy : x ≠ y) (h : HasKPath (PP k n 1) k x y) :
    (PP k n 2).Adj x y := by
  rw [PP, proc_succ]
  exact Or.inr ⟨hxy, h⟩

/-- Reflection for edges: `xy ∈ P_n^i` iff `(n−1−y)(n−1−x) ∈ P_n^i`. -/
theorem PP_adj_of_rev {k n i : ℕ} {x y : Fin n} (h : (PP k n i).Adj (Fin.rev y) (Fin.rev x)) :
    (PP k n i).Adj x y := ((PP_rev k n i y x).mp h).symm

end Cycbp

namespace Cycbp.EvPath
end Cycbp.EvPath
open Cycbp Cycbp.EvPath
open SimpleGraph

/-- Round 2 for `4 ≤ k` (no parity assumption): differences in `S_2` are edges of `P_n^2`. -/
theorem solution {k n : ℕ} (hk : 4 ≤ k) (hn : 2 * (k - 1) ≤ n)
    {x y : Fin n} (hxy : x.val < y.val) (h : S2 k (y.val - x.val)) : (PP k n 2).Adj x y := by
  obtain ⟨s, p, q, hpq, he, he1⟩ := h
  have hy := y.isLt
  have hne : x ≠ y := fun e => by rw [e] at hxy; omega
  have hrx : (Fin.rev x).val = n - 1 - x.val := by simp [Fin.val_rev]; omega
  have hry : (Fin.rev y).val = n - 1 - y.val := by simp [Fin.val_rev]; omega
  have hner : Fin.rev y ≠ Fin.rev x := fun e => hne (Fin.rev_inj.mp e).symm
  rcases (by omega : 2 ≤ s ∨ s = 1 ∨ s = 0) with hs | rfl | rfl
  · have h2 : 2 * (k - 1) ≤ s * (k - 1) := Nat.mul_le_mul_right _ hs
    exact PP2_of_kpath hne (path_up_e hk (s := s) (p := p) (q := q) (by omega) hpq (by omega)
      (by omega))
  · rw [one_mul] at he
    by_cases hr : x.val + p + (k - 1) < n
    · exact PP2_of_kpath hne (path_up_e hk (s := 1) (p := p) (q := q) le_rfl hpq (by omega) hr)
    · apply PP_adj_of_rev
      exact PP2_of_kpath hner (path_up_e hk (s := 1) (p := p) (q := q) le_rfl hpq
        (by rw [hrx, hry]; omega) (by rw [hry]; omega))
  · rw [zero_mul] at he
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · apply proc_mono k _ (by omega : 1 ≤ 2)
      exact (PP1_adj (by omega)).mpr (by omega)
    by_cases hp1 : p = q + 1
    · apply proc_mono k _ (by omega : 1 ≤ 2)
      exact (PP1_adj (by omega)).mpr (by omega)
    have hpq2 : q + 1 < p := by omega
    have core : ∀ x' y' : Fin n, x'.val < y'.val → y'.val + q = x'.val + p →
        x'.val ≤ n - 1 - y'.val → (PP k n 2).Adj x' y' := by
      intro x' y' hxy' he' hlm
      have hne' : x' ≠ y' := fun e => by rw [e] at hxy'; omega
      have hy' := y'.isLt
      by_cases hl : q ≤ x'.val + 1
      · exact PP2_of_kpath hne' (path_S0_I_e hk hq (by omega) he' hpq2 hl (by omega))
      · exact PP2_of_kpath hne' (path_S0_II_e hk hq (by omega) he' hpq2 (by omega) (by omega))
    by_cases hlm : x.val ≤ n - 1 - y.val
    · exact core x y hxy (by omega) hlm
    · apply PP_adj_of_rev
      exact core (Fin.rev y) (Fin.rev x) (by rw [hrx, hry]; omega) (by rw [hrx, hry]; omega)
        (by rw [hrx, hry]; omega)
