-- Prove2me | solution 1 for Erdos128.Slab.grotzsch_apex_zero
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:51:37.981459+00:00
-- url     : https://prove2.me/submissions/6a32fb36-281e-4268-a10e-62bbc9618999

import Mathlib
import Definitions.hex_94.hex_15.Def_E128_Grotzsch
import Theorems.hex_88.hex_05.Thm_Erdos128_Slab_exists_pair_ge
import Theorems.hex_f7.hex_7d.Thm_Erdos128_Slab_exists_half_fold

section
namespace Erdos128.Slab

open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

omit [DecidableEq V] in
/-- If the fold has no bad edge of positive weight, some half has edge weight at most `1/50`. -/
theorem exists_half_le_of_badIn_eq_zero {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v)
    (hx1 : ∑ v, x v = 1) (f : V → Fin 5) (hbad : badIn G f univ x = 0) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧ edgeW G y ≤ 1 / 50 := by
  obtain ⟨i₀, hi₀⟩ := exists_pair_ge hx1 f
  obtain ⟨y, hy, hys, hyw⟩ := exists_half_fold (G := G) hx0 hx1 f i₀
  refine ⟨y, hy, hys, hyw.trans ?_⟩
  rw [hbad, add_zero]
  exact max_le (by norm_num) (by linarith)

end

end Erdos128.Slab
end

section
namespace Erdos128.Slab

open Finset

/-- Only edges at the apex fail to fold onto `C₅`. -/
theorem apexFold_bad : ∀ a b : Fin 11,
    grotzsch.Adj a b → ¬ cycAdj (apexFold a) (apexFold b) → a = 10 ∨ b = 10 := by decide

end Erdos128.Slab
end

open Erdos128
open Erdos128.Slab
open Finset
theorem solution (x : Fin 11 → ℝ) (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (hz : x 10 = 0) :
    ∃ y : Fin 11 → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW grotzsch y ≤ 1 / 50 := by
  refine exists_half_le_of_badIn_eq_zero hx0 hx1 apexFold ?_
  unfold badIn
  rw [div_eq_zero_iff]; left
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  split_ifs with h
  · rcases apexFold_bad a b h.1 h.2.1 with rfl | rfl <;> simp [hz]
  · rfl
