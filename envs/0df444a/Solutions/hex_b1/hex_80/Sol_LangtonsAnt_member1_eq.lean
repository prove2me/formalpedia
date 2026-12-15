-- Prove2me | solution 1 for LangtonsAnt.member1_eq
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:32:04.710072+00:00
-- url     : https://prove2.me/submissions/4f1a3bf0-30a9-40b4-86e2-b7951e165631

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
import Theorems.hex_9a.hex_ad.Thm_LangtonsAnt_stretchN_black_iff
import Theorems.hex_5f.hex_59.Thm_LangtonsAnt_stretchN_dir
import Theorems.hex_10.hex_75.Thm_LangtonsAnt_stretchN_pos_low

open LangtonsAnt in
theorem solution (d : Drift) (seam : Int) (cells : List Cell) (n : Nat) (hs : 0 < seam)
    (hw : ∀ z, z ∈ cells → ¬ (seam - 4 ≤ d.lev z ∧ d.lev z < seam)) :
    stretchN d.lvl seam n (ofCells cells) = member1 d seam cells n := by
  have hwhite : ∀ z, seam - 4 ≤ d.lvl.lev z → d.lvl.lev z < seam → (ofCells cells).col z = false := by
    intro z h1 h2
    show decide (z ∈ cells) = false
    exact decide_eq_false (fun hz => hw z hz ⟨h1, h2⟩)
  apply State.ext
  · funext y
    rw [Bool.eq_iff_iff, stretchN_black_iff d.lvl seam n (ofCells cells) hwhite y]
    show (∃ z, decide (z ∈ cells) = true ∧ moveCell d.lvl seam n z = y) ↔
      decide (y ∈ cells.map (moveCell d.lvl seam n)) = true
    rw [decide_eq_true_iff, List.mem_map]
    constructor
    · rintro ⟨z, hz, e⟩
      exact ⟨z, of_decide_eq_true hz, e⟩
    · rintro ⟨z, hz, e⟩
      exact ⟨z, decide_eq_true hz, e⟩
  · show (stretchN d.lvl seam n (ofCells cells)).pos = ⟨0, 0⟩
    rw [stretchN_pos_low d.lvl seam n (ofCells cells) (by
      show d.lev ⟨0, 0⟩ < seam
      simp [Drift.lev]; exact hs)]
    rfl
  · show (stretchN d.lvl seam n (ofCells cells)).dir = Dir.N
    rw [stretchN_dir]
    rfl
