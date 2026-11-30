-- Prove2me | solution 1 for AgnosticTNS.Aux.LCA.lc_attained_short
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:54:07.721551+00:00
-- url     : https://prove2.me/submissions/80d4f7c1-fd14-44c3-94f1-7237f85daf03

import Mathlib
import Theorems.hex_62.hex_9b.Thm_AgnosticTNS_Aux_NRM_normalise
import Theorems.hex_45.hex_82.Thm_AgnosticTNS_Aux_LEN_normalised_length_le
import Definitions.hex_36.hex_f1.Def_AgnosticTNS_Supplement_lcGraph

open AgnosticTNS AgnosticTNS.Supplement in
theorem solution {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (G : SimpleGraph (Fin n)) (χ : ℕ) :
    ∃ Ls : LearningSequence n, IsNormalised Ls ∧ Ls.L ≤ 2 * n - 1 ∧
      lcSeq d Ls (rr G χ Ls) = lcGraph d G χ := by
  -- the one-step sequence shows the defining set is nonempty
  let one : LearningSequence n :=
    { L := 1, L_pos := Nat.one_pos, S := fun _ => Finset.univ, I := fun _ => ∅,
      F := fun _ => Finset.univ,
      S_nonempty := fun _ => Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩,
      I_lt := by simp, S_eq := by simp, F_disjoint_S := by simp, S_disjoint := by simp,
      F_disjoint := by intro i j h; exact absurd (Subsingleton.elim i j) h,
      parent_unique := by intro j hj; exact absurd (by omega) hj,
      root_no_parent := by simp, S_root := rfl }
  have hne : {c | ∃ Ls : LearningSequence n, lcSeq d Ls (rr G χ Ls) = c}.Nonempty :=
    ⟨_, one, rfl⟩
  obtain ⟨Ls0, h0⟩ := Nat.sInf_mem hne
  obtain ⟨Ls, hN, -, -, hlc⟩ := AgnosticTNS.Aux.NRM.normalise Ls0
  refine ⟨Ls, hN, AgnosticTNS.Aux.LEN.normalised_length_le Ls hN, le_antisymm ?_ ?_⟩
  · unfold lcGraph; rw [← h0]; exact hlc d G χ
  · unfold lcGraph; exact Nat.sInf_le ⟨Ls, rfl⟩
