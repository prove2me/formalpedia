-- Prove2me | solution 1 for TarskiQuasiFPT.UpperBound.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:37:16.303805+00:00
-- url     : https://prove2.me/submissions/b215ae0a-34a4-47fb-ac95-d02360738c99

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_ae.hex_3f.Def_TarskiQuasiFPT_UpperBound_QueryComplexity
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets
import Theorems.hex_58.hex_79.Thm_TarskiQuasiFPT_UpperBound_appendix_A_claim
import Theorems.hex_ee.hex_5e.Thm_TarskiQuasiFPT_UpperBound_Recursion_lemma_12_tree

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound.FG

theorem safe_attain (n d : ℕ) (hn : 1 ≤ n) :
    ∃ U : DecisionTree (Point n d) (Point n d × Label) (Point n d),
      ∀ g : Point n d → Point n d × Label, IsSafe g →
        IsSolution g (U.eval g) ∧ U.queries g ≤ safeTarskiStarQC n d := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨.leaf (fun i => i.elim0), fun g _ => ⟨?_, ?_⟩⟩
    · have hle : ∀ a b : Point n 0, a ≤ b := fun a b i => i.elim0
      simp only [DecisionTree.eval]
      cases h : (g (fun i => i.elim0)).2
      · exact Or.inr ⟨hle _ _, h⟩
      · exact Or.inl ⟨hle _ _, h⟩
    · simp [DecisionTree.queries, safeTarskiStarQC]
  · obtain ⟨A, -, hA⟩ := appendix_A_claim
    obtain ⟨T, hT⟩ := hA n d hn hd
    have hne : (⌈A * 5 ^ d * Real.logb 2 n ^ (⌈Real.logb 2 (((d : ℝ) + 3) / 3)⌉).toNat⌉₊) ∈
        {b : ℕ | ∃ T : DecisionTree (Point n d) (Point n d × Label) (Point n d),
          ∀ f : Point n d → Point n d × Label, IsSafe f →
            IsSolution f (T.eval f) ∧ T.queries f ≤ b} := by
      refine ⟨T, fun f hf => ⟨(hT f hf).1, ?_⟩⟩
      have h1 := (hT f hf).2
      have h2 := Nat.le_ceil (A * 5 ^ d * Real.logb 2 n ^ (⌈Real.logb 2 (((d : ℝ) + 3) / 3)⌉).toNat)
      exact_mod_cast h1.trans h2
    obtain ⟨U, hU⟩ := Nat.sInf_mem ⟨_, hne⟩
    have hd0 : d ≠ 0 := by omega
    refine ⟨U, fun g hg => ⟨(hU g hg).1, ?_⟩⟩
    simp only [safeTarskiStarQC, hd0, if_false]
    exact (hU g hg).2

end TarskiQuasiFPT.UpperBound.FG

open TarskiQuasiFPT.UpperBound in
theorem solution {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (c : Fin k) (hc : (c : ℕ) + 1 = k)
    (Q : QASet n k) (hQ : IsSafeQA Q) (Sm Sp : Finset (Point n k))
    (hSm : Sm ⊆ FixMinus Q) (hSp : Sp ⊆ FixPlus Q)
    (hSm_ne : Sm.Nonempty) (hSp_ne : Sp.Nonempty) (hanti : IsAntipodal c Sm Sp) :
    ∃ T : DecisionTree (Point n k) (Point n k × Label) Unit,
      ∀ g : Point n k → Point n k × Label, IsSafe g → Consistent g Q →
        T.queries g ≤ safeTarskiStarQC n (k / 2 - 1) + 1 ∧
        (Sm ∩ FixMinus (extendQA Q g (queriedPoints T g)) = ∅ ∨
          Sp ∩ FixPlus (extendQA Q g (queriedPoints T g)) = ∅) :=
  Recursion.lemma_12_tree hk c hc Q hQ Sm Sp hSm hSp hSm_ne hSp_ne hanti _
    (fun _ => FG.safe_attain n (k / 2 - 1) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)))
