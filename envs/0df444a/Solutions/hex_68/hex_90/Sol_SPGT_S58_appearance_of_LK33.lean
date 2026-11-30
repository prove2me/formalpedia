-- Prove2me | solution 1 for SPGT.S58.appearance_of_LK33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:16:00.208154+00:00
-- url     : https://prove2.me/submissions/b16a7f07-1365-44f7-895b-32ba23be7c4c

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : ContainsLK33 G) :
    ∃ R : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → List V, IsAppearance K33 G R ∧ IsK33App K33 R := by
  obtain ⟨f⟩ := h
  classical
  let R : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → List V := fun u v =>
    if hh : K33.Adj u v then [f ⟨s(u, v), hh⟩] else []
  have hR : ∀ u v (hh : K33.Adj u v), R u v = [f ⟨s(u, v), hh⟩] := by
    intro u v hh; exact dif_pos hh
  have hsw : ∀ u v (hh : K33.Adj u v),
      f ⟨s(v, u), hh.symm⟩ = f ⟨s(u, v), hh⟩ := by
    intro u v hh; congr 2; exact Sym2.eq_swap
  have hne_of : ∀ u v w x, s(u, v) ≠ s(w, x) → ∀ (h1 : K33.Adj u v) (h2 : K33.Adj w x),
      f ⟨s(u, v), h1⟩ ≠ f ⟨s(w, x), h2⟩ := by
    intro u v w x hne h1 h2 heq
    have := f.injective heq
    exact hne (congrArg Subtype.val this)
  refine ⟨R, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨⟨SimpleGraph.Iso.refl⟩, ?_⟩⟩
  · intro u v huv
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp [hR u v huv]
    · simp [hR u v huv]
    · rw [hR u v huv]; intro i j
      fin_cases i; fin_cases j; simp
    · rw [hR u v huv, hR v u huv.symm, hsw u v huv]; simp
  · intro u v w x huv hwx hne y hy hy'
    rw [hR u v huv, List.mem_singleton] at hy
    rw [hR w x hwx, List.mem_singleton] at hy'
    exact hne_of u v w x hne huv hwx (hy.symm.trans hy')
  · intro u v w x huv hwx a b c d y hy z hz hadj
    rw [hR u v huv, List.mem_singleton] at hy
    rw [hR w x hwx, List.mem_singleton] at hz
    subst hy; subst hz
    rw [f.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists] at hadj
    obtain ⟨-, p, hp1, hp2⟩ := hadj
    simp only [Sym2.mem_iff] at hp1 hp2
    rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
    exacts [a (h1.symm.trans h2), b (h1.symm.trans h2), c (h1.symm.trans h2), d (h1.symm.trans h2)]
  · intro u v w huv huw hvw y hy z hz
    rw [hR u v huv, List.mem_singleton] at hy
    rw [hR u w huw, List.mem_singleton] at hz
    subst hy; subst hz
    rw [hR u v huv, hR u w huw]
    simp only [List.head?_cons, true_and, iff_true]
    rw [f.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists]
    refine ⟨?_, u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    intro heq
    have h2 := congrArg Subtype.val heq
    simp only at h2
    rcases Sym2.eq_iff.mp h2 with ⟨-, h3⟩ | ⟨h3, -⟩
    · exact hvw h3
    · exact huw.ne h3
  · refine ⟨fun u => Sum.elim (fun _ => 0) (fun _ => 1) u, ?_⟩
    intro u v huv
    rw [hR u v huv]
    clear_value R
    rcases u with u | u <;> rcases v with v | v <;> simp at huv ⊢
  · intro u v huv; rw [hR u v huv]; rfl
