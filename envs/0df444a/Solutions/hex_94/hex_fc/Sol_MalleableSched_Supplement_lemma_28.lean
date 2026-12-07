-- Prove2me | solution 1 for MalleableSched.Supplement.lemma_28
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:54:20.203932+00:00
-- url     : https://prove2.me/submissions/9b0faca7-5ceb-4373-8848-cc38bb6e4449

import Mathlib
import Definitions.hex_c8.hex_b8.Def_ContPatrol_Multigraph

namespace MalleableSched.Supplement

/-- **Lemma 28 (Hakimi, 1965: an orientation with in-degree at least half the degree).**
Fotakis, Matuschke & Papadigenopoulos, *Assigning and Scheduling Generalized Malleable Jobs under
Subadditive or Submodular Processing Speeds*, arXiv:2111.06225v2, Appendix C.1, Lemma 28, p.30:
"Let G = (V, E) be an undirected graph. For v ∈ V, let d(v) be the degree of node v in G. There is
an orientation of G such that the in-degree of each node v ∈ V is at least ⌊d(v)/2⌋."

**Formalization Note.** `G` is a finite multigraph (the published `ContPatrol.Multigraph`):
finitely many edges `E`, each with two ends `src e`, `tgt e`; loops and parallel edges are allowed
and the vertex type `V` is arbitrary (vertices outside every edge have degree `0`). The degree
`G.deg v` counts a loop twice. An orientation picks, for each edge `e`, one of its two darts
`(e, o e)`; its head is `G.head (e, o e)` (`tgt e` if `o e`, else `src e`), and the in-degree of
`v` is the number of edges whose head is `v`. `⌊d(v)/2⌋` is natural-number division. A simple graph
is the case without loops or parallel edges. -/
theorem lemma_28_p2o_stage3 {V E : Type} [Fintype E] [DecidableEq V] (G : ContPatrol.Multigraph V E) :
    ∃ o : E → Bool, ∀ v : V,
      G.deg v / 2 ≤ (Finset.univ.filter (fun e => G.head (e, o e) = v)).card := by
        classical
        have key : ∀ n : ℕ, ∀ (S : Finset E) (s t : E → V), S.card = n → ∃ o : E → Bool, ∀ v : V,
            ((S.filter (fun e => s e = v)).card + (S.filter (fun e => t e = v)).card) / 2 ≤
              (S.filter (fun e => (if o e then t e else s e) = v)).card := by
          intro n
          induction n with
          | zero =>
            intro S s t hS
            rw [Finset.card_eq_zero] at hS
            subst hS
            exact ⟨fun _ => true, fun v => by simp⟩
          | succ n ih =>
            intro S s t hS
            by_cases hm : ∃ e1 ∈ S, ∃ e2 ∈ S, e1 ≠ e2 ∧ s e1 = s e2
            · obtain ⟨e1, h1, e2, h2, hne, hb⟩ := hm
              have hcard : (S.erase e2).card = n := by
                rw [Finset.card_erase_of_mem h2, hS]; rfl
              obtain ⟨o', ho'⟩ := ih (S.erase e2) (Function.update s e1 (t e1))
                (Function.update t e1 (t e2)) hcard
              refine ⟨fun e => if e = e1 then !o' e1 else if e = e2 then o' e1 else o' e, fun v => ?_⟩
              have h1' : e1 ∈ S.erase e2 := Finset.mem_erase.mpr ⟨hne, h1⟩
              have decomp : ∀ f : E → ℕ, ∑ e ∈ S, f e
                  = f e2 + (f e1 + ∑ e ∈ (S.erase e2).erase e1, f e) := by
                intro f
                rw [Finset.add_sum_erase _ _ h1', Finset.add_sum_erase _ _ h2]
              have decomp' : ∀ f : E → ℕ, ∑ e ∈ S.erase e2, f e
                  = f e1 + ∑ e ∈ (S.erase e2).erase e1, f e := by
                intro f
                rw [Finset.add_sum_erase _ _ h1']
              have hT : ∀ e ∈ (S.erase e2).erase e1, e ≠ e1 ∧ e ≠ e2 := by
                intro e he
                simp only [Finset.mem_erase] at he
                exact ⟨he.1, he.2.1⟩
              have hv := ho' v
              simp only [Finset.card_filter] at hv ⊢
              rw [decomp, decomp, decomp]
              rw [decomp', decomp', decomp'] at hv
              have r1 : ∑ e ∈ (S.erase e2).erase e1, (if Function.update s e1 (t e1) e = v then 1 else 0)
                  = ∑ e ∈ (S.erase e2).erase e1, (if s e = v then 1 else 0) :=
                Finset.sum_congr rfl (fun e he => by rw [Function.update_of_ne (hT e he).1])
              have r2 : ∑ e ∈ (S.erase e2).erase e1, (if Function.update t e1 (t e2) e = v then 1 else 0)
                  = ∑ e ∈ (S.erase e2).erase e1, (if t e = v then 1 else 0) :=
                Finset.sum_congr rfl (fun e he => by rw [Function.update_of_ne (hT e he).1])
              have r3 : ∑ e ∈ (S.erase e2).erase e1, (if (if o' e then Function.update t e1 (t e2) e
                    else Function.update s e1 (t e1) e) = v then 1 else 0)
                  = ∑ e ∈ (S.erase e2).erase e1, (if (if (if e = e1 then !o' e1 else if e = e2 then o' e1 else o' e) then t e else s e) = v then 1 else 0) :=
                Finset.sum_congr rfl (fun e he => by
                  rw [Function.update_of_ne (hT e he).1, Function.update_of_ne (hT e he).1,
                    if_neg (hT e he).1, if_neg (hT e he).2])
              rw [r1, r2, r3] at hv
              generalize ∑ e ∈ (S.erase e2).erase e1, (if s e = v then 1 else 0) = A at hv ⊢
              generalize ∑ e ∈ (S.erase e2).erase e1, (if t e = v then 1 else 0) = B at hv ⊢
              generalize ∑ e ∈ (S.erase e2).erase e1, (if (if (if e = e1 then !o' e1 else if e = e2 then o' e1 else o' e) then t e else s e) = v then 1 else 0) = C at hv ⊢
              simp only [Function.update_self, if_neg hne.symm, if_neg hne, if_true, ite_true, ↓reduceIte] at hv ⊢
              rw [← hb]
              generalize o' e1 = b at hv ⊢
              cases b <;> simp only [Bool.not_true, Bool.not_false, if_true, if_false, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;>
                split_ifs at hv ⊢ <;> (try simp only [zero_add, add_zero] at hv ⊢) <;> omega
            · push Not at hm
              refine ⟨fun _ => true, fun v => ?_⟩
              have hle : (S.filter (fun e => s e = v)).card ≤ 1 := by
                rw [Finset.card_le_one]
                intro a ha b hb
                simp only [Finset.mem_filter] at ha hb
                by_contra h
                exact hm a ha.1 b hb.1 h (ha.2.trans hb.2.symm)
              simp only [if_true]
              omega
        obtain ⟨o, ho⟩ := key _ Finset.univ G.src G.tgt rfl
        refine ⟨o, fun v => ?_⟩
        have := ho v
        unfold ContPatrol.Multigraph.deg ContPatrol.Multigraph.head
        convert this using 3

end MalleableSched.Supplement

theorem solution : type_of% @MalleableSched.Supplement.lemma_28_p2o_stage3 := @MalleableSched.Supplement.lemma_28_p2o_stage3
