-- Prove2me | solution 1 for AccelNewtonDinkelbach.Supplement.theorem_4_11
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:14:55.001883+00:00
-- url     : https://prove2.me/submissions/0f376549-3aad-4df5-95d5-10ecd973a274

import Mathlib
import Definitions.hex_78.hex_55.Def_AccelNewtonDinkelbach_Supplement_Algorithm3

open AccelNewtonDinkelbach
open AccelNewtonDinkelbach.Supplement

set_option autoImplicit false

/-- **Theorem 4.11 (linear iteration bound in every phase).**
Dadush, Koh, Natura, Végh, arXiv:2004.08634v4, Theorem 4.11, p.17.

There is one absolute constant `C > 0` such that for every M2VPI system, every node order, every
execution of phases `0, …, k−1` of Algorithm 3 that continues to phase `k`, and every start of
Algorithm 1 at line 14 of phase `k`: every execution of Algorithm 1 with the Grapevine oracle has
at most `C · |E(G^(k))|` iterates.

**Formalization Note** Bounding the length of every partial execution `s 1, …, s N` asserts
termination as well as the bound: a non-terminating execution would have prefixes of every
length. `∃ C` precedes every instance, so `C` is absolute; the paper gives no numeric constant.
`|E(G^(k))|` is the number of arcs out of the first `k` processed nodes (`k` is 0-indexed here,
so this is `PhaseEdges order (k+1)`), and it is at least 1 whenever line 14 runs. -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n m : ℕ) (M : M2VPI n m) (order : Fin n → Fin n), Function.Bijective order →
        ∀ (ys : ℕ → Fin n → EReal), ys 0 = (fun _ => ⊤) → ∀ k : Fin n,
          (∀ j : Fin n, j < k → M.PhaseStep order j (ys j.val) (some (ys (j.val + 1)))) →
          ∀ s0 : M2VPI.InnerState n, M.Line14Start order k (ys k.val) s0 →
          ∀ (s : ℕ → M2VPI.InnerState n) (N : ℕ), s 1 = s0 →
            M.InnerRun (M.PhaseEdges order (k.val + 1)) (order k) s N →
            (N : ℝ) ≤ C * M2VPI.activeArcCount (M.PhaseEdges order (k.val + 1)) := by
              open M2VPI in
              · open Classical in
                suffices key :
                    ∀ (halving_lemma : ∀ (δ f g : ℕ → ℝ) (a T : ℕ) (hf : ∀ i, a ≤ i → i ≤ T → f i < 0) (hg : ∀ i, a ≤ i → i ≤ T → g i < 0) (valid : ∀ i j, a ≤ i → i ≤ T → a ≤ j → j ≤ T → f j ≤ f i + g i * (δ j - δ i)) (step : ∀ i, a ≤ i → i < T →
                        δ (i+1) = δ i - f i / g i ∨ δ (i+1) = 2 * (δ i - f i / g i) - δ i) (unsucc : ∀ i, a ≤ i → i < T → δ (i+1) = δ i - f i / g i →
                        2 * (δ i - f i / g i) - δ i ≤ δ T),
                      (∀ i, a ≤ i → i < T → 0 < f i + g i * (δ T - δ i) - f T) ∧
                      (∀ i, a ≤ i → i + 1 ≤ T →
                        f (i+1) + g (i+1) * (δ T - δ (i+1)) - f T ≤ f i + g i * (δ T - δ i) - f T) ∧
                      (∀ i, a ≤ i → i + 2 ≤ T →
                        f (i+2) + g (i+2) * (δ T - δ (i+2)) - f T ≤ (f i + g i * (δ T - δ i) - f T) / 2)),
                    ∀ (count_lemma : ∀ (m : ℕ) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e) (x : ℕ → Fin m → ℝ) (hx : ∀ i e, 0 ≤ x i e) (E : ℕ → ℝ) (a b : ℕ) (hE : ∀ i, a ≤ i → i < b → E i = ∑ e, w e * x i e) (hpos : ∀ i, a ≤ i → i < b → 0 < E i) (hdec : ∀ i, a ≤ i → i + 1 < b → E (i+1) ≤ E i) (hhalf : ∀ i, a ≤ i → i + 2 < b → E (i+2) ≤ E i / 2) (hmono : ∀ i j e, a ≤ i → i < j → j < b → 0 < w e → 0 < x i e → 0 < x j e → x i e ≤ x j e),
                      b ≤ a + 2 * m + 2),
                    ∀ (split_append : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n),
                      ∀ (Q R : List (Fin m)) (s t : SplitNode n),
                        M.IsSplitWalkEdges A u s t (Q ++ R) ↔ ∃ v, M.IsSplitWalkEdges A u s v Q ∧ M.IsSplitWalkEdges A u v t R),
                    ∀ (cost_append : ∀ {n m : ℕ} (M : M2VPI n m),
                      ∀ (Q R : List (Fin m)),
                      Walk.cost M (Q ++ R) = Walk.cost M Q + Walk.gain M Q * Walk.cost M R ∧
                      Walk.gain M (Q ++ R) = Walk.gain M Q * Walk.gain M R),
                    ∀ (gain_pos : ∀ {n m : ℕ} (M : M2VPI n m),
                      ∀ (Q : List (Fin m)), 0 < Walk.gain M Q),
                    ∀ (telescope : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (L : SplitNode n → EReal) (hF : ¬ M.HasViolatedArc A u L),
                      ∀ (es : List (Fin m)) (s t : SplitNode n),
                        M.IsSplitWalkEdges A u s t es → L s ≤ (Walk.cost M es : EReal) + (Walk.gain M es : EReal) * L t),
                    ∀ (grapevine_basic : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (I O : SplitNode n → EReal) (P : M.SplitWalk A u) (h : M.Grapevine A u I O P),
                      O none = I none ∧ (∀ v, O v ≤ I v) ∧ P.start = some u ∧
                        O (some u) = (P.walkCost : EReal) + (P.walkGain : EReal) * I P.finish),
                    ∀ (grapevine_nobot : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (I O : SplitNode n → EReal) (P : M.SplitWalk A u) (h : M.Grapevine A u I O P) (hI : ∀ v, I v ≠ ⊥),
                      ∀ v, O v ≠ ⊥),
                    ∀ (bf_converge : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (L0 : SplitNode n → EReal) (hL0 : ¬ M.HasViolatedArc A u L0) (x : ℝ) (hx : L0 none ≠ ⊤) (L' : SplitNode n → EReal) (hL' : ¬ M.HasViolatedArc A u L') (hle : ∀ v, L' v ≤ Function.update L0 none (x : EReal) v) (hbot : ∀ v, L' v ≠ ⊥) (O : SplitNode n → EReal) (P : M.SplitWalk A u) (h : M.Grapevine A u (Function.update L0 none (x : EReal)) O P),
                      ¬ M.HasViolatedArc A u O),
                    ∀ (nobot_run : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (s : ℕ → InnerState n) (N : ℕ) (hrun : M.InnerRun A u s N) (h1 : ∀ v, (s 1).labels v ≠ ⊥),
                      ∀ i, 1 ≤ i → i ≤ N → ∀ v, (s i).labels v ≠ ⊥),
                    ∀ (nobot_line14 : ∀ {n m : ℕ} (M : M2VPI n m) (order : Fin n → Fin n) (k : Fin n) (y : Fin n → EReal) (s0 : InnerState n) (hy : ∀ v, y v ≠ ⊥) (h : M.Line14Start order k y s0),
                      ∀ v, s0.labels v ≠ ⊥),
                    ∀ (nobot_phases : ∀ {n m : ℕ} (M : M2VPI n m) (order : Fin n → Fin n) (ys : ℕ → Fin n → EReal) (hys0 : ys 0 = fun _ => ⊤) (k : Fin n) (hph : ∀ j : Fin n, j < k → M.PhaseStep order j (ys j.val) (some (ys (j.val + 1)))),
                      ∀ v, ys k.val v ≠ ⊥),
                    ∀ (flow_facts : ∀ {n m : ℕ} (M : M2VPI n m),
                      let fl : List (Fin m) → Fin m → ℝ := fun es e => es.foldr (fun a acc => (if a = e then 1 else 0) + M.gain a * acc) 0
                      (∀ es e, 0 ≤ fl es e) ∧ (∀ es e, 0 < fl es e → e ∈ es) ∧
                      (∀ Q R e, e ∉ Q → e ∉ R → fl (Q ++ e :: R) e = Walk.gain M Q) ∧
                      (∀ C e, 1 ≤ fl (e :: C) e)),
                    ∀ (flow_identity : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (L : SplitNode n → EReal) (hF : ¬ M.HasViolatedArc A u L),
                      let w : Fin m → ℝ := fun e => if A e ∧ L (M.splitTail e) ≠ ⊤ ∧ L (M.splitTail e) ≠ ⊥ ∧
                          L (M.splitHead u e) ≠ ⊤ ∧ L (M.splitHead u e) ≠ ⊥ then
                          M.cost e + M.gain e * (L (M.splitHead u e)).toReal - (L (M.splitTail e)).toReal else 0
                      let fl : List (Fin m) → Fin m → ℝ := fun es e => es.foldr (fun a acc => (if a = e then 1 else 0) + M.gain a * acc) 0
                      (∀ e, 0 ≤ w e) ∧
                      ∀ (es : List (Fin m)) (s t : SplitNode n), M.IsSplitWalkEdges A u s t es → L s ≠ ⊥ → L t ≠ ⊤ →
                        L s ≠ ⊤ ∧ L t ≠ ⊥ ∧
                        ∑ e, w e * fl es e = Walk.cost M es + Walk.gain M es * (L t).toReal - (L s).toReal),
                    ∀ (closed_zero : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (Lp Li Ln LT : SplitNode n → EReal) (hFp : ¬ M.HasViolatedArc A u Lp) (hFi : ¬ M.HasViolatedArc A u Li) (hFn : ¬ M.HasViolatedArc A u Ln) (hFT : ¬ M.HasViolatedArc A u LT) (dp di dn dT fp fi fn fT : ℝ) (hnp : Lp none = dp) (hni : Li none = di) (hnn : Ln none = dn) (hnT : LT none = dT) (hup : Lp (some u) = ((dp + fp : ℝ) : EReal)) (hui : Li (some u) = ((di + fi : ℝ) : EReal)) (hun : Ln (some u) = ((dn + fn : ℝ) : EReal)) (huT : LT (some u) = ((dT + fT : ℝ) : EReal)) (hstrict : di + fi < dp + fp) (hdn : dn < di) (hdec : ∀ v, v ≠ none → Li v ≤ Lp v) (Q C R : List (Fin m)) (e : Fin m) (hval : M.IsSplitWalkEdges A u (some u) none (Q ++ (e :: C) ++ (e :: R))) (htight : di + fi = Walk.cost M (Q ++ (e :: C) ++ (e :: R)) +
                        Walk.gain M (Q ++ (e :: C) ++ (e :: R)) * di),
                      (if A e ∧ LT (M.splitTail e) ≠ ⊤ ∧ LT (M.splitTail e) ≠ ⊥ ∧
                          LT (M.splitHead u e) ≠ ⊤ ∧ LT (M.splitHead u e) ≠ ⊥ then
                          M.cost e + M.gain e * (LT (M.splitHead u e)).toReal - (LT (M.splitTail e)).toReal else 0) = 0),
                    ∀ (subpath_mono : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (Li Lj : SplitNode n → EReal) (hFi : ¬ M.HasViolatedArc A u Li) (hFj : ¬ M.HasViolatedArc A u Lj) (di dj fi fj : ℝ) (hni : Li none = di) (hnj : Lj none = dj) (hui : Li (some u) = ((di + fi : ℝ) : EReal)) (huj : Lj (some u) = ((dj + fj : ℝ) : EReal)) (hd : dj < di) (Qi Ri Qj Rj : List (Fin m)) (e : Fin m) (hvi : M.IsSplitWalkEdges A u (some u) none (Qi ++ e :: Ri)) (hvj : M.IsSplitWalkEdges A u (some u) none (Qj ++ e :: Rj)) (hti : di + fi = Walk.cost M (Qi ++ e :: Ri) + Walk.gain M (Qi ++ e :: Ri) * di) (htj : dj + fj = Walk.cost M (Qj ++ e :: Rj) + Walk.gain M (Qj ++ e :: Rj) * dj),
                      Walk.gain M Qi ≤ Walk.gain M Qj),
                    ∃ C : ℝ, 0 < C ∧
                      ∀ (n m : ℕ) (M : M2VPI n m) (order : Fin n → Fin n), Function.Bijective order →
                        ∀ (ys : ℕ → Fin n → EReal), ys 0 = (fun _ => ⊤) → ∀ k : Fin n,
                          (∀ j : Fin n, j < k → M.PhaseStep order j (ys j.val) (some (ys (j.val + 1)))) →
                          ∀ s0 : M2VPI.InnerState n, M.Line14Start order k (ys k.val) s0 →
                          ∀ (s : ℕ → M2VPI.InnerState n) (N : ℕ), s 1 = s0 →
                            M.InnerRun (M.PhaseEdges order (k.val + 1)) (order k) s N →
                            (N : ℝ) ≤ C * M2VPI.activeArcCount (M.PhaseEdges order (k.val + 1)) by
                  have halving_lemma : ∀ (δ f g : ℕ → ℝ) (a T : ℕ) (hf : ∀ i, a ≤ i → i ≤ T → f i < 0) (hg : ∀ i, a ≤ i → i ≤ T → g i < 0) (valid : ∀ i j, a ≤ i → i ≤ T → a ≤ j → j ≤ T → f j ≤ f i + g i * (δ j - δ i)) (step : ∀ i, a ≤ i → i < T →
                        δ (i+1) = δ i - f i / g i ∨ δ (i+1) = 2 * (δ i - f i / g i) - δ i) (unsucc : ∀ i, a ≤ i → i < T → δ (i+1) = δ i - f i / g i →
                        2 * (δ i - f i / g i) - δ i ≤ δ T),
                      (∀ i, a ≤ i → i < T → 0 < f i + g i * (δ T - δ i) - f T) ∧
                      (∀ i, a ≤ i → i + 1 ≤ T →
                        f (i+1) + g (i+1) * (δ T - δ (i+1)) - f T ≤ f i + g i * (δ T - δ i) - f T) ∧
                      (∀ i, a ≤ i → i + 2 ≤ T →
                        f (i+2) + g (i+2) * (δ T - δ (i+2)) - f T ≤ (f i + g i * (δ T - δ i) - f T) / 2) := by
                    intro δ f g a T hf hg valid step unsucc
                    clear key
                    obtain ⟨q, hqdef⟩ : ∃ q : ℕ → ℝ, ∀ i, q i = f i / g i := ⟨fun i => f i / g i, fun _ => rfl⟩
                    have hfq : ∀ i, a ≤ i → i ≤ T → f i = q i * g i := by
                      intro i h1 h2
                      rw [hqdef, div_mul_cancel₀]
                      exact ne_of_lt (hg i h1 h2)
                    have hqpos : ∀ i, a ≤ i → i ≤ T → 0 < q i := by
                      intro i h1 h2
                      rw [hqdef]; exact div_pos_of_neg_of_neg (hf i h1 h2) (hg i h1 h2)
                    simp only [← hqdef] at step unsucc
                    have hstep : ∀ i, a ≤ i → i < T → δ (i+1) ≤ δ i - q i := by
                      intro i h1 h2
                      have := hqpos i h1 h2.le
                      rcases step i h1 h2 with h | h <;> rw [h] <;> linarith
                    have hmono : ∀ n j, a ≤ j → j + n = T → δ T ≤ δ j := by
                      intro n
                      induction n with
                      | zero =>
                        intro j _ h
                        have hj : j = T := by omega
                        rw [hj]
                      | succ n ih =>
                        intro j h1 h2
                        have := ih (j+1) (by omega) (by omega)
                        have := hstep j h1 (by omega)
                        have := hqpos j h1 (by omega)
                        linarith
                    have hT : ∀ j, a ≤ j → j ≤ T → δ T ≤ δ j := fun j h1 h2 => hmono (T - j) j h1 (by omega)
                    have hfT : ∀ i, a ≤ i → i ≤ T → f i ≤ f T := by
                      intro i h1 h2
                      have h := valid T i (by omega) le_rfl h1 h2
                      have h3 := hT i h1 h2
                      have h4 := hg T (by omega) le_rfl
                      linarith [mul_nonneg (neg_nonneg.mpr h4.le) (sub_nonneg.mpr h3)]
                    have hgmono : ∀ i, a ≤ i → i < T → g i ≤ g (i+1) := by
                      intro i h1 h2
                      have e1 := valid (i+1) i (by omega) (by omega) h1 h2.le
                      have e2 := valid i (i+1) h1 h2.le (by omega) (by omega)
                      have := hstep i h1 h2
                      have := hqpos i h1 h2.le
                      have hd : δ (i+1) < δ i := by linarith
                      by_contra hc
                      push_neg at hc
                      linarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hd)]
                    have hEmono : ∀ i, a ≤ i → i + 1 ≤ T →
                        f (i+1) + g (i+1) * (δ T - δ (i+1)) - f T ≤ f i + g i * (δ T - δ i) - f T := by
                      intro i h1 h2
                      have e1 := valid i (i+1) h1 (by omega) (by omega) h2
                      have hgm := hgmono i h1 (by omega)
                      have h3 := hT (i+1) (by omega) h2
                      linarith [mul_nonneg (sub_nonneg.mpr hgm) (show 0 ≤ δ (i+1) - δ T by linarith)]
                    refine ⟨?_, hEmono, ?_⟩
                    · intro i h1 h2
                      have := hstep i h1 h2
                      have := hT (i+1) (by omega) h2
                      have := hfq i h1 h2.le
                      have := hf T (by omega) le_rfl
                      linarith [mul_nonneg (neg_nonneg.mpr (hg i h1 h2.le).le)
                        (show 0 ≤ -(δ T - δ i + q i) by linarith)]
                    · intro i h1 h2
                      have hE1 : f (i+1+1) + g (i+1+1) * (δ T - δ (i+1+1)) - f T
                          ≤ f (i+1) + g (i+1) * (δ T - δ (i+1)) - f T := hEmono (i+1) (by omega) (by omega)
                      have hE0 := hEmono i h1 (by omega)
                      have hg01 := hgmono i h1 (by omega)
                      have hg12 := hgmono (i+1) (by omega) (by omega)
                      have hf2T := hfT (i+1+1) (by omega) h2
                      have hf2 := hf (i+1+1) (by omega) h2
                      have hf1 := hf (i+1) (by omega) (by omega)
                      have hfT' := hf T (by omega) le_rfl
                      have hg2 := hg (i+1+1) (by omega) h2
                      have hg0 := hg i h1 (by omega)
                      have hq1 := hqpos (i+1) (by omega) (by omega)
                      have hq0 := hqpos i h1 (by omega)
                      have hfq1 := hfq (i+1) (by omega) (by omega)
                      have hfq0 := hfq i h1 (by omega)
                      have hs0 := hstep i h1 (by omega)
                      have hT1 := hT (i+1) (by omega) (by omega)
                      have hT2 := hT (i+1+1) (by omega) h2
                      show f (i+1+1) + g (i+1+1) * (δ T - δ (i+1+1)) - f T ≤ (f i + g i * (δ T - δ i) - f T) / 2
                      rcases step (i+1) (by omega) (by omega) with hs | hs
                      · have hu := unsucc (i+1) (by omega) (by omega) hs
                        linarith [mul_nonneg (neg_nonneg.mpr hg0.le) (show 0 ≤ -(δ (i+1) - δ i + q i) by linarith),
                          mul_nonneg (show 0 ≤ g (i+1+1) - g i by linarith) (show 0 ≤ δ (i+1) - δ T by linarith),
                          mul_nonneg (neg_nonneg.mpr hg2.le)
                            (show 0 ≤ 2 * (δ T - δ (i+1+1)) - (δ T - δ (i+1)) by linarith)]
                      · have v := valid (i+1+1) (i+1) (by omega) h2 (by omega) (by omega)
                        have hv' : g (i+1+1) * (δ (i+1) - δ (i+1+1)) = 2 * (g (i+1+1) * q (i+1)) := by
                          rw [hs]; ring
                        have hprod : g (i+1) * δ (i+1+1) = g (i+1) * δ (i+1) - 2 * (g (i+1) * q (i+1)) := by
                          rw [hs]; ring
                        have hgg : g (i+1) ≤ 2 * g (i+1+1) := by
                          by_contra hc
                          push_neg at hc
                          linarith [mul_pos hq1 (sub_pos.mpr hc)]
                        linarith [mul_nonneg (show 0 ≤ 2 * g (i+1+1) - g (i+1) by linarith)
                          (show 0 ≤ δ (i+1+1) - δ T by linarith)]
                  have count_lemma : ∀ (m : ℕ) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e) (x : ℕ → Fin m → ℝ) (hx : ∀ i e, 0 ≤ x i e) (E : ℕ → ℝ) (a b : ℕ) (hE : ∀ i, a ≤ i → i < b → E i = ∑ e, w e * x i e) (hpos : ∀ i, a ≤ i → i < b → 0 < E i) (hdec : ∀ i, a ≤ i → i + 1 < b → E (i+1) ≤ E i) (hhalf : ∀ i, a ≤ i → i + 2 < b → E (i+2) ≤ E i / 2) (hmono : ∀ i j e, a ≤ i → i < j → j < b → 0 < w e → 0 < x i e → 0 < x j e → x i e ≤ x j e),
                      b ≤ a + 2 * m + 2 := by
                    intro m w hw x hx E a b hE hpos hdec hhalf hmono
                    clear key
                    clear halving_lemma
                    by_contra hcon
                    push_neg at hcon
                    have hab : a < b := by omega
                    have hmonoE : ∀ i j, a ≤ i → i ≤ j → j < b → E j ≤ E i := by
                      intro i j hi hij
                      induction j, hij using Nat.le_induction with
                      | base => intro _; exact le_rfl
                      | succ k hik ih =>
                        intro hk
                        exact (hdec k (by omega) hk).trans (ih (by omega))
                    have hterm : ∀ i, a ≤ i → i < b → ∀ e, w e * x i e ≤ E i := by
                      intro i hi hib e
                      rw [hE i hi hib]
                      exact Finset.single_le_sum (f := fun e => w e * x i e)
                        (fun e _ => mul_nonneg (hw e) (hx i e)) (Finset.mem_univ e)
                    have hJ : ∀ e, ∃ j, a ≤ j ∧ j < b ∧ ∀ i, a ≤ i → i < b → w e * x i e ≤ w e * x j e := by
                      intro e
                      obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.Ico a b) (fun i => w e * x i e)
                        ⟨a, Finset.mem_Ico.mpr ⟨le_refl _, hab⟩⟩
                      rw [Finset.mem_Ico] at hj
                      exact ⟨j, hj.1, hj.2, fun i hi hib => hjmax i (Finset.mem_Ico.mpr ⟨hi, hib⟩)⟩
                    choose J hJa hJb hJmax using hJ
                    obtain ⟨A, hAdef⟩ : ∃ A : Fin m → ℝ, ∀ e, A e = w e * x (J e) e := ⟨_, fun _ => rfl⟩
                    have P1 : ∀ i, a ≤ i → i < b → ∀ e, w e * x i e ≤ A e := by
                      intro i hi hib e
                      rw [hAdef e]
                      exact hJmax e i hi hib
                    have P2 : ∀ i, a ≤ i → i < b → ∀ e, E i < A e → w e * x i e = 0 := by
                      intro i hi hib e hlt
                      rw [hAdef e] at hlt
                      by_contra hne
                      have hpos' : 0 < w e * x i e := lt_of_le_of_ne (mul_nonneg (hw e) (hx i e)) (Ne.symm hne)
                      have hwe : 0 < w e := by
                        rcases (hw e).lt_or_eq with h | h
                        · exact h
                        · rw [← h, zero_mul] at hpos'; exact absurd hpos' (lt_irrefl _)
                      have hxi : 0 < x i e := by
                        rcases (hx i e).lt_or_eq with h | h
                        · exact h
                        · rw [← h, mul_zero] at hpos'; exact absurd hpos' (lt_irrefl _)
                      rcases Nat.lt_or_ge i (J e) with h | h
                      · have h1 := hterm (J e) (hJa e) (hJb e) e
                        have h2 := hmonoE i (J e) hi h.le (hJb e)
                        linarith
                      · have hAp : 0 < w e * x (J e) e := lt_trans (hpos i hi hib) hlt
                        have hxJ : 0 < x (J e) e := by
                          rcases (hx (J e) e).lt_or_eq with h' | h'
                          · exact h'
                          · rw [← h', mul_zero] at hAp; exact absurd hAp (lt_irrefl _)
                        have hle : w e * x (J e) e ≤ w e * x i e := by
                          rcases h.lt_or_eq with h' | h'
                          · exact mul_le_mul_of_nonneg_left (hmono (J e) i e (hJa e) h' hib hwe hxJ hxi) (hw e)
                          · rw [h']
                        have h3 := hterm i hi hib e
                        linarith
                    have F : ∀ i, a ≤ i → i < b → ∀ T : Finset (Fin m), (∀ f, f ∉ T → E i < A f) →
                        E i ≤ ∑ e ∈ T, A e := by
                      intro i hi hib T hT
                      calc E i = ∑ e, w e * x i e := hE i hi hib
                        _ ≤ ∑ e, if e ∈ T then A e else 0 := by
                            apply Finset.sum_le_sum
                            intro e _
                            split_ifs with he
                            · exact P1 i hi hib e
                            · exact (P2 i hi hib e (hT e he)).le
                        _ = ∑ e ∈ T, A e := by rw [Finset.sum_ite_mem, Finset.univ_inter]
                    have main : ∀ t, a + 2 * t < b → ∃ T : Finset (Fin m), T.card + t ≤ m ∧
                        (∀ e ∈ T, ∀ f, f ∉ T → A e ≤ A f) ∧ E (a + 2 * t) ≤ ∑ e ∈ T, A e := by
                      intro t
                      induction t with
                      | zero =>
                        intro h
                        refine ⟨Finset.univ, by simp, fun e _ f hf => absurd (Finset.mem_univ f) hf, ?_⟩
                        exact F _ (by omega) h _ (fun f hf => absurd (Finset.mem_univ f) hf)
                      | succ t ih =>
                        intro h
                        obtain ⟨T, hcard, hdown, hle⟩ := ih (by omega)
                        have hne : T.Nonempty := by
                          rw [Finset.nonempty_iff_ne_empty]
                          rintro rfl
                          rw [Finset.sum_empty] at hle
                          have := hpos (a + 2 * t) (by omega) (by omega)
                          linarith
                        obtain ⟨g, hg, hgmax⟩ := Finset.exists_max_image T A hne
                        refine ⟨T.erase g, ?_, ?_, ?_⟩
                        · have h1 := Finset.card_erase_of_mem hg
                          have h2 := Finset.card_pos.mpr hne
                          omega
                        · intro e he f hf
                          rw [Finset.mem_erase] at he hf
                          by_cases hfg : f = g
                          · rw [hfg]; exact hgmax e he.2
                          · exact hdown e he.2 f (fun hfT => hf ⟨hfg, hfT⟩)
                        · have hsum := Finset.add_sum_erase T A hg
                          have hh := hhalf (a + 2 * t) (by omega) (by omega)
                          have heq : a + 2 * (t + 1) = a + 2 * t + 2 := by ring
                          rw [heq]
                          by_cases hc : A g ≤ ∑ e ∈ T.erase g, A e
                          · linarith
                          · push_neg at hc
                            apply F _ (by omega) (by omega)
                            intro f hf
                            have hlt : E (a + 2 * t + 2) < A g := by linarith
                            by_cases hfg : f = g
                            · rw [hfg]; exact hlt
                            · rw [Finset.mem_erase] at hf
                              have hfT : f ∉ T := fun hfT => hf ⟨hfg, hfT⟩
                              exact lt_of_lt_of_le hlt (hdown g hg f hfT)
                    obtain ⟨T, hcard, -, -⟩ := main (m + 1) (by omega)
                    omega
                  have split_append : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n),
                      ∀ (Q R : List (Fin m)) (s t : SplitNode n),
                        M.IsSplitWalkEdges A u s t (Q ++ R) ↔ ∃ v, M.IsSplitWalkEdges A u s v Q ∧ M.IsSplitWalkEdges A u v t R := by
                    intro n m M A u
                    clear key
                    clear halving_lemma count_lemma
                    intro Q R
                    induction Q with
                    | nil =>
                      intro s t
                      simp only [List.nil_append, M2VPI.IsSplitWalkEdges]
                      constructor
                      · intro h; exact ⟨s, rfl, h⟩
                      · rintro ⟨v, rfl, h⟩; exact h
                    | cons e es ih =>
                      intro s t
                      simp only [List.cons_append, M2VPI.IsSplitWalkEdges, ih]
                      constructor
                      · rintro ⟨h1, h2, v, h3, h4⟩; exact ⟨v, ⟨h1, h2, h3⟩, h4⟩
                      · rintro ⟨v, ⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, v, h3, h4⟩
                  have cost_append : ∀ {n m : ℕ} (M : M2VPI n m),
                      ∀ (Q R : List (Fin m)),
                      Walk.cost M (Q ++ R) = Walk.cost M Q + Walk.gain M Q * Walk.cost M R ∧
                      Walk.gain M (Q ++ R) = Walk.gain M Q * Walk.gain M R := by
                    intro n m M
                    clear key
                    clear halving_lemma count_lemma split_append
                    intro Q R
                    induction Q with
                    | nil => simp [M2VPI.Walk.cost, M2VPI.Walk.gain]
                    | cons e es ih =>
                      simp only [List.cons_append, M2VPI.Walk.cost, M2VPI.Walk.gain, ih.1, ih.2]
                      constructor <;> ring
                  have gain_pos : ∀ {n m : ℕ} (M : M2VPI n m),
                      ∀ (Q : List (Fin m)), 0 < Walk.gain M Q := by
                    intro n m M
                    clear key
                    clear halving_lemma count_lemma split_append cost_append
                    intro Q
                    induction Q with
                    | nil => simp [M2VPI.Walk.gain]
                    | cons e es ih =>
                      simp only [M2VPI.Walk.gain]
                      exact mul_pos (M.gain_pos e) ih

                  -- K2 telescoping feasibility
                  have telescope : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (L : SplitNode n → EReal) (hF : ¬ M.HasViolatedArc A u L),
                      ∀ (es : List (Fin m)) (s t : SplitNode n),
                        M.IsSplitWalkEdges A u s t es → L s ≤ (Walk.cost M es : EReal) + (Walk.gain M es : EReal) * L t := by
                    intro n m M A u L hF
                    clear key
                    clear halving_lemma count_lemma split_append cost_append
                    have hid : ∀ (x : EReal) (c γ c' γ' : ℝ), 0 < γ →
                        (c:EReal) + (γ:EReal) * ((c':EReal) + (γ':EReal) * x)
                          = ((c + γ*c' : ℝ):EReal) + ((γ*γ':ℝ):EReal) * x := by
                      intro x c γ c' γ' hγ
                      rw [EReal.left_distrib_of_nonneg_of_ne_top (by exact_mod_cast hγ.le) (EReal.coe_ne_top _)]
                      rw [← add_assoc, ← mul_assoc]; norm_cast
                    intro es
                    induction es with
                    | nil =>
                      intro s t h
                      simp only [M2VPI.IsSplitWalkEdges] at h
                      subst h
                      simp [M2VPI.Walk.cost, M2VPI.Walk.gain]
                    | cons e es ih =>
                      intro s t h
                      simp only [M2VPI.IsSplitWalkEdges] at h
                      obtain ⟨hA, hs, hrest⟩ := h
                      have h1 : L s ≤ (M.cost e : EReal) + (M.gain e : EReal) * L (M.splitHead u e) := by
                        by_contra hc
                        exact hF ⟨e, hA, by rw [hs]; exact lt_of_not_ge hc⟩
                      have h2 := ih _ _ hrest
                      have h3 : (M.cost e : EReal) + (M.gain e : EReal) * L (M.splitHead u e) ≤
                          (M.cost e : EReal) + (M.gain e : EReal) *
                            ((Walk.cost M es : EReal) + (Walk.gain M es : EReal) * L t) := by
                        have hg : (0 : EReal) ≤ (M.gain e : EReal) := by exact_mod_cast (M.gain_pos e).le
                        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hg)
                      rw [hid _ _ _ _ _ (M.gain_pos e)] at h3
                      simp only [M2VPI.Walk.cost, M2VPI.Walk.gain]
                      exact h1.trans h3

                  -- K3 Grapevine basics
                  have grapevine_basic : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (I O : SplitNode n → EReal) (P : M.SplitWalk A u) (h : M.Grapevine A u I O P),
                      O none = I none ∧ (∀ v, O v ≤ I v) ∧ P.start = some u ∧
                        O (some u) = (P.walkCost : EReal) + (P.walkGain : EReal) * I P.finish := by
                    intro n m M A u I O P h
                    clear key
                    clear halving_lemma count_lemma split_append cost_append telescope
                    have hid : ∀ (x : EReal) (c γ c' γ' : ℝ), 0 < γ →
                        (c:EReal) + (γ:EReal) * ((c':EReal) + (γ':EReal) * x)
                          = ((c + γ*c' : ℝ):EReal) + ((γ*γ':ℝ):EReal) * x := by
                      intro x c γ c' γ' hγ
                      rw [EReal.left_distrib_of_nonneg_of_ne_top (by exact_mod_cast hγ.le) (EReal.coe_ne_top _)]
                      rw [← add_assoc, ← mul_assoc]; norm_cast
                    obtain ⟨ys, pred, h0, hstep, hO, hstart, hedges⟩ := h
                    set N := Fintype.card (SplitNode n) with hN
                    have hle : ∀ i < N, ∀ v, ys (i+1) v ≤ ys i v := by
                      intro i hi v
                      rw [(hstep i hi).1 v, M2VPI.grapevineUpdate]
                      exact sInf_le (Or.inl rfl)
                    have hnone : ∀ i < N, ys (i+1) none = ys i none := by
                      intro i hi
                      apply le_antisymm (hle i hi none)
                      rw [(hstep i hi).1 none, M2VPI.grapevineUpdate]
                      apply le_sInf
                      rintro z (hz | ⟨e, _, he, _⟩)
                      · rw [Set.mem_singleton_iff] at hz; rw [hz]
                      · simp [M2VPI.splitTail] at he
                    have hnoneR : ∀ r ≤ N, ys r none = ys 0 none := by
                      intro r
                      induction r with
                      | zero => intro _; rfl
                      | succ r ih => intro hr; rw [hnone r (by omega), ih (by omega)]
                    have hleR : ∀ r ≤ N, ∀ v, ys r v ≤ ys 0 v := by
                      intro r
                      induction r with
                      | zero => intro _ v; exact le_rfl
                      | succ r ih => intro hr v; exact (hle r (by omega) v).trans (ih (by omega) v)
                    have htrace : ∀ r ≤ N, ∀ v, ∃ t, M.IsSplitWalkEdges A u v t (M.traceEdges u pred r v) ∧
                        ys r v = (Walk.cost M (M.traceEdges u pred r v) : EReal) +
                          (Walk.gain M (M.traceEdges u pred r v) : EReal) * ys 0 t := by
                      intro r
                      induction r with
                      | zero =>
                        intro _ v
                        refine ⟨v, ?_, ?_⟩
                        · simp [M2VPI.traceEdges, M2VPI.IsSplitWalkEdges]
                        · simp [M2VPI.traceEdges, M2VPI.Walk.cost, M2VPI.Walk.gain]
                      | succ r ih =>
                        intro hr v
                        have hP := (hstep r (by omega)).2 v
                        cases hp : pred (r+1) v with
                        | none =>
                          obtain ⟨t, ht1, ht2⟩ := ih (by omega) v
                          have heq : ys (r+1) v = ys r v := by
                            apply le_antisymm (hle r (by omega) v)
                            by_contra hc
                            rw [if_pos (lt_of_not_ge hc)] at hP
                            obtain ⟨e, he, _⟩ := hP
                            rw [hp] at he; exact absurd he (by simp)
                          refine ⟨t, ?_, ?_⟩
                          · simp only [M2VPI.traceEdges, hp]; exact ht1
                          · simp only [M2VPI.traceEdges, hp]; rw [heq]; exact ht2
                        | some e =>
                          split_ifs at hP with hlt
                          · obtain ⟨e', he', hA, htl, hval⟩ := hP
                            rw [hp] at he'
                            cases he'
                            obtain ⟨t, ht1, ht2⟩ := ih (by omega) (M.splitHead u e)
                            refine ⟨t, ?_, ?_⟩
                            · simp only [M2VPI.traceEdges, hp, M2VPI.IsSplitWalkEdges]
                              exact ⟨hA, htl, ht1⟩
                            · simp only [M2VPI.traceEdges, hp, M2VPI.Walk.cost, M2VPI.Walk.gain]
                              rw [hval, ht2, hid _ _ _ _ _ (M.gain_pos e)]
                          · rw [hp] at hP; exact absurd hP (by simp)
                    have huniq : ∀ (es : List (Fin m)) (s t t' : SplitNode n), M.IsSplitWalkEdges A u s t es →
                        M.IsSplitWalkEdges A u s t' es → t = t' := by
                      intro es
                      induction es with
                      | nil =>
                        intro s t t' h1 h2
                        simp only [M2VPI.IsSplitWalkEdges] at h1 h2
                        rw [← h1, ← h2]
                      | cons e es ih =>
                        intro s t t' h1 h2
                        simp only [M2VPI.IsSplitWalkEdges] at h1 h2
                        exact ih _ _ _ h1.2.2 h2.2.2
                    refine ⟨?_, ?_, hstart, ?_⟩
                    · rw [hO, h0.symm]; exact hnoneR N le_rfl
                    · intro v; rw [hO, ← h0]; exact hleR N le_rfl v
                    · obtain ⟨t, ht1, ht2⟩ := htrace N le_rfl (some u)
                      have hv := P.valid
                      rw [hstart, hedges] at hv
                      have hft : P.finish = t := huniq _ _ _ _ hv ht1
                      rw [hO, ht2, M2VPI.SplitWalk.walkCost, M2VPI.SplitWalk.walkGain, hedges, hft, h0]
                  have grapevine_nobot : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (I O : SplitNode n → EReal) (P : M.SplitWalk A u) (h : M.Grapevine A u I O P) (hI : ∀ v, I v ≠ ⊥),
                      ∀ v, O v ≠ ⊥ := by
                    intro n m M A u I O P h hI
                    clear key
                    clear halving_lemma count_lemma split_append cost_append telescope grapevine_basic
                    obtain ⟨ys, pred, h0, hstep, hO, _, _⟩ := h
                    set N := Fintype.card (SplitNode n) with hN
                    have hval : ∀ (c γ : ℝ) (y : EReal), 0 < γ → y ≠ ⊥ → (c : EReal) + (γ : EReal) * y ≠ ⊥ := by
                      intro c γ y hγ hy
                      induction y using EReal.rec with
                      | bot => exact absurd rfl hy
                      | coe x => norm_cast; exact EReal.coe_ne_bot _
                      | top => rw [EReal.coe_mul_top_of_pos hγ, EReal.coe_add_top]; exact top_ne_bot
                    have hR : ∀ r ≤ N, ∀ v, ys r v ≠ ⊥ := by
                      intro r
                      induction r with
                      | zero => intro _ v; rw [h0]; exact hI v
                      | succ r ih =>
                        intro hr v
                        rw [(hstep r (by omega)).1 v, M2VPI.grapevineUpdate]
                        set S : Set EReal := {ys r v} ∪ {z | ∃ e, A e ∧ M.splitTail e = v ∧
                          z = (M.cost e : EReal) + (M.gain e : EReal) * ys r (M.splitHead u e)} with hS
                        let f : Option (Fin m) → EReal := fun o => match o with
                          | none => ys r v
                          | some e => (M.cost e : EReal) + (M.gain e : EReal) * ys r (M.splitHead u e)
                        have hsub : S ⊆ Set.range f := by
                          rintro z (hz | ⟨e, _, _, hz⟩)
                          · rw [Set.mem_singleton_iff] at hz; exact ⟨none, hz.symm⟩
                          · exact ⟨some e, hz.symm⟩
                        have hfin : S.Finite := (Set.finite_range f).subset hsub
                        have hne : S.Nonempty := ⟨ys r v, Or.inl rfl⟩
                        have hmem := hne.csInf_mem hfin
                        rcases hmem with hz | ⟨e, _, _, hz⟩
                        · rw [Set.mem_singleton_iff] at hz; rw [hz]; exact ih (by omega) v
                        · rw [hz]; exact hval _ _ _ (M.gain_pos e) (ih (by omega) _)
                    intro v; rw [hO]; exact hR N le_rfl v
                  have bf_converge : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (L0 : SplitNode n → EReal) (hL0 : ¬ M.HasViolatedArc A u L0) (x : ℝ) (hx : L0 none ≠ ⊤) (L' : SplitNode n → EReal) (hL' : ¬ M.HasViolatedArc A u L') (hle : ∀ v, L' v ≤ Function.update L0 none (x : EReal) v) (hbot : ∀ v, L' v ≠ ⊥) (O : SplitNode n → EReal) (P : M.SplitWalk A u) (h : M.Grapevine A u (Function.update L0 none (x : EReal)) O P),
                      ¬ M.HasViolatedArc A u O := by
                    intro n m M A u L0 hL0 x hx L' hL' hle hbot O P h
                    clear key
                    clear halving_lemma count_lemma split_append cost_append telescope grapevine_basic grapevine_nobot
                    classical
                    have hmono : ∀ (c g : ℝ) (a b : EReal), 0 < g → a ≤ b →
                        (c:EReal) + (g:EReal) * a ≤ (c:EReal) + (g:EReal) * b := by
                      intro c g a b hg hab
                      gcongr
                    have htop : ∀ (c g : ℝ), 0 < g → (c:EReal) + (g:EReal) * ⊤ = ⊤ := by
                      intro c g hg
                      rw [EReal.coe_mul_top_of_pos hg, EReal.coe_add_top]
                    have hcomp : ∀ (c1 g1 c g : ℝ) (z : EReal), 0 < g1 → 0 < g →
                        (c1:EReal) + (g1:EReal) * ((c:EReal) + (g:EReal) * z)
                          = ((c1 + g1*c : ℝ):EReal) + ((g1*g:ℝ):EReal) * z := by
                      intro c1 g1 c g z hg1 hg
                      induction z using EReal.rec with
                      | bot =>
                        rw [EReal.coe_mul_bot_of_pos hg, EReal.add_bot, EReal.coe_mul_bot_of_pos hg1,
                          EReal.add_bot, EReal.coe_mul_bot_of_pos (mul_pos hg1 hg), EReal.add_bot]
                      | coe z => norm_cast; ring_nf
                      | top => rw [htop c g hg, htop c1 g1 hg1, htop _ _ (mul_pos hg1 hg)]
                    have fp : ∀ L : SplitNode n → EReal, ¬ M.HasViolatedArc A u L → ∀ e, A e →
                        L (M.splitTail e) ≤ (M.cost e : EReal) + (M.gain e : EReal) * L (M.splitHead u e) :=
                      fun L hL e hA => not_lt.1 (fun hlt => hL ⟨e, hA, hlt⟩)
                    obtain ⟨ys, pred, h0, hstep, hO, -, -⟩ := h
                    set N := Fintype.card (SplitNode n) with hN
                    have hNn : N = n + 1 := by simp [hN]
                    have hupd : ∀ i < N, ∀ v, ys (i+1) v = M.grapevineUpdate A u (ys i) v :=
                      fun i hi v => (hstep i hi).1 v
                    have hA1 : ∀ i < N, ∀ v, ys (i+1) v ≤ ys i v := by
                      intro i hi v; rw [hupd i hi v]; exact sInf_le (Or.inl rfl)
                    have hA2 : ∀ i < N, ∀ e, A e → ys (i+1) (M.splitTail e) ≤
                        (M.cost e : EReal) + (M.gain e : EReal) * ys i (M.splitHead u e) := by
                      intro i hi e he; rw [hupd i hi]; exact sInf_le (Or.inr ⟨e, he, rfl, rfl⟩)
                    have hA3 : ∀ i < N, ∀ v, ys (i+1) v < ys i v → ∃ e, A e ∧ M.splitTail e = v ∧
                        ys (i+1) v = (M.cost e : EReal) + (M.gain e : EReal) * ys i (M.splitHead u e) := by
                      intro i hi v hlt
                      have := (hstep i hi).2 v
                      rw [if_pos hlt] at this
                      obtain ⟨e, -, he, h1, h2⟩ := this
                      exact ⟨e, he, h1, h2⟩
                    have hlow : ∀ r ≤ N, ∀ v, L' v ≤ ys r v := by
                      intro r
                      induction r with
                      | zero => intro _ v; rw [h0]; exact hle v
                      | succ r ih =>
                        intro hr v
                        by_cases hlt : ys (r+1) v < ys r v
                        · obtain ⟨e, he, rfl, heq⟩ := hA3 r (by omega) _ hlt
                          rw [heq]
                          exact (fp L' hL' e he).trans (hmono _ _ _ _ (M.gain_pos e) (ih (by omega) _))
                        · rw [le_antisymm (hA1 r (by omega) v) (not_lt.1 hlt)]; exact ih (by omega) v
                    have hanti : ∀ i j, i ≤ j → j ≤ N → ∀ v, ys j v ≤ ys i v := by
                      intro i j hij hj v
                      induction j, hij using Nat.le_induction with
                      | base => exact le_rfl
                      | succ j hij ih => exact (hA1 j (by omega) v).trans (ih (by omega))
                    have hnetop : ∀ (c g : ℝ) (z : EReal), 0 < g → z ≠ ⊤ → (c:EReal) + (g:EReal) * z ≠ ⊤ := by
                      intro c g z hg hz
                      induction z using EReal.rec with
                      | bot => rw [EReal.coe_mul_bot_of_pos hg, EReal.add_bot]; exact bot_ne_top
                      | coe z => norm_cast; exact EReal.coe_ne_top _
                      | top => exact absurd rfl hz
                    have htopc : ∀ r ≤ N, ∀ v, L0 v = ⊤ → ys r v = ⊤ := by
                      intro r
                      induction r with
                      | zero =>
                        intro _ v hv
                        rw [h0]
                        have : v ≠ none := by rintro rfl; exact hx hv
                        rw [Function.update_of_ne this]; exact hv
                      | succ r ih =>
                        intro hr v hv
                        by_contra hne
                        have hlt : ys (r+1) v < ys r v := by
                          rw [ih (by omega) v hv]; exact lt_top_iff_ne_top.2 hne
                        obtain ⟨e, he, rfl, heq⟩ := hA3 r (by omega) _ hlt
                        have h1 : L0 (M.splitHead u e) = ⊤ := by
                          have := fp L0 hL0 e he
                          rw [hv] at this
                          by_contra hne'
                          exact hnetop _ _ _ (M.gain_pos e) hne' (top_le_iff.1 this)
                        rw [heq, ih (by omega) _ h1, htop _ _ (M.gain_pos e)] at hne
                        exact hne rfl
                    have hchain : ∀ r, r + 1 ≤ N → ∀ e, A e →
                        (M.cost e : EReal) + (M.gain e : EReal) * ys (r+1) (M.splitHead u e)
                          < ys (r+1) (M.splitTail e) →
                        ∃ e', A e' ∧ (M.cost e' : EReal) + (M.gain e' : EReal) * ys r (M.splitHead u e')
                            < ys r (M.splitTail e') ∧
                          M.splitTail e' = M.splitHead u e ∧ ys (r+1) (M.splitTail e')
                            = (M.cost e' : EReal) + (M.gain e' : EReal) * ys r (M.splitHead u e') := by
                      intro r hr e he hv
                      have hlt : ys (r+1) (M.splitHead u e) < ys r (M.splitHead u e) := by
                        by_contra hnl
                        have heq := le_antisymm (hA1 r (by omega) _) (not_lt.1 hnl)
                        have := hA2 r (by omega) e he
                        rw [← heq] at this
                        exact lt_irrefl _ (hv.trans_le this)
                      obtain ⟨e', he', ht, heq⟩ := hA3 r (by omega) _ hlt
                      refine ⟨e', he', ?_, ht, by rw [ht]; exact heq⟩
                      rw [ht, ← heq]; exact hlt
                    intro hviol
                    obtain ⟨e0, he0, hv0⟩ := hviol
                    rw [hO] at hv0
                    have hseq : ∀ k ≤ N, ∃ E : ℕ → Fin m,
                        (∀ r, N - k ≤ r → r ≤ N → A (E r) ∧ (M.cost (E r) : EReal) + (M.gain (E r) : EReal)
                            * ys r (M.splitHead u (E r)) < ys r (M.splitTail (E r))) ∧
                        (∀ r, N - k ≤ r → r < N → M.splitTail (E r) = M.splitHead u (E (r+1)) ∧
                          ys (r+1) (M.splitTail (E r)) = (M.cost (E r) : EReal) + (M.gain (E r) : EReal)
                            * ys r (M.splitHead u (E r))) := by
                      intro k
                      induction k with
                      | zero =>
                        intro _
                        refine ⟨fun _ => e0, ?_, ?_⟩
                        · intro r h1 h2
                          have : r = N := by omega
                          rw [this]; exact ⟨he0, hv0⟩
                        · intro r h1 h2; omega
                      | succ k ih =>
                        intro hk
                        obtain ⟨E, hE1, hE2⟩ := ih (by omega)
                        obtain ⟨e', he', hv', ht', heq'⟩ := hchain (N - k - 1) (by omega) (E (N - k - 1 + 1))
                          (hE1 _ (by omega) (by omega)).1 (hE1 _ (by omega) (by omega)).2
                        refine ⟨fun r => if r = N - k - 1 then e' else E r, ?_, ?_⟩
                        · intro r h1 h2
                          by_cases hr : r = N - k - 1
                          · rw [hr]; simp only [if_true]; exact ⟨he', hv'⟩
                          · simp only [if_neg hr]; exact hE1 r (by omega) h2
                        · intro r h1 h2
                          by_cases hr : r = N - k - 1
                          · rw [hr]
                            simp only [if_true, if_neg (show N - k - 1 + 1 ≠ N - k - 1 by omega)]
                            exact ⟨ht', heq'⟩
                          · simp only [if_neg hr, if_neg (show r + 1 ≠ N - k - 1 by omega)]
                            exact hE2 r (by omega) h2
                    obtain ⟨E, hE1, hE2⟩ := hseq N le_rfl
                    obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt
                      (fun i : Fin (N+1) => M.tail (E i)) (by simp [hNn])
                    have hpq : ∃ q p, q < p ∧ p ≤ N ∧ M.tail (E p) = M.tail (E q) := by
                      have := i.isLt; have := j.isLt
                      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
                      · exact ⟨i, j, h, by omega, hfij.symm⟩
                      · exact ⟨j, i, h, by omega, hfij⟩
                    obtain ⟨q, p, hqp, hpN, htt⟩ := hpq
                    have hw : M.splitTail (E p) = M.splitTail (E q) := by simp [splitTail, htt]
                    have hcompo : ∀ j, q + 1 ≤ j → j ≤ p → ∃ c g : ℝ, 0 < g ∧
                        (M.cost (E j) : EReal) + (M.gain (E j) : EReal) * ys j (M.splitHead u (E j))
                          = (c:EReal) + (g:EReal) * ys (q+1) (M.splitTail (E q)) ∧
                        ∀ L : SplitNode n → EReal, ¬ M.HasViolatedArc A u L →
                          L (M.splitTail (E j)) ≤ (c:EReal) + (g:EReal) * L (M.splitTail (E q)) := by
                      intro j hj hjp
                      induction j, hj using Nat.le_induction with
                      | base =>
                        have hl := (hE2 q (by omega) (by omega)).1
                        refine ⟨M.cost (E (q+1)), M.gain (E (q+1)), M.gain_pos _, by rw [hl], fun L hL => ?_⟩
                        rw [hl]; exact fp L hL _ (hE1 (q+1) (by omega) (by omega)).1
                      | succ j hj ih =>
                        obtain ⟨c, g, hg, h1, h2⟩ := ih (by omega)
                        obtain ⟨hl, hl2⟩ := hE2 j (by omega) (by omega)
                        refine ⟨M.cost (E (j+1)) + M.gain (E (j+1)) * c, M.gain (E (j+1)) * g,
                          mul_pos (M.gain_pos _) hg, ?_, fun L hL => ?_⟩
                        · rw [← hl, hl2, h1, hcomp _ _ _ _ _ (M.gain_pos _) hg]
                        · rw [← hcomp _ _ _ _ _ (M.gain_pos _) hg]
                          refine (fp L hL _ (hE1 (j+1) (by omega) (by omega)).1).trans ?_
                          rw [← hl]
                          exact hmono _ _ _ _ (M.gain_pos _) (h2 L hL)
                    obtain ⟨c, g, hg, h1, h2⟩ := hcompo p (by omega) le_rfl
                    have hvp := (hE1 p (by omega) hpN).2
                    rw [h1] at hvp
                    have hYw : ys p (M.splitTail (E p)) ≤ ys (q+1) (M.splitTail (E q)) := by
                      rw [hw]; exact hanti (q+1) p (by omega) hpN _
                    have hlt := hvp.trans_le hYw
                    have hL0w := h2 L0 hL0
                    rw [hw] at hL0w
                    have hL'w := h2 L' hL'
                    rw [hw] at hL'w
                    have hwsome : M.splitTail (E q) ≠ none := by simp [splitTail]
                    have hYI : ys (q+1) (M.splitTail (E q)) ≤ L0 (M.splitTail (E q)) := by
                      have := hanti 0 (q+1) (by omega) (by omega) (M.splitTail (E q))
                      rw [h0, Function.update_of_ne hwsome] at this; exact this
                    have hL'Y : L' (M.splitTail (E q)) ≤ ys (q+1) (M.splitTail (E q)) :=
                      hlow (q+1) (by omega) _
                    have hL0top : L0 (M.splitTail (E q)) = ⊤ → ys (q+1) (M.splitTail (E q)) = ⊤ :=
                      htopc (q+1) (by omega) _
                    have hbw := hbot (M.splitTail (E q))
                    generalize ys (q+1) (M.splitTail (E q)) = Y at hlt hYI hL'Y hL0top
                    generalize L0 (M.splitTail (E q)) = a at hL0w hYI hL0top
                    generalize L' (M.splitTail (E q)) = b at hL'w hL'Y hbw
                    have hYtop : Y ≠ ⊤ := by intro hY; rw [hY, htop c g hg] at hlt; exact lt_irrefl _ hlt
                    have hYbot : Y ≠ ⊥ := by intro hY; rw [hY] at hL'Y; exact hbw (le_bot_iff.1 hL'Y)
                    have hatop : a ≠ ⊤ := fun h => hYtop (hL0top h)
                    have habot : a ≠ ⊥ := fun h => hYbot (le_bot_iff.1 (h ▸ hYI))
                    have hbtop : b ≠ ⊤ := fun h => hYtop (top_le_iff.1 (h ▸ hL'Y))
                    obtain ⟨y, rfl⟩ : ∃ y : ℝ, Y = y := ⟨Y.toReal, (EReal.coe_toReal hYtop hYbot).symm⟩
                    obtain ⟨a, rfl⟩ : ∃ a' : ℝ, a = a' := ⟨_, (EReal.coe_toReal hatop habot).symm⟩
                    obtain ⟨b, rfl⟩ : ∃ b' : ℝ, b = b' := ⟨_, (EReal.coe_toReal hbtop hbw).symm⟩
                    norm_cast at hlt hYI hL'Y hL0w hL'w
                    rcases le_or_gt g 1 with hg1 | hg1
                    · linarith [mul_nonneg (sub_nonneg.2 hg1) (sub_nonneg.2 hYI)]
                    · linarith [mul_nonneg (sub_nonneg.2 hg1.le) (sub_nonneg.2 hL'Y)]
                  have nobot_run : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (s : ℕ → InnerState n) (N : ℕ) (hrun : M.InnerRun A u s N) (h1 : ∀ v, (s 1).labels v ≠ ⊥),
                      ∀ i, 1 ≤ i → i ≤ N → ∀ v, (s i).labels v ≠ ⊥ := by
                    intro n m M A u s N hrun h1
                    clear key
                    clear halving_lemma count_lemma split_append cost_append gain_pos telescope grapevine_basic bf_converge
                    have hstep : ∀ t t' : InnerState n, M.InnerStep A u t t' → (∀ v, t.labels v ≠ ⊥) →
                        ∀ v, t'.labels v ≠ ⊥ := by
                      intro t t' hst ht
                      obtain ⟨_, fd, gd, Ld, hd, _, aℓ, Lℓ, hℓ, hcase⟩ := hst
                      have key : ∀ (x : ℝ) (ans : Option (ℝ × ℝ)) (L' : SplitNode n → EReal),
                          M.OracleCall A u t.labels x ans L' → ∀ v, L' v ≠ ⊥ := by
                        rintro x ans L' ⟨P, hG, _⟩
                        apply grapevine_nobot M A u _ _ P hG
                        intro v
                        by_cases hv : v = none
                        · subst hv; rw [Function.update_self]; exact EReal.coe_ne_bot _
                        · rw [Function.update_of_ne hv]; exact ht v
                      rcases hcase with ⟨fℓ, gℓ, _, _, _, rfl⟩ | ⟨_, rfl⟩
                      · exact key _ _ _ hℓ
                      · exact key _ _ _ hd
                    intro i hi1 hiN
                    induction i, hi1 using Nat.le_induction with
                    | base => exact h1
                    | succ k hk ih => exact hstep _ _ (hrun.2 k hk (by omega)) (ih (by omega))
                  have nobot_line14 : ∀ {n m : ℕ} (M : M2VPI n m) (order : Fin n → Fin n) (k : Fin n) (y : Fin n → EReal) (s0 : InnerState n) (hy : ∀ v, y v ≠ ⊥) (h : M.Line14Start order k y s0),
                      ∀ v, s0.labels v ≠ ⊥ := by
                    intro n m M order k y s0 hy h
                    clear key
                    clear halving_lemma count_lemma split_append cost_append gain_pos telescope grapevine_basic bf_converge nobot_run
                    obtain ⟨δ1, L, P, ⟨_, hG⟩, _, z, _, rfl⟩ := h
                    apply grapevine_nobot M _ _ _ _ P hG
                    intro v
                    rcases v with _ | w
                    · exact EReal.coe_ne_bot _
                    · show Function.update y (order k) (δ1 : EReal) w ≠ ⊥
                      rw [Function.update_apply]
                      split_ifs
                      · exact EReal.coe_ne_bot _
                      · exact hy w
                  have nobot_phases : ∀ {n m : ℕ} (M : M2VPI n m) (order : Fin n → Fin n) (ys : ℕ → Fin n → EReal) (hys0 : ys 0 = fun _ => ⊤) (k : Fin n) (hph : ∀ j : Fin n, j < k → M.PhaseStep order j (ys j.val) (some (ys (j.val + 1)))),
                      ∀ v, ys k.val v ≠ ⊥ := by
                    intro n m M order ys hys0 k hph
                    clear key
                    clear halving_lemma count_lemma split_append cost_append gain_pos telescope grapevine_basic grapevine_nobot bf_converge
                    have main : ∀ j, j ≤ k.val → ∀ v, ys j v ≠ ⊥ := by
                      intro j
                      induction j with
                      | zero => intro _ v; rw [hys0]; exact top_ne_bot
                      | succ j ih =>
                        intro hj
                        have hyj := ih (by omega)
                        let J : Fin n := ⟨j, by omega⟩
                        have hJ : J < k := by rw [Fin.lt_def]; show j < k.val; omega
                        have hp : M.PhaseStep order J (ys j) (some (ys (j+1))) := hph J hJ
                        rcases hp with ⟨_, hr⟩ | ⟨_, _, _, _, _, hr⟩ | ⟨s0, hs0, out, hout, hcase⟩
                        · rw [Option.some.inj hr]
                          intro v
                          rw [Function.update_apply]
                          split_ifs
                          · exact top_ne_bot
                          · exact hyj v
                        · exact absurd hr (by simp)
                        · have hl := nobot_line14 M order J (ys j) s0 hyj hs0
                          obtain ⟨s', N', hs1, hrun, hfin⟩ := hout
                          have hr := nobot_run M _ _ s' N' hrun (by rw [hs1]; exact hl) N' hrun.1 le_rfl
                          rcases hcase with ⟨_, hr'⟩ | ⟨L, hL, hr'⟩
                          · exact absurd hr' (by simp)
                          · rcases hfin with ⟨_, hout'⟩ | ⟨_, hout'⟩
                            · have hLeq : L = (s' N').labels := Option.some.inj (hL.symm.trans hout')
                              rw [Option.some.inj hr']
                              intro v
                              rw [hLeq]
                              exact hr (some v)
                            · rw [hL] at hout'; exact absurd hout' (by simp)
                    exact main k.val le_rfl
                  have flow_facts : ∀ {n m : ℕ} (M : M2VPI n m),
                      let fl : List (Fin m) → Fin m → ℝ := fun es e => es.foldr (fun a acc => (if a = e then 1 else 0) + M.gain a * acc) 0
                      (∀ es e, 0 ≤ fl es e) ∧ (∀ es e, 0 < fl es e → e ∈ es) ∧
                      (∀ Q R e, e ∉ Q → e ∉ R → fl (Q ++ e :: R) e = Walk.gain M Q) ∧
                      (∀ C e, 1 ≤ fl (e :: C) e) := by
                    intro n m M
                    clear key
                    clear halving_lemma count_lemma split_append cost_append telescope grapevine_basic grapevine_nobot bf_converge nobot_run nobot_line14 nobot_phases
                    intro fl
                    have hnil : ∀ e, fl [] e = 0 := fun _ => rfl
                    have hcons : ∀ a es e, fl (a :: es) e = (if a = e then 1 else 0) + M.gain a * fl es e :=
                      fun _ _ _ => rfl
                    clear_value fl
                    have h1 : ∀ es e, 0 ≤ fl es e := by
                      intro es e
                      induction es with
                      | nil => rw [hnil]
                      | cons a es ih =>
                        rw [hcons]
                        have := (M.gain_pos a).le
                        have : (0:ℝ) ≤ if a = e then 1 else 0 := by split_ifs <;> norm_num
                        positivity
                    have h2 : ∀ es e, 0 < fl es e → e ∈ es := by
                      intro es e
                      induction es with
                      | nil => intro h; rw [hnil] at h; exact absurd h (lt_irrefl _)
                      | cons a es ih =>
                        intro h
                        rw [hcons] at h
                        by_cases hae : a = e
                        · rw [hae]; exact List.mem_cons_self
                        · rw [if_neg hae, zero_add] at h
                          have hp : 0 < fl es e := by
                            by_contra hc
                            have hc' : fl es e ≤ 0 := not_lt.mp hc
                            have := (M.gain_pos a).le
                            nlinarith [h1 es e]
                          exact List.mem_cons_of_mem _ (ih hp)
                    refine ⟨h1, h2, ?_, ?_⟩
                    · intro Q R e hQ hR
                      induction Q with
                      | nil =>
                        have h0 : fl R e = 0 := by
                          rcases (h1 R e).lt_or_eq with h | h
                          · exact absurd (h2 R e h) hR
                          · exact h.symm
                        rw [List.nil_append, hcons, h0, if_pos rfl]
                        simp [Walk.gain]
                      | cons q Q ih =>
                        have hqe : q ≠ e := fun h => hQ (h ▸ List.mem_cons_self)
                        have hQ' : e ∉ Q := fun h => hQ (List.mem_cons_of_mem _ h)
                        rw [List.cons_append, hcons, if_neg hqe, ih hQ', zero_add]
                        simp [Walk.gain]
                    · intro C e
                      rw [hcons, if_pos rfl]
                      have := (M.gain_pos e).le
                      have := h1 C e
                      nlinarith
                  open Classical in
                  have flow_identity : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (L : SplitNode n → EReal) (hF : ¬ M.HasViolatedArc A u L),
                      let w : Fin m → ℝ := fun e => if A e ∧ L (M.splitTail e) ≠ ⊤ ∧ L (M.splitTail e) ≠ ⊥ ∧
                          L (M.splitHead u e) ≠ ⊤ ∧ L (M.splitHead u e) ≠ ⊥ then
                          M.cost e + M.gain e * (L (M.splitHead u e)).toReal - (L (M.splitTail e)).toReal else 0
                      let fl : List (Fin m) → Fin m → ℝ := fun es e => es.foldr (fun a acc => (if a = e then 1 else 0) + M.gain a * acc) 0
                      (∀ e, 0 ≤ w e) ∧
                      ∀ (es : List (Fin m)) (s t : SplitNode n), M.IsSplitWalkEdges A u s t es → L s ≠ ⊥ → L t ≠ ⊤ →
                        L s ≠ ⊤ ∧ L t ≠ ⊥ ∧
                        ∑ e, w e * fl es e = Walk.cost M es + Walk.gain M es * (L t).toReal - (L s).toReal := by
                    intro n m M A u L hF
                    clear key
                    clear halving_lemma count_lemma split_append cost_append telescope grapevine_basic grapevine_nobot bf_converge nobot_run nobot_line14 nobot_phases flow_facts
                    intro w fl
                    have hwdef : ∀ e, w e = if A e ∧ L (M.splitTail e) ≠ ⊤ ∧ L (M.splitTail e) ≠ ⊥ ∧
                          L (M.splitHead u e) ≠ ⊤ ∧ L (M.splitHead u e) ≠ ⊥ then
                          M.cost e + M.gain e * (L (M.splitHead u e)).toReal - (L (M.splitTail e)).toReal else 0 :=
                      fun _ => rfl
                    have hnil : ∀ e, fl [] e = 0 := fun _ => rfl
                    have hcons : ∀ a es e, fl (a :: es) e = (if a = e then 1 else 0) + M.gain a * fl es e :=
                      fun _ _ _ => rfl
                    clear_value w fl
                    have hfe : ∀ e, A e → L (M.splitTail e) ≤ (M.cost e : EReal) + (M.gain e : EReal) * L (M.splitHead u e) :=
                      fun e he => not_lt.mp (fun h => hF ⟨e, he, h⟩)
                    have hreal : ∀ e, A e → L (M.splitTail e) ≠ ⊤ → L (M.splitTail e) ≠ ⊥ →
                        L (M.splitHead u e) ≠ ⊤ → L (M.splitHead u e) ≠ ⊥ →
                        (L (M.splitTail e)).toReal ≤ M.cost e + M.gain e * (L (M.splitHead u e)).toReal := by
                      intro e he h1 h2 h3 h4
                      have h := hfe e he
                      obtain ⟨r, hr⟩ : ∃ r : ℝ, L (M.splitTail e) = r := ⟨_, (EReal.coe_toReal h1 h2).symm⟩
                      obtain ⟨q, hq⟩ : ∃ q : ℝ, L (M.splitHead u e) = q := ⟨_, (EReal.coe_toReal h3 h4).symm⟩
                      rw [hr, hq] at h
                      rw [hr, hq, EReal.toReal_coe, EReal.toReal_coe]
                      rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
                      exact h
                    refine ⟨?_, ?_⟩
                    · intro e
                      rw [hwdef]
                      split_ifs with h
                      · have := hreal e h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
                        linarith
                      · exact le_rfl
                    · intro es
                      induction es with
                      | nil =>
                        intro s t hst hs ht
                        have hst' : s = t := hst
                        subst hst'
                        refine ⟨ht, hs, ?_⟩
                        simp [hnil, Walk.cost, Walk.gain]
                      | cons e es ih =>
                        intro s t hst hs ht
                        obtain ⟨hAe, hts, hrest⟩ := hst
                        subst hts
                        have hfe' := hfe e hAe
                        have hhb : L (M.splitHead u e) ≠ ⊥ := by
                          intro hb
                          rw [hb, EReal.coe_mul_bot_of_pos (M.gain_pos e), EReal.add_bot, le_bot_iff] at hfe'
                          exact hs hfe'
                        obtain ⟨hht, htb, hsum⟩ := ih (M.splitHead u e) t hrest hhb ht
                        have hst : L (M.splitTail e) ≠ ⊤ := by
                          obtain ⟨q, hq⟩ : ∃ q : ℝ, L (M.splitHead u e) = q := ⟨_, (EReal.coe_toReal hht hhb).symm⟩
                          rw [hq, ← EReal.coe_mul, ← EReal.coe_add] at hfe'
                          exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hfe'
                        refine ⟨hst, htb, ?_⟩
                        have hwe : w e = M.cost e + M.gain e * (L (M.splitHead u e)).toReal - (L (M.splitTail e)).toReal := by
                          rw [hwdef, if_pos ⟨hAe, hst, hs, hht, hhb⟩]
                        calc ∑ e', w e' * fl (e :: es) e'
                            = ∑ e', ((if e = e' then w e' else 0) + M.gain e * (w e' * fl es e')) := by
                              apply Finset.sum_congr rfl
                              intro e' _
                              rw [hcons]
                              split_ifs <;> ring
                          _ = w e + M.gain e * ∑ e', w e' * fl es e' := by
                              rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum]
                              simp
                          _ = Walk.cost M (e :: es) + Walk.gain M (e :: es) * (L t).toReal - (L (M.splitTail e)).toReal := by
                              rw [hsum, hwe]
                              simp only [Walk.cost, Walk.gain]
                              ring
                  open Classical in
                  have closed_zero : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (Lp Li Ln LT : SplitNode n → EReal) (hFp : ¬ M.HasViolatedArc A u Lp) (hFi : ¬ M.HasViolatedArc A u Li) (hFn : ¬ M.HasViolatedArc A u Ln) (hFT : ¬ M.HasViolatedArc A u LT) (dp di dn dT fp fi fn fT : ℝ) (hnp : Lp none = dp) (hni : Li none = di) (hnn : Ln none = dn) (hnT : LT none = dT) (hup : Lp (some u) = ((dp + fp : ℝ) : EReal)) (hui : Li (some u) = ((di + fi : ℝ) : EReal)) (hun : Ln (some u) = ((dn + fn : ℝ) : EReal)) (huT : LT (some u) = ((dT + fT : ℝ) : EReal)) (hstrict : di + fi < dp + fp) (hdn : dn < di) (hdec : ∀ v, v ≠ none → Li v ≤ Lp v) (Q C R : List (Fin m)) (e : Fin m) (hval : M.IsSplitWalkEdges A u (some u) none (Q ++ (e :: C) ++ (e :: R))) (htight : di + fi = Walk.cost M (Q ++ (e :: C) ++ (e :: R)) +
                        Walk.gain M (Q ++ (e :: C) ++ (e :: R)) * di),
                      (if A e ∧ LT (M.splitTail e) ≠ ⊤ ∧ LT (M.splitTail e) ≠ ⊥ ∧
                          LT (M.splitHead u e) ≠ ⊤ ∧ LT (M.splitHead u e) ≠ ⊥ then
                          M.cost e + M.gain e * (LT (M.splitHead u e)).toReal - (LT (M.splitTail e)).toReal else 0) = 0 := by
                    intro n m M A u Lp Li Ln LT hFp hFi hFn hFT dp di dn dT fp fi fn fT hnp hni hnn hnT hup hui hun huT hstrict hdn hdec Q C R e hval htight
                    clear key
                    clear halving_lemma count_lemma grapevine_basic grapevine_nobot bf_converge nobot_run nobot_line14 nobot_phases
                    obtain ⟨v1, h1, hR⟩ := (split_append M A u _ _ _ _).1 hval
                    obtain ⟨v0, hQ, hC⟩ := (split_append M A u _ _ _ _).1 h1
                    have hC0 : M.splitTail e = v0 := by
                      have hh := hC; simp only [M2VPI.IsSplitWalkEdges] at hh; exact hh.2.1
                    have hR0 : M.splitTail e = v1 := by
                      have hh := hR; simp only [M2VPI.IsSplitWalkEdges] at hh; exact hh.2.1
                    subst hC0
                    subst hR0
                    have G : ∀ L : SplitNode n → EReal, ¬ M.HasViolatedArc A u L → ∀ x y : ℝ, L none = x →
                        L (some u) = y → ∃ b : ℝ, L (M.splitTail e) = b ∧
                          y ≤ Walk.cost M Q + Walk.gain M Q * b ∧
                          b ≤ Walk.cost M (e :: R) + Walk.gain M (e :: R) * x ∧
                          b ≤ Walk.cost M (e :: C) + Walk.gain M (e :: C) * b := by
                      intro L hF x y hx hy
                      have t1 := telescope M A u L hF Q _ _ hQ
                      have t2 := telescope M A u L hF (e :: R) _ _ hR
                      have t3 := telescope M A u L hF (e :: C) _ _ hC
                      rw [hx] at t2
                      rw [hy] at t1
                      have hgQ := gain_pos M Q
                      have hne_top : L (M.splitTail e) ≠ ⊤ := by
                        intro ht
                        rw [ht] at t2
                        have : ((Walk.cost M (e :: R) : EReal) + (Walk.gain M (e :: R) : EReal) * (x : EReal))
                            = ((Walk.cost M (e :: R) + Walk.gain M (e :: R) * x : ℝ) : EReal) := by norm_cast
                        rw [this, top_le_iff] at t2
                        exact EReal.coe_ne_top _ t2
                      have hne_bot : L (M.splitTail e) ≠ ⊥ := by
                        intro hb
                        rw [hb, EReal.coe_mul_bot_of_pos hgQ, EReal.add_bot, le_bot_iff] at t1
                        exact EReal.coe_ne_bot _ t1
                      have hb : L (M.splitTail e) = ((L (M.splitTail e)).toReal : EReal) :=
                        (EReal.coe_toReal hne_top hne_bot).symm
                      refine ⟨(L (M.splitTail e)).toReal, hb, ?_, ?_, ?_⟩
                      · rw [hb] at t1; exact_mod_cast t1
                      · rw [hb] at t2; exact_mod_cast t2
                      · rw [hb] at t3; exact_mod_cast t3
                    have ca1 := cost_append M (Q ++ e :: C) (e :: R)
                    have ca2 := cost_append M Q (e :: C)
                    rw [ca1.1, ca1.2, ca2.1, ca2.2] at htight
                    have hgQ := gain_pos M Q
                    have hgC := gain_pos M (e :: C)
                    have hgR := gain_pos M (e :: R)
                    obtain ⟨b, hbv, i1, i2, i3⟩ := G Li hFi di (di + fi) hni hui
                    set cQ := Walk.cost M Q with hcQ
                    set gQ := Walk.gain M Q with hgQd
                    set cC := Walk.cost M (e :: C) with hcC
                    set gC := Walk.gain M (e :: C) with hgCd
                    set cR := Walk.cost M (e :: R) with hcR
                    set gR := Walk.gain M (e :: R) with hgRd
                    have ht' : di + fi = cQ + gQ * (cC + gC * (cR + gR * di)) := by rw [htight]; ring
                    have k1 : gQ * (cC + gC * (cR + gR * di)) ≤ gQ * b := by linarith
                    have k2 : cC + gC * (cR + gR * di) ≤ b := le_of_mul_le_mul_left k1 hgQ
                    have k3 : gC * b ≤ gC * (cR + gR * di) := mul_le_mul_of_nonneg_left i2 hgC.le
                    have hbfix : b = cC + gC * b := by linarith
                    have hbX' : gC * b = gC * (cR + gR * di) := by linarith
                    have hbX : b = cR + gR * di := mul_left_cancel₀ hgC.ne' hbX'
                    have hvi : di + fi = cQ + gQ * b := by
                      have : cC + gC * (cR + gR * di) = b := by linarith
                      rw [this] at ht'; exact ht'
                    rcases lt_trichotomy gC 1 with hlt | heq | hgt
                    · exfalso
                      obtain ⟨b', hb'v, j1, j2, j3⟩ := G Lp hFp dp (dp + fp) hnp hup
                      have hd := hdec (M.splitTail e) (by simp [M2VPI.splitTail])
                      rw [hbv, hb'v] at hd
                      have hbb' : b ≤ b' := by exact_mod_cast hd
                      have hb'b : b' ≤ b := by
                        by_contra hc
                        rw [not_le] at hc
                        linarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hc)]
                      have : b' = b := le_antisymm hb'b hbb'
                      rw [this] at j1
                      linarith
                    · obtain ⟨bT, hbTv, -, -, -⟩ := G LT hFT dT (dT + fT) hnT huT
                      have hcC0 : cC = 0 := by rw [heq] at hbfix; linarith
                      have hfi := flow_identity M A u LT hFT
                      have hff := flow_facts M
                      dsimp only at hfi hff
                      obtain ⟨hw, hfl⟩ := hfi
                      obtain ⟨-, -, hsum⟩ := hfl (e :: C) _ _ hC (by rw [hbTv]; exact EReal.coe_ne_bot _)
                        (by rw [hbTv]; exact EReal.coe_ne_top _)
                      rw [hbTv, EReal.toReal_coe, ← hcC, ← hgCd, hcC0, heq] at hsum
                      have hsum0 := hsum.trans (by ring : (0:ℝ) + 1 * bT - bT = 0)
                      have hz := (Finset.sum_eq_zero_iff_of_nonneg
                        (fun i _ => mul_nonneg (hw i) (hff.1 (e :: C) i))).1 hsum0 e (Finset.mem_univ _)
                      rcases mul_eq_zero.1 hz with hz | hz
                      · exact hz
                      · have := hff.2.2.2 C e
                        linarith
                    · exfalso
                      obtain ⟨b'', hb''v, -, j2, j3⟩ := G Ln hFn dn (dn + fn) hnn hun
                      have hlt'' : b'' < b := by
                        have : gR * dn < gR * di := mul_lt_mul_of_pos_left hdn hgR
                        linarith
                      linarith [mul_pos (sub_pos.2 hgt) (sub_pos.2 hlt'')]
                  have subpath_mono : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (Li Lj : SplitNode n → EReal) (hFi : ¬ M.HasViolatedArc A u Li) (hFj : ¬ M.HasViolatedArc A u Lj) (di dj fi fj : ℝ) (hni : Li none = di) (hnj : Lj none = dj) (hui : Li (some u) = ((di + fi : ℝ) : EReal)) (huj : Lj (some u) = ((dj + fj : ℝ) : EReal)) (hd : dj < di) (Qi Ri Qj Rj : List (Fin m)) (e : Fin m) (hvi : M.IsSplitWalkEdges A u (some u) none (Qi ++ e :: Ri)) (hvj : M.IsSplitWalkEdges A u (some u) none (Qj ++ e :: Rj)) (hti : di + fi = Walk.cost M (Qi ++ e :: Ri) + Walk.gain M (Qi ++ e :: Ri) * di) (htj : dj + fj = Walk.cost M (Qj ++ e :: Rj) + Walk.gain M (Qj ++ e :: Rj) * dj),
                      Walk.gain M Qi ≤ Walk.gain M Qj := by
                    intro n m M A u Li Lj hFi hFj di dj fi fj hni hnj hui huj hd Qi Ri Qj Rj e hvi hvj hti htj
                    clear key
                    clear halving_lemma count_lemma grapevine_basic grapevine_nobot bf_converge nobot_run nobot_line14 nobot_phases flow_facts flow_identity closed_zero
                    have gen : ∀ L : SplitNode n → EReal, ¬ M.HasViolatedArc A u L → ∀ x y : ℝ,
                        L none = x → L (some u) = y → ∀ (Q R : List (Fin m)) (s : SplitNode n),
                        M.IsSplitWalkEdges A u (some u) s Q → M.IsSplitWalkEdges A u s none R →
                        ∃ b : ℝ, L s = b ∧ y ≤ Walk.cost M Q + Walk.gain M Q * b ∧
                          b ≤ Walk.cost M R + Walk.gain M R * x := by
                      intro L hF x y hx hy Q R s hQ hR
                      have h1 := telescope M A u L hF Q _ _ hQ
                      have h2 := telescope M A u L hF R _ _ hR
                      rw [hy] at h1
                      rw [hx] at h2
                      have hntop : L s ≠ ⊤ := by
                        intro h; rw [h] at h2
                        exact EReal.coe_ne_top _ (top_le_iff.1 (by exact_mod_cast h2))
                      have hnbot : L s ≠ ⊥ := by
                        intro h
                        rw [h, EReal.coe_mul_bot_of_pos (gain_pos M Q), EReal.add_bot] at h1
                        exact EReal.coe_ne_bot _ (le_bot_iff.1 h1)
                      obtain ⟨b, hb⟩ : ∃ b : ℝ, L s = b := ⟨_, (EReal.coe_toReal hntop hnbot).symm⟩
                      rw [hb] at h1 h2
                      exact ⟨b, hb, by exact_mod_cast h1, by exact_mod_cast h2⟩
                    obtain ⟨vi, hQi, hRi⟩ := (split_append M A u Qi (e :: Ri) _ _).1 hvi
                    obtain ⟨vj, hQj, hRj⟩ := (split_append M A u Qj (e :: Rj) _ _).1 hvj
                    have hvi' : M.splitTail e = vi := hRi.2.1
                    have hvj' : M.splitTail e = vj := hRj.2.1
                    subst hvi' hvj'
                    obtain ⟨bi, hbi, hi1, hi2⟩ := gen Li hFi di (di + fi) hni hui Qi (e :: Ri) _ hQi hRi
                    obtain ⟨bi', hbi', hi1', -⟩ := gen Li hFi di (di + fi) hni hui Qj (e :: Rj) _ hQj hRj
                    obtain ⟨bj, hbj, hj1, hj2⟩ := gen Lj hFj dj (dj + fj) hnj huj Qj (e :: Rj) _ hQj hRj
                    obtain ⟨bj', hbj', hj1', hj2'⟩ := gen Lj hFj dj (dj + fj) hnj huj Qi (e :: Ri) _ hQi hRi
                    have e1 : bi = bi' := by rw [hbi] at hbi'; exact_mod_cast hbi'
                    have e2 : bj = bj' := by rw [hbj] at hbj'; exact_mod_cast hbj'
                    subst e1 e2
                    obtain ⟨ci, gi⟩ := cost_append M Qi (e :: Ri)
                    obtain ⟨cj, gj⟩ := cost_append M Qj (e :: Rj)
                    rw [ci, gi] at hti
                    rw [cj, gj] at htj
                    have pQi := gain_pos M Qi
                    have pQj := gain_pos M Qj
                    have pRi := gain_pos M (e :: Ri)
                    have pRj := gain_pos M (e :: Rj)
                    generalize Walk.gain M Qi = gQi at *
                    generalize Walk.gain M Qj = gQj at *
                    generalize Walk.gain M (e :: Ri) = gRi at *
                    generalize Walk.gain M (e :: Rj) = gRj at *
                    generalize Walk.cost M Qi = cQi at *
                    generalize Walk.cost M Qj = cQj at *
                    generalize Walk.cost M (e :: Ri) = cRi at *
                    generalize Walk.cost M (e :: Rj) = cRj at *
                    -- bi ≥ cRi + gRi * di
                    have k1 : cRi + gRi * di ≤ bi := by
                      by_contra hc; rw [not_le] at hc
                      linarith [mul_lt_mul_of_pos_left hc pQi]
                    have k2 : bj < bi := by linarith [mul_lt_mul_of_pos_left hd pRi]
                    have k3 : dj + fj = cQj + gQj * bj := by
                      linarith [mul_le_mul_of_nonneg_left hj2 pQj.le]
                    have k4 : di + fi = cQi + gQi * bi := by
                      linarith [mul_le_mul_of_nonneg_left hi2 pQi.le]
                    have k5 : gQi * (bi - bj) ≤ gQj * (bi - bj) := by linarith
                    exact le_of_mul_le_mul_right k5 (by linarith)
                  exact key halving_lemma count_lemma split_append cost_append gain_pos telescope grapevine_basic grapevine_nobot bf_converge nobot_run nobot_line14 nobot_phases flow_facts flow_identity closed_zero subpath_mono
                intro halving_lemma count_lemma split_append cost_append gain_pos telescope grapevine_basic grapevine_nobot bf_converge nobot_run nobot_line14 nobot_phases flow_facts flow_identity closed_zero subpath_mono
                refine ⟨10, by norm_num, ?_⟩
                intro n m M order _hord ys hys0 k hphases s0 hs0 s N hs1 hrun
                -- generic facts about one Grapevine-based state transition
                have hstepA : ∀ (A : Fin m → Prop) (u : Fin n) (t t' : InnerState n), M.InnerStep A u t t' →
                    t.val < 0 ∧
                    ∃ es : List (Fin m), ∃ fin : SplitNode n, M.IsSplitWalkEdges A u (some u) fin es ∧
                      t'.labels (some u) = (Walk.cost M es : EReal) + (Walk.gain M es : EReal) *
                        Function.update t.labels none (t'.delta : EReal) fin ∧
                      t'.g = (if fin = none then Walk.gain M es - 1 else -1) ∧
                      ¬ M.HasViolatedArc A u t'.labels ∧
                      t'.labels none = t'.delta ∧
                      t'.labels (some u) = ((t'.delta + t'.val : ℝ) : EReal) ∧
                      (∀ v, t'.labels v ≤ Function.update t.labels none (t'.delta : EReal) v) ∧
                      (t'.val < 0 → t'.g < 0) ∧
                      (t'.delta = 2 * (t.delta - t.val / t.g) - t.delta ∨
                       (t'.delta = t.delta - t.val / t.g ∧
                         ∃ aℓ Lℓ, M.OracleCall A u t.labels (2 * (t.delta - t.val / t.g) - t.delta) aℓ Lℓ ∧
                           ¬ ∃ fℓ gℓ : ℝ, aℓ = some (fℓ, gℓ) ∧ fℓ < 0 ∧ gℓ < 0)) := by
                  intro A u t t' hst
                  obtain ⟨hv, fd, gd, Ld, hd, hnot, aℓ, Lℓ, hℓ, hcase⟩ := hst
                  refine ⟨hv, ?_⟩
                  rcases hcase with ⟨fℓ, gℓ, haℓ, hfℓ, hgℓ, rfl⟩ | ⟨hnℓ, rfl⟩
                  · obtain ⟨P, hG, hans⟩ := hℓ
                    obtain ⟨hGn, hGle, hGs, hGu⟩ := grapevine_basic M A u _ _ P hG
                    rcases hans with ⟨_, hnone⟩ | ⟨hnv, z, hz, hsome⟩
                    · rw [haℓ] at hnone; exact absurd hnone (by simp)
                    rw [haℓ] at hsome
                    simp only [Option.some.injEq, Prod.mk.injEq] at hsome
                    obtain ⟨rfl, rfl⟩ := hsome
                    have hv0 := P.valid
                    rw [hGs] at hv0
                    refine ⟨P.edges, P.finish, hv0, hGu, rfl, hnv, ?_, ?_, hGle, fun _ => hgℓ, Or.inl rfl⟩
                    · dsimp only; rw [hGn]; simp
                    · dsimp only; rw [hz]; congr 1; ring
                  · obtain ⟨P, hG, hans⟩ := hd
                    obtain ⟨hGn, hGle, hGs, hGu⟩ := grapevine_basic M A u _ _ P hG
                    rcases hans with ⟨_, hnone⟩ | ⟨hnv, z, hz, hsome⟩
                    · exact absurd hnone (by simp)
                    simp only [Option.some.injEq, Prod.mk.injEq] at hsome
                    obtain ⟨rfl, rfl⟩ := hsome
                    have hv0 := P.valid
                    rw [hGs] at hv0
                    refine ⟨P.edges, P.finish, hv0, hGu, rfl, hnv, ?_, ?_, hGle, ?_, Or.inr ⟨rfl, aℓ, Lℓ, hℓ, hnℓ⟩⟩
                    · dsimp only; rw [hGn]; simp
                    · dsimp only; rw [hz]; congr 1; ring
                    · intro hlt
                      by_contra hge
                      exact hnot ⟨hlt, not_lt.mp hge⟩
                -- phase-level setup
                have hnbk := nobot_phases M order ys hys0 k hphases
                have hnb0 := nobot_line14 M order k (ys k.val) s0 hnbk hs0
                set A := M.PhaseEdges order (k.val + 1) with hA
                set u := order k with hu
                obtain ⟨δ1, L1, P1, ⟨h68, hG1⟩, h12, z1, hz1, hs0eq⟩ := hs0
                -- at least one active arc
                have hmA : 1 ≤ activeArcCount A := by
                  have hex : ∃ e, A e := by
                    have hAu : ∀ e, M.tail e = u → A e := fun e he => ⟨k, by omega, he⟩
                    rcases h68 with ⟨_, C, hC, hCA, _, _⟩ | ⟨_, hy6⟩
                    · obtain ⟨_, _, hne, _⟩ := hC
                      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
                      exact ⟨e, hCA e he⟩
                    · by_contra hno
                      push_neg at hno
                      have hempty : {z : EReal | ∃ e, M.tail e = u ∧
                          z = (M.cost e : EReal) + (M.gain e : EReal) * ys k.val (M.head e)} = ∅ := by
                        ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
                        rintro ⟨e, he, -⟩; exact hno e (hAu e he)
                      rw [hempty, sInf_empty] at hy6
                      exact EReal.coe_ne_top _ hy6
                  obtain ⟨e, he⟩ := hex
                  unfold activeArcCount
                  haveI : Nonempty {e : Fin m // A e} := ⟨⟨e, he⟩⟩
                  exact Nat.card_pos
                have hinit : ¬ M.HasViolatedArc A u (s 1).labels ∧ (s 1).labels none = (s 1).delta ∧
                    (s 1).labels (some u) = (((s 1).delta + (s 1).val : ℝ) : EReal) ∧ -1 ≤ (s 1).g ∧
                    ((s 1).val < 0 → (s 1).g < 0) := by
                  rw [hs1, hs0eq]
                  obtain ⟨hGn, -, hGs, hGu⟩ := grapevine_basic M A u _ _ P1 hG1
                  simp only [Line12Fails, not_or, not_and, not_le] at h12
                  obtain ⟨hnv, hgain⟩ := h12
                  refine ⟨hnv, ?_, ?_, ?_, ?_⟩
                  · dsimp only; rw [hGn]
                  · dsimp only; rw [hz1]; congr 1; ring
                  · dsimp only; linarith [gain_pos M P1.edges, show P1.walkGain = Walk.gain M P1.edges from rfl]
                  · dsimp only
                    intro hlt
                    by_cases he : P1.edges = []
                    · exfalso
                      have hv := P1.valid
                      rw [he] at hv
                      simp only [IsSplitWalkEdges] at hv
                      rw [hz1, show P1.walkCost = Walk.cost M P1.edges from rfl,
                        show P1.walkGain = Walk.gain M P1.edges from rfl, he, ← hv, hGs] at hGu
                      simp [Walk.cost, Walk.gain] at hGu
                      have hup : Function.update (ys k.val) (order k) (δ1 : EReal) u = δ1 := by simp [hu]
                      rw [hup] at hGu
                      have : z1 = δ1 := by exact_mod_cast hGu
                      linarith
                    · have := hgain he; linarith
                -- run facts
                have hR : ∀ i, 1 ≤ i → i ≤ N → ¬ M.HasViolatedArc A u (s i).labels ∧ (s i).labels none = (s i).delta ∧
                    (s i).labels (some u) = (((s i).delta + (s i).val : ℝ) : EReal) ∧ -1 ≤ (s i).g := by
                  intro i hi1 hiN
                  rcases Nat.lt_or_ge 1 i with hlt | hle
                  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
                    obtain ⟨-, es, fin, -, -, hg, hnv, hn, hu1, -, -, -⟩ :=
                      hstepA A u _ _ (hrun.2 j (by omega) (by omega))
                    refine ⟨hnv, hn, hu1, ?_⟩
                    rw [hg]; split_ifs
                    · linarith [gain_pos M es]
                    · exact le_rfl
                  · obtain rfl : i = 1 := by omega
                    exact ⟨hinit.1, hinit.2.1, hinit.2.2.1, hinit.2.2.2.1⟩
                have hdecr : ∀ i j, 1 ≤ i → i ≤ j → j ≤ N → ∀ v, v ≠ none → (s j).labels v ≤ (s i).labels v := by
                  intro i j hi hij
                  induction j, hij using Nat.le_induction with
                  | base => intro _ v _; exact le_rfl
                  | succ j hij ih =>
                    intro hjN v hv
                    obtain ⟨-, es, fin, -, -, -, -, -, -, hle, -, -⟩ :=
                      hstepA A u _ _ (hrun.2 j (by omega) (by omega))
                    have h1 := hle v
                    rw [Function.update_of_ne hv] at h1
                    exact h1.trans (ih (by omega) v hv)
                have hnbrun : ∀ i, 1 ≤ i → i ≤ N → ∀ v, (s i).labels v ≠ ⊥ :=
                  nobot_run M A u s N hrun (by rw [hs1]; exact hnb0)
                have hfneg : ∀ i, 1 ≤ i → i < N → (s i).val < 0 := fun i h1 h2 => (hstepA A u _ _ (hrun.2 i h1 h2)).1
                have hgneg : ∀ i, 1 ≤ i → i < N → (s i).g < 0 := by
                  intro i h1 h2
                  rcases Nat.lt_or_ge 1 i with hlt | hle
                  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
                    obtain ⟨-, es, fin, -, -, -, -, -, -, -, himp, -⟩ :=
                      hstepA A u _ _ (hrun.2 j (by omega) (by omega))
                    exact himp (hfneg _ h1 h2)
                  · obtain rfl : i = 1 := by omega
                    exact hinit.2.2.2.2 (hfneg 1 le_rfl h2)
                have hq : ∀ i, 1 ≤ i → i < N → 0 < (s i).val / (s i).g ∧ -(s i).val ≤ (s i).val / (s i).g := by
                  intro i h1 h2
                  have hf := hfneg i h1 h2
                  have hg := hgneg i h1 h2
                  have hg1 := (hR i h1 h2.le).2.2.2
                  refine ⟨div_pos_of_neg_of_neg hf hg, ?_⟩
                  rw [le_div_iff_of_neg hg]
                  linarith [mul_le_mul_of_nonneg_left hg1 (neg_nonneg.mpr hf.le)]
                have hdelta : ∀ i, 1 ≤ i → i < N → (s (i+1)).delta < (s i).delta ∧
                    (s (i+1)).delta ≤ (s i).delta + (s i).val := by
                  intro i h1 h2
                  obtain ⟨hq1, hq2⟩ := hq i h1 h2
                  obtain ⟨-, es, fin, -, -, -, -, -, -, -, -, hdisj⟩ := hstepA A u _ _ (hrun.2 i h1 h2)
                  rcases hdisj with h | ⟨h, -⟩ <;> rw [h] <;> constructor <;> linarith
                have hstrict : ∀ i, 1 ≤ i → i < N → (s (i+1)).val < 0 →
                    (s (i+1)).delta + (s (i+1)).val < (s i).delta + (s i).val := by
                  intro i h1 h2 h3
                  linarith [(hdelta i h1 h2).2]
                have hδanti : ∀ i j, 1 ≤ i → i < j → j ≤ N → (s j).delta < (s i).delta := by
                  intro i j hi hij
                  induction j, hij using Nat.le_induction with
                  | base => intro hN; exact (hdelta i hi (by omega)).1
                  | succ j hij ih => intro hN; exact (hdelta j (by omega) (by omega)).1.trans (ih (by omega))
                have hcoe : ∀ a c γ d : ℝ, ((a : ℝ) : EReal) ≤ (c : EReal) + (γ : EReal) * (d : EReal) → a ≤ c + γ * d := by
                  intro a c γ d h
                  rw [← EReal.coe_mul, ← EReal.coe_add] at h
                  exact_mod_cast h
                have hcoe' : ∀ a c γ d : ℝ, ((a : ℝ) : EReal) = (c : EReal) + (γ : EReal) * (d : EReal) → a = c + γ * d := by
                  intro a c γ d h
                  rw [← EReal.coe_mul, ← EReal.coe_add] at h
                  exact_mod_cast h
                have hwalk : ∀ i : ℕ, ∃ es : List (Fin m), 2 ≤ i → i < N →
                    (M.IsSplitWalkEdges A u (some u) none es ∧
                      (s i).delta + (s i).val = Walk.cost M es + Walk.gain M es * (s i).delta ∧
                      (s i).g = Walk.gain M es - 1) := by
                  intro i
                  by_cases hi : 2 ≤ i ∧ i < N
                  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
                    obtain ⟨-, es, fin, hval, heq, hg, -, -, hu1, -, -, -⟩ :=
                      hstepA A u _ _ (hrun.2 j (by omega) (by omega))
                    refine ⟨es, fun _ _ => ?_⟩
                    rcases fin with _ | v
                    · refine ⟨hval, ?_, by rw [hg, if_pos rfl]⟩
                      rw [Function.update_self, hu1] at heq
                      exact hcoe' _ _ _ _ heq
                    · exfalso
                      rw [Function.update_of_ne (by simp), hu1] at heq
                      have ht := telescope M A u _ (hR j (by omega) (by omega)).1 es _ _ hval
                      rw [(hR j (by omega) (by omega)).2.2.1, ← heq] at ht
                      have ht' : (s j).delta + (s j).val ≤ (s (j+1)).delta + (s (j+1)).val := by exact_mod_cast ht
                      linarith [hstrict j (by omega) (by omega) (hfneg (j+1) (by omega) hi.2)]
                  · exact ⟨[], fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
                choose W hW using hwalk
                -- small N
                have hmAr : (1 : ℝ) ≤ (activeArcCount A : ℝ) := by exact_mod_cast hmA
                by_cases hN : N ≤ 5
                · have : (N : ℝ) ≤ 5 := by exact_mod_cast hN
                  linarith
                push_neg at hN
                set T := N - 1 with hT
                have hTN : T < N := by omega
                have hvalid : ∀ i j, 2 ≤ i → i ≤ T → 2 ≤ j → j ≤ T →
                    (s j).val ≤ (s i).val + (s i).g * ((s j).delta - (s i).delta) := by
                  intro i j hi1 hi2 hj1 hj2
                  obtain ⟨hv, he, hg⟩ := hW i hi1 (by omega)
                  have ht := telescope M A u _ (hR j (by omega) (by omega)).1 _ _ _ hv
                  rw [(hR j (by omega) (by omega)).2.2.1, (hR j (by omega) (by omega)).2.1] at ht
                  have ht' := hcoe _ _ _ _ ht
                  rw [hg]
                  linarith
                have hunsucc : ∀ i, 2 ≤ i → i < T → (s (i+1)).delta = (s i).delta - (s i).val / (s i).g →
                    2 * ((s i).delta - (s i).val / (s i).g) - (s i).delta ≤ (s T).delta := by
                  intro i hi1 hi2 hdi
                  obtain ⟨hq1, -⟩ := hq i (by omega) (by omega)
                  obtain ⟨-, es, fin, -, -, -, -, -, -, -, -, hdisj⟩ := hstepA A u _ _ (hrun.2 i (by omega) (by omega))
                  rcases hdisj with h | ⟨-, aℓ, Lℓ, hOC, hnℓ⟩
                  · exfalso; rw [hdi] at h; linarith
                  set ℓ := 2 * ((s i).delta - (s i).val / (s i).g) - (s i).delta with hℓ
                  by_contra hlt
                  push_neg at hlt
                  obtain ⟨P, hG, hans⟩ := hOC
                  obtain ⟨hGn, -, hGs, hGu⟩ := grapevine_basic M A u _ _ P hG
                  obtain ⟨hvT, heT, hgT⟩ := hW T (by omega) hTN
                  have hfT := hfneg T (by omega) hTN
                  have hgTn := hgneg T (by omega) hTN
                  rcases hans with ⟨hviol, -⟩ | ⟨hnv, z, hz, hsome⟩
                  · refine bf_converge M A u (s i).labels (hR i (by omega) (by omega)).1 ℓ
                      (by rw [(hR i (by omega) (by omega)).2.1]; exact EReal.coe_ne_top _)
                      (s T).labels (hR T (by omega) hTN.le).1 ?_ (hnbrun T (by omega) hTN.le) _ P hG hviol
                    intro v
                    rcases v with _ | w
                    · rw [Function.update_self, (hR T (by omega) hTN.le).2.1]
                      exact_mod_cast hlt.le
                    · rw [Function.update_of_ne (by simp)]
                      exact hdecr i T (by omega) (by omega) hTN.le _ (by simp)
                  · apply hnℓ
                    rw [Function.update_self] at hGn
                    -- value at ℓ is negative
                    have ht := telescope M A u _ hnv _ _ _ hvT
                    rw [hz, hGn] at ht
                    have ht' := hcoe _ _ _ _ ht
                    have hfl : z - ℓ < 0 := by
                      rw [hgT] at hgTn
                      linarith [mul_neg_of_neg_of_pos hgTn (sub_pos.mpr hlt)]
                    refine ⟨z - ℓ, _, hsome, hfl, ?_⟩
                    by_contra hge
                    push_neg at hge
                    split_ifs at hge with hfin
                    · rw [hfin, Function.update_self, hz] at hGu
                      have hzz := hcoe' _ _ _ _ hGu
                      have hv2 := P.valid
                      rw [hGs, hfin] at hv2
                      have ht2 := telescope M A u _ (hR T (by omega) hTN.le).1 _ _ _ hv2
                      rw [(hR T (by omega) hTN.le).2.2.1, (hR T (by omega) hTN.le).2.1] at ht2
                      have ht2' := hcoe _ _ _ _ ht2
                      have hgp : P.walkGain = Walk.gain M P.edges := rfl
                      have hcp : P.walkCost = Walk.cost M P.edges := rfl
                      rw [← hgp, ← hcp] at ht2'
                      rw [hgT] at hgTn
                      linarith [mul_nonneg hge (sub_nonneg.mpr hlt.le), mul_neg_of_neg_of_pos hgTn (sub_pos.mpr hlt)]
                    · linarith
                have hH := halving_lemma (fun i => (s i).delta) (fun i => (s i).val) (fun i => (s i).g) 2 T
                  (fun i h1 h2 => hfneg i (by omega) (by omega)) (fun i h1 h2 => hgneg i (by omega) (by omega))
                  hvalid
                  (fun i h1 h2 => by
                    obtain ⟨-, es, fin, -, -, -, -, -, -, -, -, hdisj⟩ := hstepA A u _ _ (hrun.2 i (by omega) (by omega))
                    rcases hdisj with h | ⟨h, -⟩
                    · exact Or.inr h
                    · exact Or.inl h)
                  hunsucc

                obtain ⟨hEpos, hEdec, hEhalf⟩ := hH
                classical
                set fl : List (Fin m) → Fin m → ℝ := fun es e =>
                  es.foldr (fun a acc => (if a = e then 1 else 0) + M.gain a * acc) 0 with hfl
                have hff : (∀ es e, 0 ≤ fl es e) ∧ (∀ es e, 0 < fl es e → e ∈ es) ∧
                    (∀ Q R e, e ∉ Q → e ∉ R → fl (Q ++ e :: R) e = Walk.gain M Q) ∧
                    (∀ C e, 1 ≤ fl (e :: C) e) := flow_facts M
                set LT := (s T).labels with hLT
                set wT : Fin m → ℝ := fun e => if A e ∧ LT (M.splitTail e) ≠ ⊤ ∧ LT (M.splitTail e) ≠ ⊥ ∧
                      LT (M.splitHead u e) ≠ ⊤ ∧ LT (M.splitHead u e) ≠ ⊥ then
                      M.cost e + M.gain e * (LT (M.splitHead u e)).toReal - (LT (M.splitTail e)).toReal else 0 with hwT
                have hfi : (∀ e, 0 ≤ wT e) ∧
                    ∀ (es : List (Fin m)) (s t : SplitNode n), M.IsSplitWalkEdges A u s t es → LT s ≠ ⊥ → LT t ≠ ⊤ →
                      LT s ≠ ⊤ ∧ LT t ≠ ⊥ ∧
                      ∑ e, wT e * fl es e = Walk.cost M es + Walk.gain M es * (LT t).toReal - (LT s).toReal :=
                  flow_identity M A u LT (hR T (by omega) hTN.le).1
                -- E as a flow sum
                have hEsum : ∀ i, 2 ≤ i → i < T →
                    (s i).val + (s i).g * ((s T).delta - (s i).delta) - (s T).val = ∑ e, wT e * fl (W i) e := by
                  intro i hi1 hi2
                  obtain ⟨hv, he, hg⟩ := hW i hi1 (by omega)
                  obtain ⟨-, -, hsum⟩ := hfi.2 (W i) _ _ hv
                    (by rw [hLT, (hR T (by omega) hTN.le).2.2.1]; exact EReal.coe_ne_bot _)
                    (by rw [hLT, (hR T (by omega) hTN.le).2.1]; exact EReal.coe_ne_top _)
                  rw [hsum, hLT, (hR T (by omega) hTN.le).2.2.1, (hR T (by omega) hTN.le).2.1,
                    EReal.toReal_coe, EReal.toReal_coe, hg]
                  linarith
                -- single occurrence of arcs with positive weight
                have hsingle : ∀ i, 2 ≤ i → i < T → ∀ Q R e, W i = Q ++ e :: R → 0 < wT e → e ∉ Q ∧ e ∉ R := by
                  intro i hi1 hi2 Q R e hWi hw
                  obtain ⟨hv, he, hg⟩ := hW i hi1 (by omega)
                  have key : ∀ Q' C R', W i = Q' ++ (e :: C) ++ (e :: R') → False := by
                    intro Q' C R' hW'
                    rw [hW'] at hv he
                    have hz := closed_zero M A u (s (i-1)).labels (s i).labels (s (i+1)).labels LT
                      (hR (i-1) (by omega) (by omega)).1 (hR i (by omega) (by omega)).1
                      (hR (i+1) (by omega) (by omega)).1 (hR T (by omega) hTN.le).1
                      (s (i-1)).delta (s i).delta (s (i+1)).delta (s T).delta
                      (s (i-1)).val (s i).val (s (i+1)).val (s T).val
                      (hR (i-1) (by omega) (by omega)).2.1 (hR i (by omega) (by omega)).2.1
                      (hR (i+1) (by omega) (by omega)).2.1 (hR T (by omega) hTN.le).2.1
                      (hR (i-1) (by omega) (by omega)).2.2.1 (hR i (by omega) (by omega)).2.2.1
                      (hR (i+1) (by omega) (by omega)).2.2.1 (hR T (by omega) hTN.le).2.2.1
                      (by
                        have := hstrict (i-1) (by omega) (by omega)
                        rw [show i - 1 + 1 = i by omega] at this
                        exact this (hfneg i (by omega) (by omega)))
                      (hdelta i (by omega) (by omega)).1
                      (fun v hv' => hdecr (i-1) i (by omega) (by omega) (by omega) v hv')
                      Q' C R' e hv he
                    have : wT e = 0 := hz
                    linarith
                  constructor
                  · intro hmem
                    obtain ⟨Q1, Q2, hQ⟩ := List.append_of_mem hmem
                    exact key Q1 Q2 R (by rw [hWi, hQ]; try simp)
                  · intro hmem
                    obtain ⟨R1, R2, hR'⟩ := List.append_of_mem hmem
                    exact key Q R1 R2 (by rw [hWi, hR']; simp)
                -- reindex over active arcs
                set σ := (Fintype.equivFin {e : Fin m // A e}).symm with hσ
                have hcount := count_lemma (Fintype.card {e : Fin m // A e}) (fun j => wT (σ j).1)
                  (fun j => hfi.1 _) (fun i j => fl (W i) (σ j).1) (fun i j => hff.1 _ _)
                  (fun i => (s i).val + (s i).g * ((s T).delta - (s i).delta) - (s T).val) 2 T
                  (by
                    intro i hi1 hi2
                    rw [hEsum i hi1 hi2, ← Fintype.sum_subtype_add_sum_subtype A (fun e => wT e * fl (W i) e)]
                    have h0 : ∑ e : {e : Fin m // ¬ A e}, wT e.1 * fl (W i) e.1 = 0 := by
                      apply Finset.sum_eq_zero
                      intro e _
                      have : wT e.1 = 0 := by
                        rw [hwT]; dsimp only; rw [if_neg]; exact fun h => e.2 h.1
                      rw [this, zero_mul]
                    rw [h0, add_zero]
                    exact (Equiv.sum_comp σ (fun e => wT e.1 * fl (W i) e.1)).symm)
                  (fun i h1 h2 => hEpos i h1 h2)
                  (fun i h1 h2 => hEdec i h1 (by omega))
                  (fun i h1 h2 => hEhalf i h1 (by omega))
                  (by
                    intro i j e' hi hij hj hw hxi hxj
                    set e := (σ e').1
                    obtain ⟨Qi, Ri, hWi⟩ := List.append_of_mem (hff.2.1 _ _ hxi)
                    obtain ⟨Qj, Rj, hWj⟩ := List.append_of_mem (hff.2.1 _ _ hxj)
                    obtain ⟨hni, hni'⟩ := hsingle i hi (by omega) Qi Ri e hWi hw
                    obtain ⟨hnj, hnj'⟩ := hsingle j (by omega) hj Qj Rj e hWj hw
                    try dsimp only
                    rw [hWi, hWj, hff.2.2.1 _ _ _ hni hni', hff.2.2.1 _ _ _ hnj hnj']
                    obtain ⟨hvi, hei, -⟩ := hW i hi (by omega)
                    obtain ⟨hvj, hej, -⟩ := hW j (by omega) (by omega)
                    rw [hWi] at hvi hei
                    rw [hWj] at hvj hej
                    exact subpath_mono M A u (s i).labels (s j).labels (hR i (by omega) (by omega)).1
                      (hR j (by omega) (by omega)).1 (s i).delta (s j).delta (s i).val (s j).val
                      (hR i (by omega) (by omega)).2.1 (hR j (by omega) (by omega)).2.1
                      (hR i (by omega) (by omega)).2.2.1 (hR j (by omega) (by omega)).2.2.1
                      (hδanti i j (by omega) hij (by omega)) Qi Ri Qj Rj e hvi hvj hei hej)
                have hcard : activeArcCount A = Fintype.card {e : Fin m // A e} := by
                  unfold activeArcCount; exact Nat.card_eq_fintype_card
                rw [hcard] at hmAr
                have : (N : ℝ) ≤ 5 + 2 * (Fintype.card {e : Fin m // A e} : ℝ) := by
                  have : N ≤ 5 + 2 * Fintype.card {e : Fin m // A e} := by omega
                  exact_mod_cast this
                rw [hcard]
                linarith
