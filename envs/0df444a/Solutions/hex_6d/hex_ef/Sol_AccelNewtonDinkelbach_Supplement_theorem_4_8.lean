-- Prove2me | solution 1 for AccelNewtonDinkelbach.Supplement.theorem_4_8
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:48:45.022839+00:00
-- url     : https://prove2.me/submissions/888b3e58-bb5c-4749-af47-62334af39477

import Mathlib
import Definitions.hex_78.hex_55.Def_AccelNewtonDinkelbach_Supplement_Algorithm3

open AccelNewtonDinkelbach
open AccelNewtonDinkelbach.Supplement

set_option autoImplicit false

/-- **Theorem 4.8 (correctness of Algorithm 3).**
Dadush, Koh, Natura, Végh, arXiv:2004.08634v4, Theorem 4.8, p.16.

For every execution of Algorithm 3 (every node order, choice of flow-absorbing cycle in line 8,
and Grapevine tie-break, hence every oracle answer): if it returns labels `y ∈ ℝ̄ⁿ` and the
system is feasible, then `y = ymax`; if it returns `INFEASIBLE`, the system is infeasible.

**Formalization Note** A label return alone is not asserted to imply feasibility (p.15: "this
does not necessarily imply that the full system (G, c, γ) is feasible"). `ymax` is the pointwise
supremum of feasible real solutions in `EReal`, so `+∞` coordinates are allowed. The execution
model is `M2VPI.Algorithm3Returns`; see its note for the label state inside line 14. -/
theorem solution {n m : ℕ} (M : M2VPI n m) (result : M2VPI.Algorithm3Result n)
    (hrun : M.Algorithm3Returns result) :
    (∀ y, result = .labels y → M.IsFeasible → y = M.ymax) ∧
      (result = .infeasible → ¬ M.IsFeasible) := by
        have ereal_affine_mono : ∀ (c p : ℝ) (hp : 0 < p) (x x' : EReal) (h : x ≤ x'), (c : EReal) + (p : EReal) * x ≤ (c : EReal) + (p : EReal) * x' := by
          intro c p hp x x' h
          have hp' : (0 : EReal) ≤ (p : EReal) := by exact_mod_cast hp.le
          exact add_le_add_right (mul_le_mul_of_nonneg_left h hp') _
        have ereal_affine_comp : ∀ (c p a b : ℝ) (hp : 0 < p) (x : EReal), (c : EReal) + (p : EReal) * ((a : EReal) + (b : EReal) * x) =
            ((c + p * a : ℝ) : EReal) + ((p * b : ℝ) : EReal) * x := by
          intro c p a b hp x
          have hp' : (0 : EReal) ≤ (p : EReal) := by exact_mod_cast hp.le
          rw [EReal.left_distrib_of_nonneg_of_ne_top hp' (EReal.coe_ne_top p), ← mul_assoc,
            ← add_assoc, EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
        have ereal_affine_top : ∀ (c p : ℝ) (hp : 0 < p) (x : EReal), (c : EReal) + (p : EReal) * x = ⊤ ↔ x = ⊤ := by
          intro c p hp x
          induction x using EReal.rec with
          | bot => simp [EReal.coe_mul_bot_of_pos hp]
          | coe x => simp [← EReal.coe_mul, ← EReal.coe_add]
          | top => simp [EReal.coe_mul_top_of_pos hp]
        have gain_pos : ∀ {n m : ℕ} (M : M2VPI n m) (es : List (Fin m)), 0 < M2VPI.Walk.gain M es := by
          intro n m M es
          induction es with
          | nil => simp [M2VPI.Walk.gain]
          | cons e es ih => simp only [M2VPI.Walk.gain]; exact mul_pos (M.gain_pos e) ih
        have walk_Y : ∀ {n m : ℕ} (M : M2VPI n m) (y : Fin n → ℝ) (hy : M.Feasible y), ∀ a b es, M.IsWalkEdges a b es → y a ≤ M2VPI.Walk.cost M es + M2VPI.Walk.gain M es * y b := by
          intro n m M y hy
          intro a b es
          induction es generalizing a with
          | nil => intro h; simp only [M2VPI.IsWalkEdges] at h; subst h; simp [M2VPI.Walk.cost, M2VPI.Walk.gain]
          | cons e es ih =>
            intro h
            simp only [M2VPI.IsWalkEdges] at h
            obtain ⟨h1, h2⟩ := h
            have := ih _ h2
            have hf := hy e
            rw [h1] at hf
            have := mul_le_mul_of_nonneg_left this (M.gain_pos e).le
            simp only [M2VPI.Walk.cost, M2VPI.Walk.gain]
            nlinarith
        have split_walk_Y : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (Y : M2VPI.SplitNode n → ℝ) (hY : ∀ e, A e → Y (M.splitTail e) ≤ M.cost e + M.gain e * Y (M.splitHead u e)), ∀ s t es, M.IsSplitWalkEdges A u s t es → Y s ≤ M2VPI.Walk.cost M es + M2VPI.Walk.gain M es * Y t := by
          intro n m M A u Y hY
          intro s t es
          induction es generalizing s with
          | nil => intro h; simp only [M2VPI.IsSplitWalkEdges] at h; subst h; simp [M2VPI.Walk.cost, M2VPI.Walk.gain]
          | cons e es ih =>
            intro h
            simp only [M2VPI.IsSplitWalkEdges] at h
            obtain ⟨h0, h1, h2⟩ := h
            have := ih _ h2
            have hf := hY e h0
            rw [h1] at hf
            have := mul_le_mul_of_nonneg_left this (M.gain_pos e).le
            simp only [M2VPI.Walk.cost, M2VPI.Walk.gain]
            nlinarith
        have split_walk_good : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (L : M2VPI.SplitNode n → EReal) (hgood : ∀ e, A e → M.splitHead u e ≠ none →
            L (M.splitTail e) ≤ (M.cost e : EReal) + (M.gain e : EReal) * L (M.splitHead u e)), ∀ s t es, M.IsSplitWalkEdges A u s t es → t ≠ none →
            L s ≤ (M2VPI.Walk.cost M es : EReal) + (M2VPI.Walk.gain M es : EReal) * L t := by
          intro n m M A u L hgood
          intro s t es
          induction es generalizing s with
          | nil => intro h _; simp only [M2VPI.IsSplitWalkEdges] at h; subst h; simp [M2VPI.Walk.cost, M2VPI.Walk.gain]
          | cons e es ih =>
            intro h ht
            simp only [M2VPI.IsSplitWalkEdges] at h
            obtain ⟨h0, h1, h2⟩ := h
            have hne : M.splitHead u e ≠ none := by
              cases es with
              | nil => simp only [M2VPI.IsSplitWalkEdges] at h2; rw [h2]; exact ht
              | cons e' es' =>
                simp only [M2VPI.IsSplitWalkEdges] at h2
                rw [← h2.2.1]; simp [M2VPI.splitTail]
            have h3 := ih _ h2 ht
            have hf := hgood e h0 hne
            rw [h1] at hf
            calc L s ≤ (M.cost e : EReal) + (M.gain e : EReal) * L (M.splitHead u e) := hf
              _ ≤ (M.cost e : EReal) + (M.gain e : EReal) *
                  ((M2VPI.Walk.cost M es : EReal) + (M2VPI.Walk.gain M es : EReal) * L t) :=
                ereal_affine_mono _ _ (M.gain_pos e) _ _ h3
              _ = _ := by rw [ereal_affine_comp _ _ _ _ (M.gain_pos e)]; rfl
        have gv_basic : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (input output : M2VPI.SplitNode n → EReal) (P : M.SplitWalk A u) (hG : M.Grapevine A u input output P), (∀ v, output v ≤ input v) ∧
          (∀ v, (∀ e, A e → M.splitTail e ≠ v) → output v = input v) ∧
          (∀ Y : M2VPI.SplitNode n → ℝ,
            (∀ e, A e → Y (M.splitTail e) ≤ M.cost e + M.gain e * Y (M.splitHead u e)) →
            (∀ v, (Y v : EReal) ≤ input v) → ∀ v, (Y v : EReal) ≤ output v) ∧
          P.start = some u ∧
          output (some u) = (P.walkCost : EReal) + (P.walkGain : EReal) * input P.finish ∧
          (P.edges ≠ [] → output (some u) < input (some u)) := by
          intro n m M A u input output P hG
          obtain ⟨ys, pred, h0, hstep, hout, hstart, hedges⟩ := hG
          have hdec : ∀ i < Fintype.card (M2VPI.SplitNode n), ∀ v, ys (i+1) v ≤ ys i v := by
            intro i hi v
            rw [(hstep i hi).1 v]
            exact sInf_le (Set.mem_union_left _ rfl)
          have hmono : ∀ i ≤ Fintype.card (M2VPI.SplitNode n), ∀ v, ys i v ≤ ys 0 v := by
            intro i
            induction i with
            | zero => intro _ v; exact le_rfl
            | succ i ih => intro hi v; exact (hdec i (by omega) v).trans (ih (by omega) v)
          have hfix : ∀ v, (∀ e, A e → M.splitTail e ≠ v) →
              ∀ i ≤ Fintype.card (M2VPI.SplitNode n), ys i v = ys 0 v := by
            intro v hv i
            induction i with
            | zero => intro _; rfl
            | succ i ih =>
              intro hi
              rw [← ih (by omega)]
              rw [(hstep i (by omega)).1 v, M2VPI.grapevineUpdate]
              apply le_antisymm (sInf_le (Set.mem_union_left _ (Set.mem_singleton _)))
              apply le_sInf
              rintro z (hz | ⟨e, he, het, rfl⟩)
              · rw [Set.mem_singleton_iff] at hz; rw [hz]
              · exact absurd het (hv e he)
          have hlow : ∀ Y : M2VPI.SplitNode n → ℝ,
              (∀ e, A e → Y (M.splitTail e) ≤ M.cost e + M.gain e * Y (M.splitHead u e)) →
              (∀ v, (Y v : EReal) ≤ input v) →
              ∀ i ≤ Fintype.card (M2VPI.SplitNode n), ∀ v, (Y v : EReal) ≤ ys i v := by
            intro Y hY hYin i
            induction i with
            | zero => intro _ v; rw [h0]; exact hYin v
            | succ i ih =>
              intro hi v
              rw [(hstep i (by omega)).1 v, M2VPI.grapevineUpdate]
              apply le_sInf
              rintro z (hz | ⟨e, he, het, rfl⟩)
              · rw [Set.mem_singleton_iff] at hz; rw [hz]; exact ih (by omega) v
              · subst het
                calc (Y (M.splitTail e) : EReal)
                    ≤ ((M.cost e + M.gain e * Y (M.splitHead u e) : ℝ) : EReal) := by
                      exact_mod_cast hY e he
                  _ = (M.cost e : EReal) + (M.gain e : EReal) * (Y (M.splitHead u e) : EReal) := by
                      rw [EReal.coe_add, EReal.coe_mul]
                  _ ≤ _ := ereal_affine_mono _ _ (M.gain_pos e) _ _ (ih (by omega) _)
          have htrace : ∀ k ≤ Fintype.card (M2VPI.SplitNode n), ∀ v t,
              M.IsSplitWalkEdges A u v t (M2VPI.traceEdges M u pred k v) →
              ys k v = (M2VPI.Walk.cost M (M2VPI.traceEdges M u pred k v) : EReal) +
                (M2VPI.Walk.gain M (M2VPI.traceEdges M u pred k v) : EReal) * ys 0 t ∧
              (M2VPI.traceEdges M u pred k v ≠ [] → ys k v < ys 0 v) := by
            intro k
            induction k with
            | zero =>
              intro _ v t hw
              simp only [M2VPI.traceEdges, M2VPI.IsSplitWalkEdges] at hw ⊢
              subst hw
              simp [M2VPI.Walk.cost, M2VPI.Walk.gain]
            | succ k ih =>
              intro hk v t hw
              have hP := (hstep k (by omega)).2 v
              have hle := hdec k (by omega) v
              cases hpv : pred (k+1) v with
              | none =>
                have hnlt : ¬ ys (k+1) v < ys k v := by
                  intro hlt; rw [if_pos hlt] at hP; obtain ⟨e, he, _⟩ := hP; rw [hpv] at he; cases he
                have heq : ys (k+1) v = ys k v := le_antisymm hle (not_lt.mp hnlt)
                simp only [M2VPI.traceEdges, hpv] at hw ⊢
                rw [heq]
                exact ih (by omega) v t hw
              | some e =>
                have hlt : ys (k+1) v < ys k v := by
                  by_contra hlt; rw [if_neg hlt] at hP; rw [hpv] at hP; cases hP
                rw [if_pos hlt] at hP
                obtain ⟨e', he', hAe, hte, hval⟩ := hP
                rw [hpv] at he'; cases he'
                simp only [M2VPI.traceEdges, hpv] at hw ⊢
                obtain ⟨_, _, hw'⟩ := hw
                obtain ⟨ih1, _⟩ := ih (by omega) _ t hw'
                refine ⟨?_, fun _ => lt_of_lt_of_le hlt (hmono k (by omega) v)⟩
                rw [hval, ih1, ereal_affine_comp _ _ _ _ (M.gain_pos e)]
                rfl
          have hval := htrace _ le_rfl (some u) P.finish (by rw [← hedges, ← hstart]; exact P.valid)
          refine ⟨fun v => ?_, fun v hv => ?_, fun Y hY hYin v => ?_, hstart, ?_, ?_⟩
          · rw [hout, ← h0]; exact hmono _ le_rfl v
          · rw [hout, ← h0]; exact hfix v hv _ le_rfl
          · rw [hout]; exact hlow Y hY hYin _ le_rfl v
          · rw [hout, ← h0]; unfold M2VPI.SplitWalk.walkCost M2VPI.SplitWalk.walkGain; rw [hedges]; exact hval.1
          · intro hne; rw [hout, ← h0]; rw [hedges] at hne; exact hval.2 hne
        have gv_conv : ∀ {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n) (input output : M2VPI.SplitNode n → EReal) (P : M.SplitWalk A u) (hG : M.Grapevine A u input output P) (Y : M2VPI.SplitNode n → ℝ) (hY : ∀ e, A e → Y (M.splitTail e) ≤ M.cost e + M.gain e * Y (M.splitHead u e)) (hYin : ∀ v, (Y v : EReal) ≤ input v) (hgood : ∀ e, A e → M.splitHead u e ≠ none →
            input (M.splitTail e) ≤ (M.cost e : EReal) + (M.gain e : EReal) * input (M.splitHead u e)) (h : M2VPI.SplitNode n → ℝ) (hpos : ∀ v, 0 < h v) (hpot : ∀ e, A e → M.splitHead u e ≠ none → input (M.splitTail e) = ⊤ →
            h (M.splitTail e) ≤ M.gain e * h (M.splitHead u e)), ¬ M.HasViolatedArc A u output := by
          intro n m M A u input output P hG Y hY hYin hgood h hpos hpot
          rintro ⟨e0, he0, hviol⟩
          obtain ⟨ys, pred, h0, hstep, hout, -, -⟩ := hG
          set N := Fintype.card (M2VPI.SplitNode n) with hN
          have G1 : ∀ (y : M2VPI.SplitNode n → EReal) v, M.grapevineUpdate A u y v ≤ y v := by
            intro y v
            exact sInf_le (Or.inl rfl)
          have G2 : ∀ (y : M2VPI.SplitNode n → EReal) e, A e →
              M.grapevineUpdate A u y (M.splitTail e) ≤
                (M.cost e : EReal) + (M.gain e : EReal) * y (M.splitHead u e) := by
            intro y e he
            exact sInf_le (Or.inr ⟨e, he, rfl, rfl⟩)
          have G3 : ∀ (y : M2VPI.SplitNode n → EReal) v, M.grapevineUpdate A u y v < y v →
              ∃ e, A e ∧ M.splitTail e = v ∧ M.grapevineUpdate A u y v =
                (M.cost e : EReal) + (M.gain e : EReal) * y (M.splitHead u e) := by
            intro y v hlt
            have hfin : ({y v} ∪ {z | ∃ e, A e ∧ M.splitTail e = v ∧
                z = (M.cost e : EReal) + (M.gain e : EReal) * y (M.splitHead u e)}).Finite := by
              apply Set.Finite.union (Set.finite_singleton _)
              apply (Set.finite_range (fun e : Fin m =>
                (M.cost e : EReal) + (M.gain e : EReal) * y (M.splitHead u e))).subset
              rintro z ⟨e, -, -, rfl⟩
              exact ⟨e, rfl⟩
            have hmem := Set.Nonempty.csInf_mem ⟨y v, Or.inl rfl⟩ hfin
            rcases hmem with hm | ⟨e, he, ht, hz⟩
            · exact absurd (Set.mem_singleton_iff.mp hm) (ne_of_lt hlt)
            · exact ⟨e, he, ht, hz⟩
          have G4 : ∀ (y : M2VPI.SplitNode n → EReal) v (z : EReal), z ≤ y v →
              (∀ e, A e → M.splitTail e = v →
                z ≤ (M.cost e : EReal) + (M.gain e : EReal) * y (M.splitHead u e)) →
              z ≤ M.grapevineUpdate A u y v := by
            intro y v z h1 h2
            apply le_sInf
            rintro w (hw | ⟨e, he, ht, rfl⟩)
            · rw [Set.mem_singleton_iff.mp hw]; exact h1
            · exact h2 e he ht
          set F : ℕ → M2VPI.SplitNode n → EReal :=
            fun i => if i ≤ N then ys i else M.grapevineUpdate A u (ys N) with hF
          have hFle : ∀ i ≤ N, F i = ys i := fun i hi => if_pos hi
          have hFupd : ∀ i ≤ N, F (i+1) = M.grapevineUpdate A u (F i) := by
            intro i hi
            rcases lt_or_eq_of_le hi with hi | rfl
            · rw [hFle i hi.le, hFle (i+1) hi]
              funext v
              exact (hstep i hi).1 v
            · rw [hFle _ le_rfl]
              exact if_neg (by omega)
          have hF0 : F 0 = input := by rw [hFle 0 (Nat.zero_le _), h0]
          have hFN : F N = output := by rw [hFle N le_rfl, hout]
          have hdec1 : ∀ i ≤ N, ∀ v, F (i+1) v ≤ F i v := by
            intro i hi v; rw [hFupd i hi]; exact G1 _ _
          have hdec : ∀ i j, i ≤ j → j ≤ N + 1 → ∀ v, F j v ≤ F i v := by
            intro i j hij
            induction j, hij using Nat.le_induction with
            | base => intro _ v; exact le_rfl
            | succ j hij ih =>
              intro hj v
              exact (hdec1 j (by omega) v).trans (ih (by omega) v)
          have hlow : ∀ i ≤ N + 1, ∀ v, (Y v : EReal) ≤ F i v := by
            intro i
            induction i with
            | zero => intro _ v; rw [hF0]; exact hYin v
            | succ i ih =>
              intro hi v
              rw [hFupd i (by omega)]
              apply G4 _ _ _ (ih (by omega) v)
              intro e he ht
              subst ht
              have h1 : ((Y (M.splitTail e) : ℝ) : EReal) ≤
                  (M.cost e : EReal) + (M.gain e : EReal) * (Y (M.splitHead u e) : EReal) := by
                have := hY e he
                rw [← EReal.coe_mul, ← EReal.coe_add]
                exact EReal.coe_le_coe_iff.mpr this
              exact h1.trans (ereal_affine_mono _ _ (M.gain_pos e) _ _ (ih (by omega) _))
          have hchain : ∀ t ≤ N, ∀ v, F (t+1) v < F t v →
              ∃ (ws : ℕ → M2VPI.SplitNode n) (es : ℕ → Fin m),
              ws (t+1) = v ∧ ∀ s ≤ t, A (es s) ∧ M.splitTail (es s) = ws (s+1) ∧
                M.splitHead u (es s) = ws s ∧
                F (s+1) (ws (s+1)) < F s (ws (s+1)) ∧
                F (s+1) (ws (s+1)) = (M.cost (es s) : EReal) + (M.gain (es s) : EReal) * F s (ws s) := by
            intro t
            induction t with
            | zero =>
              intro _ v hlt
              have hlt' := hlt
              rw [hFupd 0 (Nat.zero_le _)] at hlt
              obtain ⟨e, he, ht, heq⟩ := G3 _ _ hlt
              rw [← hFupd 0 (Nat.zero_le _)] at heq
              refine ⟨fun k => if k = 0 then M.splitHead u e else v, fun _ => e, by simp, ?_⟩
              intro s hs
              obtain rfl : s = 0 := by omega
              refine ⟨he, by simpa using ht, by simp, by simpa using hlt', by simpa using heq⟩
            | succ t ih =>
              intro ht v hlt
              have hlt' := hlt
              rw [hFupd (t+1) ht] at hlt
              obtain ⟨e, he, hte, heq⟩ := G3 _ _ hlt
              rw [← hFupd (t+1) ht] at heq
              have hh : F (t+1) (M.splitHead u e) < F t (M.splitHead u e) := by
                by_contra hcon
                push Not at hcon
                have h1 : F (t+1) v ≤
                    (M.cost e : EReal) + (M.gain e : EReal) * F t (M.splitHead u e) := by
                  rw [hFupd t (by omega), ← hte]; exact G2 _ e he
                have h2 := ereal_affine_mono (M.cost e) (M.gain e) (M.gain_pos e) _ _ hcon
                rw [← heq] at h2
                exact absurd (h1.trans h2) (not_le.mpr hlt')
              obtain ⟨ws, es, hws, hall⟩ := ih (by omega) _ hh
              refine ⟨Function.update ws (t+1+1) v, Function.update es (t+1) e, by simp, ?_⟩
              intro s hs
              rcases lt_or_eq_of_le hs with hs | rfl
              · have h1 : s + 1 ≠ t + 1 + 1 := by omega
                have h2 : s ≠ t + 1 + 1 := by omega
                have h3 : s ≠ t + 1 := by omega
                simp only [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
                exact hall s (by omega)
              · have h2 : t + 1 ≠ t + 1 + 1 := by omega
                simp only [Function.update_self, Function.update_of_ne h2, hws]
                exact ⟨he, hte, trivial, hlt', heq⟩
          have hNv : F (N+1) (M.splitTail e0) < F N (M.splitTail e0) := by
            rw [hFupd N le_rfl]
            refine lt_of_le_of_lt (G2 _ e0 he0) ?_
            rw [hFN]; exact hviol
          obtain ⟨ws, es, -, hall⟩ := hchain N le_rfl _ hNv
          have hsome : ∀ s, 1 ≤ s → s ≤ N + 1 → ws s ≠ none := by
            intro s hs1 hs2
            obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
            rw [← (hall s' (by omega)).2.1]
            simp [M2VPI.splitTail]
          have key : ∀ i j, i < j → j ≤ N → ws (i+1) = ws (j+1) → False := by
            intro i j hij hjN hw
            have hseg : ∀ d, i + 1 + d ≤ j + 1 → ∃ C Γ : ℝ, 0 < Γ ∧
                F (i+1+d) (ws (i+1+d)) = (C : EReal) + (Γ : EReal) * F (i+1) (ws (i+1)) ∧
                Y (ws (i+1+d)) ≤ C + Γ * Y (ws (i+1)) ∧
                input (ws (i+1+d)) ≤ (C : EReal) + (Γ : EReal) * input (ws (i+1)) ∧
                (input (ws (i+1+d)) = ⊤ → h (ws (i+1+d)) ≤ Γ * h (ws (i+1))) := by
              intro d
              induction d with
              | zero =>
                intro _
                refine ⟨0, 1, one_pos, by simp, by simp, by simp, by simp⟩
              | succ d ih =>
                intro hd
                obtain ⟨C, Γ, hΓ, hFe, hYe, hine, hhe⟩ := ih (by omega)
                obtain ⟨hA, htl, hhd, -, hval⟩ := hall (i+1+d) (by omega)
                have hne : M.splitHead u (es (i+1+d)) ≠ none := by
                  rw [hhd]; exact hsome _ (by omega) (by omega)
                have hγ := M.gain_pos (es (i+1+d))
                have hidx : i+1+(d+1) = i+1+d+1 := by omega
                refine ⟨M.cost (es (i+1+d)) + M.gain (es (i+1+d)) * C, M.gain (es (i+1+d)) * Γ,
                  mul_pos hγ hΓ, ?_, ?_, ?_, ?_⟩
                · rw [hidx, hval, hFe, ereal_affine_comp _ _ _ _ hγ]
                · have := hY _ hA
                  rw [htl, hhd] at this
                  rw [hidx]
                  nlinarith
                · have := hgood _ hA hne
                  rw [htl, hhd] at this
                  rw [hidx]
                  refine this.trans ?_
                  rw [← ereal_affine_comp _ _ _ _ hγ]
                  exact ereal_affine_mono _ _ hγ _ _ hine
                · intro htop
                  rw [hidx] at htop ⊢
                  have hp := hpot _ hA hne
                  rw [htl, hhd] at hp
                  have hp' := hp htop
                  have h2 := hgood _ hA hne
                  rw [htl, hhd, htop] at h2
                  have htop2 : input (ws (i+1+d)) = ⊤ := by
                    rw [← ereal_affine_top _ _ hγ]; exact top_le_iff.mp h2
                  have := hhe htop2
                  have hpd := hpos (ws (i+1+d))
                  nlinarith
            obtain ⟨C, Γ, hΓ, hFe, hYe, hine, hhe⟩ := hseg (j - i) (by omega)
            rw [show i + 1 + (j - i) = j + 1 by omega, ← hw] at hFe hYe hine hhe
            have hci := hall i (by omega)
            have hcj := hall j hjN
            rw [← hw] at hcj
            set w := ws (i+1)
            have hlo := hlow (i+1) (by omega) w
            have hup : F (i+1) w < ⊤ := lt_of_lt_of_le hci.2.2.2.1 le_top
            obtain ⟨x, hx⟩ : ∃ x : ℝ, F (i+1) w = x :=
              ⟨(F (i+1) w).toReal, (EReal.coe_toReal hup.ne
                (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo)).symm⟩
            have hYx : Y w ≤ x := by rw [hx] at hlo; exact_mod_cast hlo
            have hlt1 : (C : EReal) + (Γ : EReal) * (x : EReal) < x := by
              rw [← hx, ← hFe]
              exact lt_of_lt_of_le hcj.2.2.2.1 (hdec (i+1) j (by omega) (by omega) w)
            have hlt1' : C + Γ * x < x := by
              rw [← EReal.coe_mul, ← EReal.coe_add] at hlt1
              exact EReal.coe_lt_coe_iff.mp hlt1
            have hΓ1 : Γ < 1 := by
              by_contra hc
              push Not at hc
              nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hYx)]
            have hxin : (x : EReal) < input w := by
              rw [← hx, ← hF0]
              exact lt_of_lt_of_le hci.2.2.2.1 (hdec 0 i (by omega) (by omega) w)
            have hinlo := hYin w
            by_cases htop : input w = ⊤
            · have := hhe htop
              have := hpos w
              nlinarith
            · have hbot : input w ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hinlo
              obtain ⟨ι, hι⟩ : ∃ ι : ℝ, input w = ι := ⟨(input w).toReal, (EReal.coe_toReal htop hbot).symm⟩
              rw [hι] at hine hxin
              rw [← EReal.coe_mul, ← EReal.coe_add] at hine
              have hine' := EReal.coe_le_coe_iff.mp hine
              have hxin' := EReal.coe_lt_coe_iff.mp hxin
              nlinarith [mul_pos (sub_pos.mpr hΓ1) (sub_pos.mpr hxin')]
          obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt
            (fun k : Fin (N+1) => ws (k.val + 1)) (by rw [Fintype.card_fin]; omega)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h1
          · exact key i j h1 (by have := j.isLt; omega) hfij
          · exact key j i h1 (by have := i.isLt; omega) hfij.symm
        have pot_extend : ∀ {n m : ℕ} (M : M2VPI n m) (B : Fin m → Prop) (u : Fin n) (h : Fin n → ℝ) (hpos : ∀ v, 0 < h v) (hB : ∀ e, B e → M.tail e ≠ u) (hpot : ∀ e, B e → h (M.tail e) ≤ M.gain e * h (M.head e)) (hcyc : ∀ C : M.Walk, C.IsCycleAt u → (∀ e ∈ C.edges, B e ∨ M.tail e = u) →
            ¬ C.FlowAbsorbing), ∃ h' : Fin n → ℝ, (∀ v, 0 < h' v) ∧
            ∀ e, (B e ∨ M.tail e = u) → h' (M.tail e) ≤ M.gain e * h' (M.head e) := by
          intro n m M B u h hpos hB hpot hcyc
          classical
          have hgainApp : ∀ p q : List (Fin m), M2VPI.Walk.gain M (p ++ q) = M2VPI.Walk.gain M p * M2VPI.Walk.gain M q := by
            intro p q
            induction p with
            | nil => simp [M2VPI.Walk.gain]
            | cons e p ih => simp only [List.cons_append, M2VPI.Walk.gain, ih]; ring
          have hwalkApp : ∀ p q : List (Fin m), ∀ v z w : Fin n, M.IsWalkEdges v z p →
              M.IsWalkEdges z w q → M.IsWalkEdges v w (p ++ q) := by
            intro p q
            induction p with
            | nil => intro v z w hp hq; simp only [M2VPI.IsWalkEdges] at hp; subst hp; simpa using hq
            | cons e p ih => intro v z w hp hq; exact ⟨hp.1, ih _ _ _ hp.2 hq⟩
          have hpotW : ∀ es : List (Fin m), ∀ v w : Fin n, M.IsWalkEdges v w es → (∀ f ∈ es, B f) →
              h v ≤ M2VPI.Walk.gain M es * h w := by
            intro es
            induction es with
            | nil => intro v w hw _; simp only [M2VPI.IsWalkEdges] at hw; subst hw; simp [M2VPI.Walk.gain]
            | cons e es ih =>
              intro v w hw hBs
              obtain ⟨h1, h2⟩ := hw
              have := ih _ _ h2 (fun f hf => hBs f (List.mem_cons_of_mem _ hf))
              have he := hpot e (hBs e List.mem_cons_self)
              rw [h1] at he
              have hg := M.gain_pos e
              calc h v ≤ M.gain e * h (M.head e) := he
                _ ≤ M.gain e * (M2VPI.Walk.gain M es * h w) := mul_le_mul_of_nonneg_left this hg.le
                _ = M2VPI.Walk.gain M (e :: es) * h w := by simp only [M2VPI.Walk.gain]; ring
          have hvne : ∀ es : List (Fin m), ∀ v, M2VPI.Walk.verticesFrom M v es ≠ [] := by
            intro es v; cases es <;> simp [M2VPI.Walk.verticesFrom]
          have hnotin : ∀ es : List (Fin m), ∀ v w : Fin n, M.IsWalkEdges v w es → (∀ f ∈ es, B f) →
              u ∉ (M2VPI.Walk.verticesFrom M v es).dropLast := by
            intro es
            induction es with
            | nil => intro v w _ _; simp [M2VPI.Walk.verticesFrom]
            | cons e es ih =>
              intro v w hw hBs
              obtain ⟨h1, h2⟩ := hw
              simp only [M2VPI.Walk.verticesFrom]
              rw [List.dropLast_cons_of_ne_nil (hvne _ _)]
              simp only [List.mem_cons, not_or]
              refine ⟨?_, ih _ _ h2 (fun f hf => hBs f (List.mem_cons_of_mem _ hf))⟩
              intro hu
              exact hB e (hBs e List.mem_cons_self) (h1.trans hu.symm)
          have hsplit : ∀ es : List (Fin m), ∀ v w x : Fin n, M.IsWalkEdges v w es →
              x ∈ M2VPI.Walk.verticesFrom M v es →
              ∃ p q, es = p ++ q ∧ M.IsWalkEdges v x p ∧ M.IsWalkEdges x w q := by
            intro es
            induction es with
            | nil =>
              intro v w x hw hx
              simp only [M2VPI.Walk.verticesFrom, List.mem_singleton] at hx
              simp only [M2VPI.IsWalkEdges] at hw
              subst hx; subst hw
              exact ⟨[], [], rfl, rfl, rfl⟩
            | cons e es ih =>
              intro v w x hw hx
              simp only [M2VPI.Walk.verticesFrom, List.mem_cons] at hx
              rcases hx with hx | hx
              · subst hx
                exact ⟨[], e :: es, rfl, rfl, hw⟩
              · obtain ⟨p, q, hpq, hp, hq⟩ := ih _ _ _ hw.2 hx
                exact ⟨e :: p, q, by simp [hpq], ⟨hw.1, hp⟩, hq⟩
          have hdecomp : ∀ es : List (Fin m), ∀ v w : Fin n, M.IsWalkEdges v w es →
              ¬ (M2VPI.Walk.verticesFrom M v es).Nodup →
              ∃ p c q z, es = p ++ c ++ q ∧ c ≠ [] ∧ M.IsWalkEdges v z p ∧ M.IsWalkEdges z z c ∧
                M.IsWalkEdges z w q := by
            intro es
            induction es with
            | nil => intro v w _ hnd; exact absurd (by simp [M2VPI.Walk.verticesFrom]) hnd
            | cons e es ih =>
              intro v w hw hnd
              simp only [M2VPI.Walk.verticesFrom, List.nodup_cons, not_and_or, not_not] at hnd
              by_cases hv : v ∈ M2VPI.Walk.verticesFrom M (M.head e) es
              · obtain ⟨c', q, hcq, hc', hq⟩ := hsplit es _ _ _ hw.2 hv
                exact ⟨[], e :: c', q, v, by simp [hcq], List.cons_ne_nil _ _, rfl, ⟨hw.1, hc'⟩, hq⟩
              · have hnd' : ¬ (M2VPI.Walk.verticesFrom M (M.head e) es).Nodup := by
                  rcases hnd with h | h
                  · exact absurd h hv
                  · exact h
                obtain ⟨p, c, q, z, hes, hc, hp, hcc, hq⟩ := ih _ _ hw.2 hnd'
                exact ⟨e :: p, c, q, z, by simp [hes], hc, ⟨hw.1, hp⟩, hcc, hq⟩
          have key : ∀ k : ℕ, ∀ es : List (Fin m), es.length < k → ∀ e : Fin m, M.tail e = u →
              M.IsWalkEdges (M.head e) u es → (∀ f ∈ es, B f) → 1 ≤ M.gain e * M2VPI.Walk.gain M es := by
            intro k
            induction k with
            | zero => intro es hk; omega
            | succ k ih =>
              intro es hk e he hw hBs
              by_cases hnd : (M2VPI.Walk.verticesFrom M (M.head e) es).Nodup
              · let C : M.Walk := ⟨u, u, e :: es, ⟨he, hw⟩⟩
                have hC : C.IsCycleAt u := by
                  refine ⟨rfl, rfl, List.cons_ne_nil _ _, ?_⟩
                  show (u :: M2VPI.Walk.verticesFrom M (M.head e) es).dropLast.Nodup
                  rw [List.dropLast_cons_of_ne_nil (hvne _ _), List.nodup_cons]
                  exact ⟨hnotin es _ _ hw hBs, (List.dropLast_sublist _).nodup hnd⟩
                have hCe : ∀ f ∈ C.edges, B f ∨ M.tail f = u := by
                  intro f hf
                  rcases List.mem_cons.mp hf with rfl | hf
                  · exact Or.inr he
                  · exact Or.inl (hBs f hf)
                have := hcyc C hC hCe
                simp only [M2VPI.Walk.FlowAbsorbing, M2VPI.Walk.walkGain, not_lt] at this
                exact this
              · obtain ⟨p, c, q, z, hes, hc, hp, hcc, hq⟩ := hdecomp es _ _ hw hnd
                subst hes
                have hBs' : ∀ f ∈ p ++ q, B f := by
                  intro f hf; apply hBs; simp only [List.mem_append] at hf ⊢; tauto
                have hlen : (p ++ q).length < k := by
                  have := List.length_pos_of_ne_nil hc
                  simp only [List.length_append] at hk ⊢; omega
                have h1 := ih (p ++ q) hlen e he (hwalkApp _ _ _ _ _ hp hq) hBs'
                have hBc : ∀ f ∈ c, B f := by intro f hf; apply hBs; simp [hf]
                have hcz := hpotW c z z hcc hBc
                have hgc : 1 ≤ M2VPI.Walk.gain M c := by
                  have := hpos z
                  nlinarith
                rw [hgainApp] at h1
                rw [hgainApp, hgainApp]
                have := gain_pos M p
                have := gain_pos M q
                have := M.gain_pos e
                nlinarith [mul_pos (mul_pos (M.gain_pos e) (gain_pos M p)) (gain_pos M q)]
          obtain ⟨a, ha_pos, ha_u, ha_e⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ h u ∧
              ∀ e, a ≤ M.gain e * h (M.head e) := by
            have hTfin : (insert (h u) (Set.range fun e => M.gain e * h (M.head e))).Finite :=
              (Set.finite_range _).insert _
            have haT := Set.Nonempty.csInf_mem ⟨h u, Set.mem_insert _ _⟩ hTfin
            refine ⟨_, ?_, csInf_le hTfin.bddBelow (Set.mem_insert _ _),
              fun e => csInf_le hTfin.bddBelow (Set.mem_insert_of_mem _ ⟨e, rfl⟩)⟩
            rcases haT with h1 | ⟨e, he⟩
            · rw [h1]; exact hpos u
            · rw [← he]; exact mul_pos (M.gain_pos e) (hpos _)
          let S : Fin n → Set ℝ := fun v => insert (h v)
            {g | ∃ es, M.IsWalkEdges v u es ∧ (∀ f ∈ es, B f) ∧ g = M2VPI.Walk.gain M es * a}
          have hSlb : ∀ v, ∀ s ∈ S v, min (h v) (h v / h u * a) ≤ s := by
            intro v s hs
            rcases hs with rfl | ⟨es, hw, hBs, rfl⟩
            · exact min_le_left _ _
            · refine (min_le_right _ _).trans ?_
              have := hpotW es v u hw hBs
              have hu := hpos u
              have : h v / h u ≤ M2VPI.Walk.gain M es := by rw [div_le_iff₀ hu]; exact this
              exact mul_le_mul_of_nonneg_right this ha_pos.le
          have hSbdd : ∀ v, BddBelow (S v) := fun v => ⟨_, hSlb v⟩
          have hSne : ∀ v, (S v).Nonempty := fun v => ⟨h v, Set.mem_insert _ _⟩
          refine ⟨fun v => sInf (S v), ?_, ?_⟩
          · intro v
            have := le_csInf (hSne v) (hSlb v)
            refine lt_of_lt_of_le ?_ this
            exact lt_min (hpos v) (mul_pos (div_pos (hpos v) (hpos u)) ha_pos)
          · intro e he
            have hγ := M.gain_pos e
            show sInf (S (M.tail e)) ≤ M.gain e * sInf (S (M.head e))
            rw [mul_comm, ← div_le_iff₀ hγ]
            apply le_csInf (hSne _)
            intro s hs
            rw [div_le_iff₀ hγ]
            rcases he with hBe | htu
            · rcases hs with rfl | ⟨es, hw, hBs, rfl⟩
              · calc sInf (S (M.tail e)) ≤ h (M.tail e) := csInf_le (hSbdd _) (Set.mem_insert _ _)
                  _ ≤ _ := by rw [mul_comm]; exact hpot e hBe
              · apply csInf_le (hSbdd _)
                refine Set.mem_insert_of_mem _ ⟨e :: es, ⟨rfl, hw⟩, ?_, ?_⟩
                · intro f hf
                  rcases List.mem_cons.mp hf with rfl | hf
                  · exact hBe
                  · exact hBs f hf
                · simp only [M2VPI.Walk.gain]; ring
            · have hu' : sInf (S (M.tail e)) ≤ a := by
                apply csInf_le (hSbdd _)
                exact Set.mem_insert_of_mem _ ⟨[], htu, by simp, by simp [M2VPI.Walk.gain]⟩
              refine hu'.trans ?_
              rcases hs with rfl | ⟨es, hw, hBs, rfl⟩
              · rw [mul_comm]; exact ha_e e
              · have := key _ es (Nat.lt_succ_self _) e htu hw hBs
                nlinarith
        have final_eq : ∀ {n m : ℕ} (M : M2VPI n m) (y : Fin n → EReal) (ystar : Fin n → ℝ) (hfeas : M.Feasible ystar) (hub : ∀ z : Fin n → ℝ, M.Feasible z → ∀ v, (z v : EReal) ≤ y v) (harc : ∀ e, y (M.tail e) ≤ (M.cost e : EReal) + (M.gain e : EReal) * y (M.head e)) (h : Fin n → ℝ) (hpos : ∀ v, 0 < h v) (hpot : ∀ e, y (M.tail e) = ⊤ → h (M.tail e) ≤ M.gain e * h (M.head e)), y = M.ymax := by
          intro n m M y ystar hfeas hub harc h hpos hpot
          have hbot : ∀ v, y v ≠ ⊥ := by
            intro v hv
            have := hub ystar hfeas v
            rw [hv] at this
            exact EReal.coe_ne_bot _ (le_bot_iff.mp this)
          have htopprop : ∀ e, y (M.tail e) = ⊤ → y (M.head e) = ⊤ := by
            intro e he
            have h1 := harc e
            rw [he, top_le_iff] at h1
            exact (ereal_affine_top (M.cost e) _ (M.gain_pos e) _).mp h1
          have hreal : ∀ e, y (M.tail e) ≠ ⊤ → y (M.head e) ≠ ⊤ →
              (y (M.tail e)).toReal ≤ M.cost e + M.gain e * (y (M.head e)).toReal := by
            intro e h1 h2
            have h3 := harc e
            rw [← EReal.coe_toReal h1 (hbot _), ← EReal.coe_toReal h2 (hbot _)] at h3
            rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h3
            exact h3
          let w : ℝ → Fin n → ℝ := fun l v =>
            if y v = ⊤ then ystar v + l * h v else (y v).toReal
          let q : Fin m → ℝ := fun e =>
            ((y (M.tail e)).toReal - M.cost e - M.gain e * ystar (M.head e)) /
              (M.gain e * h (M.head e))
          let L : ℝ := ∑ e, |q e|
          have hL0 : 0 ≤ L := Finset.sum_nonneg (fun i _ => abs_nonneg (q i))
          have hqL : ∀ e, q e ≤ L := fun e =>
            (le_abs_self _).trans (Finset.single_le_sum (f := fun e => |q e|)
              (fun i _ => abs_nonneg _) (Finset.mem_univ e))
          have hwfeas : ∀ l, L ≤ l → M.Feasible (w l) := by
            intro l hl e
            have hl0 : 0 ≤ l := hL0.trans hl
            have hg := M.gain_pos e
            have hh := hpos (M.head e)
            simp only [w]
            split_ifs with h1 h2 h2
            · have := hfeas e
              have := hpot e h1
              nlinarith [mul_le_mul_of_nonneg_left (hpot e h1) hl0]
            · exact absurd (htopprop e h1) h2
            · have hq := (hqL e).trans hl
              have hpos' : 0 < M.gain e * h (M.head e) := mul_pos hg hh
              have := mul_le_mul_of_nonneg_right hq hpos'.le
              have heq : q e * (M.gain e * h (M.head e)) =
                  (y (M.tail e)).toReal - M.cost e - M.gain e * ystar (M.head e) :=
                div_mul_cancel₀ _ hpos'.ne'
              nlinarith
            · have := hreal e h1 h2
              linarith
          have hle : ∀ l (hl : L ≤ l) v, ((w l v : ℝ) : EReal) ≤ M.ymax v := fun l hl v =>
            le_iSup (fun z : {z : Fin n → ℝ // M.Feasible z} => ((z.1 v : ℝ) : EReal))
              ⟨w l, hwfeas l hl⟩
          funext v
          apply le_antisymm
          · by_cases hv : y v = ⊤
            · rw [hv, top_le_iff, EReal.eq_top_iff_forall_lt]
              intro R
              have hhv := hpos v
              set l : ℝ := L + (|R - ystar v| + 1) / h v with hldef
              have hl : L ≤ l := by
                have : 0 ≤ (|R - ystar v| + 1) / h v := div_nonneg (by positivity) hhv.le
                linarith
              have h1 := hle l hl v
              have hwv : w l v = ystar v + l * h v := by simp only [w, if_pos hv]
              rw [hwv] at h1
              refine lt_of_lt_of_le ?_ h1
              rw [EReal.coe_lt_coe_iff]
              have : l * h v = L * h v + (|R - ystar v| + 1) := by
                rw [hldef, add_mul, div_mul_cancel₀ _ hhv.ne']
              have := le_abs_self (R - ystar v)
              nlinarith [mul_nonneg hL0 hhv.le]
            · have h1 := hle L le_rfl v
              have hwv : w L v = (y v).toReal := by simp only [w, if_neg hv]
              rw [hwv, EReal.coe_toReal hv (hbot v)] at h1
              exact h1
          · exact iSup_le fun z => hub z.1 z.2 v

        obtain ⟨order, hbij, ys, hys0, hrun⟩ := hrun
        have sT : ∀ e, M.splitTail e = some (M.tail e) := fun e => rfl
        have sHne : ∀ (u : Fin n) e, M.head e ≠ u → M.splitHead u e = some (M.head e) := by
          intro u e h; simp [M2VPI.splitHead, h]
        have sHeq : ∀ (u : Fin n) e, M.head e = u → M.splitHead u e = none := by
          intro u e h; simp [M2VPI.splitHead, h]
        have sHne' : ∀ (u : Fin n) e, M.splitHead u e ≠ none → M.head e ≠ u := by
          intro u e h h'; exact h (sHeq u e h')
        let Yl : (Fin n → ℝ) → Fin n → M2VPI.SplitNode n → ℝ := fun z u v =>
          match v with | none => z u | some w => z w
        have Yl_none : ∀ z u, Yl z u none = z u := fun _ _ => rfl
        have Yl_some : ∀ z u w, Yl z u (some w) = z w := fun _ _ _ => rfl
        have hYl_arc : ∀ z, M.Feasible z → ∀ (u : Fin n) e,
            Yl z u (M.splitTail e) ≤ M.cost e + M.gain e * Yl z u (M.splitHead u e) := by
          intro z hz u e
          have := hz e
          by_cases h : M.head e = u
          · rw [sT, sHeq u e h]; show z (M.tail e) ≤ M.cost e + M.gain e * z u
            rw [← h]; linarith
          · rw [sT, sHne u e h]; show z (M.tail e) ≤ M.cost e + M.gain e * z (M.head e)
            linarith
        have PE_succ : ∀ (k : Fin n) e, M.PhaseEdges order (k.val+1) e → M.tail e ≠ order k →
            M.PhaseEdges order k.val e := by
          rintro k e ⟨i, hi, he⟩ h
          refine ⟨i, ?_, he⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
          · exact h1
          · exfalso; apply h; rw [he]; congr 1; exact Fin.ext h1
        have PE_lt : ∀ (k : Fin n) e, M.PhaseEdges order k.val e → M.tail e ≠ order k := by
          rintro k e ⟨i, hi, he⟩ h
          rw [he] at h
          have := hbij.1 h; subst this; omega
        have PE_self : ∀ (k : Fin n) e, M.tail e = order k → M.PhaseEdges order (k.val+1) e :=
          fun k e h => ⟨k, Nat.lt_succ_self _, h⟩
        have PE_mono : ∀ (k : ℕ) e, M.PhaseEdges order k e → M.PhaseEdges order (k+1) e := by
          rintro k e ⟨i, hi, he⟩; exact ⟨i, by omega, he⟩
        have PE_all : ∀ e, M.PhaseEdges order n e := by
          intro e; obtain ⟨i, hi⟩ := hbij.2 (M.tail e); exact ⟨i, i.2, hi.symm⟩
        have PE_tail_ne : ∀ (k : Fin n) (i : Fin n), k.val + 1 ≤ i.val → ∀ e,
            M.PhaseEdges order (k.val+1) e → M.tail e ≠ order i := by
          rintro k i hi e ⟨j, hj, he⟩ h
          rw [he] at h; have := hbij.1 h; subst this; omega
        have arith1 : ∀ c γ q zu : ℝ, γ < 1 → zu ≤ c + γ * zu →
            zu ≤ q - ((c + γ * q) - q) / (γ - 1) := by
          intro c γ q zu hγ hz
          have h1 : γ - 1 ≠ 0 := by linarith
          have h2 : (1 - γ) ≠ 0 := by linarith
          have : q - ((c + γ * q) - q) / (γ - 1) = c / (1 - γ) := by
            field_simp; ring
          rw [this, le_div_iff₀ (by linarith)]; nlinarith
        let PI : ℕ → (Fin n → EReal) → Prop := fun k y =>
          (∀ z, M.Feasible z → ∀ v, ((z v : ℝ) : EReal) ≤ y v) ∧
          (∀ e, M.PhaseEdges order k e →
            y (M.tail e) ≤ (M.cost e : EReal) + (M.gain e : EReal) * y (M.head e)) ∧
          (∀ i : Fin n, k ≤ i.val → y (order i) = ⊤) ∧
          (∃ h : Fin n → ℝ, (∀ v, 0 < h v) ∧ ∀ e, M.PhaseEdges order k e → y (M.tail e) = ⊤ →
            h (M.tail e) ≤ M.gain e * h (M.head e))
        have phase : M.IsFeasible → ∀ (k : Fin n) (y : Fin n → EReal), PI k.val y →
            (¬ M.PhaseStep order k y none) ∧
            (∀ y', M.PhaseStep order k y (some y') → PI (k.val+1) y') := by
          intro hfeas k y hPI
          obtain ⟨ystar, hystar⟩ := hfeas
          obtain ⟨P1, P2, P3, h, hpos, P4⟩ := hPI
          let hS : M2VPI.SplitNode n → ℝ := fun v => match v with | none => 1 | some w => h w
          have hS_some : ∀ w, hS (some w) = h w := fun _ => rfl
          have hSpos : ∀ v, 0 < hS v := by
            intro v; cases v with
            | none => show (0:ℝ) < 1; exact one_pos
            | some w => exact hpos w
          -- line 6-8 facts
          have L68 : ∀ δ1 : ℝ, M.Line6to8 order k y (δ1 : EReal) →
              (∀ z, M.Feasible z → z (order k) ≤ δ1) ∧
              (∀ e, M.tail e = order k →
                (δ1 : EReal) ≤ (M.cost e : EReal) + (M.gain e : EReal) * y (M.head e)) := by
            intro δ1 h68
            simp only [M2VPI.Line6to8] at h68
            rcases h68 with ⟨hy6, C, hC, hCA, hCabs, hδ⟩ | ⟨_, hδ⟩
            · have hδ' : δ1 = C.walkCost / (1 - C.walkGain) := EReal.coe_eq_coe_iff.1 hδ
              constructor
              · intro z hz
                have hw := walk_Y M z hz C.start C.finish C.edges C.valid
                rw [hC.1, hC.2.1] at hw
                have hg : C.walkGain < 1 := hCabs
                rw [hδ', le_div_iff₀ (by linarith)]
                simp only [M2VPI.Walk.walkCost, M2VPI.Walk.walkGain] at *
                nlinarith
              · intro e he
                have : (M.cost e : EReal) + (M.gain e : EReal) * y (M.head e) = ⊤ := by
                  rw [sInf_eq_top] at hy6
                  exact hy6 _ ⟨e, he, rfl⟩
                rw [this]; exact le_top
            · constructor
              · intro z hz
                have : ((z (order k) : ℝ) : EReal) ≤ (δ1 : EReal) := by
                  rw [hδ]
                  apply le_sInf
                  rintro _ ⟨e, he, rfl⟩
                  have h1 := ereal_affine_mono (M.cost e) (M.gain e) (M.gain_pos e) _ _ (P1 z hz (M.head e))
                  have h2 : ((z (order k) : ℝ) : EReal) ≤
                      ((M.cost e + M.gain e * z (M.head e) : ℝ) : EReal) := by
                    rw [EReal.coe_le_coe_iff]; have := hz e; rw [he] at this; linarith
                  calc _ ≤ _ := h2
                    _ = _ := by rw [EReal.coe_add, EReal.coe_mul]
                    _ ≤ _ := h1
                exact EReal.coe_le_coe_iff.1 this
              · intro e he
                rw [hδ]; exact sInf_le ⟨e, he, rfl⟩
          -- input of line 11
          have IN0 : ∀ (δ1 : ℝ) (inp : M2VPI.SplitNode n → EReal), M.Line6to8 order k y (δ1 : EReal) →
              inp none = δ1 → (∀ w, inp (some w) = Function.update y (order k) (δ1:EReal) w) →
              (∀ z, M.Feasible z → ∀ v, ((Yl z (order k) v : ℝ) : EReal) ≤ inp v) ∧
              (∀ e, M.PhaseEdges order (k.val+1) e → M.splitHead (order k) e ≠ none →
                inp (M.splitTail e) ≤ (M.cost e : EReal) + (M.gain e : EReal) * inp (M.splitHead (order k) e)) ∧
              (∀ e, M.PhaseEdges order (k.val+1) e → M.splitHead (order k) e ≠ none →
                inp (M.splitTail e) = ⊤ → hS (M.splitTail e) ≤ M.gain e * hS (M.splitHead (order k) e)) := by
            intro δ1 inp h68 hn hs
            obtain ⟨La, Lb⟩ := L68 δ1 h68
            refine ⟨?_, ?_, ?_⟩
            · intro z hz v
              cases v with
              | none => rw [hn]; exact EReal.coe_le_coe_iff.2 (La z hz)
              | some w =>
                rw [hs w]
                by_cases hw : w = order k
                · subst hw; rw [Function.update_self]; exact EReal.coe_le_coe_iff.2 (La z hz)
                · rw [Function.update_of_ne hw]; exact P1 z hz w
            · intro e he hne
              have hH := sHne' _ _ hne
              rw [sT, sHne _ _ hH, hs, hs, Function.update_of_ne hH]
              by_cases ht : M.tail e = order k
              · rw [ht, Function.update_self]; exact Lb e ht
              · rw [Function.update_of_ne ht]; exact P2 e (PE_succ k e he ht)
            · intro e he hne htop
              have hH := sHne' _ _ hne
              rw [sT, hs] at htop
              rw [sT, sHne _ _ hH, hS_some, hS_some]
              by_cases ht : M.tail e = order k
              · rw [ht, Function.update_self] at htop; exact absurd htop (EReal.coe_ne_top _)
              · rw [Function.update_of_ne ht] at htop; exact P4 e (PE_succ k e he ht) htop
          -- state invariant
          let SI : M2VPI.InnerState n → Prop := fun s =>
            (∀ z, M.Feasible z → ∀ v, ((Yl z (order k) v : ℝ) : EReal) ≤ s.labels v) ∧
            s.labels none = (s.delta : EReal) ∧
            ¬ M.HasViolatedArc (M.PhaseEdges order (k.val+1)) (order k) s.labels ∧
            s.labels (some (order k)) = ((s.val + s.delta : ℝ) : EReal) ∧
            (∀ v, v ≠ order k → s.labels (some v) ≤ y v) ∧
            (∀ i : Fin n, k.val + 1 ≤ i.val → s.labels (some (order i)) = ⊤) ∧
            (s.val < 0 → ∀ z, M.Feasible z → z (order k) ≤ s.delta - s.val / s.g)
          have noarc_some : ∀ v : Fin n, (∀ e, M.PhaseEdges order (k.val+1) e → M.tail e ≠ v) →
              ∀ e, M.PhaseEdges order (k.val+1) e → M.splitTail e ≠ some v := by
            intro v hv e he h; rw [sT] at h; exact hv e he (Option.some_inj.1 h)
          have noarc_none : ∀ e, M.PhaseEdges order (k.val+1) e → M.splitTail e ≠ none := by
            intro e _ h; rw [sT] at h; simp at h
          -- oracle lemma
          have ORC : ∀ s, SI s → ∀ (q : ℝ) ans L', M.OracleCall (M.PhaseEdges order (k.val+1)) (order k) s.labels q ans L' →
              ((∀ z, M.Feasible z → z (order k) ≤ q) → ∃ f g', ans = some (f, g') ∧ ¬ (f < 0 ∧ 0 ≤ g')) ∧
              (∀ f g', ans = some (f, g') → f < 0 → g' < 0 → ∀ z, M.Feasible z → z (order k) ≤ q) ∧
              (∀ f g', ans = some (f, g') → (∀ z, M.Feasible z → z (order k) ≤ q) → (f < 0 → g' < 0) →
                SI ⟨q, g', f, L'⟩) := by
            intro s hs q ans L' hO
            obtain ⟨S1, S2, S3, S4, S5a, S5b, S6⟩ := hs
            obtain ⟨P, hG, hans⟩ := hO
            obtain ⟨Gle, Gun, Glow, Gstart, Gtrace, Gstrict⟩ := gv_basic M _ _ _ _ P hG
            have inN : Function.update s.labels none (q : EReal) none = q := Function.update_self _ _ _
            have inS : ∀ w, Function.update s.labels none (q : EReal) (some w) = s.labels (some w) :=
              fun w => Function.update_of_ne (Option.some_ne_none w) _ _
            have hlab : ∀ e, M.PhaseEdges order (k.val+1) e → s.labels (M.splitTail e) ≤
                (M.cost e : EReal) + (M.gain e : EReal) * s.labels (M.splitHead (order k) e) :=
              fun e he => not_lt.1 (fun hlt => S3 ⟨e, he, hlt⟩)
            have good : ∀ e, M.PhaseEdges order (k.val+1) e → M.splitHead (order k) e ≠ none →
                Function.update s.labels none (q : EReal) (M.splitTail e) ≤ (M.cost e : EReal) +
                  (M.gain e : EReal) * Function.update s.labels none (q : EReal) (M.splitHead (order k) e) := by
              intro e he hne
              have hH := sHne' _ _ hne
              have := hlab e he
              rw [sT, sHne _ _ hH] at this ⊢
              rw [inS, inS]; exact this
            have Yin : ∀ z, M.Feasible z → z (order k) ≤ q → ∀ v,
                ((Yl z (order k) v : ℝ) : EReal) ≤ Function.update s.labels none (q : EReal) v := by
              intro z hz hq v
              cases v with
              | none => rw [inN]; exact EReal.coe_le_coe_iff.2 hq
              | some w => rw [inS]; exact S1 z hz (some w)
            have pot : ∀ e, M.PhaseEdges order (k.val+1) e → M.splitHead (order k) e ≠ none →
                Function.update s.labels none (q : EReal) (M.splitTail e) = ⊤ →
                hS (M.splitTail e) ≤ M.gain e * hS (M.splitHead (order k) e) := by
              intro e he hne htop
              have hH := sHne' _ _ hne
              rw [sT, inS] at htop
              rw [sT, sHne _ _ hH, hS_some, hS_some]
              have ht : M.tail e ≠ order k := by
                intro ht; rw [ht, S4] at htop; exact EReal.coe_ne_top _ htop
              have hy : y (M.tail e) = ⊤ := top_le_iff.1 (htop ▸ S5a _ ht)
              exact P4 e (PE_succ k e he ht) hy
            have hval := P.valid
            rw [Gstart] at hval
            have hwalkY : ∀ z, M.Feasible z → z (order k) ≤ M2VPI.Walk.cost M P.edges +
                M2VPI.Walk.gain M P.edges * Yl z (order k) P.finish := fun z hz =>
              split_walk_Y M _ _ (Yl z (order k)) (fun e _ => hYl_arc z hz (order k) e) _ _ _ hval
            have hgpos := gain_pos M P.edges
            refine ⟨?_, ?_, ?_⟩
            · intro hq
              have noviol := gv_conv M _ _ _ _ P hG (Yl ystar (order k))
                (fun e _ => hYl_arc ystar hystar (order k) e) (Yin ystar hystar (hq ystar hystar))
                good hS hSpos pot
              rcases hans with ⟨hv, _⟩ | ⟨_, zz, hzz, hans⟩
              · exact absurd hv noviol
              refine ⟨_, _, hans, ?_⟩
              rintro ⟨hf, hg⟩
              by_cases hfin : P.finish = none
              · rw [if_pos hfin] at hg
                rw [hfin, inN, hzz] at Gtrace
                have hzz' : zz = M2VPI.Walk.cost M P.edges + M2VPI.Walk.gain M P.edges * q := by
                  have : ((zz : ℝ) : EReal) = ((M2VPI.Walk.cost M P.edges + M2VPI.Walk.gain M P.edges * q : ℝ) : EReal) := by
                    rw [Gtrace, EReal.coe_add, EReal.coe_mul]; rfl
                  exact EReal.coe_eq_coe_iff.1 this
                have hw := hwalkY ystar hystar
                rw [hfin, Yl_none _ (order k)] at hw
                have := hq ystar hystar
                simp only [M2VPI.SplitWalk.walkGain] at hg
                nlinarith [mul_nonneg (sub_nonneg.2 hg) (sub_nonneg.2 this)]
              · rw [if_neg hfin] at hg; norm_num at hg
            · intro f g' hfg hf hg z hz
              rcases hans with ⟨_, hn⟩ | ⟨_, zz, hzz, hans⟩
              · rw [hn] at hfg; simp at hfg
              rw [hans] at hfg
              simp only [Option.some.injEq, Prod.mk.injEq] at hfg
              obtain ⟨hf1, hg1⟩ := hfg
              have hw := hwalkY z hz
              by_cases hfin : P.finish = none
              · rw [if_pos hfin] at hg1
                rw [hfin, inN, hzz] at Gtrace
                have hzz' : zz = M2VPI.Walk.cost M P.edges + M2VPI.Walk.gain M P.edges * q := by
                  have : ((zz : ℝ) : EReal) = ((M2VPI.Walk.cost M P.edges + M2VPI.Walk.gain M P.edges * q : ℝ) : EReal) := by
                    rw [Gtrace, EReal.coe_add, EReal.coe_mul]; rfl
                  exact EReal.coe_eq_coe_iff.1 this
                rw [hfin, Yl_none _ (order k)] at hw
                simp only [M2VPI.SplitWalk.walkGain] at hg1
                by_contra hcon
                push Not at hcon
                nlinarith [mul_pos (show (0:ℝ) < 1 - M2VPI.Walk.gain M P.edges by linarith) (sub_pos.2 hcon)]
              · obtain ⟨w, hw'⟩ := Option.ne_none_iff_exists'.1 hfin
                rw [hw', inS, hzz] at Gtrace
                rw [hw', Yl_some _ (order k)] at hw
                have h1 := ereal_affine_mono (M2VPI.Walk.cost M P.edges) (M2VPI.Walk.gain M P.edges) hgpos _ _ (S1 z hz (some w))
                rw [Yl_some _ (order k), ← EReal.coe_mul, ← EReal.coe_add] at h1
                have h2 : ((M2VPI.Walk.cost M P.edges + M2VPI.Walk.gain M P.edges * z w : ℝ) : EReal) ≤ (zz : EReal) := by
                  rw [Gtrace]; exact h1
                have h3 := EReal.coe_le_coe_iff.1 h2
                linarith
            · intro f g' hfg hq hfg'
              rcases hans with ⟨_, hn⟩ | ⟨hnv, zz, hzz, hans⟩
              · rw [hn] at hfg; simp at hfg
              rw [hans] at hfg
              simp only [Option.some.injEq, Prod.mk.injEq] at hfg
              obtain ⟨hf1, hg1⟩ := hfg
              have Snew : ∀ z, M.Feasible z → ∀ v, ((Yl z (order k) v : ℝ) : EReal) ≤ L' v :=
                fun z hz => Glow (Yl z (order k)) (fun e _ => hYl_arc z hz (order k) e) (Yin z hz (hq z hz))
              refine ⟨Snew, ?_, hnv, ?_, ?_, ?_, ?_⟩
              · show L' none = (q : EReal)
                rw [Gun none noarc_none, inN]
              · show L' (some (order k)) = ((f + q : ℝ) : EReal)
                rw [hzz, ← hf1]; congr 1; ring
              · intro v hv
                exact (Gle (some v)).trans (by rw [inS]; exact S5a v hv)
              · intro i hi
                show L' (some (order i)) = ⊤
                rw [Gun _ (noarc_some _ (PE_tail_ne k i hi)), inS]; exact S5b i hi
              · intro hf z hz
                show z (order k) ≤ q - f / g'
                have hg := hfg' hf
                by_cases hfin : P.finish = none
                · rw [if_pos hfin] at hg1
                  rw [hfin, inN, hzz] at Gtrace
                  have hzz' : zz = M2VPI.Walk.cost M P.edges + M2VPI.Walk.gain M P.edges * q := by
                    have : ((zz : ℝ) : EReal) = ((M2VPI.Walk.cost M P.edges + M2VPI.Walk.gain M P.edges * q : ℝ) : EReal) := by
                      rw [Gtrace, EReal.coe_add, EReal.coe_mul]; rfl
                    exact EReal.coe_eq_coe_iff.1 this
                  have hw := hwalkY z hz
                  rw [hfin, Yl_none _ (order k)] at hw
                  simp only [M2VPI.SplitWalk.walkGain] at hg1
                  rw [← hg1, ← hf1, hzz']
                  rw [← hg1] at hg
                  exact arith1 _ _ _ _ (by linarith) hw
                · rw [if_neg hfin] at hg1
                  rw [← hg1, ← hf1]
                  have := Snew z hz (some (order k))
                  rw [hzz, Yl_some _ (order k)] at this
                  have := EReal.coe_le_coe_iff.1 this
                  have : q - (zz - q) / (-1:ℝ) = zz := by ring
                  linarith
          -- line 11 lemma
          have LINE11 : ∀ (δ1 : ℝ) L (P : M.SplitWalk (M.PhaseEdges order (k.val + 1)) (order k)),
              M.Line11 order k y δ1 L P →
              (¬ M.Line12Fails order k L P → ∀ z : ℝ, L (some (order k)) = (z : EReal) →
                SI ⟨δ1, P.walkGain - 1, z - δ1, L⟩) ∧ ¬ M.Line12Fails order k L P := by
            intro δ1 L P hL11
            obtain ⟨h68, hG0⟩ := hL11
            obtain ⟨inp, hinp, hG⟩ : ∃ inp, inp = (_ : M2VPI.SplitNode n → EReal) ∧
              M.Grapevine _ _ inp L P := ⟨_, rfl, hG0⟩
            obtain ⟨I1, I2, I3⟩ := IN0 δ1 inp h68 (by rw [hinp]) (fun w => by rw [hinp])
            obtain ⟨La, Lb⟩ := L68 δ1 h68
            obtain ⟨Gle, Gun, Glow, Gstart, Gtrace, Gstrict⟩ := gv_basic M _ _ _ _ P hG
            simp only [M2VPI.SplitWalk.walkCost, M2VPI.SplitWalk.walkGain] at Gtrace
            have inN : inp none = δ1 := by rw [hinp]
            have hval := P.valid
            rw [Gstart] at hval
            have hgpos := gain_pos M P.edges
            have inU : inp (some (order k)) = δ1 := by
              rw [hinp]
              show Function.update y (order k) (δ1 : EReal) (order k) = δ1
              exact Function.update_self _ _ _
            -- the trace walk ends at none whenever it is nonempty
            have fin_none : P.edges ≠ [] → P.finish = none := by
              intro hne
              by_contra hfin
              have hlt := Gstrict hne
              have hgw := split_walk_good M _ _ _ I2 _ _ _ hval hfin
              rw [← Gtrace] at hgw
              exact absurd (lt_of_lt_of_le hlt hgw) (lt_irrefl _)
            have notfail : ¬ M.Line12Fails order k L P := by
              rintro (hv | ⟨hne, hge⟩)
              · exact gv_conv M _ _ _ _ P hG (Yl ystar (order k))
                  (fun e _ => hYl_arc ystar hystar (order k) e) (I1 ystar hystar) I2 hS hSpos I3 hv
              · have hlt := Gstrict hne
                have hfin := fin_none hne
                rw [hfin, inN] at Gtrace
                rw [Gtrace, inU] at hlt
                have hlt' : M2VPI.Walk.cost M P.edges + M2VPI.Walk.gain M P.edges * δ1 < δ1 := by
                  have : ((M2VPI.Walk.cost M P.edges + M2VPI.Walk.gain M P.edges * δ1 : ℝ) : EReal) < (δ1 : EReal) := by
                    rw [EReal.coe_add, EReal.coe_mul]; exact hlt
                  exact EReal.coe_lt_coe_iff.1 this
                have hw := split_walk_Y M _ _ (Yl ystar (order k)) (fun e _ => hYl_arc ystar hystar (order k) e) _ _ _ hval
                rw [hfin, Yl_none _ (order k)] at hw; try rw [Yl_some _ (order k)] at hw
                have := La ystar hystar
                simp only [M2VPI.SplitWalk.walkGain] at hge
                nlinarith [mul_nonneg (sub_nonneg.2 hge) (sub_nonneg.2 this)]
            refine ⟨fun _ z hz => ?_, notfail⟩
            refine ⟨fun z hz => Glow (Yl z (order k)) (fun e _ => hYl_arc z hz (order k) e) (I1 z hz), ?_, ?_, ?_, ?_, ?_, ?_⟩
            · show L none = (δ1 : EReal)
              rw [Gun none noarc_none, hinp]
            · exact fun hv => notfail (Or.inl hv)
            · show L (some (order k)) = ((z - δ1 + δ1 : ℝ) : EReal)
              rw [hz]; congr 1; ring
            · intro v hv
              refine (Gle (some v)).trans ?_
              rw [hinp]
              show Function.update y (order k) (δ1 : EReal) v ≤ y v
              rw [Function.update_of_ne hv]
            · intro i hi
              show L (some (order i)) = ⊤
              rw [Gun _ (noarc_some _ (PE_tail_ne k i hi)), hinp]
              show Function.update y (order k) (δ1 : EReal) (order i) = ⊤
              have hik : order i ≠ order k := by
                intro h; have := hbij.1 h; subst this; omega
              rw [Function.update_of_ne hik]; exact P3 i (by omega)
            · intro hneg z' hz'
              show z' (order k) ≤ δ1 - (z - δ1) / (P.walkGain - 1)
              have hne : P.edges ≠ [] := by
                intro he
                have : P.finish = some (order k) := by
                  have := hval; rw [he] at this; exact this.symm
                rw [this, inU, he] at Gtrace
                rw [hz] at Gtrace
                simp [M2VPI.Walk.cost, M2VPI.Walk.gain, M2VPI.SplitWalk.walkCost, M2VPI.SplitWalk.walkGain] at Gtrace
                simp only at hneg
                rw [Gtrace] at hneg; linarith
              have hfin := fin_none hne
              have hγ : P.walkGain < 1 := by
                by_contra hc; exact notfail (Or.inr ⟨hne, not_lt.1 hc⟩)
              rw [hfin, inN] at Gtrace
              rw [hz] at Gtrace
              have hzz' : z = M2VPI.Walk.cost M P.edges + M2VPI.Walk.gain M P.edges * δ1 := by
                have : ((z : ℝ) : EReal) = ((M2VPI.Walk.cost M P.edges + M2VPI.Walk.gain M P.edges * δ1 : ℝ) : EReal) := by
                  rw [Gtrace, EReal.coe_add, EReal.coe_mul]
                exact EReal.coe_eq_coe_iff.1 this
              have hw := split_walk_Y M _ _ (Yl z' (order k)) (fun e _ => hYl_arc z' hz' (order k) e) _ _ _ hval
              rw [hfin, Yl_none _ (order k)] at hw; try rw [Yl_some _ (order k)] at hw
              rw [hzz']
              exact arith1 _ _ _ _ hγ hw
          have START : ∀ s0, M.Line14Start order k y s0 → SI s0 := by
            rintro s0 ⟨δ1, L, P, hL11, hnf, z, hz, rfl⟩
            exact (LINE11 δ1 L P hL11).1 hnf z hz
          have STEP : ∀ s s', SI s → M.InnerStep (M.PhaseEdges order (k.val+1)) (order k) s s' → SI s' := by
            intro s s' hs hst
            obtain ⟨hval, fd, gd, Ld, hOd, hnd, aℓ, Lℓ, hOℓ, hcase⟩ := hst
            rcases hcase with ⟨fℓ, gℓ, rfl, hf, hg, rfl⟩ | ⟨_, rfl⟩
            · have hq := (ORC s hs _ _ _ hOℓ).2.1 fℓ gℓ rfl hf hg
              exact (ORC s hs _ _ _ hOℓ).2.2 fℓ gℓ rfl hq (fun _ => hg)
            · have hq := hs.2.2.2.2.2.2 hval
              exact (ORC s hs _ _ _ hOd).2.2 fd gd rfl hq
                (fun hf => by by_contra hg; exact hnd ⟨hf, not_lt.1 hg⟩)
          have NOROOT : ∀ s, SI s → M.InnerNoRoot (M.PhaseEdges order (k.val+1)) (order k) s → False := by
            intro s hs ⟨hval, ad, Ld, hO, hcase⟩
            have hq := hs.2.2.2.2.2.2 hval
            obtain ⟨f, g', hans, hnot⟩ := (ORC s hs _ _ _ hO).1 hq
            rcases hcase with rfl | ⟨fd, gd, rfl, hf, hg⟩
            · simp at hans
            · simp only [Option.some.injEq, Prod.mk.injEq] at hans
              obtain ⟨rfl, rfl⟩ := hans
              exact hnot ⟨hf, hg⟩
          have FIN : ∀ s, SI s → 0 ≤ s.val → PI (k.val+1) (fun v => s.labels (some v)) := by
            intro s hs hv0
            obtain ⟨S1, S2, S3, S4, S5a, S5b, S6⟩ := hs
            refine ⟨fun z hz v => S1 z hz (some v), ?_, S5b, h, hpos, ?_⟩
            · intro e he
              have := not_lt.1 (fun hlt => S3 ⟨e, he, hlt⟩)
              rw [sT] at this
              show s.labels (some (M.tail e)) ≤ _
              by_cases hh : M.head e = order k
              · rw [sHeq _ _ hh, S2] at this
                refine this.trans ?_
                show _ ≤ (M.cost e : EReal) + (M.gain e : EReal) * s.labels (some (M.head e))
                rw [hh, S4]
                exact ereal_affine_mono _ _ (M.gain_pos e) _ _ (EReal.coe_le_coe_iff.2 (by linarith))
              · rw [sHne _ _ hh] at this; exact this
            · intro e he htop
              have ht : M.tail e ≠ order k := by
                intro ht; simp only at htop; rw [ht, S4] at htop; exact EReal.coe_ne_top _ htop
              have hy : y (M.tail e) = ⊤ := top_le_iff.1 (htop ▸ S5a _ ht)
              exact P4 e (PE_succ k e he ht) hy
          have INNER : ∀ s0, SI s0 → ∀ out, M.InnerOutcome (M.PhaseEdges order (k.val+1)) (order k) s0 out →
              ∃ L, out = some L ∧ PI (k.val+1) (fun v => L (some v)) := by
            intro s0 hs0 out ⟨s, N, hs1, ⟨hN, hstep⟩, hout⟩
            have hSI : ∀ i, 1 ≤ i → i ≤ N → SI (s i) := by
              intro i hi
              induction i, hi using Nat.le_induction with
              | base => intro _; rw [hs1]; exact hs0
              | succ i hi ih =>
                intro hiN
                exact STEP (s i) (s (i+1)) (ih (by omega)) (hstep i hi (by omega))
            have hsN := hSI N hN le_rfl
            rcases hout with ⟨hval, rfl⟩ | ⟨hnr, rfl⟩
            · exact ⟨_, rfl, FIN (s N) hsN hval⟩
            · exact (NOROOT (s N) hsN hnr).elim
          constructor
          · intro hps
            rcases hps with ⟨_, hr⟩ | ⟨δ1, L, P, hL11, hfail, _⟩ | ⟨s0, hstart, out, hout, hr⟩
            · simp at hr
            · exact (LINE11 δ1 L P hL11).2 hfail
            · obtain ⟨L, rfl, _⟩ := INNER s0 (START s0 hstart) out hout
              rcases hr with ⟨h1, _⟩ | ⟨L', _, h2⟩
              · simp at h1
              · simp at h2
          · intro y' hps
            rcases hps with ⟨h68, hr⟩ | ⟨δ1, L, P, hL11, hfail, hr⟩ | ⟨s0, hstart, out, hout, hr⟩
            · simp only [M2VPI.Line6to8] at h68
              rcases h68 with ⟨_, C, _, _, _, hbad⟩ | ⟨hnot, hy6⟩
              · exact absurd hbad.symm (EReal.coe_ne_top _)
              have hnoabs : ¬ M.HasAbsorbingCycleAt (M.PhaseEdges order (k.val+1)) (order k) :=
                fun habs => hnot ⟨hy6.symm, habs⟩
              have hheads : ∀ e, M.tail e = order k → y (M.head e) = ⊤ := by
                intro e he
                have h1 := (sInf_eq_top.1 hy6.symm) _ ⟨e, he, rfl⟩
                exact (ereal_affine_top _ _ (M.gain_pos e) _).1 h1
              simp only [Option.some.injEq] at hr
              subst hr
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro z hz v
                by_cases hv : v = order k
                · subst hv; rw [Function.update_self]; exact le_top
                · rw [Function.update_of_ne hv]; exact P1 z hz v
              · intro e he
                by_cases ht : M.tail e = order k
                · rw [ht, Function.update_self]
                  have : Function.update y (order k) ⊤ (M.head e) = ⊤ := by
                    by_cases hh : M.head e = order k
                    · rw [hh, Function.update_self]
                    · rw [Function.update_of_ne hh]; exact hheads e ht
                  rw [this, (ereal_affine_top _ _ (M.gain_pos e) _).2 rfl]
                · rw [Function.update_of_ne ht]
                  refine (P2 e (PE_succ k e he ht)).trans ?_
                  apply ereal_affine_mono _ _ (M.gain_pos e)
                  by_cases hh : M.head e = order k
                  · rw [hh, Function.update_self]; exact le_top
                  · rw [Function.update_of_ne hh]
              · intro i hi
                have hik : order i ≠ order k := by
                  intro h; have := hbij.1 h; subst this; omega
                rw [Function.update_of_ne hik]; exact P3 i (by omega)
              · obtain ⟨h', hpos', hpot'⟩ := pot_extend M
                  (fun e => M.PhaseEdges order k.val e ∧ y (M.tail e) = ⊤) (order k) h hpos
                  (fun e he => PE_lt k e he.1) (fun e he => P4 e he.1 he.2)
                  (by
                    intro C hC hCe habs
                    apply hnoabs
                    refine ⟨C, hC, ?_, habs⟩
                    intro e he
                    rcases hCe e he with h1 | h1
                    · exact PE_mono _ e h1.1
                    · exact PE_self k e h1)
                refine ⟨h', hpos', fun e he htop => hpot' e ?_⟩
                by_cases ht : M.tail e = order k
                · exact Or.inr ht
                · rw [Function.update_of_ne ht] at htop
                  exact Or.inl ⟨PE_succ k e he ht, htop⟩
            · simp at hr
            · obtain ⟨L, rfl, hPI'⟩ := INNER s0 (START s0 hstart) out hout
              rcases hr with ⟨h1, _⟩ | ⟨L', h1, h2⟩
              · simp at h1
              · simp only [Option.some.injEq] at h1 h2
                subst h1; subst h2; exact hPI'
        have PI0 : PI 0 (ys 0) := by
          rw [hys0]
          refine ⟨fun z _ v => le_top, ?_, fun i _ => rfl, fun _ => 1, fun _ => one_pos, ?_⟩
          · rintro e ⟨i, hi, _⟩; omega
          · rintro e ⟨i, hi, _⟩; omega
        have PIind : M.IsFeasible → ∀ K, K ≤ n →
            (∀ j : Fin n, j.val < K → M.PhaseStep order j (ys j.val) (some (ys (j.val + 1)))) →
            ∀ j, j ≤ K → PI j (ys j) := by
          intro hf K hK hsteps j hj
          induction j with
          | zero => exact PI0
          | succ j ih =>
            exact (phase hf ⟨j, by omega⟩ (ys j) (ih (by omega))).2 _
              (hsteps ⟨j, by omega⟩ (by simp; omega))
        constructor
        · intro y hres hf
          rcases hrun with ⟨k, _, _, hres'⟩ | ⟨hall, hres'⟩
          · rw [hres'] at hres; cases hres
          · rw [hres'] at hres
            have hy : y = ys n := (M2VPI.Algorithm3Result.labels.inj hres).symm
            subst hy
            obtain ⟨P1, P2, _, h, hpos, P4⟩ := PIind hf n le_rfl (fun j _ => hall j) n le_rfl
            obtain ⟨ystar, hystar⟩ := hf
            exact final_eq M (ys n) ystar hystar P1 (fun e => P2 e (PE_all e)) h hpos
              (fun e => P4 e (PE_all e))
        · intro hres hf
          rcases hrun with ⟨k, hsteps, hnone, _⟩ | ⟨_, hres'⟩
          · have := PIind hf k.val k.2.le (fun j hj => hsteps j (Fin.lt_def.2 hj)) k.val le_rfl
            exact (phase hf k (ys k) this).1 hnone
          · rw [hres'] at hres; cases hres
