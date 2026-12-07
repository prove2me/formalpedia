-- Prove2me | solution 1 for AccelNewtonDinkelbach.Supplement.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:48:54.930711+00:00
-- url     : https://prove2.me/submissions/0fdb284b-ec5c-4c95-814f-e3eec1cba785

import Mathlib
import Definitions.hex_10.hex_99.Def_AccelNewtonDinkelbach_Supplement_M2VPIFractional
import Definitions.hex_10.hex_aa.Def_AccelNewtonDinkelbach_Supplement_SubpathMonotone

open AccelNewtonDinkelbach
open AccelNewtonDinkelbach.Supplement

set_option autoImplicit false

/-- **Lemma 4.10 (subpath monotonicity of optimal paths).**
Dadush, Koh, Natura, Végh, arXiv:2004.08634v4, Lemma 4.10, p.17. -/
theorem solution {n m ℓ : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n)
    (δ : Fin ℓ → ℝ) (P : Fin ℓ → M.SplitWalk A u)
    (hdec : ∀ i j : Fin ℓ, i < j → δ j < δ i)
    (hpath : ∀ i, (P i).start = some u ∧ (P i).finish = none ∧ (P i).IsPath)
    (hopt : ∀ i, M.PrimalOptimal A u (δ i) (M.pathUnitFlow (P i).edges)) :
    M2VPI.SubpathMonotone P := by
      classical
      have hC : ∀ l1 l2 : List (Fin m), M2VPI.Walk.cost M (l1 ++ l2)
          = M2VPI.Walk.cost M l1 + M2VPI.Walk.gain M l1 * M2VPI.Walk.cost M l2 := by
        intro l1 l2
        induction l1 with
        | nil => simp [M2VPI.Walk.cost, M2VPI.Walk.gain]
        | cons a l ih => simp only [List.cons_append, M2VPI.Walk.cost, M2VPI.Walk.gain, ih]; ring
      have hG : ∀ l1 l2 : List (Fin m), M2VPI.Walk.gain M (l1 ++ l2)
          = M2VPI.Walk.gain M l1 * M2VPI.Walk.gain M l2 := by
        intro l1 l2
        induction l1 with
        | nil => simp [M2VPI.Walk.gain]
        | cons a l ih => simp only [List.cons_append, M2VPI.Walk.gain, ih]; ring
      have hGpos : ∀ l : List (Fin m), 0 < M2VPI.Walk.gain M l := by
        intro l
        induction l with
        | nil => simp [M2VPI.Walk.gain]
        | cons a l ih => simp only [M2VPI.Walk.gain]; exact mul_pos (M.gain_pos a) ih
      have hApp : ∀ (l1 l2 : List (Fin m)) (s t : M2VPI.SplitNode n),
          M.IsSplitWalkEdges A u s t (l1 ++ l2) ↔
            ∃ w, M.IsSplitWalkEdges A u s w l1 ∧ M.IsSplitWalkEdges A u w t l2 := by
        intro l1 l2
        induction l1 with
        | nil => intro s t; simp [M2VPI.IsSplitWalkEdges]
        | cons a l ih =>
          intro s t
          simp only [List.cons_append, M2VPI.IsSplitWalkEdges, ih]
          constructor
          · rintro ⟨h1, h2, w, h3, h4⟩; exact ⟨w, ⟨h1, h2, h3⟩, h4⟩
          · rintro ⟨w, ⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, w, h3, h4⟩
      have hUniq : ∀ (l : List (Fin m)) (s t t' : M2VPI.SplitNode n),
          M.IsSplitWalkEdges A u s t l → M.IsSplitWalkEdges A u s t' l → t = t' := by
        intro l
        induction l with
        | nil =>
          intro s t t' h1 h2
          simp only [M2VPI.IsSplitWalkEdges] at h1 h2
          rw [← h1, ← h2]
        | cons a l ih => intro s t t' h1 h2; exact ih _ t t' h1.2.2 h2.2.2
      have hMem : ∀ (l : List (Fin m)) (s t : M2VPI.SplitNode n), M.IsSplitWalkEdges A u s t l →
          ∀ e ∈ l, M.splitTail e ∈ M2VPI.SplitWalk.verticesFrom M u s l := by
        intro l
        induction l with
        | nil => intro s t _ e he; simp at he
        | cons a l ih =>
          intro s t h e he
          simp only [M2VPI.SplitWalk.verticesFrom, List.mem_cons]
          rcases List.mem_cons.mp he with rfl | he'
          · left; exact h.2.1
          · right; exact ih _ t h.2.2 e he'
      have hPathT : ∀ i, ∀ e ∈ (P i).edges.tail, M.tail e ≠ u := by
        intro i e he
        obtain ⟨hs, hf, hp⟩ := hpath i
        have hv := (P i).valid
        unfold M2VPI.SplitWalk.IsPath M2VPI.SplitWalk.vertices at hp
        rw [hs] at hv hp
        rcases hE : (P i).edges with _ | ⟨a, l⟩
        · rw [hE] at he; simp at he
        · rw [hE] at he hv hp
          simp only [List.tail_cons] at he
          simp only [M2VPI.SplitWalk.verticesFrom, List.nodup_cons] at hp
          intro hte
          apply hp.1
          have := hMem l _ _ hv.2.2 e he
          unfold M2VPI.splitTail at this
          rw [hte] at this
          exact this
      have hlin : ∀ (c : Fin m → ℝ) (a : Fin m) (es : List (Fin m)),
          ∑ e, c e * M.pathUnitFlow (a :: es) e = c a + M.gain a * ∑ e, c e * M.pathUnitFlow es e := by
        intro c a es
        simp [M2VPI.pathUnitFlow, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _; ring
      have hnil : ∀ (c : Fin m → ℝ), ∑ e, c e * M.pathUnitFlow [] e = 0 := by
        intro c; simp [M2VPI.pathUnitFlow]
      have hOut : ∀ x v, M.outgoingMass A x v = ∑ e, (if A e ∧ M.tail e = v then (1:ℝ) else 0) * x e := by
        intro x v; unfold M2VPI.outgoingMass
        apply Finset.sum_congr rfl; intro e _; split_ifs <;> simp
      have hIn : ∀ x v, M.incomingGainMass A x v
          = ∑ e, (if A e ∧ M.head e = v then M.gain e else 0) * x e := by
        intro x v; unfold M2VPI.incomingGainMass
        apply Finset.sum_congr rfl; intro e _; split_ifs <;> simp
      have hCo : ∀ x, M.flowCost A x = ∑ e, (if A e then M.cost e else 0) * x e := by
        intro x; unfold M2VPI.flowCost
        apply Finset.sum_congr rfl; intro e _; split_ifs <;> simp
      have hNN : ∀ (l : List (Fin m)) e, 0 ≤ M.pathUnitFlow l e := by
        intro l e
        induction l with
        | nil => simp [M2VPI.pathUnitFlow]
        | cons a l ih =>
          simp only [M2VPI.pathUnitFlow]
          have := M.gain_pos a
          have : (0:ℝ) ≤ if a = e then 1 else 0 := by split_ifs <;> norm_num
          positivity
      have hF : ∀ (l : List (Fin m)) (s t : M2VPI.SplitNode n), M.IsSplitWalkEdges A u s t l →
          M.flowCost A (M.pathUnitFlow l) = M2VPI.Walk.cost M l := by
        intro l
        induction l with
        | nil => intro s t _; rw [hCo, hnil]; simp [M2VPI.Walk.cost]
        | cons a l ih =>
          intro s t h
          have := ih _ t h.2.2
          rw [hCo] at this ⊢
          rw [hlin, this, if_pos h.1]
          simp [M2VPI.Walk.cost]
      have hO : ∀ (l : List (Fin m)), (∀ e ∈ l, M.tail e ≠ u) →
          M.outgoingMass A (M.pathUnitFlow l) u = 0 := by
        intro l
        induction l with
        | nil => intro _; rw [hOut, hnil]
        | cons a l ih =>
          intro h
          have := ih (fun e he => h e (List.mem_cons_of_mem a he))
          rw [hOut] at this ⊢
          rw [hlin, this, if_neg]
          · simp
          · rintro ⟨_, h2⟩; exact h a (List.mem_cons_self) h2
      have hSH : ∀ (a : Fin m) (v : Fin n), v ≠ u → (M.splitHead u a = some v ↔ M.head a = v) := by
        intro a v hv
        unfold M2VPI.splitHead
        split_ifs with hh
        · simp only [false_iff]; intro h; exact hv (h ▸ hh)
        · simp
      have hN : ∀ (l : List (Fin m)) (s t : M2VPI.SplitNode n), M.IsSplitWalkEdges A u s t l →
          ∀ v : Fin n, v ≠ u → M.netFlow A (M.pathUnitFlow l) v
            = (if s = some v then 1 else 0) - M2VPI.Walk.gain M l * (if t = some v then 1 else 0) := by
        intro l
        induction l with
        | nil =>
          intro s t h v hv
          simp only [M2VPI.IsSplitWalkEdges] at h
          subst h
          rw [M2VPI.netFlow, hOut, hIn, hnil, hnil]
          simp [M2VPI.Walk.gain]
        | cons a l ih =>
          intro s t h v hv
          obtain ⟨hA, hs, hl⟩ := h
          have := ih _ t hl v hv
          rw [M2VPI.netFlow, hOut, hIn] at this ⊢
          rw [hlin, hlin]
          have e1 : (if A a ∧ M.tail a = v then (1:ℝ) else 0) = if s = some v then 1 else 0 := by
            rw [← hs]; unfold M2VPI.splitTail
            by_cases h1 : M.tail a = v <;> simp [h1, hA]
          have e2 : (if A a ∧ M.head a = v then M.gain a else 0)
              = M.gain a * if M.splitHead u a = some v then 1 else 0 := by
            simp only [hSH a v hv]
            by_cases h1 : M.head a = v <;> simp [h1, hA]
          rw [e1, e2]
          simp only [M2VPI.Walk.gain]
          linear_combination M.gain a * this
      have hI : ∀ (l : List (Fin m)) (s t : M2VPI.SplitNode n), M.IsSplitWalkEdges A u s t l →
          M.incomingGainMass A (M.pathUnitFlow l) u
            = M2VPI.Walk.gain M l * (if t = none then 1 else 0) - (if s = none then 1 else 0) := by
        intro l
        induction l with
        | nil =>
          intro s t h
          simp only [M2VPI.IsSplitWalkEdges] at h
          subst h
          rw [hIn, hnil]
          simp [M2VPI.Walk.gain]
        | cons a l ih =>
          intro s t h
          obtain ⟨hA, hs, hl⟩ := h
          have := ih _ t hl
          rw [hIn] at this ⊢
          rw [hlin]
          have e2 : (if A a ∧ M.head a = u then M.gain a else 0)
              = M.gain a * if M.splitHead u a = none then 1 else 0 := by
            unfold M2VPI.splitHead
            by_cases h1 : M.head a = u <;> simp [h1, hA]
          have e1 : (if s = none then (1:ℝ) else 0) = 0 := by
            rw [← hs]; simp [M2VPI.splitTail]
          rw [e1, e2]
          simp only [M2VPI.Walk.gain]
          linear_combination M.gain a * this
      have hval : ∀ l : List (Fin m), M.IsSplitWalkEdges A u (some u) none l →
          (∀ e ∈ l.tail, M.tail e ≠ u) →
          M.InD A u (M.pathUnitFlow l) ∧ M.flowCost A (M.pathUnitFlow l) = M2VPI.Walk.cost M l ∧
            M.denominator A u (M.pathUnitFlow l) = 1 - M2VPI.Walk.gain M l := by
        intro l h hT
        refine ⟨⟨hNN l, ?_, ?_⟩, hF l _ _ h, ?_⟩
        · rcases l with _ | ⟨a, r⟩
          · simp [M2VPI.IsSplitWalkEdges] at h
          · have hta : M.tail a = u := Option.some.inj h.2.1
            have h0 := hO r hT
            rw [hOut] at h0 ⊢
            rw [hlin, h0, if_pos ⟨h.1, hta⟩]
            simp
        · intro v hv
          rw [hN l _ _ h v hv]
          simp [Ne.symm hv]
        · unfold M2VPI.denominator
          rw [hI l _ _ h]
          simp
      have hle : ∀ i (l : List (Fin m)), M.IsSplitWalkEdges A u (some u) none l →
          (∀ e ∈ l.tail, M.tail e ≠ u) →
          M2VPI.Walk.cost M (P i).edges - δ i * (1 - M2VPI.Walk.gain M (P i).edges)
            ≤ M2VPI.Walk.cost M l - δ i * (1 - M2VPI.Walk.gain M l) := by
        intro i l hv hT
        obtain ⟨hD, hFl, hDen⟩ := hval l hv hT
        obtain ⟨_, hFi, hDeni⟩ := hval (P i).edges
          (by have := (P i).valid; rwa [(hpath i).1, (hpath i).2.1] at this) (hPathT i)
        have h1 := (hopt i).2
        rw [hFi, hDeni] at h1
        have h2 : M.paramF A u (δ i) ≤ ((M2VPI.Walk.cost M l - δ i * (1 - M2VPI.Walk.gain M l) : ℝ) : EReal) :=
          sInf_le ⟨M.pathUnitFlow l, hD, by rw [hFl, hDen]⟩
        rw [h1] at h2
        exact_mod_cast h2
      intro i j hij v hv Qi Qj hQis hQif hQip hQjs hQjf hQjp
      obtain ⟨b, hb⟩ := hQip
      obtain ⟨d, hd⟩ := hQjp
      have hQiv := Qi.valid
      have hQjv := Qj.valid
      rw [hQis, hQif] at hQiv
      rw [hQjs, hQjf] at hQjv
      have hPiv := (P i).valid
      have hPjv := (P j).valid
      rw [(hpath i).1, (hpath i).2.1, ← hb, hApp] at hPiv
      rw [(hpath j).1, (hpath j).2.1, ← hd, hApp] at hPjv
      obtain ⟨w1, hw1, hbv⟩ := hPiv
      obtain ⟨w2, hw2, hdv⟩ := hPjv
      have := hUniq _ _ _ _ hQiv hw1
      subst this
      have := hUniq _ _ _ _ hQjv hw2
      subst this
      have hTi := hPathT i
      have hTj := hPathT j
      rw [← hb] at hTi
      rw [← hd] at hTj
      rcases hQie : Qi.edges with _ | ⟨a0, ar⟩
      · rw [hQie] at hQiv; exact absurd hQiv.symm hv
      rcases hQje : Qj.edges with _ | ⟨c0, cr⟩
      · rw [hQje] at hQjv; exact absurd hQjv.symm hv
      rw [hQie] at hTi hb hQiv
      rw [hQje] at hTj hd hQjv
      simp only [List.cons_append, List.tail_cons, List.mem_append] at hTi hTj
      have hcb : M.IsSplitWalkEdges A u (some u) none ((c0 :: cr) ++ b) := (hApp _ _ _ _).2 ⟨v, hQjv, hbv⟩
      have had : M.IsSplitWalkEdges A u (some u) none ((a0 :: ar) ++ d) := (hApp _ _ _ _).2 ⟨v, hQiv, hdv⟩
      have hTcb : ∀ e ∈ ((c0 :: cr) ++ b).tail, M.tail e ≠ u := by
        intro e he
        simp only [List.cons_append, List.tail_cons, List.mem_append] at he
        rcases he with he | he
        · exact hTj e (Or.inl he)
        · exact hTi e (Or.inr he)
      have hTad : ∀ e ∈ ((a0 :: ar) ++ d).tail, M.tail e ≠ u := by
        intro e he
        simp only [List.cons_append, List.tail_cons, List.mem_append] at he
        rcases he with he | he
        · exact hTi e (Or.inl he)
        · exact hTj e (Or.inr he)
      have h1 := hle i _ hcb hTcb
      have h3 := hle j _ had hTad
      have h4 := hle j _ hcb hTcb
      rw [← hb] at h1
      rw [← hd] at h3 h4
      rw [hC, hG, hC, hG] at h1
      rw [hC, hG, hC, hG] at h3
      rw [hC, hG, hC, hG] at h4
      show M2VPI.Walk.gain M Qi.edges ≤ M2VPI.Walk.gain M Qj.edges
      rw [hQie, hQje]
      have hδ := hdec i j hij
      have gb := hGpos b
      have gc := hGpos (c0 :: cr)
      have ga := hGpos (a0 :: ar)
      set Ga := M2VPI.Walk.gain M (a0 :: ar)
      set Gc := M2VPI.Walk.gain M (c0 :: cr)
      set Gb := M2VPI.Walk.gain M b
      set Gd := M2VPI.Walk.gain M d
      set Ca := M2VPI.Walk.cost M (a0 :: ar)
      set Cc := M2VPI.Walk.cost M (c0 :: cr)
      set Cb := M2VPI.Walk.cost M b
      set Cd := M2VPI.Walk.cost M d
      have h4' : Cd + δ j * Gd ≤ Cb + δ j * Gb := by
        have : Gc * (Cd + δ j * Gd) ≤ Gc * (Cb + δ j * Gb) := by nlinarith
        exact le_of_mul_le_mul_left this gc
      have hX : 0 < (Cb + δ i * Gb) - (Cd + δ j * Gd) := by nlinarith
      have hsum : (Ga - Gc) * ((Cb + δ i * Gb) - (Cd + δ j * Gd)) ≤ 0 := by nlinarith
      by_contra hcon
      rw [not_le] at hcon
      have := mul_pos (sub_pos.mpr hcon) hX
      linarith
