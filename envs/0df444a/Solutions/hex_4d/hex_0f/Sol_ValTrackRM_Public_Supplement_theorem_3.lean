-- Prove2me | solution 1 for ValTrackRM.Public.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:52:39.616265+00:00
-- url     : https://prove2.me/submissions/4f123279-f51b-4d4d-8cf0-db9daf29a44b

import Mathlib
import Definitions.hex_41.hex_bd.Def_ValTrackRM_Public_Supplement_Inventory

open ValTrackRM
open ValTrackRM.Public
open ValTrackRM.Public.Supplement
set_option maxHeartbeats 0

theorem solution
    (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (r : ℕ → ℝ)
    (hr0 : r 0 = 0) (hr : ∀ j < m, r j < r (j + 1))
    (sel : (Fin k → Fin (m + 1)) → Fin k) (hsel : isMin sel)
    (W : List (Fin (m + 1)))
    (hpos : 0 < probSold r sel W (sel (levels sel W)))
    (hlt : probSold r sel W (sel (levels sel W)) < 1)
    (a b : Fin (k + 1)) (hab : a.val < b.val)
    (ha : 0 < a1Stock r sel W a.val) (hb : 0 < a1Stock r sel W b.val) :
    soldConditional r sel W b.val < soldConditional r sel W a.val := by
      -- strict monotonicity of r on [0, m]
      have hrmono : ∀ a b : ℕ, a < b → b ≤ m → r a < r b := by
        intro a b hab hbm
        induction b with
        | zero => omega
        | succ b ih =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
          · exact lt_trans (ih h (by omega)) (hr b (by omega))
          · subst h; exact hr a (by omega)
      have hrpos : ∀ j : ℕ, 1 ≤ j → j ≤ m → 0 < r j := by
        intro j hj1 hjm
        have := hrmono 0 j (by omega) hjm
        rwa [hr0] at this
      have hrnonneg : ∀ j : ℕ, j ≤ m → 0 ≤ r j := by
        intro j hjm
        rcases Nat.eq_zero_or_pos j with h | h
        · subst h; rw [hr0]
        · exact le_of_lt (hrpos j h hjm)
      have hqj_nonneg : ∀ j : ℕ, 1 ≤ j → j ≤ m → 0 ≤ qj r j := by
        intro j hj1 hjm
        unfold qj
        have h1 := hrpos j hj1 hjm
        have h2 := hrnonneg (j - 1) (by omega)
        have h3 : r (j - 1) < r j := hrmono (j - 1) j (by omega) hjm
        rw [sub_nonneg, div_le_one h1]; exact le_of_lt h3
      have hqj_mul : ∀ j : ℕ, 1 ≤ j → j ≤ m → qj r j * r j = r j - r (j - 1) := by
        intro j hj1 hjm
        unfold qj
        have h1 := hrpos j hj1 hjm
        field_simp
      have hqTot_pos : ∀ ℓ : ℕ, ℓ < m → 0 < qTot r m ℓ := by
        intro ℓ hℓ
        unfold qTot
        have hmpos : 0 < qj r m := by
          unfold qj
          have h1 := hrpos m hm le_rfl
          have h3 : r (m - 1) < r m := hrmono (m - 1) m (by omega) le_rfl
          rw [sub_pos, div_lt_one h1]; exact h3
        calc (0:ℝ) < qj r m := hmpos
          _ ≤ ∑ p ∈ Finset.Ioc ℓ m, qj r p := by
            apply Finset.single_le_sum (f := fun p => qj r p)
            · intro p hp; simp only [Finset.mem_Ioc] at hp; exact hqj_nonneg p (by omega) hp.2
            · simp only [Finset.mem_Ioc]; omega
      have hsumOffer : ∀ ℓ : ℕ, ℓ < m → ∑ p ∈ Finset.Ioc ℓ m, offerProb r m ℓ p = 1 := by
        intro ℓ hℓ
        unfold offerProb
        rw [← Finset.sum_div]
        exact div_self (ne_of_gt (hqTot_pos ℓ hℓ))
      have hOP : ∀ ℓ p : ℕ, ℓ < m → p ∈ Finset.Ioc ℓ m → 0 ≤ offerProb r m ℓ p := by
        intro ℓ p hℓ hp
        simp only [Finset.mem_Ioc] at hp
        exact div_nonneg (hqj_nonneg p (by omega) hp.2) (hqTot_pos ℓ hℓ).le
      have hstep : ∀ (L : Fin k → Fin (m + 1)) (j : Fin (m + 1)) (μ : (Fin k → Bool) → ℝ)
          (w : Fin k → Bool → ℝ), (∀ i b, 0 ≤ w i b) → (∀ i, w i true + w i false = 1) →
          (∀ s, μ s = ∏ i, w i (s i)) →
          ∃ w' : Fin k → Bool → ℝ, (∀ i b, 0 ≤ w' i b) ∧ (∀ i, w' i true + w' i false = 1) ∧
            ∀ s, lawStep r sel L j μ s = ∏ i, w' i (s i) := by
        intro L j μ w hw0 hw1 hμ
        obtain ⟨i0, hi0⟩ : ∃ i0, i0 = sel L := ⟨_, rfl⟩
        simp only [lawStep]
        rw [← hi0]
        generalize hℓ : ((L i0 : Fin (m + 1)) : ℕ) = ℓ
        clear hℓ hi0
        set β : ℝ := ∑ p ∈ Finset.Ioc ℓ m, offerProb r m ℓ p * (if r p ≤ r j then 1 else 0) with hβdef
        have hβ0 : 0 ≤ β := by
          apply Finset.sum_nonneg; intro p hp
          have hℓm : ℓ < m := by simp only [Finset.mem_Ioc] at hp; omega
          exact mul_nonneg (hOP ℓ p hℓm hp) (by split_ifs <;> norm_num)
        have hβ1 : β ≤ 1 := by
          by_cases hℓm : ℓ < m
          · rw [← hsumOffer ℓ hℓm]
            apply Finset.sum_le_sum; intro p hp
            have := hOP ℓ p hℓm hp
            split_ifs <;> nlinarith
          · have : Finset.Ioc ℓ m = ∅ := by ext p; simp only [Finset.mem_Ioc]; simp; omega
            rw [hβdef, this]; simp
        let t : Fin k → Bool → Bool → ℝ := fun i b b' =>
          if i = i0 ∧ ℓ < m ∧ b = false then (if b' = true then β else 1 - β)
          else (if b = b' then 1 else 0)
        have ht0 : ∀ i b b', 0 ≤ t i b b' := by
          intro i b b'; simp only [t]; split_ifs <;> linarith
        have ht1 : ∀ i b, t i b true + t i b false = 1 := by
          intro i b; simp only [t]; cases b <;> split_ifs <;> simp_all
        have hsplit : ℓ < m → ∀ X Y : ℝ, ∑ p ∈ Finset.Ioc ℓ m, offerProb r m ℓ p *
            (if r p ≤ r j then X else Y) = β * X + (1 - β) * Y := by
          intro hℓm X Y
          have h1 : ∀ p ∈ Finset.Ioc ℓ m, offerProb r m ℓ p * (if r p ≤ r j then X else Y) =
              offerProb r m ℓ p * (if r p ≤ r j then 1 else 0) * X +
              (offerProb r m ℓ p - offerProb r m ℓ p * (if r p ≤ r j then 1 else 0)) * Y := by
            intro p _; split_ifs <;> ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            Finset.sum_sub_distrib, hsumOffer ℓ hℓm]
        have hT : ∀ s s' : Fin k → Bool,
            (if s i0 = false ∧ ℓ < m then
              ∑ p ∈ Finset.Ioc ℓ m, offerProb r m ℓ p *
                (if r p ≤ r j then (if s' = Function.update s i0 true then (1:ℝ) else 0)
                 else (if s' = s then 1 else 0))
            else (if s' = s then 1 else 0)) = ∏ i, t i (s i) (s' i) := by
          intro s s'
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
          have hE : ∏ i ∈ Finset.univ.erase i0, t i (s i) (s' i) =
              ∏ i ∈ Finset.univ.erase i0, (if s i = s' i then (1:ℝ) else 0) := by
            apply Finset.prod_congr rfl; intro i hi
            have : i ≠ i0 := Finset.ne_of_mem_erase hi
            simp only [t, this, false_and, if_false]
          rw [hE]
          by_cases hag : ∀ i, i ≠ i0 → s i = s' i
          · have hE1 : ∏ i ∈ Finset.univ.erase i0, (if s i = s' i then (1:ℝ) else 0) = 1 := by
              apply Finset.prod_eq_one; intro i hi
              rw [if_pos (hag i (Finset.ne_of_mem_erase hi))]
            rw [hE1, mul_one]
            have hs1 : s' = s ↔ s i0 = s' i0 := by
              constructor
              · intro h; rw [h]
              · intro h; funext i; by_cases hi : i = i0
                · subst hi; exact h.symm
                · exact (hag i hi).symm
            have hs2 : s' = Function.update s i0 true ↔ s' i0 = true := by
              constructor
              · intro h; rw [h]; simp
              · intro h; funext i; by_cases hi : i = i0
                · subst hi; simp [h]
                · rw [Function.update_of_ne hi]; exact (hag i hi).symm
            simp only [hs1, hs2]
            by_cases hℓm : ℓ < m
            · rw [hsplit hℓm]
              cases h1 : s i0 <;> cases h2 : s' i0 <;> simp [t, hℓm]
            · cases h1 : s i0 <;> cases h2 : s' i0 <;> simp [t, hℓm]
          · push_neg at hag
            obtain ⟨i, hi, hne⟩ := hag
            have hE0 : ∏ i ∈ Finset.univ.erase i0, (if s i = s' i then (1:ℝ) else 0) = 0 := by
              apply Finset.prod_eq_zero (i := i) (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)
              rw [if_neg hne]
            rw [hE0, mul_zero]
            have hs1 : s' ≠ s := by intro h; rw [h] at hne; exact hne rfl
            have hs2 : s' ≠ Function.update s i0 true := by
              intro h; rw [h, Function.update_of_ne hi] at hne; exact hne rfl
            simp [hs1, hs2]
        refine ⟨fun i b' => ∑ b, w i b * t i b b', ?_, ?_, ?_⟩
        · intro i b'; exact Finset.sum_nonneg (fun b _ => mul_nonneg (hw0 i b) (ht0 i b b'))
        · intro i
          rw [← Finset.sum_add_distrib]
          simp only [← mul_add, ht1, mul_one]
          rw [Fintype.sum_bool]; exact hw1 i
        · intro s'
          have h1 : ∀ s, μ s * (if s i0 = false ∧ ℓ < m then
              ∑ p ∈ Finset.Ioc ℓ m, offerProb r m ℓ p *
                (if r p ≤ r j then (if s' = Function.update s i0 true then (1:ℝ) else 0)
                 else (if s' = s then 1 else 0))
            else (if s' = s then 1 else 0)) = ∏ i, (w i (s i) * t i (s i) (s' i)) := by
            intro s; rw [hT, hμ, Finset.prod_mul_distrib]
          rw [Finset.sum_congr rfl (fun s _ => h1 s)]
          exact (Fintype.prod_sum (fun i b => w i b * t i b (s' i))).symm
      have hprod : ∀ R : List (Fin (m + 1)), ∃ w : Fin k → Bool → ℝ, (∀ i b, 0 ≤ w i b) ∧
          (∀ i, w i true + w i false = 1) ∧ ∀ s, soldLawRev r sel R s = ∏ i, w i (s i) := by
        intro R
        induction R with
        | nil =>
          refine ⟨fun _ b => if b then 0 else 1, ?_, ?_, ?_⟩
          · intro i b; dsimp only; split_ifs <;> norm_num
          · intro i; simp
          · intro s
            simp only [soldLawRev]
            by_cases hs : s = fun _ => false
            · subst hs; simp
            · rw [if_neg hs]
              obtain ⟨i, hi⟩ : ∃ i, s i = true := by
                by_contra h; push_neg at h; apply hs; funext i; simpa using h i
              symm; apply Finset.prod_eq_zero (Finset.mem_univ i); simp [hi]
        | cons j R ih =>
          obtain ⟨w, hw0, hw1, hwe⟩ := ih
          exact hstep _ j _ w hw0 hw1 hwe
      have hD : ∀ (n : ℕ) (w : Fin (n + 1) → Bool → ℝ) (p : Fin (n + 1)) (g : Bool → ℕ → ℝ),
          ∑ s : Fin (n + 1) → Bool, (∏ i, w i (s i)) * g (s p) (inventory s) =
          ∑ b : Bool, w p b * ∑ t : Fin n → Bool, (∏ j, w (p.succAbove j) (t j)) *
            g b (inventory t + if b = false then 1 else 0) := by
        intro n w p g
        have hinv : ∀ (b : Bool) (t : Fin n → Bool),
            inventory (Fin.insertNth (α := fun _ => Bool) p b t) =
              inventory t + if b = false then 1 else 0 := by
          intro b t
          simp only [inventory, Finset.card_filter]
          rw [Fin.sum_univ_succAbove _ p]
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          ring
        rw [← (Fin.insertNthEquiv (fun _ => Bool) p).sum_comp, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
        rw [show (Fin.insertNthEquiv (fun _ => Bool) p) (b, t) = Fin.insertNth (α := fun _ => Bool) p b t from rfl, hinv]
        rw [Fin.prod_univ_succAbove _ p]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        ring
      have hAlg : ∀ (Q Q2 : ℤ → ℝ) (u v : ℝ), 0 ≤ u → 0 ≤ v → (∀ x, 0 ≤ Q x) →
          (∀ x y, x ≤ y → Q (x - 1) * Q (y + 1) ≤ Q x * Q y) →
          (∀ x y, x ≤ y → 0 < Q x * Q y → Q (x - 1) * Q (y + 1) < Q x * Q y) →
          (∀ x, Q2 x = v * Q x + u * Q (x - 1)) →
          (∀ x, 0 ≤ Q2 x) ∧ (∀ x y, x ≤ y → Q2 (x - 1) * Q2 (y + 1) ≤ Q2 x * Q2 y) ∧
          (∀ x y, x ≤ y → 0 < Q2 x * Q2 y → Q2 (x - 1) * Q2 (y + 1) < Q2 x * Q2 y) := by
        intro Q Q2 u v hu hv h0 h1 h2 hQ2
        have hexp : ∀ x y, Q2 x * Q2 y - Q2 (x - 1) * Q2 (y + 1) =
            v * v * (Q x * Q y - Q (x - 1) * Q (y + 1)) +
            u * v * (Q x * Q (y - 1) - Q (x - 1 - 1) * Q (y + 1)) +
            u * u * (Q (x - 1) * Q (y - 1) - Q (x - 1 - 1) * Q y) := by
          intro x y
          rw [hQ2, hQ2, hQ2, hQ2, show y + 1 - 1 = y by ring]
          ring
        have hA : ∀ x y, x ≤ y → Q (x - 1 - 1) * Q y ≤ Q (x - 1) * Q (y - 1) := by
          intro x y hxy
          have := h1 (x - 1) (y - 1) (by linarith)
          rwa [sub_add_cancel] at this
        have hAs : ∀ x y, x ≤ y → 0 < Q (x - 1) * Q (y - 1) →
            Q (x - 1 - 1) * Q y < Q (x - 1) * Q (y - 1) := by
          intro x y hxy hp
          have := h2 (x - 1) (y - 1) (by linarith) hp
          rwa [sub_add_cancel] at this
        have hC : ∀ x y, x ≤ y → Q (x - 1 - 1) * Q (y + 1) ≤ Q x * Q (y - 1) := by
          intro x y hxy
          rcases lt_or_eq_of_le hxy with hlt | heq
          · have e1 := h1 (x - 1) y (by linarith)
            have e2 := h1 x (y - 1) (by linarith)
            rw [sub_add_cancel] at e2
            linarith
          · subst heq
            have e1 := h1 (x - 1) x (by linarith)
            linarith [mul_comm (Q x) (Q (x - 1))]
        have hCs : ∀ x y, x ≤ y → (0 < Q x * Q (y - 1) ∨ 0 < Q (x - 1) * Q y) →
            Q (x - 1 - 1) * Q (y + 1) < Q x * Q (y - 1) := by
          intro x y hxy hp
          rcases lt_or_eq_of_le hxy with hlt | heq
          · rcases hp with hp | hp
            · have e1 := h1 (x - 1) y (by linarith)
              have e2 := h2 x (y - 1) (by linarith) hp
              rw [sub_add_cancel] at e2
              linarith
            · have e1 := h2 (x - 1) y (by linarith) hp
              have e2 := h1 x (y - 1) (by linarith)
              rw [sub_add_cancel] at e2
              linarith
          · subst heq
            have hp' : 0 < Q (x - 1) * Q x := by
              rcases hp with hp | hp <;> linarith [mul_comm (Q x) (Q (x - 1))]
            have e1 := h2 (x - 1) x (by linarith) hp'
            linarith [mul_comm (Q x) (Q (x - 1))]
        refine ⟨?_, ?_, ?_⟩
        · intro x; rw [hQ2]; have := h0 x; have := h0 (x - 1); positivity
        · intro x y hxy
          have e := hexp x y
          have eA := hA x y hxy
          have eB := h1 x y hxy
          have eC := hC x y hxy
          have p1 : 0 ≤ v * v * (Q x * Q y - Q (x - 1) * Q (y + 1)) :=
            mul_nonneg (mul_nonneg hv hv) (by linarith)
          have p2 : 0 ≤ u * v * (Q x * Q (y - 1) - Q (x - 1 - 1) * Q (y + 1)) :=
            mul_nonneg (mul_nonneg hu hv) (by linarith)
          have p3 : 0 ≤ u * u * (Q (x - 1) * Q (y - 1) - Q (x - 1 - 1) * Q y) :=
            mul_nonneg (mul_nonneg hu hu) (by linarith)
          linarith
        · intro x y hxy hpos
          have e := hexp x y
          have eA := hA x y hxy
          have eB := h1 x y hxy
          have eC := hC x y hxy
          have p1 : 0 ≤ v * v * (Q x * Q y - Q (x - 1) * Q (y + 1)) :=
            mul_nonneg (mul_nonneg hv hv) (by linarith)
          have p2 : 0 ≤ u * v * (Q x * Q (y - 1) - Q (x - 1 - 1) * Q (y + 1)) :=
            mul_nonneg (mul_nonneg hu hv) (by linarith)
          have p3 : 0 ≤ u * u * (Q (x - 1) * Q (y - 1) - Q (x - 1 - 1) * Q y) :=
            mul_nonneg (mul_nonneg hu hu) (by linarith)
          have hprodE : Q2 x * Q2 y = v * v * (Q x * Q y) + u * v * (Q x * Q (y - 1)) +
              u * v * (Q (x - 1) * Q y) + u * u * (Q (x - 1) * Q (y - 1)) := by
            rw [hQ2, hQ2]; ring
          have q1 : 0 ≤ Q x * Q y := mul_nonneg (h0 _) (h0 _)
          have q2 : 0 ≤ Q x * Q (y - 1) := mul_nonneg (h0 _) (h0 _)
          have q3 : 0 ≤ Q (x - 1) * Q y := mul_nonneg (h0 _) (h0 _)
          have q4 : 0 ≤ Q (x - 1) * Q (y - 1) := mul_nonneg (h0 _) (h0 _)
          have huv : 0 ≤ u * v := mul_nonneg hu hv
          have hvv : 0 ≤ v * v := mul_nonneg hv hv
          have huu : 0 ≤ u * u := mul_nonneg hu hu
          have key : 0 < v * v * (Q x * Q y - Q (x - 1) * Q (y + 1)) +
              u * v * (Q x * Q (y - 1) - Q (x - 1 - 1) * Q (y + 1)) +
              u * u * (Q (x - 1) * Q (y - 1) - Q (x - 1 - 1) * Q y) := by
            by_cases c1 : 0 < v * v * (Q x * Q y)
            · have hq : 0 < Q x * Q y := by
                by_contra hh; push_neg at hh; nlinarith
              have hvv' : 0 < v * v := by
                by_contra hh; push_neg at hh; nlinarith
              have := h2 x y hxy hq
              have : 0 < v * v * (Q x * Q y - Q (x - 1) * Q (y + 1)) := mul_pos hvv' (by linarith)
              linarith
            by_cases c4 : 0 < u * u * (Q (x - 1) * Q (y - 1))
            · have hq : 0 < Q (x - 1) * Q (y - 1) := by
                by_contra hh; push_neg at hh; nlinarith
              have huu' : 0 < u * u := by
                by_contra hh; push_neg at hh; nlinarith
              have := hAs x y hxy hq
              have : 0 < u * u * (Q (x - 1) * Q (y - 1) - Q (x - 1 - 1) * Q y) :=
                mul_pos huu' (by linarith)
              linarith
            have c23 : 0 < u * v * (Q x * Q (y - 1)) ∨ 0 < u * v * (Q (x - 1) * Q y) := by
              by_contra hh; push_neg at hh; push_neg at c1 c4; linarith
            have huv' : 0 < u * v := by
              rcases c23 with c | c <;> (by_contra hh; push_neg at hh; nlinarith)
            have hq : 0 < Q x * Q (y - 1) ∨ 0 < Q (x - 1) * Q y := by
              rcases c23 with c | c
              · left; by_contra hh; push_neg at hh; nlinarith
              · right; by_contra hh; push_neg at hh; nlinarith
            have := hCs x y hxy hq
            have : 0 < u * v * (Q x * Q (y - 1) - Q (x - 1 - 1) * Q (y + 1)) :=
              mul_pos huv' (by linarith)
            linarith
          linarith
      have hLC : ∀ (n : ℕ) (w : Fin n → Bool → ℝ), (∀ i b, 0 ≤ w i b) → ∀ Q : ℤ → ℝ,
          (∀ x, Q x = ∑ s : Fin n → Bool, (∏ i, w i (s i)) *
            if ((inventory s : ℕ) : ℤ) = x then 1 else 0) →
          (∀ x, 0 ≤ Q x) ∧ (∀ x y, x ≤ y → Q (x - 1) * Q (y + 1) ≤ Q x * Q y) ∧
          (∀ x y, x ≤ y → 0 < Q x * Q y → Q (x - 1) * Q (y + 1) < Q x * Q y) := by
        intro n
        induction n with
        | zero =>
          intro w hw Q hQ
          have hQ0 : ∀ x, Q x = if (0:ℤ) = x then 1 else 0 := by
            intro x; rw [hQ]; simp [inventory]
          have hz : ∀ x y : ℤ, x ≤ y → Q (x - 1) * Q (y + 1) = 0 := by
            intro x y hxy; rw [hQ0, hQ0]; split_ifs <;> first | omega | norm_num
          have hnn : ∀ x, 0 ≤ Q x := by intro x; rw [hQ0]; split_ifs <;> norm_num
          refine ⟨hnn, ?_, ?_⟩
          · intro x y hxy; rw [hz x y hxy]; exact mul_nonneg (hnn x) (hnn y)
          · intro x y hxy hp; rw [hz x y hxy]; exact hp
        | succ n ih =>
          intro w hw Q hQ
          obtain ⟨h0, h1, h2⟩ := ih (fun j => w ((0 : Fin (n + 1)).succAbove j)) (fun i b => hw _ b)
            _ (fun x => rfl)
          apply hAlg _ Q (w 0 false) (w 0 true) (hw 0 false) (hw 0 true) h0 h1 h2
          intro x
          rw [hQ x, hD n w 0 (fun _ c => if ((c : ℕ) : ℤ) = x then 1 else 0), Fintype.sum_bool]
          simp only [Finset.mul_sum]
          congr 1 <;> apply Finset.sum_congr rfl <;> intro t _ <;> simp <;>
            (try split_ifs) <;> first | rfl | (exfalso; omega)
      clear hAlg hstep
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨w, hw0, hw1, hwe⟩ := hprod W.reverse
      have hsl : ∀ s, soldLaw r sel W s = ∏ i, w i (s i) := fun s => hwe s
      set i0 := sel (levels sel W) with hi0
      obtain ⟨Q, hQ⟩ : ∃ Q : ℤ → ℝ, ∀ x, Q x = ∑ t : Fin k' → Bool,
          (∏ j, w (i0.succAbove j) (t j)) * if ((inventory t : ℕ) : ℤ) = x then 1 else 0 :=
        ⟨_, fun x => rfl⟩
      obtain ⟨h0, h1, h2⟩ := hLC k' (fun j => w (i0.succAbove j)) (fun i b => hw0 _ b) Q hQ
      have hF : ∀ c : ℕ, a1Stock r sel W c = w i0 true * Q c + w i0 false * Q ((c : ℤ) - 1) := by
        intro c
        have hd := hD k' w i0 (fun _ n => if n = c then 1 else 0)
        try simp only at hd
        unfold a1Stock
        simp only [hsl]
        rw [hd, Fintype.sum_bool, hQ, hQ]
        simp only [Finset.mul_sum]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro t _ <;> simp <;>
          (try split_ifs) <;> first | rfl | (exfalso; omega)
      have hN : ∀ c : ℕ, (∑ s, soldLaw r sel W s *
          if inventory s = c ∧ s i0 = true then 1 else 0) = w i0 true * Q c := by
        intro c
        have hd := hD k' w i0 (fun b n => if n = c ∧ b = true then 1 else 0)
        try simp only at hd
        simp only [hsl]
        rw [hd, Fintype.sum_bool, hQ]
        simp only [Finset.mul_sum]
        simp
      have hPS : probSold r sel W i0 = w i0 true := by
        have hd := hD k' w i0 (fun b _ => if b = true then 1 else 0)
        try simp only at hd
        unfold probSold
        simp only [hsl]
        rw [hd, Fintype.sum_bool]
        have h1' : ∑ t : Fin k' → Bool, ∏ j, w (i0.succAbove j) (t j) = 1 := by
          rw [← Fintype.prod_sum (fun j b => w (i0.succAbove j) b)]
          apply Finset.prod_eq_one; intro j _
          rw [Fintype.sum_bool]; exact hw1 _
        simp [h1']
      rw [hPS] at hpos hlt
      have hu : 0 < w i0 false := by linarith [hw1 i0]
      have hv := hpos
      set u := w i0 false
      set v := w i0 true
      set A : ℤ := ((a.val : ℕ) : ℤ) with hA
      set B : ℤ := ((b.val : ℕ) : ℤ) with hB
      have hAB : A < B := by rw [hA, hB]; exact_mod_cast hab
      have hFa := hF a.val
      have hFb := hF b.val
      rw [← hA] at hFa
      rw [← hB] at hFb
      rw [hFa] at ha
      rw [hFb] at hb
      have qa : 0 < Q A := by
        by_contra hqa
        have hqa0 : Q A = 0 := le_antisymm (not_lt.1 hqa) (h0 _)
        have hqa1 : 0 < Q (A - 1) := by
          by_contra hh; have := le_antisymm (not_lt.1 hh) (h0 _); rw [hqa0, this] at ha; linarith
        have e1 := h1 A (B - 1) (by omega)
        rw [sub_add_cancel, hqa0, zero_mul] at e1
        have hqB : Q B = 0 := by
          by_contra hh; have := lt_of_le_of_ne (h0 B) (Ne.symm hh); nlinarith
        have hqB1 : Q (B - 1) = 0 := by
          rcases lt_or_eq_of_le (show A ≤ B - 1 by omega) with hl | he
          · have e2 := h1 A (B - 1 - 1) (by omega)
            rw [sub_add_cancel, hqa0, zero_mul] at e2
            by_contra hh; have := lt_of_le_of_ne (h0 (B - 1)) (Ne.symm hh); nlinarith
          · rw [← he]; exact hqa0
        rw [hqB, hqB1] at hb; linarith
      have qb : 0 < Q (B - 1) := by
        by_contra hqb
        have hqb0 : Q (B - 1) = 0 := le_antisymm (not_lt.1 hqb) (h0 _)
        have hqb1 : 0 < Q B := by
          by_contra hh; have := le_antisymm (not_lt.1 hh) (h0 _); rw [hqb0, this] at hb; linarith
        have e1 := h1 A (B - 1) (by omega)
        rw [sub_add_cancel, hqb0, mul_zero] at e1
        have hqA1 : Q (A - 1) = 0 := by
          by_contra hh; have := lt_of_le_of_ne (h0 (A - 1)) (Ne.symm hh); nlinarith
        have hqA : Q A = 0 := by
          rcases lt_or_eq_of_le (show A ≤ B - 1 by omega) with hl | he
          · have e2 := h1 (A + 1) (B - 1) (by omega)
            rw [add_sub_cancel_right, sub_add_cancel, hqb0, mul_zero] at e2
            by_contra hh; have := lt_of_le_of_ne (h0 A) (Ne.symm hh); nlinarith
          · rw [he]; exact hqb0
        rw [hqA, hqA1] at ha; linarith
      have key := h2 A (B - 1) (by omega) (mul_pos qa qb)
      rw [sub_add_cancel] at key
      unfold soldConditional
      rw [hN, hN, hF, hF, ← hA, ← hB, div_lt_div_iff₀ hb ha]
      nlinarith [mul_pos (mul_pos hu hv) (sub_pos.2 key)]
