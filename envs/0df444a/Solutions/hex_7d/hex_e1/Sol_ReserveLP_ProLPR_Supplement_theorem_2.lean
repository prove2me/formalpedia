-- Prove2me | solution 1 for ReserveLP.ProLPR.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:16:32.201633+00:00
-- url     : https://prove2.me/submissions/60a3b344-dd7d-4490-bf70-52ce82b57291

import Mathlib
import Definitions.hex_70.hex_05.Def_ReserveLP_ProLPR_Model

open ReserveLP
open ReserveLP.ProLPR

/-- The complete finite existential claim on p. 8, together with its p. 20 restatement.
The positive LP objective rules out the all-zero instance. -/
theorem solution :
    ∃ (m n : ℕ) (D : DataSet (Fin m) (Fin n))
      (s : Fin m → Profile (Fin n) → ℝ) (q : Fin n → ℝ → ℝ),
      LPOptimal D s q ∧ 0 < LPObj D s ∧
      ∀ r : Fin n → ℝ, (∀ b, 0 ≤ r b) →
        rev D r ≤ (0.828 : ℝ) * LPObj D s ∧
        rev D r ≤ (2 * (Real.sqrt 2 - 1)) * LPObj D s := by
          obtain ⟨D, hb0, hb00, hlow, h60, h61, h70, h71⟩ : ∃ D : DataSet (Fin 8) (Fin 4),
              D.b0 = 2 ∧ D.b00 = 3 ∧ (∀ a, a ≠ 6 → a ≠ 7 → D.bid a 0 = 1 ∧ D.bid a 1 = 1) ∧
              D.bid 6 0 = 4 ∧ D.bid 6 1 = 7 ∧ D.bid 7 0 = 7 ∧ D.bid 7 1 = 4 := by
            refine ⟨⟨fun a b => if b = 0 then (if a = 6 then 4 else if a = 7 then 7 else 1)
              else if b = 1 then (if a = 6 then 7 else if a = 7 then 4 else 1) else 0, ?_, 2, 3, by decide,
              fun _ => rfl, fun _ => rfl⟩, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
            · intro a b; split_ifs <;> norm_num
            · intro a h6 h7; dsimp only; rw [if_pos rfl, if_neg h6, if_neg h7, if_neg (by decide),
                if_pos rfl, if_neg h6, if_neg h7]; exact ⟨rfl, rfl⟩
          have hz : ∀ a, D.bid a 2 = 0 ∧ D.bid a 3 = 0 := fun a =>
            ⟨hb0 ▸ D.bid_b0 a, hb00 ▸ D.bid_b00 a⟩
          have hfin : ∀ w : Fin 4, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by decide
          -- revenue bound
          have key : ∀ {B : Type} [Fintype B] [DecidableEq B] (D : DataSet (Fin 8) B) (a : Fin 8)
              (r : B → ℝ) (M : ℝ), 0 ≤ M →
              (∀ w, r w ≤ D.bid a w → D.bid a w ≤ M ∨
                (r w ≤ M ∧ ∀ b, b ≠ w → r b ≤ D.bid a b → D.bid a b ≤ M)) → revA D a r ≤ M := by
            intro B _ _ D a r M hM H
            unfold revA
            split_ifs with h
            · apply Finset.sup'_le; intro w hw
              have hw' := Finset.mem_filter.1 hw
              have hc : r w ≤ D.bid a w := (Finset.mem_filter.1 hw'.1).2
              rcases H w hc with h1 | ⟨h1, h2⟩
              · apply max_le (hc.trans h1)
                unfold otherMax; apply Finset.max'_le; intro y hy
                rcases Finset.mem_insert.1 hy with rfl | hy
                · exact hM
                · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
                  exact (hw'.2 b (Finset.mem_of_mem_erase hb)).trans h1
              · apply max_le h1
                unfold otherMax; apply Finset.max'_le; intro y hy
                rcases Finset.mem_insert.1 hy with rfl | hy
                · exact hM
                · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
                  have hb' := Finset.mem_erase.1 hb
                  exact h2 b hb'.1 (Finset.mem_filter.1 hb'.2).2
            · exact hM
          have key4 : ∀ (a : Fin 8) (r : Fin 4 → ℝ) (M x y : ℝ), D.bid a 0 = x → D.bid a 1 = y → 0 ≤ M →
              (r 0 ≤ x → x ≤ M ∨ (r 0 ≤ M ∧ (r 1 ≤ y → y ≤ M))) →
              (r 1 ≤ y → y ≤ M ∨ (r 1 ≤ M ∧ (r 0 ≤ x → x ≤ M))) → revA D a r ≤ M := by
            intro a r M x y hx hy hM H0 H1
            apply key D a r M hM
            intro w hw
            obtain ⟨hz2, hz3⟩ := hz a
            rcases hfin w with rfl | rfl | rfl | rfl
            · rw [hx] at hw ⊢
              rcases H0 hw with h | ⟨h1, h2⟩
              · exact Or.inl h
              · refine Or.inr ⟨h1, fun b hb hcb => ?_⟩
                rcases hfin b with rfl | rfl | rfl | rfl
                · exact absurd rfl hb
                · rw [hy] at hcb ⊢; exact h2 hcb
                · rw [hz2]; exact hM
                · rw [hz3]; exact hM
            · rw [hy] at hw ⊢
              rcases H1 hw with h | ⟨h1, h2⟩
              · exact Or.inl h
              · refine Or.inr ⟨h1, fun b hb hcb => ?_⟩
                rcases hfin b with rfl | rfl | rfl | rfl
                · rw [hx] at hcb ⊢; exact h2 hcb
                · exact absurd rfl hb
                · rw [hz2]; exact hM
                · rw [hz3]; exact hM
            · rw [hz2]; exact Or.inl hM
            · rw [hz3]; exact Or.inl hM
          have hrev : ∀ r : Fin 4 → ℝ, rev D r ≤ 14 := by
            intro r
            have L1 : ∀ a, a ≠ 6 → a ≠ 7 → revA D a r ≤ 1 := fun a h6 h7 =>
              key4 a r 1 1 1 (hlow a h6 h7).1 (hlow a h6 h7).2 zero_le_one
                (fun _ => Or.inl le_rfl) (fun _ => Or.inl le_rfl)
            have L0 : 1 < r 0 → 1 < r 1 → ∀ a, a ≠ 6 → a ≠ 7 → revA D a r ≤ 0 := fun h0 h1 a h6 h7 =>
              key4 a r 0 1 1 (hlow a h6 h7).1 (hlow a h6 h7).2 le_rfl
                (fun h => absurd h (not_le.2 h0)) (fun h => absurd h (not_le.2 h1))
            have S6 : revA D 6 r ≤ 7 := key4 6 r 7 4 7 h60 h61 (by norm_num)
              (fun _ => Or.inl (by norm_num)) (fun _ => Or.inl le_rfl)
            have S7 : revA D 7 r ≤ 7 := key4 7 r 7 7 4 h70 h71 (by norm_num)
              (fun _ => Or.inl le_rfl) (fun _ => Or.inl (by norm_num))
            have T6 : r 0 ≤ 4 → r 1 ≤ 4 → revA D 6 r ≤ 4 := fun h0 h1 => key4 6 r 4 4 7 h60 h61 (by norm_num)
              (fun _ => Or.inl le_rfl) (fun _ => Or.inr ⟨h1, fun _ => le_rfl⟩)
            have T7 : r 0 ≤ 4 → r 1 ≤ 4 → revA D 7 r ≤ 4 := fun h0 h1 => key4 7 r 4 7 4 h70 h71 (by norm_num)
              (fun _ => Or.inr ⟨h0, fun _ => le_rfl⟩) (fun _ => Or.inl le_rfl)
            have U7 : r 0 ≤ 1 → 4 < r 1 → revA D 7 r ≤ 1 := fun h0 h1 => key4 7 r 1 7 4 h70 h71 zero_le_one
              (fun _ => Or.inr ⟨h0, fun h => absurd h (not_le.2 h1)⟩) (fun h => absurd h (not_le.2 h1))
            have U6 : r 1 ≤ 1 → 4 < r 0 → revA D 6 r ≤ 1 := fun h1 h0 => key4 6 r 1 4 7 h60 h61 zero_le_one
              (fun h => absurd h (not_le.2 h0)) (fun _ => Or.inr ⟨h1, fun h => absurd h (not_le.2 h0)⟩)
            have e : rev D r = revA D 0 r + revA D 1 r + revA D 2 r + revA D 3 r + revA D 4 r +
                revA D 5 r + revA D 6 r + revA D 7 r := Fin.sum_univ_eight _
            rw [e]
            have l0 := L1 0 (by decide) (by decide)
            have l1 := L1 1 (by decide) (by decide)
            have l2 := L1 2 (by decide) (by decide)
            have l3 := L1 3 (by decide) (by decide)
            have l4 := L1 4 (by decide) (by decide)
            have l5 := L1 5 (by decide) (by decide)
            by_cases c0 : r 0 ≤ 1
            · by_cases c1 : r 1 ≤ 4
              · linarith only [l0, l1, l2, l3, l4, l5, T6 (by linarith only [c0]) c1,
                  T7 (by linarith only [c0]) c1]
              · linarith only [l0, l1, l2, l3, l4, l5, S6, U7 c0 (not_le.1 c1)]
            · by_cases c1 : r 1 ≤ 1
              · by_cases c0' : r 0 ≤ 4
                · linarith only [l0, l1, l2, l3, l4, l5, T6 c0' (by linarith only [c1]),
                    T7 c0' (by linarith only [c1])]
                · linarith only [l0, l1, l2, l3, l4, l5, S7, U6 c1 (not_le.1 c0')]
              · have L := L0 (not_le.1 c0) (not_le.1 c1)
                linarith only [L 0 (by decide) (by decide), L 1 (by decide) (by decide),
                  L 2 (by decide) (by decide), L 3 (by decide) (by decide), L 4 (by decide) (by decide),
                  L 5 (by decide) (by decide), S6, S7]
          -- reserves
          have h0 : (0:ℝ) ∈ reserves D := Finset.mem_insert_self _ _
          have h1 : (1:ℝ) ∈ reserves D := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.2 ⟨((0:Fin 8), (0:Fin 4)), Finset.mem_univ _, (hlow 0 (by decide) (by decide)).1⟩))
          have h7 : (7:ℝ) ∈ reserves D := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.2 ⟨((6:Fin 8), (1:Fin 4)), Finset.mem_univ _, h61⟩))
          -- profiles
          obtain ⟨P1, P2, hP6, hP7, hPl⟩ : ∃ P1 P2 : Fin 8 → Profile (Fin 4),
              (P1 6 = (1, 0, 1, 1) ∧ P2 6 = (1, 2, 7, 0)) ∧ (P1 7 = (0, 1, 1, 1) ∧ P2 7 = (0, 2, 7, 0)) ∧
              ∀ a, a ≠ 6 → a ≠ 7 → P1 a = (0, 2, 1, 0) ∧ P2 a = (1, 3, 1, 0) :=
            ⟨fun a => if a = 6 then (1, 0, 1, 1) else if a = 7 then (0, 1, 1, 1) else (0, 2, 1, 0),
             fun a => if a = 6 then (1, 2, 7, 0) else if a = 7 then (0, 2, 7, 0) else (1, 3, 1, 0),
             ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun a h6 h7 => ⟨by dsimp only; rw [if_neg h6, if_neg h7],
               by dsimp only; rw [if_neg h6, if_neg h7]⟩⟩
          obtain ⟨s0, hs0⟩ : ∃ s0 : Fin 8 → Profile (Fin 4) → ℝ, ∀ a p,
              s0 a p = (if p = P1 a then (1/2:ℝ) else 0) + (if p = P2 a then (1/2:ℝ) else 0) :=
            ⟨_, fun _ _ => rfl⟩
          obtain ⟨q0, hq0⟩ : ∃ q0 : Fin 4 → ℝ → ℝ, ∀ b r, q0 b r = if b = 2 ∨ b = 3 then
              (if r = 0 then 1 else 0) else (if r = 1 then (1/2:ℝ) else 0) + (if r = 7 then (1/2:ℝ) else 0) :=
            ⟨_, fun _ _ => rfl⟩
          have hsum : ∀ a (S : Finset (Profile (Fin 4))), ∑ p ∈ S, s0 a p =
              (if P1 a ∈ S then (1/2:ℝ) else 0) + (if P2 a ∈ S then (1/2:ℝ) else 0) := by
            intro a S; simp only [hs0, Finset.sum_add_distrib, Finset.sum_ite_eq']
          have hqnn : ∀ b r, 0 ≤ q0 b r := by
            intro b r; rw [hq0]; split_ifs <;> norm_num
          have hqA : ∀ b, b = 2 ∨ b = 3 → (1/2:ℝ) ≤ q0 b 0 := by
            intro b hb; rw [hq0, if_pos hb, if_pos rfl]; norm_num
          have hqB : ∀ b r, b = 0 ∨ b = 1 → r = 1 ∨ r = 7 → (1/2:ℝ) ≤ q0 b r := by
            intro b r hb hr
            have hb' : ¬ (b = 2 ∨ b = 3) := by rcases hb with rfl | rfl <;> decide
            rw [hq0, if_neg hb']
            rcases hr with rfl | rfl
            · rw [if_pos rfl]; have := hqnn 0 7; split_ifs <;> norm_num
            · rw [if_pos rfl]; split_ifs <;> norm_num
          have hmG : ∀ {B : Type} [Fintype B] [DecidableEq B] (D : DataSet (Fin 8) B) a b r (b1 b2 : B)
              (r1 r2 : ℝ), ((b1, b2, r1, r2) : Profile B) ∈ Qset D a b r →
              (b2 = b ∧ r2 = r) ∨ (b1 = b ∧ r1 = r) := by
            intro B _ _ D a b r b1 b2 r1 r2 h; exact (Finset.mem_filter.1 h).2
          have hm := hmG D
          have hQbG : ∀ {B : Type} [Fintype B] [DecidableEq B] (D : DataSet (Fin 8) B) a b r (P : Profile B),
              (if P ∈ Qset D a b r then (1/2:ℝ) else 0) ≤
                (if (P.2.1 = b ∧ P.2.2.2 = r) ∨ (P.1 = b ∧ P.2.2.1 = r) then (1/2:ℝ) else 0) := by
            intro B _ _ D a b r P
            by_cases h1 : P ∈ Qset D a b r
            · rw [if_pos h1, if_pos (Finset.mem_filter.1 h1).2]
            · rw [if_neg h1]; split_ifs <;> norm_num
          have hQb := hQbG D
          have hfeas0 : LPFeasible D s0 q0 := by
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro a p _; rw [hs0]; split_ifs <;> norm_num
            · intro a; rw [hsum]; split_ifs <;> norm_num
            · intro a b r _
              rw [hsum]
              refine le_trans (add_le_add (hQb a b r (P1 a)) (hQb a b r (P2 a))) ?_
              by_cases h6 : a = 6
              · subst h6; rw [hP6.1, hP6.2]; dsimp only
                split_ifs with m1 m2 m3
                · exfalso
                  rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    rcases m2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
                    first | exact absurd h (by decide) | exact absurd h' (by norm_num)
                · rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · linarith only [hqB 0 1 (Or.inl rfl) (Or.inl rfl)]
                  · linarith only [hqB 1 1 (Or.inr rfl) (Or.inl rfl)]
                · rcases m3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · linarith only [hqA 2 (Or.inl rfl)]
                  · linarith only [hqB 1 7 (Or.inr rfl) (Or.inr rfl)]
                · linarith only [hqnn b r]
              by_cases h7 : a = 7
              · subst h7; rw [hP7.1, hP7.2]; dsimp only
                split_ifs with m1 m2 m3
                · exfalso
                  rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    rcases m2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
                    first | exact absurd h (by decide) | exact absurd h' (by norm_num)
                · rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · linarith only [hqB 1 1 (Or.inr rfl) (Or.inl rfl)]
                  · linarith only [hqB 0 1 (Or.inl rfl) (Or.inl rfl)]
                · rcases m3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · linarith only [hqA 2 (Or.inl rfl)]
                  · linarith only [hqB 0 7 (Or.inl rfl) (Or.inr rfl)]
                · linarith only [hqnn b r]
              · rw [(hPl a h6 h7).1, (hPl a h6 h7).2]; dsimp only
                split_ifs with m1 m2 m3
                · exfalso
                  rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    rcases m2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
                    first | exact absurd h (by decide) | exact absurd h' (by norm_num)
                · rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · linarith only [hqA 2 (Or.inl rfl)]
                  · linarith only [hqB 0 1 (Or.inl rfl) (Or.inl rfl)]
                · rcases m3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · linarith only [hqA 3 (Or.inr rfl)]
                  · linarith only [hqB 1 1 (Or.inr rfl) (Or.inl rfl)]
                · linarith only [hqnn b r]
            · intro b
              by_cases hb : b = 2 ∨ b = 3
              · rw [Finset.sum_congr rfl (fun r _ => by rw [hq0, if_pos hb]), Finset.sum_ite_eq', if_pos h0]
              · rw [Finset.sum_congr rfl (fun r _ => by rw [hq0, if_neg hb]), Finset.sum_add_distrib,
                  Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos h1, if_pos h7]; norm_num
            · intro b r _; exact hqnn b r
          have hVG : ∀ {B : Type} [Fintype B] [DecidableEq B] (D : DataSet (Fin 8) B) a (b1 b2 : B)
              (r1 r2 : ℝ), b1 ≠ b2 → r1 ∈ reserves D → r2 ∈ reserves D →
              D.bid a b2 ≤ D.bid a b1 → r1 ≤ D.bid a b1 → r2 ≤ D.bid a b2 →
              ((b1, b2, r1, r2) : Profile B) ∈ validProfiles D a := by
            intro B _ _ D a b1 b2 r1 r2 hne hr1 hr2 c1 c2 c3
            exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2
              ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨hr1, hr2⟩⟩⟩, hne, c1, c2, c3⟩
          have hV := hVG D
          have hobjG : ∀ {B : Type} [Fintype B] [DecidableEq B] (D : DataSet (Fin 8) B) a
              (b1 b2 c1 c2 : B) (r1 r2 t1 t2 : ℝ) (s : Fin 8 → Profile B → ℝ),
              (∀ p, s a p = (if p = (b1, b2, r1, r2) then (1/2:ℝ) else 0) +
                (if p = (c1, c2, t1, t2) then (1/2:ℝ) else 0)) →
              b1 ≠ b2 → r1 ∈ reserves D → r2 ∈ reserves D →
              D.bid a b2 ≤ D.bid a b1 → r1 ≤ D.bid a b1 → r2 ≤ D.bid a b2 →
              c1 ≠ c2 → t1 ∈ reserves D → t2 ∈ reserves D →
              D.bid a c2 ≤ D.bid a c1 → t1 ≤ D.bid a c1 → t2 ≤ D.bid a c2 →
              ∑ p ∈ validProfiles D a, s a p * revProfile D a p =
                (1/2) * max (D.bid a b2) r1 + (1/2) * max (D.bid a c2) t1 := by
            intro B _ _ D a b1 b2 c1 c2 r1 r2 t1 t2 s hs e1 e2 e3 e4 e5 e6 f1 f2 f3 f4 f5 f6
            have hX := hVG D a b1 b2 r1 r2 e1 e2 e3 e4 e5 e6
            have hY := hVG D a c1 c2 t1 t2 f1 f2 f3 f4 f5 f6
            simp only [hs, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
              if_pos hX, if_pos hY]
            rfl
          have hrp : ∀ a (b1 b2 : Fin 4) (r1 r2 : ℝ),
              revProfile D a ((b1, b2, r1, r2) : Profile (Fin 4)) = max (D.bid a b2) r1 :=
            fun _ _ _ _ _ => rfl
          have i6 : ∑ p ∈ validProfiles D 6, s0 6 p * revProfile D 6 p = 11/2 := by
            rw [hobjG D 6 1 0 1 2 1 1 7 0 s0 (fun p => by rw [hs0, hP6.1, hP6.2])
              (by decide) h1 h1 (by rw [h60, h61]; norm_num)
                (by rw [h61]; norm_num) (by rw [h60]; norm_num)
              (by decide) h7 h0 (by rw [(hz 6).1, h61]; norm_num)
                (by rw [h61]) (by rw [(hz 6).1]), h60, (hz 6).1]
            norm_num
          have i7 : ∑ p ∈ validProfiles D 7, s0 7 p * revProfile D 7 p = 11/2 := by
            rw [hobjG D 7 0 1 0 2 1 1 7 0 s0 (fun p => by rw [hs0, hP7.1, hP7.2])
              (by decide) h1 h1 (by rw [h70, h71]; norm_num)
                (by rw [h70]; norm_num) (by rw [h71]; norm_num)
              (by decide) h7 h0 (by rw [(hz 7).1, h70]; norm_num)
                (by rw [h70]) (by rw [(hz 7).1]), h71, (hz 7).1]
            norm_num
          have il : ∀ a, a ≠ 6 → a ≠ 7 → ∑ p ∈ validProfiles D a, s0 a p * revProfile D a p = 1 := by
            intro a h6 h7
            obtain ⟨e0, e1⟩ := hlow a h6 h7
            obtain ⟨z2, z3⟩ := hz a
            rw [hobjG D a 0 2 1 3 1 0 1 0 s0
              (fun p => by rw [hs0, (hPl a h6 h7).1, (hPl a h6 h7).2])
              (by decide) h1 h0 (by rw [z2, e0]; norm_num) (by rw [e0]) (by rw [z2])
              (by decide) h1 h0 (by rw [z3, e1]; norm_num) (by rw [e1]) (by rw [z3]),
              z2, z3]
            norm_num
          have hobj0 : LPObj D s0 = 17 := by
            unfold LPObj
            rw [Fin.sum_univ_eight, i6, i7, il 0 (by decide) (by decide), il 1 (by decide) (by decide),
              il 2 (by decide) (by decide), il 3 (by decide) (by decide), il 4 (by decide) (by decide),
              il 5 (by decide) (by decide)]
            norm_num
          have hexG : ∀ {B : Type} [Fintype B] [DecidableEq B] (D : DataSet (Fin 8) B)
              (s0 : Fin 8 → Profile B → ℝ) (q0 : B → ℝ → ℝ), LPFeasible D s0 q0 →
              ∃ s q, LPOptimal D s q ∧ LPObj D s0 ≤ LPObj D s := by
            intro B _ _ D s0 q0 hf0
            let K : Set ((Fin 8 → Profile B → ℝ) × (B → ℝ → ℝ)) := {x | LPFeasible D x.1 x.2 ∧
              (∀ a p, p ∉ validProfiles D a → x.1 a p = 0) ∧ (∀ b r, r ∉ reserves D → x.2 b r = 0)}
            have htrunc : ∀ s' q', LPFeasible D s' q' → ∃ x ∈ K, LPObj D x.1 = LPObj D s' := by
              intro s' q' hf
              obtain ⟨f1, f2, f3, f4, f5⟩ := hf
              refine ⟨(fun a p => if p ∈ validProfiles D a then s' a p else 0,
                fun b r => if r ∈ reserves D then q' b r else 0), ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
              · intro a p hp; dsimp only; rw [if_pos hp]; exact f1 a p hp
              · intro a; dsimp only; rw [Finset.sum_congr rfl (fun p hp => if_pos hp)]; exact f2 a
              · intro a b r hr
                dsimp only
                rw [if_pos hr]
                refine le_trans (le_of_eq (Finset.sum_congr rfl fun p hp => ?_)) (f3 a b r hr)
                exact if_pos (Finset.mem_filter.1 hp).1
              · intro b; dsimp only; rw [Finset.sum_congr rfl (fun r hr => if_pos hr)]; exact f4 b
              · intro b r hr; dsimp only; rw [if_pos hr]; exact f5 b r hr
              · intro a p hp; dsimp only; rw [if_neg hp]
              · intro b r hr; dsimp only; rw [if_neg hr]
              · unfold LPObj
                refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun p hp => ?_))
                dsimp only; rw [if_pos hp]
            have c1 : ∀ a p, Continuous fun x : (Fin 8 → Profile B → ℝ) × (B → ℝ → ℝ) => x.1 a p :=
              fun a p => (continuous_apply p).comp ((continuous_apply a).comp continuous_fst)
            have c2 : ∀ b r, Continuous fun x : (Fin 8 → Profile B → ℝ) × (B → ℝ → ℝ) => x.2 b r :=
              fun b r => (continuous_apply r).comp ((continuous_apply b).comp continuous_snd)
            have hKc : IsCompact K := by
              have hT : IsCompact ((Set.univ.pi fun (_ : Fin 8) => Set.univ.pi fun (_ : Profile B) =>
                  Set.Icc (0:ℝ) 1) ×ˢ (Set.univ.pi fun (_ : B) => Set.univ.pi fun (_ : ℝ) => Set.Icc (0:ℝ) 1)) :=
                (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
                  (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
              refine hT.of_isClosed_subset ?_ ?_
              · simp only [K, LPFeasible, Set.setOf_and, Set.setOf_forall]
                repeat' (first
                  | apply IsClosed.inter
                  | (apply isClosed_iInter; intro _))
                all_goals first
                  | exact isClosed_le continuous_const (c1 _ _)
                  | exact isClosed_le continuous_const (c2 _ _)
                  | exact isClosed_le (continuous_finsetSum _ fun _ _ => c1 _ _) continuous_const
                  | exact isClosed_le (continuous_finsetSum _ fun _ _ => c1 _ _) (c2 _ _)
                  | exact isClosed_eq (continuous_finsetSum _ fun _ _ => c2 _ _) continuous_const
                  | exact isClosed_eq (c1 _ _) continuous_const
                  | exact isClosed_eq (c2 _ _) continuous_const
              · rintro x ⟨⟨f1, f2, f3, f4, f5⟩, z1, z2⟩
                refine ⟨Set.mem_univ_pi.2 fun a => Set.mem_univ_pi.2 fun p => ?_,
                  Set.mem_univ_pi.2 fun b => Set.mem_univ_pi.2 fun r => ?_⟩
                · by_cases hp : p ∈ validProfiles D a
                  · exact ⟨f1 a p hp, le_trans (Finset.single_le_sum (fun p hp => f1 a p hp) hp) (f2 a)⟩
                  · rw [z1 a p hp]; exact ⟨le_refl _, zero_le_one⟩
                · by_cases hr : r ∈ reserves D
                  · exact ⟨f5 b r hr, le_of_le_of_eq (Finset.single_le_sum (fun r hr => f5 b r hr) hr) (f4 b)⟩
                  · rw [z2 b r hr]; exact ⟨le_refl _, zero_le_one⟩
            obtain ⟨x0, hx0K, _⟩ := htrunc s0 q0 hf0
            have hcont : ContinuousOn (fun x : (Fin 8 → Profile B → ℝ) × (B → ℝ → ℝ) => LPObj D x.1) K :=
              (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun p _ =>
                (c1 a p).mul continuous_const).continuousOn
            obtain ⟨xs, hxsK, hmax⟩ := hKc.exists_isMaxOn ⟨x0, hx0K⟩ hcont
            refine ⟨xs.1, xs.2, ⟨hxsK.1, fun s' q' hf => ?_⟩, ?_⟩
            · obtain ⟨x, hxK, hx⟩ := htrunc s' q' hf
              rw [← hx]; exact hmax hxK
            · obtain ⟨x, hxK, hx⟩ := htrunc s0 q0 hf0
              rw [← hx]; exact hmax hxK
          obtain ⟨s, q, hopt, hge⟩ := hexG D s0 q0 hfeas0
          have hs2 : (0.828:ℝ) ≤ 2 * (Real.sqrt 2 - 1) := by
            have : (1.414:ℝ) ≤ Real.sqrt 2 := by
              rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
            linarith only [this]
          have hpos : (17:ℝ) ≤ LPObj D s := hobj0 ▸ hge
          refine ⟨8, 4, D, s, q, hopt, by linarith only [hpos], fun r _ => ?_⟩
          have h14 := hrev r
          have hA : rev D r ≤ (0.828:ℝ) * LPObj D s := by linarith only [h14, hpos]
          exact ⟨hA, hA.trans (mul_le_mul_of_nonneg_right hs2 (by linarith only [hpos]))⟩
