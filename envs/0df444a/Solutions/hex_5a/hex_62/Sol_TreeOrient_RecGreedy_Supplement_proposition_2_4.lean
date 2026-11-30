-- Prove2me | solution 1 for TreeOrient.RecGreedy.Supplement.proposition_2_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:24:57.057812+00:00
-- url     : https://prove2.me/submissions/5b5de2ca-dca8-4333-af3e-5f6258dd09e4

import Mathlib
import Definitions.hex_16.hex_01.Def_TreeOrient_RecGreedy_Model

open TreeOrient
open TreeOrient.RecGreedy

/-- Proposition 2.4, p. 5 (PDF 6): the step count of Algorithm 1 at depth `i` inside the
top call of depth `d`, under Proposition 2.3's invariant `|Y| + i ≤ d`. -/
theorem solution : ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (I : Inst n) (r : Fin n) (Y : Finset (Fin n)) (B : ℕ) (X : Finset (Fin n))
      (i d : ℕ), 1 ≤ i → Y.card + i ≤ d →
      ((rg I 1 .enum i r Y B X).2 : ℝ) ≤
        c * ((n : ℝ) * ((B : ℝ) + 1) * 2 ^ (d + 2)) ^ i := by
          have hfold : ∀ {β γ : Type} (g : γ → β → γ) (F : γ → ℕ) (P : ℕ) (Q : β → Prop) (l : List β)
              (init : γ), (∀ a x, Q x → F (g a x) ≤ F a + P) → (∀ x ∈ l, Q x) →
              F (l.foldl g init) ≤ F init + l.length * P := by
            intro β γ g F P Q l
            induction l with
            | nil => intro init _ _; simp
            | cons x xs ih =>
              intro init hg hl
              simp only [List.foldl_cons, List.length_cons]
              have h1 := hg init x (hl x (by simp))
              have h2 := ih (g init x) hg (fun y hy => hl y (by simp [hy]))
              calc _ ≤ F (g init x) + xs.length * P := h2
                _ ≤ F init + P + xs.length * P := by omega
                _ = F init + (xs.length + 1) * P := by ring
          refine ⟨1, one_pos, ?_⟩
          intro n I r₀ Y₀ B₀ X₀ i₀ d hi₀ hd₀
          have hn : 1 ≤ n := by have := r₀.2; omega
          have hchoose : ∀ (f : Finset (Fin n) → ℕ) (X : Finset (Fin n)) (r : Fin n)
              (init : Option (Edges n)) (l : List (Edges n)), (chooseBest f X r init l).2 ≤ l.length := by
            intro f X r init l
            unfold chooseBest
            refine le_trans (hfold _ Prod.snd 1 (fun _ => True) l (init, 0) ?_ (fun _ _ => trivial)) ?_
            · rintro ⟨inc, s⟩ x _
              simp
            · simp
          have hrun : ∀ (sub : Fin n → Finset (Fin n) → ℕ → Finset (Fin n) → Option (Edges n) × ℕ)
              (r v : Fin n) (Y1 Y2 X : Finset (Fin n)) (B M : ℕ) (acc : Edges n),
              (∀ b ≤ B, ∀ X, (sub r Y1 b X).2 ≤ M) → (∀ b ≤ B, ∀ X, (sub v Y2 b X).2 ≤ M) →
              (runPlan I .enum sub [(r, Y1), (v, Y2)] X B acc).2 ≤ (B+1) * (2*M) ∧
              (runPlan I .enum sub [(r, Y1), (v, Y2)] X B acc).1.length ≤ B + 1 := by
            intro sub r v Y1 Y2 X B M acc h1 h2
            rw [runPlan.eq_3 _ _ _ _ _ _ _ _ (by simp)]
            constructor
            · refine le_trans (hfold _ Prod.snd (2*M) (fun b => b ≤ B) _ _ ?_ ?_) ?_
              · rintro ⟨cands, steps⟩ b hb
                rcases hs : sub r Y1 b X with ⟨o, t⟩
                have ht : t ≤ M := by have := h1 b hb X; rw [hs] at this; exact this
                cases o with
                | none => simp only [hs]; omega
                | some T =>
                  simp only [hs, runPlan.eq_2]
                  rcases hs2 : sub v Y2 (B - b) (X ∪ verts r T) with ⟨o2, t2⟩
                  have ht2 : t2 ≤ M := by
                    have := h2 (B - b) (by omega) (X ∪ verts r T); rw [hs2] at this; exact this
                  simp only [hs2]; omega
              · intro b hb; simp at hb; omega
              · simp
            · refine le_trans (hfold _ (fun p : List (Edges n) × ℕ => p.1.length) 1 (fun b => b ≤ B) _ _ ?_ ?_) ?_
              · rintro ⟨cands, steps⟩ b hb
                rcases hs : sub r Y1 b X with ⟨o, t⟩
                cases o with
                | none => simp only [hs]; omega
                | some T =>
                  simp only [hs, runPlan.eq_2]
                  rcases hs2 : sub v Y2 (B - b) (X ∪ verts r T) with ⟨o2, t2⟩
                  cases o2 <;> simp [hs2]
              · intro b hb; simp at hb; omega
              · simp
          have hmem : ∀ (r : Fin n) (Y : Finset (Fin n)), ∀ plan ∈ leafPlans 1 r Y,
              ∃ v, ∃ S ⊆ Y, plan = [(r, insert v S \ {r}), (v, Y \ insert v S)] := by
            intro r Y plan hp
            simp [leafPlans, List.mem_flatMap] at hp
            exact hp
          have hlen : ∀ (r : Fin n) (Y : Finset (Fin n)), (leafPlans 1 r Y).length = n * 2 ^ Y.card := by
            intro r Y
            simp [leafPlans, List.length_flatMap]

          have key : ∀ Bmax : ℕ, ∀ i ≥ 1, ∀ (r : Fin n) (Y : Finset (Fin n)) (B : ℕ) (X : Finset (Fin n)),
              B ≤ Bmax → Y.card + i ≤ d → (rg I 1 .enum i r Y B X).2 ≤ (n * (Bmax + 1) * 2 ^ (d + 2)) ^ i := by
            intro Bmax i hi
            have hK : 1 ≤ n * (Bmax + 1) * 2 ^ (d + 2) := by
              have : 1 ≤ 2 ^ (d+2) := Nat.one_le_two_pow
              have : 1 ≤ n * (Bmax + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
              nlinarith
            have h4 : 4 ≤ 2 ^ (d+2) := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (d+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have hnK : n + 1 ≤ n * (Bmax + 1) * 2 ^ (d + 2) := by
              have : n ≤ n * (Bmax + 1) := Nat.le_mul_of_pos_right _ (by omega)
              nlinarith
            have hKeq : n * (Bmax + 1) * 2 ^ (d + 2) = 4 * (n * (Bmax + 1) * 2 ^ d) := by ring
            generalize hKdef : n * (Bmax + 1) * 2 ^ (d + 2) = K at *
            induction i, hi using Nat.le_induction with
            | base =>
              intro r Y B X hB hY
              show (rg I 1 .enum (0+1) r Y B X).2 ≤ K ^ 1
              rw [pow_one, rg.eq_2]
              by_cases h1 : capImp 1 (0 + 1) < ((Y.erase r).card : ℝ)
              · rw [if_pos h1]; simp; omega
              rw [if_neg h1, if_pos rfl, if_pos rfl, rgBasic.eq_2]
              split_ifs <;> (try split) <;> simp <;> omega
            | succ i hi ih =>
              intro r Y B X hB hY
              rw [rg.eq_2]
              by_cases h1 : capImp 1 (i + 1) < ((Y.erase r).card : ℝ)
              · rw [if_pos h1]; simp; exact Nat.one_le_pow _ _ hK
              rw [if_neg h1, if_neg (by omega : ¬ i = 0)]
              simp only []
              have hP : ∀ plan ∈ leafPlans 1 r (Y.erase r),
                  (runPlan I Mode.enum (rg I 1 Mode.enum i) plan X B ∅).2 ≤ (B + 1) * (2 * K ^ i) ∧
                  (runPlan I Mode.enum (rg I 1 Mode.enum i) plan X B ∅).1.length ≤ B + 1 := by
                intro plan hp
                obtain ⟨v, S, hS, rfl⟩ := hmem r _ plan hp
                have hc : (Y.erase r).card ≤ Y.card := Finset.card_erase_le
                apply hrun
                · intro b hb X'
                  apply ih _ _ _ _ (by omega)
                  have h1 : (insert v S \ {r}).card ≤ (insert v S).card := Finset.card_le_card Finset.sdiff_subset
                  have h2 : (insert v S).card ≤ S.card + 1 := Finset.card_insert_le _ _
                  have h3 : S.card ≤ (Y.erase r).card := Finset.card_le_card hS
                  omega
                · intro b hb X'
                  apply ih _ _ _ _ (by omega)
                  have h1 : (Y.erase r \ insert v S).card ≤ (Y.erase r).card := Finset.card_le_card Finset.sdiff_subset
                  omega
              refine le_trans (hfold _ Prod.snd ((B + 1) * (2 * K ^ i) + (B + 1))
                (fun plan => plan ∈ leafPlans 1 r (Y.erase r)) _ _ ?_ (fun _ h => h)) ?_
              · rintro ⟨best, steps⟩ plan hp
                have := hP plan hp
                have := hchoose I.f X r best (runPlan I Mode.enum (rg I 1 Mode.enum i) plan X B ∅).1
                simp only []
                omega
              · rw [hlen]
                have hc : (Y.erase r).card ≤ Y.card := Finset.card_erase_le
                have h2 : 2 ^ (Y.erase r).card ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
                have hKi : 1 ≤ K ^ i := Nat.one_le_pow _ _ hK
                have hP1 : (B + 1) * (2 * K ^ i) + (B + 1) ≤ 3 * ((Bmax + 1) * K ^ i) := by nlinarith
                have hA : n * 2 ^ (Y.erase r).card ≤ n * 2 ^ d := Nat.mul_le_mul_left _ h2
                have hpos : 1 ≤ n * 2 ^ d * ((Bmax + 1) * K ^ i) := by
                  have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
                  have : 1 ≤ n * 2 ^ d := Nat.one_le_iff_ne_zero.mpr (by positivity)
                  have : 1 ≤ (Bmax + 1) * K ^ i := by nlinarith
                  nlinarith
                have hm := Nat.mul_le_mul hA hP1
                have hfin : K ^ (i + 1) = 4 * (n * 2 ^ d * ((Bmax + 1) * K ^ i)) := by
                  rw [pow_succ]; nth_rewrite 2 [hKeq]; ring
                rw [hfin]
                show 1 + n * 2 ^ (Y.erase r).card * ((B + 1) * (2 * K ^ i) + (B + 1)) ≤ _
                set Z := n * 2 ^ d * ((Bmax + 1) * K ^ i)
                have : n * 2 ^ d * (3 * ((Bmax + 1) * K ^ i)) = 3 * Z := by simp only [Z]; ring
                omega
          have hk := key B₀ i₀ hi₀ r₀ Y₀ B₀ X₀ le_rfl hd₀
          rw [one_mul]
          exact_mod_cast hk
