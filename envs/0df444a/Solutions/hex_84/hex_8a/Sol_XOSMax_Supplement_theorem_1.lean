-- Prove2me | solution 1 for XOSMax.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:50:49.900848+00:00
-- url     : https://prove2.me/submissions/0e09d8b1-236f-474b-bf01-7da3764bf6e6

import Mathlib
import Definitions.hex_4f.hex_e4.Def_XOSMax_IsKXOS
import Definitions.hex_f0.hex_4b.Def_XOSMax_IsMaximizerApprox
import Definitions.hex_4d.hex_60.Def_XOSMax_OracleProg

namespace XOSMax.Supplement

open XOSMax OracleProg

/-- **Theorem 1.** For every `ε > 0`, one deterministic value-oracle algorithm returns a
`max(1, εn)`-maximizer of every XOS function using `O(n^⌈1/ε⌉)` charged operations
(Filmus, Kawase, Kobayashi & Yamaguchi, arXiv:1811.09045v3, Theorem 1, p.2).

**Formalization Note** The program is chosen from `ε` and the enumeration `L` before the input
function or any width. It includes the §2 singleton preprocessing, so the theorem has no sign
hypothesis. The constant depends on `ε` only and is chosen before the ground type. The ratio is
clamped at `1` because the source defines approximation ratios only for `α ≥ 1`; in the clamped
case Algorithm 1 is exhaustive and exact. -/
theorem theorem_1_p2o_stage3 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, 0 < C ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (L : List E),
        L.Nodup → L.toFinset = Finset.univ →
        ∃ A : OracleProg E (Finset E), ∀ f : Finset E → ℝ,
          (∃ k : ℕ, IsKXOS k f) →
          IsMaximizerApprox Finset.univ (max 1 (ε * Fintype.card E)) f (run f A).1 ∧
          (run f A).2 ≤ C * Fintype.card E ^ Nat.ceil (1 / ε) := by
            intro ε hε
            set t := Nat.ceil (1 / ε) with ht
            have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by
              rw [ht]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
            have htε : 1 ≤ (t : ℝ) * ε := by
              have := Nat.le_ceil (1 / ε)
              rw [← ht] at this
              have h2 : (1/ε) * ε = 1 := by field_simp
              nlinarith
            refine ⟨t + 2, by omega, ?_⟩
            intro E _ _ _ L _ _
            -- averaging lemma
            have avg : ∀ (w : E → ℝ) (m : ℕ) (X : Finset E), X.card = t + m →
                ∃ S ⊆ X, S.card = t ∧ (∑ v ∈ X, w v) * t ≤ (∑ v ∈ S, w v) * X.card := by
              intro w m
              induction m with
              | zero =>
                intro X hX
                exact ⟨X, subset_rfl, by simpa using hX, by rw [hX]; simp⟩
              | succ m ih =>
                intro X hX
                have hne : X.Nonempty := by
                  rw [← Finset.card_pos]; omega
                obtain ⟨e, he, hmin⟩ := Finset.exists_min_image X w hne
                have hc : (X.erase e).card = t + m := by
                  rw [Finset.card_erase_of_mem he]; omega
                obtain ⟨S, hS, hSc, hSw⟩ := ih (X.erase e) hc
                refine ⟨S, hS.trans (Finset.erase_subset _ _), hSc, ?_⟩
                have hsum : ∑ v ∈ X, w v = ∑ v ∈ X.erase e, w v + w e := by
                  rw [Finset.sum_erase_add _ _ he]
                have hle : ((X.erase e).card : ℝ) * w e ≤ ∑ v ∈ X.erase e, w v := by
                  have := Finset.card_nsmul_le_sum (X.erase e) w (w e)
                    (fun v hv => hmin v (Finset.mem_of_mem_erase hv))
                  simpa [nsmul_eq_mul] using this
                rw [hc] at hle hSw
                rw [hsum, hX]
                push_cast at hle hSw ⊢
                set a := ∑ v ∈ X.erase e, w v
                set s := ∑ v ∈ S, w v
                have hN : (0:ℝ) < t + m := by
                  have : (1:ℝ) ≤ t := by exact_mod_cast ht1
                  positivity
                have ht0 : (0:ℝ) ≤ t := by positivity
                have key : ((a + w e) * t) * (t + m) ≤ (s * (t + m + 1)) * (t + m) := by
                  nlinarith [mul_le_mul_of_nonneg_left hle ht0, mul_le_mul_of_nonneg_right hSw
                    (show (0:ℝ) ≤ t + m + 1 by positivity)]
                have := le_of_mul_le_mul_right key hN
                linarith
            -- program
            obtain ⟨P, hP0, hP1⟩ : ∃ P : List (Finset E) → Finset E → ℝ → OracleProg E (Finset E),
                (∀ best bv, P [] best bv = OracleProg.ret best) ∧
                ∀ X l best bv, P (X :: l) best bv =
                  OracleProg.query X (fun r => if bv < r then P l X r else P l best bv) :=
              ⟨fun l => l.foldr (fun X k best bv =>
                  OracleProg.query X (fun r => if bv < r then k X r else k best bv))
                  (fun best _ => OracleProg.ret best), fun _ _ => rfl, fun _ _ _ _ => rfl⟩
            let S : Finset (Finset E) :=
              (Finset.range (t + 1)).biUnion (fun j => Finset.powersetCard j Finset.univ)
            have hmemS : ∀ X : Finset E, X ∈ S ↔ X.card ≤ t := by
              intro X
              simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
                Finset.subset_univ, true_and]
              constructor
              · rintro ⟨j, hj, rfl⟩; omega
              · intro h; exact ⟨X.card, by omega, rfl⟩
            have hcardS : S.card + 1 ≤ (t + 2) * Fintype.card E ^ t := by
              have hn : 1 ≤ Fintype.card E := Fintype.card_pos
              have hpow : 1 ≤ Fintype.card E ^ t := Nat.one_le_pow _ _ hn
              have h1 : S.card ≤ ∑ j ∈ Finset.range (t + 1), (Finset.powersetCard j (Finset.univ : Finset E)).card :=
                Finset.card_biUnion_le
              have h2 : ∀ j ∈ Finset.range (t + 1),
                  (Finset.powersetCard j (Finset.univ : Finset E)).card ≤ Fintype.card E ^ t := by
                intro j hj
                rw [Finset.card_powersetCard, Finset.card_univ]
                calc (Fintype.card E).choose j ≤ Fintype.card E ^ j := Nat.choose_le_pow _ _
                  _ ≤ Fintype.card E ^ t := Nat.pow_le_pow_right hn (by simp at hj; omega)
              have h3 := Finset.sum_le_card_nsmul _ _ _ h2
              simp only [Finset.card_range, smul_eq_mul] at h3
              nlinarith
            refine ⟨OracleProg.query ∅ (fun r => P S.toList ∅ r), ?_⟩
            intro f ⟨k, w, hw⟩
            have key : ∀ (l : List (Finset E)) best bv, bv ≤ f best →
                bv ≤ f (run f (P l best bv)).1 ∧ (∀ X ∈ l, f X ≤ f (run f (P l best bv)).1) ∧
                (run f (P l best bv)).2 = l.length := by
              intro l
              induction l with
              | nil => intro best bv h; simp [hP0, h]
              | cons X l ih =>
                intro best bv h
                rw [hP1]
                simp only [run]
                split_ifs with hlt
                · obtain ⟨a, b, c⟩ := ih X (f X) le_rfl
                  refine ⟨by linarith, ?_, by simp [c]⟩
                  intro Y hY
                  rcases List.mem_cons.mp hY with rfl | hY
                  · exact a
                  · exact b Y hY
                · obtain ⟨a, b, c⟩ := ih best bv h
                  refine ⟨a, ?_, by simp [c]⟩
                  intro Y hY
                  rcases List.mem_cons.mp hY with rfl | hY
                  · linarith
                  · exact b Y hY
            obtain ⟨k1, k2, k3⟩ := key S.toList ∅ (f ∅) le_rfl
            have hrun1 : (run f (OracleProg.query ∅ (fun r => P S.toList ∅ r))).1
                = (run f (P S.toList ∅ (f ∅))).1 := rfl
            have hrun2 : (run f (OracleProg.query ∅ (fun r => P S.toList ∅ r))).2
                = (run f (P S.toList ∅ (f ∅))).2 + 1 := rfl
            set Y := (run f (P S.toList ∅ (f ∅))).1
            have hbest : ∀ X : Finset E, X.card ≤ t → f X ≤ f Y := fun X hX =>
              k2 X (Finset.mem_toList.mpr ((hmemS X).mpr hX))
            have hf0 : f ∅ = 0 := by
              obtain ⟨i, hi⟩ := (hw ∅).1
              simp at hi; exact hi.symm
            refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
            · rw [hrun1]
              intro X _
              have hα1 : (1:ℝ) ≤ max 1 (ε * Fintype.card E) := le_max_left _ _
              have hαpos : (0:ℝ) < max 1 (ε * Fintype.card E) := by linarith
              have hY0 : 0 ≤ f Y := by
                have := hbest ∅ (by simp); linarith
              by_cases hX0 : f X ≤ 0
              · have : 1 / max 1 (ε * Fintype.card E) * f X ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (by positivity) hX0
                linarith
              push Not at hX0
              by_cases hXc : X.card ≤ t
              · have h1 := hbest X hXc
                have : 1 / max 1 (ε * Fintype.card E) * f X ≤ f X := by
                  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hαpos]
                  nlinarith
                linarith
              push Not at hXc
              obtain ⟨i, hi⟩ := (hw X).1
              simp only at hi
              obtain ⟨T, -, hTc, hTw⟩ := avg (w i) (X.card - t) X (by omega)
              have hfT : ∑ v ∈ T, w i v ≤ f T := (hw T).2 ⟨i, rfl⟩
              have hT := hbest T hTc.le
              rw [← hi] at hX0 ⊢
              have hcardX : (X.card : ℝ) ≤ Fintype.card E := by exact_mod_cast Finset.card_le_univ X
              have hXpos : (0:ℝ) < X.card := by
                have : (1:ℝ) ≤ X.card := by exact_mod_cast (by omega : 1 ≤ X.card)
                linarith
              have hεn : ε * Fintype.card E ≤ max 1 (ε * Fintype.card E) := le_max_right _ _
              rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hαpos]
              -- sum ≤ f Y * ε * n ≤ f Y * α
              have hs : ∑ v ∈ X, w i v ≤ (∑ v ∈ T, w i v) * ε * X.card := by
                nlinarith [mul_le_mul_of_nonneg_left htε hX0.le]
              have h5 : (∑ v ∈ T, w i v) * ε * X.card ≤ f Y * ε * Fintype.card E := by
                have hTY : ∑ v ∈ T, w i v ≤ f Y := by linarith
                calc (∑ v ∈ T, w i v) * ε * X.card ≤ f Y * ε * X.card := by
                      apply mul_le_mul_of_nonneg_right _ hXpos.le
                      exact mul_le_mul_of_nonneg_right hTY hε.le
                  _ ≤ f Y * ε * Fintype.card E := by
                      apply mul_le_mul_of_nonneg_left hcardX
                      positivity
              have h6 : f Y * (ε * Fintype.card E) ≤ f Y * max 1 (ε * Fintype.card E) :=
                mul_le_mul_of_nonneg_left hεn hY0
              nlinarith
            · rw [hrun2, k3, Finset.length_toList]
              exact hcardS

end XOSMax.Supplement

theorem solution : type_of% @XOSMax.Supplement.theorem_1_p2o_stage3 := @XOSMax.Supplement.theorem_1_p2o_stage3
