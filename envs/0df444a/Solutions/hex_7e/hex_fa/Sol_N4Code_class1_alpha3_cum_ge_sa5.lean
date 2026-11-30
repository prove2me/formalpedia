-- Prove2me | solution 1 for N4Code.class1_alpha3_cum_ge_sa5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:32:57.563141+00:00
-- url     : https://prove2.me/submissions/c1d0f0da-a610-4cbc-830a-d9821eb01650

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_48.hex_d5.Thm_N4Code_alpha3_cumulative_card
import Theorems.hex_e6.hex_73.Thm_N4Code_count_words_htrue_weights_1356_w3
import Theorems.hex_e6.hex_66.Thm_N4Code_Y3B_word_c3one_high

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 1)
    (_hpar35 : Even (count C 5) ↔ Even (count C 6))
    (_hpar36 : Even (count C 3) ↔ Even (count C 6))
    (_hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n) (hodd5 : Odd (count C 5))
    (hd : n / 2 ≤ d) :
    (∑ i ∈ Finset.Icc 1 d, alpha3 C t i) ≥
      ∑ w1 ∈ Finset.Icc 1 (count C 1),
        ∑ w6 ∈ Finset.Icc 0 (count C 6),
          if count C 6 ≤ 2 * w6 + 1 ∧ 2 * w1 + count C 6 + 1 ≤ 2 * w6 + count C 1 then
            Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) ((count C 5 + 1) / 2) *
              Nat.choose (count C 6) w6
          else 0 := by
  rw [alpha3_cumulative_card C t d]
  let F : ℕ × ℕ → Finset (Word n) := fun w =>
    (Finset.univ : Finset (Word n)).filter
      fun y => y t = true ∧ w_i C 3 y = 1 ∧ w_i C 1 y = w.1 ∧
        w_i C 5 y = (count C 5 + 1) / 2 ∧ w_i C 6 y = w.2
  let S : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 (count C 1)) ×ˢ (Finset.Icc 0 (count C 6))
  let W : Finset (ℕ × ℕ) := S.filter fun w =>
    count C 6 ≤ 2 * w.2 + 1 ∧ 2 * w.1 + count C 6 + 1 ≤ 2 * w.2 + count C 1
  have hsub : W.biUnion F ⊆
      Finset.univ.filter (fun y : Word n => Y3 C t y ∧ 1 ≤ dCode C y ∧ dCode C y ≤ d) := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨w, hw, hyw⟩
    have hcond := (Finset.mem_filter.mp hw).2
    have hywf := (Finset.mem_filter.mp hyw).2
    have hyt : y t = true := hywf.1
    have hw3 : w_i C 3 y = 1 := hywf.2.1
    have hw1 : w_i C 1 y = w.1 := hywf.2.2.1
    have hw5 : w_i C 5 y = (count C 5 + 1) / 2 := hywf.2.2.2.1
    have hw6 : w_i C 6 y = w.2 := hywf.2.2.2.2
    have hw1pos : 1 ≤ w_i C 1 y := by
      have hw1mem : w.1 ∈ Finset.Icc 1 (count C 1) := (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).1
      have hw1ge : 1 ≤ w.1 := (Finset.mem_Icc.mp hw1mem).1
      omega
    have hw5d : 2 * w_i C 5 y = count C 5 + 1 := by
      rcases hodd5 with ⟨k, hk⟩
      have hk' : count C 5 = 2 * k + 1 := by omega
      have hdiv : (count C 5 + 1) / 2 = k + 1 := by rw [hk']; omega
      rw [hw5, hdiv, hk']
      omega
    have hcond' : count C 6 ≤ 2 * w_i C 6 y + 1 ∧
        2 * w_i C 1 y + count C 6 + 1 ≤ 2 * w_i C 6 y + count C 1 := by
      simpa [← hw1, ← hw6] using hcond
    have hb := Y3B_word_c3one_high C t y htypes hcol h3 htotal hyt hw3 hw1pos hw5d hcond'.1 hcond'.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨hb.1, hb.2.1, le_trans hb.2.2 (by omega : n / 2 ≤ d)⟩⟩
  have hdisj : ((W : Set (ℕ × ℕ))).PairwiseDisjoint F := by
    intro a ha b hb hab
    change Disjoint (F a) (F b)
    rw [Finset.disjoint_left]
    intro y hya hyb
    have ha' := (Finset.mem_filter.mp hya).2
    have hb' := (Finset.mem_filter.mp hyb).2
    have h1 : a.1 = b.1 := ha'.2.2.1.symm.trans hb'.2.2.1
    have h6 : a.2 = b.2 := ha'.2.2.2.2.symm.trans hb'.2.2.2.2
    exact hab (Prod.ext h1 h6)
  calc
    (∑ w1 ∈ Finset.Icc 1 (count C 1), ∑ w6 ∈ Finset.Icc 0 (count C 6),
        if count C 6 ≤ 2 * w6 + 1 ∧ 2 * w1 + count C 6 + 1 ≤ 2 * w6 + count C 1 then
          Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) ((count C 5 + 1) / 2) *
            Nat.choose (count C 6) w6
        else 0)
        = (W.biUnion F).card := by
          rw [Finset.card_biUnion hdisj]
          simp [W, S, F, Finset.sum_filter, Finset.sum_product]
          apply Finset.sum_congr rfl
          intro w1 hw1
          apply Finset.sum_congr rfl
          intro w6 hw6
          by_cases hc : count C 6 ≤ 2 * w6 + 1 ∧ 2 * w1 + count C 6 < 2 * w6 + count C 1
          · have hw1pos : 1 ≤ w1 := (Finset.mem_Icc.mp hw1).1
            have hc3w : Nat.choose (count C 3) 1 = 1 := by rw [h3]; rfl
            have hcnt := count_words_htrue_weights_1356_w3 C htypes t hcol w1 1 ((count C 5 + 1) / 2) w6 hw1pos
            have hcnt' : (F (w1, w6)).card =
                Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 3) 1 *
                  Nat.choose (count C 5) ((count C 5 + 1) / 2) * Nat.choose (count C 6) w6 := by
              simpa [F, and_comm, and_left_comm, and_assoc] using hcnt
            have hgoal : Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) ((count C 5 + 1) / 2) *
                  Nat.choose (count C 6) w6 = (F (w1, w6)).card := by
              rw [hc3w] at hcnt'
              simpa using hcnt'.symm
            simpa [hc] using hgoal
          · simp [hc]
      _ ≤ (Finset.univ.filter fun y : Word n => Y3 C t y ∧ 1 ≤ dCode C y ∧ dCode C y ≤ d).card := by
            exact Finset.card_le_card hsub
end N4Code
