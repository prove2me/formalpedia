-- Prove2me | solution 1 for SampleMechDesign.Supplement.theorem_A_21
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:33:24.947129+00:00
-- url     : https://prove2.me/submissions/641df62d-4121-4b94-b4db-e19fec928b68

import Mathlib
import Definitions.hex_07.hex_62.Def_SampleMechDesign_Supplement_vvcaBoost

open SampleMechDesign
open SampleMechDesign.Supplement

/-- **Theorem A.21, typo corrected.** Balcan, Sandholm, Vitercik, arXiv:1705.00243v6, p.37. For
any `m ≥ 2` and any `β ∈ (0, 1)` there is a set of `N = 2^m − 2` distinct 2-bidder additive
valuation vectors `V = {v^1, …, v^N}` such that for any `H ⊆ V` there is a VVCA with profit `0` on
`v^i` if `v^i ∈ H` and profit `1 − β` on `v^i` if `v^i ∉ H`.

**Formalization Note.**
* Typo: the paper prints "if `v^i ∈ V`" and "if `v^i ∉ V`", which is contradictory since every
  `v^i ∈ V`; the proof's claim on p.37 reads `H`. (Lemmas A.22–A.23 put profit `1 − β` on `H` and
  `0` off `H`; since `H` ranges over all subsets, the two assignments are the same theorem.)
* A VVCA is an AMA (`w > 0`, `λ ≥ 0`) with boost `λ(Q) = ∑_j c_{j, q_j}`. Zero cost, as in the
  construction. The profit `1 − β` is exact. The statement holds for every tie-breaking rule. -/
theorem solution {m : ℕ} (hm : 2 ≤ m) (tb : BVal 2 m → Finset (Alloc 2 m) → Alloc 2 m)
    (htb : IsChoice tb) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ V : Fin (2 ^ m - 2) → AVal 2 m, Function.Injective V ∧
      ∀ H : Set (Fin (2 ^ m - 2)), ∃ (w : Fin 2 → ℝ) (cc : Fin 2 → Finset (Fin m) → ℝ),
        IsAMAParam w (vvcaBoost cc) ∧
        ∀ i, (i ∈ H → amaProfit (fun _ => 0) tb w (vvcaBoost cc) (additiveVal (V i)) = 0) ∧
          (i ∉ H → amaProfit (fun _ => 0) tb w (vvcaBoost cc) (additiveVal (V i)) = 1 - β) := by
            classical
            have hcard : Fintype.card (Fin (2 ^ m - 2)) ≤ Fintype.card {q : Finset (Fin m) // q.Nonempty} := by
              rw [Fintype.card_subtype, Fintype.card_fin]
              have h1 : (Finset.univ.filter (fun q : Finset (Fin m) => q.Nonempty)) = Finset.univ.erase ∅ := by
                ext q; simp [Finset.nonempty_iff_ne_empty]
              rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
                Fintype.card_fin]
              omega
            obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
            set B : Fin (2 ^ m - 2) → Finset (Fin m) := fun k => (e k).1 with hBdef
            have hB_inj : Function.Injective B := fun a b h => e.injective (Subtype.ext h)
            have hB_ne : ∀ k, (B k).Nonempty := fun k => (e k).2
            set V : Fin (2 ^ m - 2) → AVal 2 m :=
              fun k j i => if j = 0 then (if i ∈ B k then 1 else -1) else 0 with hV
            refine ⟨V, ?_, ?_⟩
            · intro a b h
              apply hB_inj
              ext i
              have := congrFun (congrFun h 0) i
              simp only [hV, if_true] at this
              by_cases ha : i ∈ B a <;> by_cases hb : i ∈ B b <;> simp [ha, hb] at this ⊢ <;> norm_num at this
            · intro H
              set c1 : Finset (Fin m) → ℝ := fun q => if ∃ k, k ∉ H ∧ B k = q then 0 else 1 - β with hc1
              have hc1_nn : ∀ q, 0 ≤ c1 q := fun q => by simp only [hc1]; split_ifs <;> linarith
              have hc1_le : ∀ q, c1 q ≤ 1 - β := fun q => by simp only [hc1]; split_ifs <;> linarith
              have hc1_empty : c1 ∅ = 1 - β := by
                simp only [hc1]; rw [if_neg]; rintro ⟨k, -, hk⟩; exact (hB_ne k).ne_empty hk
              refine ⟨fun _ => 1, fun j q => if j = 0 then c1 q else 0, ⟨fun _ => one_pos, ?_⟩, ?_⟩
              · intro Q; simp only [vvcaBoost, Fin.sum_univ_two]; simp; exact hc1_nn _
              · intro k
                set b := B k with hb
                set a : Fin m → ℝ := fun i => if i ∈ b then 1 else -1 with ha
                set X : Finset (Fin m) → ℝ := fun q => ∑ i ∈ q, a i + c1 q with hX
                have hXb : ∀ q, q ≠ b → X q < X b := by
                  intro q hq
                  have hs : ∀ s : Finset (Fin m), ∑ i ∈ s, a i = ∑ i, (if i ∈ s then a i else 0) := by
                    intro s; rw [Finset.sum_ite_mem, Finset.univ_inter]
                  have hterm : ∀ i, (if i ∈ q then a i else 0) ≤ (if i ∈ b then a i else 0) := by
                    intro i; by_cases h1 : i ∈ q <;> by_cases h2 : i ∈ b <;> simp [h1, h2, ha]
                  obtain ⟨i0, hi0⟩ : ∃ i0, ¬ (i0 ∈ q ↔ i0 ∈ b) := by
                    by_contra hcon; push_neg at hcon; exact hq (Finset.ext hcon)
                  have hterm0 : (if i0 ∈ q then a i0 else 0) + 1 ≤ (if i0 ∈ b then a i0 else 0) := by
                    by_cases h1 : i0 ∈ q <;> by_cases h2 : i0 ∈ b <;> simp [h1, h2, ha] at hi0 ⊢ <;> norm_num
                  have hsum : ∑ i ∈ q, a i + 1 ≤ ∑ i ∈ b, a i := by
                    rw [hs q, hs b]
                    have : ∑ i, ((if i ∈ b then a i else 0) - (if i ∈ q then a i else 0)) ≥ 1 := by
                      calc (1:ℝ) ≤ (if i0 ∈ b then a i0 else 0) - (if i0 ∈ q then a i0 else 0) := by linarith
                        _ ≤ _ := Finset.single_le_sum
                            (f := fun i => (if i ∈ b then a i else 0) - (if i ∈ q then a i else 0))
                            (fun i _ => by linarith [hterm i]) (Finset.mem_univ i0)
                    rw [Finset.sum_sub_distrib] at this; linarith
                  simp only [hX]; linarith [hc1_nn b, hc1_le q]
                have hXle : ∀ q, X q ≤ X b := fun q => by
                  by_cases h : q = b
                  · rw [h]
                  · exact (hXb q h).le
                have hscore : ∀ Q : Alloc 2 m, amaScore (fun _ => 0) (fun _ => 1)
                    (vvcaBoost (fun j q => if j = 0 then c1 q else 0)) (additiveVal (V k)) Q
                      = X (Q.bundle 0) := by
                  intro Q
                  simp [amaScore, vvcaBoost, Fin.sum_univ_two, additiveVal, hV, hX, ha, hb]
                have hW0 : ∀ Q : Alloc 2 m, amaScoreWithout (fun _ => 0) 0 (fun _ => 1)
                    (vvcaBoost (fun j q => if j = 0 then c1 q else 0)) (additiveVal (V k)) Q
                      = c1 (Q.bundle 0) := by
                  intro Q
                  have : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
                  simp [amaScoreWithout, this, vvcaBoost, Fin.sum_univ_two, additiveVal, hV]
                have hW1 : ∀ Q : Alloc 2 m, amaScoreWithout (fun _ => 0) 1 (fun _ => 1)
                    (vvcaBoost (fun j q => if j = 0 then c1 q else 0)) (additiveVal (V k)) Q
                      = X (Q.bundle 0) := by
                  intro Q
                  have : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
                  simp [amaScoreWithout, this, vvcaBoost, Fin.sum_univ_two, additiveVal, hV, hX, ha, hb]
                set lam := vvcaBoost (fun j q => if j = (0 : Fin 2) then c1 q else 0) with hlam
                set v := additiveVal (V k) with hv
                set Qb : Alloc 2 m := fun i => if i ∈ b then some 0 else none with hQb
                have hQb0 : Qb.bundle 0 = b := by
                  ext i; by_cases h : i ∈ b <;> simp [Alloc.bundle, hQb, h]
                have hQb1 : Qb.bundle 1 = ∅ := by
                  ext i; by_cases h : i ∈ b <;> simp [Alloc.bundle, hQb, h]
                have hmem : Qb ∈ amaArgmax (fun _ => 0) (fun _ => 1) lam v := by
                  simp only [amaArgmax, Finset.mem_filter, Finset.mem_univ, true_and]
                  intro Q'; rw [hscore, hscore, hQb0]; exact hXle _
                set Qs := amaAllocation (fun _ => 0) tb (fun _ => 1) lam v with hQs
                have hQs_mem : Qs ∈ amaArgmax (fun _ => 0) (fun _ => 1) lam v := htb _ _ ⟨Qb, hmem⟩
                have hQs0 : Qs.bundle 0 = b := by
                  simp only [amaArgmax, Finset.mem_filter, Finset.mem_univ, true_and] at hQs_mem
                  have h := hQs_mem Qb
                  rw [hscore, hscore, hQb0] at h
                  by_contra hne
                  exact absurd h (not_le.mpr (hXb _ hne))
                have hWW0 : amaWelfareWithout (fun _ => 0) 0 (fun _ => 1) lam v = c1 ∅ := by
                  apply le_antisymm
                  · apply Finset.sup'_le
                    intro Q hQ
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
                    rw [hW0, hQ]
                  · have hmem0 : (fun _ => none : Alloc 2 m) ∈
                        (Finset.univ.filter fun Q : Alloc 2 m => Q.bundle 0 = ∅) := by
                      simp [Alloc.bundle]
                    have := Finset.le_sup' (amaScoreWithout (fun _ => 0) 0 (fun _ => 1) lam v) hmem0
                    rw [hW0] at this
                    have he : Alloc.bundle (fun _ => none : Alloc 2 m) 0 = ∅ := by simp [Alloc.bundle]
                    rw [he] at this
                    exact this
                have hWW1 : amaWelfareWithout (fun _ => 0) 1 (fun _ => 1) lam v = X b := by
                  apply le_antisymm
                  · apply Finset.sup'_le
                    intro Q hQ
                    rw [hW1]; exact hXle _
                  · have hmem1 : Qb ∈ (Finset.univ.filter fun Q : Alloc 2 m => Q.bundle 1 = ∅) := by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hQb1
                    have := Finset.le_sup' (amaScoreWithout (fun _ => 0) 1 (fun _ => 1) lam v) hmem1
                    rw [hW1, hQb0] at this
                    exact this
                have hprofit : amaProfit (fun _ => 0) tb (fun _ => 1) lam v = c1 ∅ - c1 b := by
                  simp only [amaProfit, Fin.sum_univ_two, amaPayment]
                  rw [← hQs, hWW0, hWW1, hW0, hW1, hQs0]
                  simp
                have hcb : c1 b = if k ∈ H then 1 - β else 0 := by
                  simp only [hc1]
                  by_cases hk : k ∈ H
                  · rw [if_pos hk, if_neg]
                    rintro ⟨k', hk', hkb⟩
                    rw [hB_inj hkb] at hk'
                    exact hk' hk
                  · rw [if_neg hk, if_pos ⟨k, hk, rfl⟩]
                refine ⟨fun hk => ?_, fun hk => ?_⟩
                · rw [hprofit, hc1_empty, hcb, if_pos hk]; ring
                · rw [hprofit, hc1_empty, hcb, if_neg hk]; ring
