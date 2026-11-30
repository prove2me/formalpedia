-- Prove2me | solution 1 for CrossSell.Pricing.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:24:45.507156+00:00
-- url     : https://prove2.me/submissions/a96c70dd-9824-4ae9-976c-24e837209af7

import Mathlib
import Definitions.hex_47.hex_c9.Def_CrossSell_Pricing_Supplement_Assortment

open CrossSell
open CrossSell.Pricing
open CrossSell.Pricing.Supplement

/-- For an optimal feasible configuration T, every relabeling of the main products in
    decreasing aggregate markup (any tie-breaking) has an optimal prefix. -/
theorem solution {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : Finset (Option ι → Finset κ)) (hF : F.Nonempty)
    (u c p : ι → ℝ) (s r : κ → ℝ) (v : Option ι → κ → ℝ) :
    ∃ T ∈ F, ∀ σ : Fin (Fintype.card ι) ≃ ι, Sorted (aggMarkup T c s v p r) σ →
      ∃ m : ℕ, m ≤ Fintype.card ι ∧
        ∀ T' ∈ F, ∀ S' : Finset ι,
          profit S' T' u c s v p r ≤ profit (offerPrefix σ m) T u c s v p r := by
            classical
            have hD : ∀ S : Finset ι, 0 < mainDenom S u p := by
              intro S; unfold mainDenom; positivity
            have hinner : ∀ (S : Finset ι) (T : Option ι → Finset κ) (i : Option ι),
                ∑ l ∈ T i, (r l - s l) * mainProb S u p i * secProb T v r i l
                  = mainProb S u p i * secProfit T s v r i := by
              intro S T i
              unfold secProfit; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro l _; ring
            have hid : ∀ (S : Finset ι) (T : Option ι → Finset κ),
                profit S T u c s v p r * mainDenom S u p
                  = secProfit T s v r none + ∑ i ∈ S, aggMarkup T c s v p r i * Real.exp (u i - p i) := by
              intro S T
              have hD0 := (hD S).ne'
              unfold profit
              rw [Finset.sum_insertNone]
              simp only [hinner]
              simp only [mainProb, aggMarkup]
              rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
              have h1 : 1 / mainDenom S u p * secProfit T s v r none * mainDenom S u p
                  = secProfit T s v r none := by field_simp
              have h2 : ∑ i ∈ S, (p i - c i) * (Real.exp (u i - p i) / mainDenom S u p) * mainDenom S u p
                  + ∑ i ∈ S, Real.exp (u i - p i) / mainDenom S u p * secProfit T s v r (some i)
                      * mainDenom S u p
                  = ∑ i ∈ S, (p i - c i + secProfit T s v r (some i)) * Real.exp (u i - p i) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl ?_
                intro i _
                field_simp
              linarith
            obtain ⟨⟨S0, T0⟩, hmem, hmax⟩ := Finset.exists_max_image
              ((Finset.univ : Finset (Finset ι)) ×ˢ F) (fun x => profit x.1 x.2 u c s v p r)
              (Finset.univ_nonempty.product hF)
            have hT0 : T0 ∈ F := (Finset.mem_product.mp hmem).2
            refine ⟨T0, hT0, ?_⟩
            intro σ hσ
            set z := profit S0 T0 u c s v p r with hz
            set a := aggMarkup T0 c s v p r with ha
            set w : ι → ℝ := fun i => Real.exp (u i - p i) with hw
            have hwpos : ∀ i, 0 < w i := fun i => Real.exp_pos _
            set J := (Finset.univ : Finset (Fin (Fintype.card ι))).filter (fun j => z < a (σ j)) with hJ
            set m : ℕ := if h : J.Nonempty then (J.max' h).val + 1 else 0 with hm
            have hmle : m ≤ Fintype.card ι := by
              rw [hm]; split_ifs with h
              · exact (J.max' h).isLt
              · exact Nat.zero_le _
            have hmemP : ∀ j : Fin (Fintype.card ι), σ j ∈ offerPrefix σ m ↔ j.val < m := by
              intro j
              simp [offerPrefix]
            have hin : ∀ j : Fin (Fintype.card ι), j.val < m → z ≤ a (σ j) := by
              intro j hj
              rw [hm] at hj
              split_ifs at hj with h
              · have hk := Finset.max'_mem J h
                have hk2 : z < a (σ (J.max' h)) := (Finset.mem_filter.mp hk).2
                have hle : j ≤ J.max' h := by
                  rw [Fin.le_def]; omega
                exact le_of_lt (lt_of_lt_of_le hk2 (hσ _ _ hle))
              · omega
            have hout : ∀ j : Fin (Fintype.card ι), ¬ j.val < m → a (σ j) ≤ z := by
              intro j hj
              by_contra hcon
              push Not at hcon
              have hjJ : j ∈ J := by rw [hJ, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hcon⟩
              have h : J.Nonempty := ⟨j, hjJ⟩
              have hle := Finset.le_max' J j hjJ
              apply hj
              rw [hm, dif_pos h]
              rw [Fin.le_def] at hle
              omega
            set P := offerPrefix σ m with hP
            set g : ι → ℝ := fun i => (a i - z) * w i with hg
            have hkey : ∑ i ∈ S0, g i ≤ ∑ i ∈ P, g i := by
              have e : ∀ S : Finset ι, ∑ i ∈ S, g i = ∑ i, if i ∈ S then g i else 0 := by
                intro S; rw [Finset.sum_ite_mem, Finset.univ_inter]
              rw [e S0, e P]
              refine Finset.sum_le_sum ?_
              intro i _
              obtain ⟨j, rfl⟩ := σ.surjective i
              have hgj : g (σ j) = (a (σ j) - z) * w (σ j) := rfl
              have hwj := hwpos (σ j)
              by_cases hS : σ j ∈ S0 <;> by_cases hjm : j.val < m
              · rw [if_pos hS, if_pos ((hmemP j).2 hjm)]
              · rw [if_pos hS, if_neg (fun h => hjm ((hmemP j).1 h)), hgj]
                have := hout j hjm
                nlinarith
              · rw [if_neg hS, if_pos ((hmemP j).2 hjm), hgj]
                have := hin j hjm
                nlinarith
              · rw [if_neg hS, if_neg (fun h => hjm ((hmemP j).1 h))]
            have hsumg : ∀ S : Finset ι, ∑ i ∈ S, g i
                = ∑ i ∈ S, a i * Real.exp (u i - p i) - z * ∑ i ∈ S, Real.exp (u i - p i) := by
              intro S
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl ?_
              intro i _
              simp only [hg, hw]
              ring
            have hS0 := hid S0 T0
            have hPid := hid P T0
            have hzP : z ≤ profit P T0 u c s v p r := by
              have hDP := hD P
              have hle : z * mainDenom P u p ≤ profit P T0 u c s v p r * mainDenom P u p := by
                rw [hPid]
                have e1 := hsumg S0
                have e2 := hsumg P
                unfold mainDenom at hS0 ⊢
                rw [← hz] at hS0
                nlinarith
              exact le_of_mul_le_mul_right hle hDP
            refine ⟨m, hmle, ?_⟩
            intro T' hT' S'
            exact (hmax (S', T') (Finset.mem_product.mpr ⟨Finset.mem_univ _, hT'⟩)).trans hzP
