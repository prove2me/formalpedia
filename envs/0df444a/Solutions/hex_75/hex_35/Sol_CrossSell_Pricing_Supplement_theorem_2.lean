-- Prove2me | solution 1 for CrossSell.Pricing.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:24:05.197803+00:00
-- url     : https://prove2.me/submissions/829db26d-4938-499d-af89-27aac74aacd2

import Mathlib
import Definitions.hex_d7.hex_b0.Def_CrossSell_Pricing_Supplement_PricingPolicy

open CrossSell
open CrossSell.Pricing
open CrossSell.Pricing.Supplement

theorem solution {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (S : Finset ι) (T : Option ι → Finset κ) (u c : ι → ℝ) (s : κ → ℝ)
    (v : Option ι → κ → ℝ) (p : ι → ℝ) (r : κ → ℝ)
    (hdisjoint : DisjointSecondary S T)
    (hopt : ∀ p' r', profit S T u c s v p' r' ≤ profit S T u c s v p r) :
    ∀ i ∈ S, ∀ l ∈ T (some i), ∀ j ∈ S, ∀ k ∈ T (some j),
      p i - c i + r l - s l = p j - c j + r k - s k := by
        classical
        have key : ∀ (N0 D0 σ w x0 : ℝ), 0 < D0 →
            (∀ x, (N0 + (x - σ) * Real.exp (w - x)) / (D0 + Real.exp (w - x)) ≤
              (N0 + (x0 - σ) * Real.exp (w - x0)) / (D0 + Real.exp (w - x0))) →
            x0 - σ = 1 + (N0 + (x0 - σ) * Real.exp (w - x0)) / (D0 + Real.exp (w - x0)) := by
          intro N0 D0 σ w x0 hD0 hmax
          have hpos : ∀ x, 0 < D0 + Real.exp (w - x) := fun x => by positivity
          have hx : ∀ x, N0 + (x - σ) * Real.exp (w - x) ≤
              (N0 + (x0 - σ) * Real.exp (w - x0)) / (D0 + Real.exp (w - x0)) * (D0 + Real.exp (w - x)) :=
            fun x => by
              have := hmax x
              rwa [div_le_iff₀ (hpos x)] at this
          generalize hFdef : (N0 + (x0 - σ) * Real.exp (w - x0)) / (D0 + Real.exp (w - x0)) = F at hx ⊢
          have hF : F * (D0 + Real.exp (w - x0)) = N0 + (x0 - σ) * Real.exp (w - x0) := by
            rw [← hFdef]; field_simp [(hpos x0).ne']
          by_contra hne
          have hy : x0 - (F + σ) - 1 ≠ 0 := by intro h; apply hne; linarith
          have hexp := Real.add_one_lt_exp hy
          have h1 := hx (F + σ + 1)
          have hE : Real.exp (w - (F + σ + 1)) = Real.exp (w - x0) * Real.exp (x0 - (F + σ) - 1) := by
            rw [← Real.exp_add]; congr 1; ring
          have hE0 : 0 < Real.exp (w - x0) := Real.exp_pos _
          have h2 := mul_lt_mul_of_pos_left hexp hE0
          rw [hE] at h1
          nlinarith
        have hform : ∀ p' r', profit S T u c s v p' r' =
            (∑ j ∈ S, (p' j - c j + secProfit T s v r' (some j)) * Real.exp (u j - p' j)
              + secProfit T s v r' none) / mainDenom S u p' := by
          intro p' r'
          have hD : 0 < mainDenom S u p' := by unfold mainDenom; positivity
          rw [eq_div_iff hD.ne']
          unfold profit
          rw [Finset.sum_insertNone, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          simp only [add_mul, Finset.sum_add_distrib]
          have h1 : ∑ j ∈ S, (p' j - c j) * mainProb S u p' (some j) * mainDenom S u p'
              = ∑ j ∈ S, (p' j - c j) * Real.exp (u j - p' j) := by
            apply Finset.sum_congr rfl; intro j _; simp only [mainProb]; field_simp
          have h2 : ∑ l ∈ T none, (r' l - s l) * mainProb S u p' none * secProb T v r' none l
              * mainDenom S u p' = secProfit T s v r' none := by
            simp only [secProfit, mainProb]; apply Finset.sum_congr rfl; intro l _; field_simp
          have h3 : ∑ j ∈ S, (∑ l ∈ T (some j), (r' l - s l) * mainProb S u p' (some j)
              * secProb T v r' (some j) l) * mainDenom S u p'
              = ∑ j ∈ S, secProfit T s v r' (some j) * Real.exp (u j - p' j) := by
            apply Finset.sum_congr rfl; intro j _
            simp only [secProfit, mainProb, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro l _; field_simp
          rw [h1, h2, h3]; ring
        have hloc : ∀ (o : Option ι) (r1 r2 : κ → ℝ), (∀ k ∈ T o, r1 k = r2 k) →
            secProfit T s v r1 o = secProfit T s v r2 o := by
          intro o r1 r2 h
          unfold secProfit secProb
          have hden : ∑ k ∈ T o, Real.exp (v o k - r1 k) = ∑ k ∈ T o, Real.exp (v o k - r2 k) :=
            Finset.sum_congr rfl (fun k hk => by rw [h k hk])
          rw [hden]
          apply Finset.sum_congr rfl; intro k hk; rw [h k hk]
        have hP : ∀ i ∈ S, p i - c i + secProfit T s v r (some i) = 1 + profit S T u c s v p r := by
          intro i hi
          have hdec : ∃ K D0 : ℝ, 0 < D0 ∧ ∀ x, profit S T u c s v (Function.update p i x) r =
              (K + (x - (c i - secProfit T s v r (some i))) * Real.exp (u i - x)) /
                (D0 + Real.exp (u i - x)) := by
            refine ⟨∑ j ∈ S.erase i, (p j - c j + secProfit T s v r (some j)) * Real.exp (u j - p j)
              + secProfit T s v r none, 1 + ∑ j ∈ S.erase i, Real.exp (u j - p j), by positivity, ?_⟩
            intro x
            rw [hform, mainDenom, ← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase S _ hi]
            have hS1 : ∑ j ∈ S.erase i, (Function.update p i x j - c j + secProfit T s v r (some j))
                * Real.exp (u j - Function.update p i x j)
                = ∑ j ∈ S.erase i, (p j - c j + secProfit T s v r (some j)) * Real.exp (u j - p j) :=
              Finset.sum_congr rfl (fun j hj => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
            have hS2 : ∑ j ∈ S.erase i, Real.exp (u j - Function.update p i x j)
                = ∑ j ∈ S.erase i, Real.exp (u j - p j) :=
              Finset.sum_congr rfl (fun j hj => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
            rw [hS1, hS2, Function.update_self]
            congr 1 <;> ring
          obtain ⟨K, D0, hD0, hdec⟩ := hdec
          have hmax : ∀ x, (K + (x - (c i - secProfit T s v r (some i))) * Real.exp (u i - x)) /
                (D0 + Real.exp (u i - x)) ≤
              (K + (p i - (c i - secProfit T s v r (some i))) * Real.exp (u i - p i)) /
                (D0 + Real.exp (u i - p i)) := by
            intro x
            rw [← hdec x, ← hdec (p i), Function.update_eq_self]
            exact hopt _ _
          have := key _ _ _ _ _ hD0 hmax
          rw [← hdec (p i), Function.update_eq_self] at this
          linarith
        have hR : ∀ i ∈ S, ∀ l ∈ T (some i), r l - s l = 1 + secProfit T s v r (some i) := by
          intro i hi l hl
          have hnot : ∀ o ∈ S.insertNone, o ≠ some i → l ∉ T o := by
            intro o ho hne
            have hd := hdisjoint (some i) (Finset.some_mem_insertNone.mpr hi) o ho (Ne.symm hne)
            exact Finset.disjoint_left.mp hd hl
          have hr' : ∀ x, profit S T u c s v p (Function.update r l x) =
              ((p i - c i + secProfit T s v (Function.update r l x) (some i)) * Real.exp (u i - p i)
                + (∑ j ∈ S.erase i, (p j - c j + secProfit T s v r (some j)) * Real.exp (u j - p j)
                + secProfit T s v r none)) / mainDenom S u p := by
            intro x
            rw [hform, ← Finset.add_sum_erase S _ hi]
            have hS1 : ∑ j ∈ S.erase i, (p j - c j + secProfit T s v (Function.update r l x) (some j))
                * Real.exp (u j - p j)
                = ∑ j ∈ S.erase i, (p j - c j + secProfit T s v r (some j)) * Real.exp (u j - p j) := by
              apply Finset.sum_congr rfl; intro j hj
              rw [hloc (some j) (Function.update r l x) r]
              intro k hk
              have hkl : k ≠ l := by
                intro hkl; subst hkl
                exact hnot (some j) (Finset.some_mem_insertNone.mpr (Finset.mem_of_mem_erase hj))
                  (by simpa using Finset.ne_of_mem_erase hj) hk
              rw [Function.update_of_ne hkl]
            have hS2 : secProfit T s v (Function.update r l x) none = secProfit T s v r none := by
              apply hloc; intro k hk
              have hkl : k ≠ l := by
                intro hkl; subst hkl
                exact hnot none Finset.none_mem_insertNone (by simp) hk
              rw [Function.update_of_ne hkl]
            rw [hS1, hS2]; ring
          have hdecS : ∃ N0 D0 : ℝ, 0 < D0 ∧ ∀ x,
              secProfit T s v (Function.update r l x) (some i) =
                (N0 + (x - s l) * Real.exp (v (some i) l - x)) / (D0 + Real.exp (v (some i) l - x)) := by
            refine ⟨∑ k ∈ (T (some i)).erase l, (r k - s k) * Real.exp (v (some i) k - r k),
              1 + ∑ k ∈ (T (some i)).erase l, Real.exp (v (some i) k - r k), by positivity, ?_⟩
            intro x
            unfold secProfit secProb
            simp_rw [← mul_div_assoc]
            rw [← Finset.sum_div, ← Finset.add_sum_erase _ _ hl, ← Finset.add_sum_erase _ _ hl]
            have hS1 : ∑ k ∈ (T (some i)).erase l, (Function.update r l x k - s k)
                * Real.exp (v (some i) k - Function.update r l x k)
                = ∑ k ∈ (T (some i)).erase l, (r k - s k) * Real.exp (v (some i) k - r k) :=
              Finset.sum_congr rfl (fun k hk => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
            have hS2 : ∑ k ∈ (T (some i)).erase l, Real.exp (v (some i) k - Function.update r l x k)
                = ∑ k ∈ (T (some i)).erase l, Real.exp (v (some i) k - r k) :=
              Finset.sum_congr rfl (fun k hk => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
            rw [hS1, hS2, Function.update_self]
            congr 1 <;> ring
          obtain ⟨N0, D0, hD0, hdecS⟩ := hdecS
          have hDp : 0 < mainDenom S u p := by unfold mainDenom; positivity
          have he : 0 < Real.exp (u i - p i) := Real.exp_pos _
          have ht : ∀ x, secProfit T s v (Function.update r l x) (some i) ≤
              secProfit T s v r (some i) := by
            intro x
            have h := hopt p (Function.update r l x)
            have e := hr' (r l)
            rw [Function.update_eq_self] at e
            rw [hr' x, e, div_le_div_iff_of_pos_right hDp] at h
            have h2 : secProfit T s v (Function.update r l x) (some i) * Real.exp (u i - p i) ≤
                secProfit T s v r (some i) * Real.exp (u i - p i) := by linarith
            exact le_of_mul_le_mul_right h2 he
          have hmax : ∀ x, (N0 + (x - s l) * Real.exp (v (some i) l - x)) /
                (D0 + Real.exp (v (some i) l - x)) ≤
              (N0 + (r l - s l) * Real.exp (v (some i) l - r l)) /
                (D0 + Real.exp (v (some i) l - r l)) := by
            intro x
            rw [← hdecS x, ← hdecS (r l), Function.update_eq_self]
            exact ht x
          have := key _ _ _ _ _ hD0 hmax
          rw [← hdecS (r l), Function.update_eq_self] at this
          exact this
        intro i hi l hl j hj k hk
        have h1 := hP i hi
        have h2 := hP j hj
        have h3 := hR i hi l hl
        have h4 := hR j hj k hk
        linarith
