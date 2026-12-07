-- Prove2me | solution 1 for RiskBalancingMNL.Supplement.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:18:07.355759+00:00
-- url     : https://prove2.me/submissions/87c5e227-398f-4b67-864b-a4cf1de555b1

import Mathlib
import Definitions.hex_56.hex_20.Def_RiskBalancingMNL_Supplement_AsymParams

open RiskBalancingMNL
open RiskBalancingMNL.Supplement

/-- **Lemma 5**, Li & Webster, *Optimizing Risk-balancing Return under Discrete Choice Models*,
SSRN 3959428 (PDF of 2021-11-14), §5.1, p.15: `θ ≥ [(1/λ − 1)π]² ≥ 0`.

Stated at every optimal markup vector `m` of problem (6) for `λ ∈ (0, 1)`, with `π` and `θ`
evaluated at `m`.

**Formalization Note** `θ` is the printed expression of p.15 (`AsymParams.theta`). Assumption 1 is
not assumed. `λ > 0` because `θ` contains `π/λ`. -/
theorem solution {n : ℕ} (P : AsymParams n) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (m : Fin n → ℝ) (hm : P.IsOptimal lam m) :
    ((1 / lam - 1) * P.profit m) ^ 2 ≤ P.theta lam m ∧ 0 ≤ ((1 / lam - 1) * P.profit m) ^ 2 := by
      refine ⟨?_, sq_nonneg _⟩
      set e := P.attraction m with he_def
      have he : ∀ j, 0 < e j := fun j => Real.exp_pos _
      have hb := P.hb
      set E := ∑ j, e j with hE
      have hE0 : 0 ≤ E := Finset.sum_nonneg (fun j _ => (he j).le)
      set A := ∑ j, m j * e j with hA
      set B := ∑ j, e j / P.bHat j with hB
      set C := ∑ j, m j ^ 2 * e j with hC
      set D := ∑ j, m j * e j / P.bHat j with hD
      set F := ∑ j, e j / P.bHat j ^ 2 with hF
      have hB0 : 0 ≤ B := Finset.sum_nonneg (fun j _ => (div_pos (he j) (hb j)).le)
      let h : ℝ → ℝ := fun t => Real.exp (-t) / (E * Real.exp (-t) + 1)
      have hpos : ∀ t, 0 < E * Real.exp (-t) + 1 := fun t => by positivity
      have hhpos : ∀ t, 0 < h t := fun t => div_pos (Real.exp_pos _) (hpos t)
      let mm : ℝ → Fin n → ℝ := fun t j => m j + t / P.bHat j
      have hatt : ∀ t j, P.attraction (mm t) j = e j * Real.exp (-t) := by
        intro t j
        simp only [he_def, AsymParams.attraction, mm, ← Real.exp_add]
        congr 1
        have := (hb j).ne'
        field_simp
        ring
      have hshare : ∀ t j, P.share (mm t) j = e j * h t := by
        intro t j
        simp only [AsymParams.share, FlagshipMEA.Monopoly.logitShare, hatt, h]
        rw [← Finset.sum_mul]
        ring
      have hprof : ∀ t, P.profit (mm t) = (A + t * B) * h t := by
        intro t
        simp only [AsymParams.profit, hshare, hA, hB, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [mm]
        have := (hb j).ne'
        field_simp
      have hspread : ∀ t, P.spread (mm t) = (C + 2 * t * D + t ^ 2 * F) * h t := by
        intro t
        simp only [AsymParams.spread, hshare, hC, hD, hF, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [mm]
        have := (hb j).ne'
        field_simp
        ring
      have hmm0 : mm 0 = m := by funext j; simp [mm]
      have hh0 : h 0 = 1 / (E + 1) := by simp [h]
      set q := 1 / (E + 1) with hq
      have hq0 : 0 < q := by positivity
      have hprof0 : P.profit m = A * q := by rw [← hmm0, hprof, hh0]; ring
      have hspread0 : P.spread m = C * q := by rw [← hmm0, hspread, hh0]; ring
      have hA0 : 0 ≤ A := by
        have := hm.1
        unfold AsymParams.Feasible at this
        rw [hprof0] at this
        exact nonneg_of_mul_nonneg_left this hq0
      let φ : ℝ → ℝ := fun t => ((A + t * B) * h t) ^ 2 - lam * ((C + 2 * t * D + t ^ 2 * F) * h t)
      have hφle : ∀ t, 0 ≤ t → φ t ≤ φ 0 := by
        intro t ht
        have h1 := hm.2 (mm t) (by
          unfold AsymParams.Feasible
          rw [hprof]
          exact mul_nonneg (by positivity) (hhpos t).le)
        unfold AsymParams.objective at h1
        rw [hprof, hspread, ← hmm0, hprof, hspread] at h1
        simpa [φ] using h1
      -- derivative
      have hs : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
        have := (hasDerivAt_neg (0:ℝ)).exp
        simpa using this
      have hh : HasDerivAt h (-q ^ 2) 0 := by
        have := hs.div ((hs.const_mul E).add_const 1) (by simp; positivity)
        refine this.congr_deriv ?_
        simp only [neg_zero, Real.exp_zero]
        rw [hq]
        field_simp
        ring
      have hlin1 : HasDerivAt (fun t : ℝ => A + t * B) B 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const B).const_add A
      have hlin2 : HasDerivAt (fun t : ℝ => C + 2 * t * D + t ^ 2 * F) (2 * D) 0 := by
        have h1 := (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const D).const_add C
        have h2 := ((hasDerivAt_pow 2 (0:ℝ)).mul_const F)
        have := h1.add h2
        refine this.congr_deriv ?_
        simp
      set φ' := 2 * (A * q) * (B * q + A * (-q ^ 2)) - lam * (2 * D * q + C * (-q ^ 2)) with hφ'
      have hφ : HasDerivAt φ φ' 0 := by
        have := ((hlin1.mul hh).pow 2).sub ((hlin2.mul hh).const_mul lam)
        refine this.congr_deriv ?_
        simp only [φ', Pi.mul_apply, hh0]
        push_cast
        ring
      have hφ'le : φ' ≤ 0 := by
        have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi (0:ℝ)) (by simp)).1 hφ.hasDerivWithinAt
        refine le_of_tendsto ht ?_
        filter_upwards [self_mem_nhdsWithin] with t (htt : 0 < t)
        rw [slope_def_field]
        have := hφle t htt.le
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      -- theta
      have hnp : P.noPurchase m = q := by
        simp only [AsymParams.noPurchase, hq]; rw [add_comm]
      have hsh : ∀ i, P.share m i = e i * q := by
        intro i; rw [← hmm0, hshare, hh0]
      have htheta : P.theta lam m = (P.profit m / lam) ^ 2 + 2 * (D - P.profit m / lam * B) := by
        unfold AsymParams.theta
        congr 2
        rw [hD, hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hnp, hsh]
        have := (hb j).ne'
        have := hq0.ne'
        field_simp
      -- Cauchy-Schwarz
      have hC0 : 0 ≤ C := Finset.sum_nonneg (fun j _ => by have := he j; positivity)
      have hCS : A ^ 2 ≤ C * E := by
        have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ) (r := fun j => m j * e j)
          (f := fun j => m j ^ 2 * e j) (g := e) (fun j _ => by have := he j; positivity)
          (fun j _ => (he j).le) (fun j _ => by ring_nf; rfl)
        simpa [hA, hC, hE] using this
      have hgπ : (P.profit m) ^ 2 ≤ P.spread m := by
        rw [hprof0, hspread0]
        have hqE : q * (E + 1) = 1 := by rw [hq]; field_simp
        have : A ^ 2 * q ≤ C := by
          have : A ^ 2 ≤ C * (E + 1) := by nlinarith [hC0]
          calc A ^ 2 * q ≤ C * (E + 1) * q := by gcongr
            _ = C := by rw [mul_assoc, mul_comm (E+1), hqE, mul_one]
        nlinarith
      rw [htheta]
      set π := P.profit m
      set g := P.spread m
      have key : 2 * π * (B - π) ≤ lam * (2 * D - g) := by
        have : q * (2 * π * (B - π) - lam * (2 * D - g)) ≤ 0 := by
          rw [hprof0, hspread0] at *
          have := hφ'le
          rw [hφ'] at this
          nlinarith
        have := (mul_nonpos_iff.1 this)
        rcases this with ⟨h1, h2⟩ | ⟨h1, _⟩
        · linarith
        · linarith
      have hl : lam ≠ 0 := hlam0.ne'
      have : 0 ≤ (π / lam) ^ 2 + 2 * (D - π / lam * B) - ((1 / lam - 1) * π) ^ 2 := by
        have e1 : (π / lam) ^ 2 + 2 * (D - π / lam * B) - ((1 / lam - 1) * π) ^ 2
            = (lam * (2 * D) - 2 * π * B + 2 * π ^ 2 - lam * π ^ 2) / lam := by
          field_simp; ring
        rw [e1]
        apply div_nonneg _ hlam0.le
        nlinarith
      linarith
