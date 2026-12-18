-- Prove2me | solution 1 for MeasSmoothPA.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:11:45.282615+00:00
-- url     : https://prove2.me/submissions/af67f798-8b59-4651-8068-3a1325420246

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences

open Matrix
open scoped Kronecker ComplexOrder ENNReal

open MeasSmoothPA

namespace L9

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem trace_eq_sum_col {ι : Type*} [Fintype ι] [DecidableEq ι] (U M : Matrix ι ι ℂ) (hU : star U * U = 1)
    (hU' : U * star U = 1) :
    M.trace = ∑ i, star (fun k => U k i) ⬝ᵥ (M *ᵥ fun k => U k i) := by
  have h1 : M.trace = (star U * M * U).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hU', Matrix.mul_one]
  rw [h1, Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.star_apply, dotProduct, Pi.star_apply,
    Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  ring

theorem trace_psd_mul_nonneg (Y P : Matrix d d ℂ) (hY : Y.PosSemidef) (hP : P.PosSemidef) :
    0 ≤ (Y * P).trace.re := by
  set hPh := hP.1
  set U := (hPh.eigenvectorUnitary : Matrix d d ℂ)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  rw [trace_eq_sum_col U (Y * P) hUU hUU', Complex.re_sum]
  refine Finset.sum_nonneg (fun i _ => ?_)
  have hc : (fun k => U k i) = ⇑(hPh.eigenvectorBasis i) := by funext k; simp [U]
  rw [← Matrix.mulVec_mulVec, hc, hPh.mulVec_eigenvectorBasis, Matrix.mulVec_smul, dotProduct_smul]
  rw [← hc]
  have h1 := hY.dotProduct_mulVec_nonneg (fun k => U k i)
  have h2 := hP.eigenvalues_nonneg i
  rw [Complex.real_smul, Complex.re_ofReal_mul]
  exact mul_nonneg h2 (Complex.nonneg_iff.mp h1).1

theorem coord_le_cPlusNorm {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ cPlusNorm v := by
  unfold cPlusNorm
  have hsplit : ∑ x, |v x| = |v i| + ∑ x ∈ Finset.univ.erase i, |v x| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsplit2 : ∑ x, v x = v i + ∑ x ∈ Finset.univ.erase i, v x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h3 : |∑ x ∈ Finset.univ.erase i, v x| ≤ ∑ x ∈ Finset.univ.erase i, |v x| :=
    Finset.abs_sum_le_sum_abs _ _
  rw [hsplit, hsplit2]
  have h4 : |v i| ≤ |v i + ∑ x ∈ Finset.univ.erase i, v x| + |∑ x ∈ Finset.univ.erase i, v x| := by
    have := abs_sub_le (v i + ∑ x ∈ Finset.univ.erase i, v x) 0 (∑ x ∈ Finset.univ.erase i, v x)
    have e : v i = (v i + ∑ x ∈ Finset.univ.erase i, v x) - ∑ x ∈ Finset.univ.erase i, v x := by ring
    calc |v i| = |(v i + ∑ x ∈ Finset.univ.erase i, v x) - ∑ x ∈ Finset.univ.erase i, v x| := by rw [← e]
      _ ≤ |v i + ∑ x ∈ Finset.univ.erase i, v x| + |∑ x ∈ Finset.univ.erase i, v x| := abs_sub _ _
  linarith

theorem povm_sum (ρ : Matrix d d ℂ) {n : ℕ} (M : Fin n → Matrix d d ℂ) (hM : IsPOVM M) :
    ∑ i, (M i * ρ).trace.re = ρ.trace.re := by
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hM.2, Matrix.one_mul]

theorem cD_two {ι : Type*} [Fintype ι] (p q : ι → ℝ) : cD 2 p q = ENNReal.log (cQ 2 p q) := by
  unfold cD
  norm_num


section Cl
variable {ι : Type*} [Fintype ι]

theorem posPart_le_cPlusNorm (v : ι → ℝ) : ∑ i, max (v i) 0 ≤ cPlusNorm v := by
  unfold cPlusNorm
  have h : ∀ i, max (v i) 0 = (v i + |v i|) / 2 := by
    intro i
    rcases le_total 0 (v i) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  simp only [h]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have := le_abs_self (∑ i, v i)
  linarith

theorem cQ_top_of (x q : ι → ℝ) (i : ι) (hx : x i ≠ 0) (hq : q i = 0) : cQ 2 x q = ⊤ := by
  unfold cQ
  rw [ENNReal.sum_eq_top]
  exact ⟨i, Finset.mem_univ _, by rw [if_neg hx, if_pos hq, if_pos (by norm_num)]⟩


theorem cQ2_eq' (x q : ι → ℝ) (hq : ∀ x, 0 ≤ q x) (hxq : ∀ i, q i = 0 → x i = 0) :
    cQ 2 x q = ENNReal.ofReal (∑ i, if q i = 0 then 0 else x i ^ 2 / q i) := by
  have hnn : ∀ i, 0 ≤ (if q i = 0 then 0 else x i ^ 2 / q i) := by
    intro i; split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (hq i)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn i)]
  unfold cQ
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hxi : x i = 0
  · rw [if_pos hxi]; split_ifs <;> simp [hxi]
  · have hqi : q i ≠ 0 := fun h => hxi (hxq i h)
    rw [if_neg hxi, if_neg hqi, if_neg hqi, show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
      Real.rpow_two, div_eq_mul_inv]

theorem cPlusNorm_add (u v : ι → ℝ) : cPlusNorm (u + v) ≤ cPlusNorm u + cPlusNorm v := by
  unfold cPlusNorm
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  have h1 := abs_add_le (∑ x, u x) (∑ x, v x)
  have h2 : ∑ x, |u x + v x| ≤ ∑ x, |u x| + ∑ x, |v x| := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum (fun x _ => abs_add_le _ _)
  linarith

theorem cPlusNorm_nonneg_eq (v : ι → ℝ) (hv : ∀ x, 0 ≤ v x) : cPlusNorm v = ∑ x, v x := by
  unfold cPlusNorm
  rw [Finset.sum_congr rfl (fun x _ => abs_of_nonneg (hv x)), abs_of_nonneg (Finset.sum_nonneg (fun x _ => hv x))]
  ring

theorem cDmax_le_of (x q : ι → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) (h : ∀ y, x y ≤ lam * q y) :
    cDmax x q ≤ ENNReal.log (ENNReal.ofReal lam) := by
  unfold cDmax
  apply ENNReal.log_le_log
  have := iInf₂_le (f := fun (l : NNReal) (_ : ∀ y, x y ≤ (l : ℝ) * q y) => (l : ℝ≥0∞)) ⟨lam, hlam⟩ h
  refine this.trans (le_of_eq ?_)
  rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hlam]
  rfl

/-- (66), first inequality, classical form -/
theorem c66a (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 ≤ q x) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    cD2T ε p q + ((Real.log (1 / (1 - ε)) : ℝ) : EReal) ≤ cDmaxT ε p q := by
  unfold cDmaxT cSmoothInf
  refine le_iInf₂ (fun p' hp' => ?_)
  set A := cD2T ε p q + ((Real.log (1 / (1 - ε)) : ℝ) : EReal) with hA
  suffices H : ∀ lam : NNReal, (∀ x, p' x ≤ (lam : ℝ) * q x) → A ≤ ENNReal.log (lam : ℝ≥0∞) by
    unfold cDmax
    calc A = ENNReal.log (EReal.exp A) := (EReal.log_exp A).symm
      _ ≤ _ := by
        apply ENNReal.log_le_log
        refine le_iInf₂ (fun lam hlam => ?_)
        rw [← ENNReal.log_le_log_iff, EReal.log_exp]
        exact H lam hlam
  intro lam hlam
  set s := ∑ x, min (p' x) (p x) with hsdef
  have hs : 1 - ε ≤ s := by
    have h1 : ∑ x, max ((p - p') x) 0 ≤ ε := (posPart_le_cPlusNorm _).trans hp'.2.2
    have h2 : ∀ x, max ((p - p') x) 0 = p x - min (p' x) (p x) := by
      intro x; simp only [Pi.sub_apply]
      rcases le_total (p' x) (p x) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    simp only [h2, Finset.sum_sub_distrib, hp1] at h1
    linarith
  have hspos : 0 < s := by linarith
  set c := (1 - ε) / s with hcdef
  have hc0 : 0 < c := div_pos (by linarith) hspos
  have hc1 : c ≤ 1 := by rw [hcdef, div_le_one hspos]; exact hs
  set p'' : ι → ℝ := fun x => c * min (p' x) (p x) with hp''def
  have hmin0 : ∀ x, 0 ≤ min (p' x) (p x) := fun x => le_min (hp'.1 x) (hp x)
  have hp''0 : ∀ x, 0 ≤ p'' x := fun x => mul_nonneg hc0.le (hmin0 x)
  have hp''le : ∀ x, p'' x ≤ min (p' x) (p x) := fun x => by
    have := hmin0 x; simp only [hp''def]; nlinarith
  have hsum'' : ∑ x, p'' x = 1 - ε := by
    simp only [hp''def]; rw [← Finset.mul_sum, ← hsdef, hcdef]; field_simp
  have hmem : p'' ∈ smoothSet ε p := by
    refine ⟨hp''0, by linarith, ?_⟩
    rw [cPlusNorm_nonneg_eq _ (fun x => by simp only [Pi.sub_apply]; linarith [hp''le x, min_le_right (p' x) (p x)])]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hp1, hsum'']
    linarith
  have hlampos : 0 < (lam : ℝ) := by
    rcases eq_or_lt_of_le (NNReal.coe_nonneg lam) with h | h
    · exfalso
      have h' : (lam : ℝ) = 0 := h.symm
      have : ∀ x, p' x = 0 := fun x => by
        have := hlam x; rw [h', zero_mul] at this; linarith [hp'.1 x]
      have : s = 0 := by
        simp only [hsdef, this]
        exact Finset.sum_eq_zero (fun x _ => min_eq_left (hp x))
      linarith
    · exact h
  have hcQ : cQ 2 p'' q ≤ ENNReal.ofReal ((lam : ℝ) * (1 - ε)) := by
    rw [← hsum'', Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (NNReal.coe_nonneg lam) (hp''0 x))]
    unfold cQ
    refine Finset.sum_le_sum (fun x _ => ?_)
    split_ifs with h1 h2 h3
    · exact zero_le
    · exfalso
      have hpos : 0 < p'' x := lt_of_le_of_ne (hp''0 x) (Ne.symm h1)
      have : 0 < p' x := lt_of_lt_of_le hpos ((hp''le x).trans (min_le_left _ _))
      have := hlam x; rw [h2, mul_zero] at this; linarith
    · exfalso; norm_num at *
    · apply ENNReal.ofReal_le_ofReal
      have hqpos : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm h2)
      rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two, ← div_eq_mul_inv,
        div_le_iff₀ hqpos]
      have hb : p'' x ≤ (lam : ℝ) * q x := (hp''le x).trans ((min_le_left _ _).trans (hlam x))
      nlinarith [hp''0 x]
  have h1 : cD2T ε p q ≤ ((Real.log ((lam : ℝ) * (1 - ε)) : ℝ) : EReal) := by
    have : cD2T ε p q ≤ cD 2 p'' q := by unfold cD2T cSmoothInf; exact iInf₂_le _ hmem
    refine this.trans ?_
    rw [cD_two, ← ENNReal.log_ofReal_of_pos (mul_pos hlampos (by linarith))]
    exact ENNReal.log_le_log hcQ
  have e : Real.log ((lam : ℝ) * (1 - ε)) + Real.log (1 / (1 - ε)) = Real.log (lam : ℝ) := by
    rw [Real.log_mul hlampos.ne' (by linarith), one_div, Real.log_inv]; ring
  calc A ≤ ((Real.log ((lam : ℝ) * (1 - ε)) : ℝ) : EReal) + ((Real.log (1 / (1 - ε)) : ℝ) : EReal) :=
        add_le_add h1 le_rfl
    _ = ((Real.log (lam : ℝ) : ℝ) : EReal) := by rw [← EReal.coe_add, e]
    _ = ENNReal.log (lam : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.log_ofReal_of_pos hlampos]

theorem quad_ineq (P δ : ℝ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ * P - (1 - δ) * P ^ 2 ≤ δ ^ 2 := by
  rcases le_or_gt δ (3 / 4) with h | h
  · nlinarith [sq_nonneg (2 * (1 - δ) * P - δ), sq_nonneg P]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hP1) hP0, mul_nonneg (sub_nonneg.mpr hP1) (sub_nonneg.mpr hP1)]

/-- (68), classical form -/
theorem c68 (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 ≤ q x) (ε δ : ℝ)
    (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (p' : ι → ℝ) (hp' : p' ∈ smoothSet ε p) :
    cDmaxT (ε + δ) p q ≤ cD 2 p' q + ((Real.log ((1 - δ) / δ) : ℝ) : EReal) := by
  rw [cD_two]
  by_cases hbad : ∃ x, p' x ≠ 0 ∧ q x = 0
  · obtain ⟨x, h1, h2⟩ := hbad
    rw [cQ_top_of p' q x h1 h2, ENNReal.log_top, EReal.top_add_coe]; exact le_top
  · push_neg at hbad
    have hbad' : ∀ x, q x = 0 → p' x = 0 := fun x hqx => by
      by_contra h; exact absurd hqx (hbad x h)
    set Qv := ∑ x, (if q x = 0 then 0 else p' x ^ 2 / q x) with hQv
    rw [cQ2_eq' p' q hq hbad']
    have hterm0 : ∀ x, 0 ≤ (if q x = 0 then 0 else p' x ^ 2 / q x) := by
      intro x; split_ifs
      · exact le_rfl
      · exact div_nonneg (sq_nonneg _) (hq x)
    have hQpos : 0 < Qv := by
      rcases eq_or_lt_of_le (Finset.sum_nonneg (fun x _ => hterm0 x)) with h | h
      · exfalso
        have hz : ∀ x, p' x = 0 := by
          intro x
          by_cases hqx : q x = 0
          · exact hbad' x hqx
          · have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hterm0 x)).mp h.symm x (Finset.mem_univ _)
            rw [if_neg hqx] at this
            have hqpos : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm hqx)
            have : p' x ^ 2 = 0 := by
              rcases (div_eq_zero_iff.mp this) with h2 | h2
              · exact h2
              · exact absurd h2 hqx
            exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
        have h2 := hp'.2.2
        have : p - p' = p := by funext x; simp [hz x]
        rw [this, cPlusNorm_nonneg_eq _ hp, hp1] at h2
        linarith
      · exact h
    set lam := Qv * ((1 - δ) / δ) with hlam
    have hlampos : 0 < lam := mul_pos hQpos (div_pos (by linarith) hδ0)
    set p'' : ι → ℝ := fun x => min (p' x) (lam * q x) with hp''def
    -- the excess mass above `lam * q` is at most `δ`
    have hexcess : ∑ x, max (p' x - lam * q x) 0 ≤ δ := by
      set B := Finset.univ.filter (fun x => lam * q x < p' x) with hB
      have hsplit : ∑ x, max (p' x - lam * q x) 0 = ∑ x ∈ B, (p' x - lam * q x) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        split_ifs with h
        · exact max_eq_left (by linarith)
        · exact max_eq_right (by linarith)
      rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
      set P := ∑ x ∈ B, p' x
      set Qb := ∑ x ∈ B, q x
      have hP0 : 0 ≤ P := Finset.sum_nonneg (fun x _ => hp'.1 x)
      have hP1 : P ≤ 1 := by
        calc P ≤ ∑ x, p' x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun x _ _ => hp'.1 x)
          _ ≤ 1 := hp'.2.1
      have hBq : ∀ x ∈ B, 0 < q x := by
        intro x hx
        rw [hB, Finset.mem_filter] at hx
        have h1 : 0 < p' x := lt_of_le_of_lt (mul_nonneg hlampos.le (hq x)) hx.2
        exact lt_of_le_of_ne (hq x) (fun h => absurd (hbad' x h.symm) (ne_of_gt h1))
      have hCS : P ^ 2 ≤ Qv * Qb := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq B (fun x => p' x / Real.sqrt (q x)) (fun x => Real.sqrt (q x))
        have e1 : ∑ x ∈ B, p' x / Real.sqrt (q x) * Real.sqrt (q x) = P :=
          Finset.sum_congr rfl (fun x hx => by
            rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hBq x hx)).ne'])
        have e2 : ∑ x ∈ B, (p' x / Real.sqrt (q x)) ^ 2 ≤ Qv := by
          calc ∑ x ∈ B, (p' x / Real.sqrt (q x)) ^ 2 = ∑ x ∈ B, (if q x = 0 then 0 else p' x ^ 2 / q x) :=
                Finset.sum_congr rfl (fun x hx => by
                  rw [if_neg (hBq x hx).ne', div_pow, Real.sq_sqrt (hBq x hx).le])
            _ ≤ Qv := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun x _ _ => hterm0 x)
        have e3 : ∑ x ∈ B, Real.sqrt (q x) ^ 2 = Qb :=
          Finset.sum_congr rfl (fun x hx => Real.sq_sqrt (hBq x hx).le)
        rw [e1, e3] at h
        have hQb0 : 0 ≤ Qb := Finset.sum_nonneg (fun x hx => (hBq x hx).le)
        nlinarith
      have hq_ineq := quad_ineq P δ hP0 hP1 hδ0 hδ1
      -- P - lam * Qb ≤ δ
      have h1 : lam * Qb * δ ≥ (1 - δ) * P ^ 2 := by
        have : lam * Qb * δ = (1 - δ) * (Qv * Qb) := by
          rw [hlam]; field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left hCS (by linarith)
      nlinarith
    have hp''0 : ∀ x, 0 ≤ p'' x := fun x => le_min (hp'.1 x) (mul_nonneg hlampos.le (hq x))
    have hmem : p'' ∈ smoothSet (ε + δ) p := by
      refine ⟨hp''0, ?_, ?_⟩
      · calc ∑ x, p'' x ≤ ∑ x, p' x := Finset.sum_le_sum (fun x _ => min_le_left _ _)
          _ ≤ 1 := hp'.2.1
      · have hdec : p - p'' = (p - p') + (p' - p'') := by funext x; simp
        rw [hdec]
        refine (cPlusNorm_add _ _).trans ?_
        have hnn : ∀ x, 0 ≤ (p' - p'') x := fun x => by simp only [Pi.sub_apply]; linarith [min_le_left (p' x) (lam * q x)]
        rw [cPlusNorm_nonneg_eq _ hnn]
        have : ∀ x, (p' - p'') x = max (p' x - lam * q x) 0 := by
          intro x; simp only [Pi.sub_apply, hp''def]
          rcases le_total (p' x) (lam * q x) with h | h
          · rw [min_eq_left h, max_eq_right (by linarith)]; ring
          · rw [min_eq_right h, max_eq_left (by linarith)]
        simp only [this]
        linarith [hp'.2.2]
    have h1 : cDmaxT (ε + δ) p q ≤ cDmax p'' q := by unfold cDmaxT cSmoothInf; exact iInf₂_le _ hmem
    refine h1.trans ((cDmax_le_of p'' q lam hlampos.le (fun x => min_le_right _ _)).trans (le_of_eq ?_))
    rw [ENNReal.log_ofReal_of_pos hlampos, ENNReal.log_ofReal_of_pos hQpos, ← EReal.coe_add, hlam,
      Real.log_mul hQpos.ne' (div_pos (by linarith) hδ0).ne']

end Cl

theorem psd_sum {κ : Type*} (s : Finset κ) (A : κ → Matrix d d ℂ) (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)))

theorem psd_rsmul (c : ℝ) (hc : 0 ≤ c) (A : Matrix d d ℂ) (hA : A.PosSemidef) : ((c : ℂ) • A).PosSemidef :=
  hA.smul (by exact_mod_cast hc)

/-- (66), second inequality, per measurement -/
theorem q66b (ρ σ : Matrix d d ℂ) (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    {n : ℕ} (M : Fin n → Matrix d d ℂ) (hM : IsPOVM M) :
    cDmaxT ε (measMap M ρ) (measMap M σ) ≤ DH (1 - ε) ρ σ + ((Real.log (ε * (1 - ε)) : ℝ) : EReal) := by
  unfold DH
  set β := ⨅ (M' : Matrix d d ℂ) (_ : M'.PosSemidef ∧ (1 - M').PosSemidef ∧ ((1 - M') * ρ).trace.re ≤ 1 - ε),
    ENNReal.ofReal (M' * σ).trace.re with hβdef
  by_cases hβ0 : β = 0
  · rw [hβ0, ENNReal.log_zero, EReal.neg_bot, EReal.top_add_coe]; exact le_top
  have hβtop : β ≠ ⊤ := by
    have : β ≤ ENNReal.ofReal ((1 : Matrix d d ℂ) * σ).trace.re :=
      iInf₂_le (f := fun (M' : Matrix d d ℂ) (_ : M'.PosSemidef ∧ (1 - M').PosSemidef ∧
        ((1 - M') * ρ).trace.re ≤ 1 - ε) => ENNReal.ofReal (M' * σ).trace.re) 1
        ⟨Matrix.PosSemidef.one, by simpa using Matrix.PosSemidef.zero, by simp; linarith⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  set b := β.toReal with hbdef
  have hb : 0 < b := ENNReal.toReal_pos hβ0 hβtop
  have hβb : β = ENNReal.ofReal b := (ENNReal.ofReal_toReal hβtop).symm
  set lam := ε * (1 - ε) / b with hlamdef
  have hlampos : 0 < lam := div_pos (mul_pos hε0 (by linarith)) hb
  set p := measMap M ρ with hpdef
  set q := measMap M σ with hqdef
  have hp0 : ∀ i, 0 ≤ p i := fun i => trace_psd_mul_nonneg (M i) ρ (hM.1 i) hρ.1
  have hq0 : ∀ i, 0 ≤ q i := fun i => trace_psd_mul_nonneg (M i) σ (hM.1 i) hσ
  have hp1 : ∑ i, p i = 1 := by
    simp only [hpdef, measMap]; rw [povm_sum ρ M hM, hρ.2, Complex.one_re]
  have hclaim : ∑ i, max (p i - lam * q i) 0 ≤ ε := by
    by_contra hgt
    push_neg at hgt
    set B := Finset.univ.filter (fun i => lam * q i < p i) with hB
    have hsplit : ∑ i, max (p i - lam * q i) 0 = ∑ i ∈ B, p i - lam * ∑ i ∈ B, q i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs with h
      · exact max_eq_left (by linarith)
      · exact max_eq_right (by linarith)
    set P := ∑ i ∈ B, p i with hPdef
    set Qb := ∑ i ∈ B, q i with hQbdef
    rw [hsplit] at hgt
    have hQb0 : 0 ≤ Qb := Finset.sum_nonneg (fun i _ => hq0 i)
    have hPpos : 0 < P := by nlinarith
    have hP1 : P ≤ 1 := by
      rw [← hp1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hp0 i)
    set T : Matrix d d ℂ := ((ε / P : ℝ) : ℂ) • ∑ i ∈ B, M i with hT
    have hsumB : (∑ i ∈ B, M i) + ∑ i ∈ Finset.univ.filter (fun i => ¬ (lam * q i < p i)), M i = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, hM.2]
    have hTpsd : T.PosSemidef :=
      psd_rsmul _ (div_nonneg hε0.le hPpos.le) _ (psd_sum B M (fun i _ => hM.1 i))
    have h1T : (1 - T).PosSemidef := by
      have e : 1 - T = (∑ i ∈ Finset.univ.filter (fun i => ¬ (lam * q i < p i)), M i) +
          ((1 - ε / P : ℝ) : ℂ) • ∑ i ∈ B, M i := by
        rw [← hsumB, hT]
        push_cast
        rw [sub_smul, one_smul]
        abel
      rw [e]
      refine (psd_sum _ M (fun i _ => hM.1 i)).add (psd_rsmul _ ?_ _ (psd_sum B M (fun i _ => hM.1 i)))
      rw [sub_nonneg, div_le_one hPpos]; nlinarith [mul_nonneg hlampos.le hQb0]
    have htrT : ∀ X : Matrix d d ℂ, (T * X).trace.re = ε / P * ∑ i ∈ B, (M i * X).trace.re := by
      intro X
      rw [hT, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Finset.sum_mul,
        Matrix.trace_sum, Complex.re_sum]
    have hfeas : T.PosSemidef ∧ (1 - T).PosSemidef ∧ ((1 - T) * ρ).trace.re ≤ 1 - ε := by
      refine ⟨hTpsd, h1T, ?_⟩
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hρ.2, Complex.one_re, htrT]
      have : ∑ i ∈ B, (M i * ρ).trace.re = P := rfl
      rw [this, div_mul_cancel₀ _ hPpos.ne']
    have hβle : β ≤ ENNReal.ofReal (T * σ).trace.re :=
      iInf₂_le (f := fun (M' : Matrix d d ℂ) (_ : M'.PosSemidef ∧ (1 - M').PosSemidef ∧
        ((1 - M') * ρ).trace.re ≤ 1 - ε) => ENNReal.ofReal (M' * σ).trace.re) T hfeas
    rw [htrT, hβb] at hβle
    have hbQ : b ≤ ε / P * Qb := by
      have h0 : 0 ≤ ε / P * Qb := mul_nonneg (div_nonneg hε0.le hPpos.le) hQb0
      exact (ENNReal.ofReal_le_ofReal_iff h0).mp hβle
    have hQbpos : 0 < Qb := by
      rcases eq_or_lt_of_le hQb0 with h | h
      · rw [← h, mul_zero] at hbQ; linarith
      · exact h
    have hlamQ : (1 - ε) * P ≤ lam * Qb := by
      rw [hlamdef, div_mul_eq_mul_div, le_div_iff₀ hb]
      have : b * P ≤ ε * Qb := by
        have := mul_le_mul_of_nonneg_right hbQ hPpos.le
        rw [show ε / P * Qb * P = ε * Qb by field_simp] at this
        exact this
      nlinarith
    nlinarith
  set p' : Fin n → ℝ := fun i => min (p i) (lam * q i) with hp'def
  have hp'0 : ∀ i, 0 ≤ p' i := fun i => le_min (hp0 i) (mul_nonneg hlampos.le (hq0 i))
  have hmem : p' ∈ smoothSet ε p := by
    refine ⟨hp'0, ?_, ?_⟩
    · calc ∑ i, p' i ≤ ∑ i, p i := Finset.sum_le_sum (fun i _ => min_le_left _ _)
        _ = 1 := hp1
    · have hnn : ∀ i, 0 ≤ (p - p') i := fun i => by simp only [Pi.sub_apply]; linarith [min_le_left (p i) (lam * q i)]
      rw [cPlusNorm_nonneg_eq _ hnn]
      have : ∀ i, (p - p') i = max (p i - lam * q i) 0 := by
        intro i; simp only [Pi.sub_apply, hp'def]
        rcases le_total (p i) (lam * q i) with h | h
        · rw [min_eq_left h, max_eq_right (by linarith)]; ring
        · rw [min_eq_right h, max_eq_left (by linarith)]
      simp only [this]
      exact hclaim
  have h1 : cDmaxT ε p q ≤ cDmax p' q := by unfold cDmaxT cSmoothInf; exact iInf₂_le _ hmem
  refine h1.trans ((cDmax_le_of p' q lam hlampos.le (fun i => min_le_right _ _)).trans (le_of_eq ?_))
  rw [ENNReal.log_ofReal_of_pos hlampos, hβb, ENNReal.log_ofReal_of_pos hb, ← EReal.coe_neg,
    ← EReal.coe_add, hlamdef, Real.log_div (mul_pos hε0 (by linarith)).ne' hb.ne']
  congr 1
  ring

/-- (67), per test -/
theorem q67 (ρ σ : Matrix d d ℂ) (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε δ : ℝ) (hδ0 : 0 < δ)
    (M' : Matrix d d ℂ) (h1 : M'.PosSemidef) (h2 : (1 - M').PosSemidef)
    (h3 : ((1 - M') * ρ).trace.re ≤ 1 - ε - δ) :
    -ENNReal.log (ENNReal.ofReal (M' * σ).trace.re) ≤ D2εM ε ρ σ + ((Real.log (1 / δ ^ 2) : ℝ) : EReal) := by
  set N : Fin 2 → Matrix d d ℂ := ![M', 1 - M'] with hNdef
  have hN : IsPOVM N := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact h1
      · exact h2
    · simp [hNdef, Fin.sum_univ_two]
  set p := measMap N ρ with hpdef
  set q := measMap N σ with hqdef
  have hp0 : p 0 = (M' * ρ).trace.re := by simp [hpdef, measMap, hNdef]
  have hq0 : q 0 = (M' * σ).trace.re := by simp [hqdef, measMap, hNdef]
  have hpge : ε + δ ≤ p 0 := by
    rw [hp0]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hρ.2, Complex.one_re] at h3
    linarith
  have hD : cD2T ε p q ≤ D2εM ε ρ σ := by
    unfold D2εM measured
    exact le_iSup_of_le 2 (le_iSup_of_le N (le_iSup_of_le hN le_rfl))
  have hcoord : ∀ p'' ∈ smoothSet ε p, δ ≤ p'' 0 := by
    intro p'' hp''
    have hc := coord_le_cPlusNorm (p - p'') 0
    have := (abs_le.mp (hc.trans hp''.2.2)).2
    simp only [Pi.sub_apply] at this
    linarith
  set t := (M' * σ).trace.re with htdef
  have ht0 : 0 ≤ t := trace_psd_mul_nonneg M' σ h1 hσ
  rcases eq_or_lt_of_le ht0 with ht | ht
  · -- t = 0: the measured divergence is infinite
    have htop : cD2T ε p q = ⊤ := by
      unfold cD2T cSmoothInf
      refine le_antisymm le_top (le_iInf₂ (fun p'' hp'' => ?_))
      rw [cD_two, cQ_top_of p'' q 0 (by linarith [hcoord p'' hp'']) (by rw [hq0]; exact ht.symm),
        ENNReal.log_top]
    rw [htop, top_le_iff] at hD
    rw [hD, EReal.top_add_coe]
    exact le_top
  · have hlow : ((Real.log (δ ^ 2 / t) : ℝ) : EReal) ≤ cD2T ε p q := by
      unfold cD2T cSmoothInf
      refine le_iInf₂ (fun p'' hp'' => ?_)
      rw [cD_two, ← ENNReal.log_ofReal_of_pos (div_pos (pow_pos hδ0 2) ht)]
      apply ENNReal.log_le_log
      have hpd := hcoord p'' hp''
      have hterm : ENNReal.ofReal (δ ^ 2 / t) ≤ (if p'' 0 = 0 then (0 : ℝ≥0∞) else
          if q 0 = 0 then (if (1 : ℝ) < 2 then ⊤ else 0) else
            ENNReal.ofReal (p'' 0 ^ (2 : ℝ) * q 0 ^ (1 - 2 : ℝ))) := by
        rw [if_neg (by linarith), if_neg (by rw [hq0]; exact ht.ne')]
        apply ENNReal.ofReal_le_ofReal
        rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two, ← div_eq_mul_inv]
        apply div_le_div_of_nonneg_right _ ht.le
        exact pow_le_pow_left₀ hδ0.le hpd 2
      unfold cQ
      refine hterm.trans ?_
      exact Finset.single_le_sum (f := fun x => if p'' x = 0 then (0 : ℝ≥0∞) else
          if q x = 0 then (if (1 : ℝ) < 2 then ⊤ else 0) else
            ENNReal.ofReal (p'' x ^ (2 : ℝ) * q x ^ (1 - 2 : ℝ))) (fun _ _ => zero_le) (Finset.mem_univ 0)
    rw [ENNReal.log_ofReal_of_pos ht, ← EReal.coe_neg]
    calc ((-Real.log t : ℝ) : EReal) = ((Real.log (δ ^ 2 / t) : ℝ) : EReal) + ((Real.log (1 / δ ^ 2) : ℝ) : EReal) := by
          rw [← EReal.coe_add]
          congr 1
          rw [Real.log_div (pow_pos hδ0 2).ne' ht.ne', one_div, Real.log_inv]
          ring
      _ ≤ D2εM ε ρ σ + ((Real.log (1 / δ ^ 2) : ℝ) : EReal) := add_le_add (hlow.trans hD) le_rfl

end L9

namespace L10

open L9

section Cl
variable {ι : Type*} [Fintype ι]

theorem emul_mono (c : ℝ) (hc : 0 ≤ c) {x y : EReal} (h : x ≤ y) : (c : EReal) * x ≤ (c : EReal) * y :=
  mul_le_mul_of_nonneg_left h (by exact_mod_cast hc)

theorem smooth_min (p p' : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (ε : ℝ)
    (hp' : p' ∈ smoothSet ε p) :
    (fun x => min (p' x) (p x)) ∈ smoothSet ε p ∧ 1 - ε ≤ ∑ x, min (p' x) (p x) := by
  have h2 : ∀ x, (p - fun x => min (p' x) (p x)) x = max ((p - p') x) 0 := by
    intro x; simp only [Pi.sub_apply]
    rcases le_total (p' x) (p x) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have hnn : ∀ x, 0 ≤ (p - fun x => min (p' x) (p x)) x := fun x => by rw [h2]; exact le_max_right _ _
  have hle : cPlusNorm (p - fun x => min (p' x) (p x)) ≤ ε := by
    rw [cPlusNorm_nonneg_eq _ hnn]; simp only [h2]
    exact (posPart_le_cPlusNorm _).trans hp'.2.2
  refine ⟨⟨fun x => le_min (hp'.1 x) (hp x), ?_, hle⟩, ?_⟩
  · calc ∑ x, min (p' x) (p x) ≤ ∑ x, p x := Finset.sum_le_sum (fun x _ => min_le_right _ _)
      _ = 1 := hp1
  · rw [cPlusNorm_nonneg_eq _ hnn] at hle
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hp1] at hle
    linarith

/-- `D_max^{ε,T}` is bounded below -/
theorem cDmaxT_ne_bot (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 ≤ q x)
    (ε : ℝ) (hε1 : ε < 1) : cDmaxT ε p q ≠ ⊥ := by
  set b := (1 - ε) / (∑ x, q x + 1) with hb
  have hq1 : 0 < ∑ x, q x + 1 := by have := Finset.sum_nonneg (fun x (_ : x ∈ Finset.univ) => hq x); linarith
  have hbpos : 0 < b := div_pos (by linarith) hq1
  have hlow : ENNReal.log (ENNReal.ofReal b) ≤ cDmaxT ε p q := by
    unfold cDmaxT cSmoothInf
    refine le_iInf₂ (fun p' hp' => ?_)
    unfold cDmax
    apply ENNReal.log_le_log
    refine le_iInf₂ (fun lam hlam => ?_)
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    have hs := (smooth_min p p' hp hp1 ε hp').2
    have h1 : ∑ x, min (p' x) (p x) ≤ (lam : ℝ) * ∑ x, q x := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun x _ => (min_le_left _ _).trans (hlam x))
    rw [hb, div_le_iff₀ hq1]
    have := NNReal.coe_nonneg lam
    nlinarith
  intro hbot
  rw [hbot, le_bot_iff, ENNReal.log_eq_bot_iff] at hlow
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr hbpos)) hlow

theorem cQ_finite_supp (α : ℝ) (hα : 1 < α) (p q : ι → ℝ) (h : cQ α p q ≠ ⊤) (x : ι) (hx : p x ≠ 0) :
    q x ≠ 0 := by
  intro hq
  apply h
  unfold cQ
  rw [ENNReal.sum_eq_top]
  exact ⟨x, Finset.mem_univ _, by rw [if_neg hx, if_pos hq, if_pos hα]⟩

theorem rpow_key (m pv qv lam α : ℝ) (hm : 0 < m) (hq : 0 < qv) (hmp : m ≤ pv) (hml : m ≤ lam * qv)
    (hα1 : 1 < α) (hα2 : α ≤ 2) :
    m ^ (2 : ℝ) * qv ^ (1 - 2 : ℝ) ≤ lam ^ (2 - α) * (pv ^ α * qv ^ (1 - α)) := by
  have hlam : 0 ≤ lam := by
    by_contra h; push_neg at h; nlinarith [mul_neg_of_neg_of_pos h hq]
  have hA : m ^ α * m ^ (2 - α) = m ^ (2 : ℝ) := by
    rw [← Real.rpow_add hm]; congr 1; ring
  have hB : qv ^ (1 - α) / qv ^ (2 - α) = qv ^ (1 - 2 : ℝ) := by
    rw [← Real.rpow_sub hq]; congr 1; ring
  have e : m ^ (2 : ℝ) * qv ^ (1 - 2 : ℝ) = (m ^ α * qv ^ (1 - α)) * ((m / qv) ^ (2 - α)) := by
    rw [Real.div_rpow hm.le hq.le]
    calc m ^ (2 : ℝ) * qv ^ (1 - 2 : ℝ) = (m ^ α * m ^ (2 - α)) * (qv ^ (1 - α) / qv ^ (2 - α)) := by
          rw [hA, hB]
      _ = (m ^ α * qv ^ (1 - α)) * (m ^ (2 - α) / qv ^ (2 - α)) := by ring
  rw [e]
  have h1 : m ^ α ≤ pv ^ α := Real.rpow_le_rpow hm.le hmp (by linarith)
  have h2 : (m / qv) ^ (2 - α) ≤ lam ^ (2 - α) := by
    apply Real.rpow_le_rpow (div_nonneg hm.le hq.le) _ (by linarith)
    rw [div_le_iff₀ hq]; exact hml
  have h3 : 0 ≤ qv ^ (1 - α) := Real.rpow_nonneg hq.le _
  have h4 : 0 ≤ (m / qv) ^ (2 - α) := Real.rpow_nonneg (div_nonneg hm.le hq.le) _
  have h5 : 0 ≤ m ^ α := Real.rpow_nonneg hm.le _
  calc m ^ α * qv ^ (1 - α) * (m / qv) ^ (2 - α) ≤ pv ^ α * qv ^ (1 - α) * lam ^ (2 - α) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h1 h3) h2 h4
        exact mul_nonneg (Real.rpow_nonneg (le_trans hm.le hmp) _) h3
    _ = lam ^ (2 - α) * (pv ^ α * qv ^ (1 - α)) := by ring

theorem core73a (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2)
    (p' : ι → ℝ) (hp'0 : ∀ x, 0 ≤ p' x) (lam : ℝ) (hlam : 0 ≤ lam) (hle : ∀ x, p' x ≤ lam * q x) :
    cQ 2 (fun x => min (p' x) (p x)) q ≤ ENNReal.ofReal (lam ^ (2 - α)) * cQ α p q := by
  unfold cQ
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun x _ => ?_)
  by_cases hm0 : min (p' x) (p x) = 0
  · rw [if_pos hm0]; exact zero_le
  · have hmpos : 0 < min (p' x) (p x) := lt_of_le_of_ne (le_min (hp'0 x) (hp x)) (Ne.symm hm0)
    have hp'pos : 0 < p' x := lt_of_lt_of_le hmpos (min_le_left _ _)
    have hppos : 0 < p x := lt_of_lt_of_le hmpos (min_le_right _ _)
    have hqpos : 0 < q x := by
      rcases eq_or_lt_of_le (hq x) with h | h
      · exfalso; have := hle x; rw [← h, mul_zero] at this; linarith
      · exact h
    rw [if_neg hm0, if_neg hqpos.ne', if_neg hppos.ne', if_neg hqpos.ne',
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam _)]
    apply ENNReal.ofReal_le_ofReal
    exact rpow_key _ _ _ _ _ hmpos hqpos (min_le_right _ _) ((min_le_left _ _).trans (hle x)) hα1 hα2

theorem cmul_ne_bot (c : ℝ) (hc : 0 ≤ c) (x : EReal) (hx : x ≠ ⊥) : (c : EReal) * x ≠ ⊥ := by
  rcases eq_or_lt_of_le hc with h | h
  · rw [← h, EReal.coe_zero, zero_mul]; exact EReal.zero_ne_bot
  · induction x using EReal.rec with
    | bot => exact absurd rfl hx
    | top => rw [EReal.coe_mul_top_of_pos h]; exact top_ne_bot
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

theorem cQ_pos (α : ℝ) (hα : 1 < α) (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hq : ∀ x, 0 ≤ q x) (h : cQ α p q ≠ ⊤) : cQ α p q ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, p x ≠ 0 := by
    by_contra hc; push_neg at hc
    rw [Finset.sum_eq_zero (fun x _ => hc x)] at hp1; norm_num at hp1
  have hqx := cQ_finite_supp α hα p q h x hx
  have hppos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
  have hqpos : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm hqx)
  intro h0
  unfold cQ at h0
  have := (Finset.sum_eq_zero_iff.mp h0) x (Finset.mem_univ _)
  rw [if_neg hx, if_neg hqx, ENNReal.ofReal_eq_zero] at this
  have : 0 < p x ^ α * q x ^ (1 - α) := mul_pos (Real.rpow_pos_of_pos hppos _) (Real.rpow_pos_of_pos hqpos _)
  linarith

/-- (73), first inequality, classical form -/
theorem c73a (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 ≤ q x) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2) :
    cD2T ε p q ≤ ((α - 1 : ℝ) : EReal) * cD α p q + ((2 - α : ℝ) : EReal) * cDmaxT ε p q := by
  have hcD : ((α - 1 : ℝ) : EReal) * cD α p q = ENNReal.log (cQ α p q) := by
    unfold cD
    rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ (by linarith : α - 1 ≠ 0), EReal.coe_one, one_mul]
  rw [hcD]
  by_cases htop : cQ α p q = ⊤
  · rw [htop, ENNReal.log_top,
      EReal.top_add_of_ne_bot (cmul_ne_bot _ (by linarith) _ (cDmaxT_ne_bot p q hp hp1 hq ε hε1))]
    exact le_top
  · set A := (cQ α p q).toReal with hAdef
    have hA : cQ α p q = ENNReal.ofReal A := (ENNReal.ofReal_toReal htop).symm
    have hApos : 0 < A := ENNReal.toReal_pos (cQ_pos α hα1 p q hp hp1 hq htop) htop
    have hpmem : p ∈ smoothSet ε p := ⟨hp, le_of_eq hp1, by
      have : p - p = 0 := sub_self p
      rw [this]; unfold cPlusNorm; simp; exact hε0⟩
    rcases eq_or_lt_of_le hα2 with h2 | h2
    · subst h2
      rw [show ((2 - 2 : ℝ) : EReal) = 0 by norm_num, zero_mul, add_zero]
      have : cD2T ε p q ≤ cD 2 p q := by unfold cD2T cSmoothInf; exact iInf₂_le _ hpmem
      rwa [cD_two] at this
    · set c := 2 - α with hcdef
      have hc : 0 < c := by linarith
      rw [hA, ENNReal.log_ofReal_of_pos hApos]
      set L : EReal := ((Real.log A : ℝ) : EReal) with hL
      have key : (cD2T ε p q - L) * ((1 / c : ℝ) : EReal) ≤ cDmaxT ε p q := by
        unfold cDmaxT cSmoothInf
        refine le_iInf₂ (fun p' hp' => ?_)
        unfold cDmax
        set y := (cD2T ε p q - L) * ((1 / c : ℝ) : EReal)
        calc y = ENNReal.log (EReal.exp y) := (EReal.log_exp y).symm
          _ ≤ _ := by
            apply ENNReal.log_le_log
            refine le_iInf₂ (fun lam hlam => ?_)
            rw [← ENNReal.log_le_log_iff, EReal.log_exp]
            obtain ⟨hmmem, hms⟩ := smooth_min p p' hp hp1 ε hp'
            have hlampos : 0 < (lam : ℝ) := by
              rcases eq_or_lt_of_le (NNReal.coe_nonneg lam) with h | h
              · exfalso
                have h' : (lam : ℝ) = 0 := h.symm
                have : ∀ x, min (p' x) (p x) ≤ 0 := fun x => by
                  have := hlam x; rw [h', zero_mul] at this; exact (min_le_left _ _).trans this
                have : ∑ x, min (p' x) (p x) ≤ 0 := Finset.sum_nonpos (fun x _ => this x)
                linarith
              · exact h
            have hcore := core73a p q hp hq α hα1 hα2 p' hp'.1 lam (NNReal.coe_nonneg lam) hlam
            rw [hA, ← ENNReal.ofReal_mul (Real.rpow_nonneg (NNReal.coe_nonneg lam) _)] at hcore
            have hpos2 : 0 < (lam : ℝ) ^ (2 - α) * A := mul_pos (Real.rpow_pos_of_pos hlampos _) hApos
            have h1 : cD2T ε p q ≤ (((2 - α) * Real.log lam + Real.log A : ℝ) : EReal) := by
              have : cD2T ε p q ≤ cD 2 (fun x => min (p' x) (p x)) q := by
                unfold cD2T cSmoothInf; exact iInf₂_le _ hmmem
              refine this.trans ?_
              rw [cD_two]
              refine (ENNReal.log_le_log hcore).trans (le_of_eq ?_)
              rw [ENNReal.log_ofReal_of_pos hpos2, Real.log_mul (Real.rpow_pos_of_pos hlampos _).ne' hApos.ne',
                Real.log_rpow hlampos]
            have h2' : cD2T ε p q - L ≤ (((2 - α) * Real.log lam : ℝ) : EReal) := by
              rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)),
                ← EReal.coe_add]
              exact h1
            calc y ≤ (((2 - α) * Real.log lam : ℝ) : EReal) * ((1 / c : ℝ) : EReal) :=
                  mul_le_mul_of_nonneg_right h2' (by exact_mod_cast (div_pos one_pos hc).le)
              _ = ENNReal.log (lam : ℝ≥0∞) := by
                  rw [← EReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, ENNReal.log_ofReal_of_pos hlampos]
                  congr 1
                  rw [hcdef]; field_simp
      have h3 := emul_mono c hc.le key
      have e : (c : EReal) * ((cD2T ε p q - L) * ((1 / c : ℝ) : EReal)) = cD2T ε p q - L := by
        rw [mul_comm, mul_assoc, ← EReal.coe_mul, one_div_mul_cancel hc.ne', EReal.coe_one, mul_one]
      rw [e, EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))] at h3
      rw [add_comm]
      exact h3

theorem cQ_eq_real (α : ℝ) (hα : 1 < α) (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (h : cQ α p q ≠ ⊤) :
    cQ α p q = ENNReal.ofReal (∑ x, if p x = 0 then 0 else p x ^ α * q x ^ (1 - α)) := by
  have hnn : ∀ x, 0 ≤ (if p x = 0 then 0 else p x ^ α * q x ^ (1 - α)) := by
    intro x; split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (hp x) _) (Real.rpow_nonneg (hq x) _)
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => hnn x)]
  unfold cQ
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : p x = 0
  · rw [if_pos hx, if_pos hx, ENNReal.ofReal_zero]
  · rw [if_neg hx, if_neg hx, if_neg (cQ_finite_supp α hα p q h x hx)]

/-- reverse Hölder on a block -/
theorem jensen_block (α : ℝ) (hα : 1 ≤ α) (B : Finset ι) (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x ∈ B, 0 < q x) (hQ : 0 < ∑ x ∈ B, q x) :
    (∑ x ∈ B, p x) ^ α * (∑ x ∈ B, q x) ^ (1 - α) ≤ ∑ x ∈ B, p x ^ α * q x ^ (1 - α) := by
  set Q := ∑ x ∈ B, q x
  have hconv := (convexOn_rpow hα).map_sum_le (t := B) (w := fun x => q x / Q) (p := fun x => p x / q x)
    (fun x hx => div_nonneg (hq x hx).le hQ.le)
    (by rw [← Finset.sum_div]; exact div_self hQ.ne')
    (fun x hx => Set.mem_Ici.mpr (div_nonneg (hp x) (hq x hx).le))
  simp only [smul_eq_mul] at hconv
  have e1 : ∑ x ∈ B, q x / Q * (p x / q x) = (∑ x ∈ B, p x) / Q := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    field_simp [(hq x hx).ne']
  have e2 : ∀ x ∈ B, q x / Q * (p x / q x) ^ α = (p x ^ α * q x ^ (1 - α)) / Q := by
    intro x hx
    rw [Real.div_rpow (hp x) (hq x hx).le, Real.rpow_sub (hq x hx), Real.rpow_one]
    field_simp [(hq x hx).ne', (Real.rpow_pos_of_pos (hq x hx) α).ne']
  rw [e1, Finset.sum_congr rfl e2, ← Finset.sum_div, Real.div_rpow (Finset.sum_nonneg (fun x _ => hp x)) hQ.le,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hQ α) hQ] at hconv
  rw [Real.rpow_sub hQ, Real.rpow_one, mul_div_assoc']
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hQ α)]
  linarith [hconv]

theorem key_ineq (ε u α : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hu0 : 0 < u) (hu1 : u ≤ 1 - ε) (hα1 : 1 < α) :
    ε * (1 - ε) ^ (1 - α) ≤ (ε + u) ^ α * u ^ (1 - α) := by
  have h1e : 0 < 1 - ε := by linarith
  have hb1 : u / (1 - ε) ≤ ε + u := by
    rw [div_le_iff₀ h1e]; nlinarith
  have hpow : (u / (1 - ε)) ^ (α - 1) ≤ (ε + u) ^ (α - 1) :=
    Real.rpow_le_rpow (div_nonneg hu0.le h1e.le) hb1 (by linarith)
  have hsplit : (ε + u) ^ α = (ε + u) * (ε + u) ^ (α - 1) := by
    rw [← Real.rpow_one_add' (by linarith) (by linarith)]
    congr 1; ring
  have e2 : (u / (1 - ε)) ^ (α - 1) * u ^ (1 - α) = (1 - ε) ^ (1 - α) := by
    rw [Real.div_rpow hu0.le h1e.le, div_mul_eq_mul_div, ← Real.rpow_add hu0,
      show α - 1 + (1 - α) = (0 : ℝ) by ring, Real.rpow_zero, one_div,
      ← Real.rpow_neg h1e.le, neg_sub]
  have hu' : 0 ≤ u ^ (1 - α) := Real.rpow_nonneg hu0.le _
  calc ε * (1 - ε) ^ (1 - α) = ε * ((u / (1 - ε)) ^ (α - 1) * u ^ (1 - α)) := by rw [e2]
    _ ≤ (ε + u) * ((ε + u) ^ (α - 1) * u ^ (1 - α)) := by
        apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hpow hu') (mul_nonneg
          (Real.rpow_nonneg (div_nonneg hu0.le h1e.le) _) hu') (by linarith)
    _ = (ε + u) ^ α * u ^ (1 - α) := by rw [hsplit]; ring

/-- (73), the `D_max` bound, classical form -/
theorem c73b (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 ≤ q x) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (α : ℝ) (hα1 : 1 < α) :
    cDmaxT ε p q ≤ cD α p q + (((1 / (α - 1)) * Real.log (1 / ε) - Real.log (1 / (1 - ε)) : ℝ) : EReal) := by
  have hα0 : 0 < α - 1 := by linarith
  by_cases htop : cQ α p q = ⊤
  · unfold cD
    rw [htop, ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hα0), EReal.top_add_coe]
    exact le_top
  · set A := (cQ α p q).toReal with hAdef
    have hA : cQ α p q = ENNReal.ofReal A := (ENNReal.ofReal_toReal htop).symm
    have hApos : 0 < A := ENNReal.toReal_pos (cQ_pos α hα1 p q hp hp1 hq htop) htop
    set f : ι → ℝ := fun x => if p x = 0 then 0 else p x ^ α * q x ^ (1 - α) with hfdef
    have hf0 : ∀ x, 0 ≤ f x := by
      intro x; simp only [hfdef]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.rpow_nonneg (hp x) _) (Real.rpow_nonneg (hq x) _)
    have hAsum : A = ∑ x, f x := by
      rw [hAdef, cQ_eq_real α hα1 p q hp hq htop, ENNReal.toReal_ofReal (Finset.sum_nonneg (fun x _ => hf0 x))]
    have h1e : 0 < 1 - ε := by linarith
    set K := A * (1 - ε) ^ (α - 1) / ε with hKdef
    have hKpos : 0 < K := div_pos (mul_pos hApos (Real.rpow_pos_of_pos h1e _)) hε0
    set lam := K ^ (1 / (α - 1)) with hlamdef
    have hlampos : 0 < lam := Real.rpow_pos_of_pos hKpos _
    have hlampow : lam ^ (α - 1) = K := by
      rw [hlamdef, ← Real.rpow_mul hKpos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    have hclaim : ∑ x, max (p x - lam * q x) 0 ≤ ε := by
      by_contra hgt
      push_neg at hgt
      set B := Finset.univ.filter (fun x => lam * q x < p x) with hB
      have hsplit : ∑ x, max (p x - lam * q x) 0 = ∑ x ∈ B, p x - lam * ∑ x ∈ B, q x := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        split_ifs with h
        · exact max_eq_left (by linarith)
        · exact max_eq_right (by linarith)
      set P := ∑ x ∈ B, p x with hPdef
      set Qb := ∑ x ∈ B, q x with hQbdef
      rw [hsplit] at hgt
      have hBp : ∀ x ∈ B, 0 < p x := by
        intro x hx
        rw [hB, Finset.mem_filter] at hx
        exact lt_of_le_of_lt (mul_nonneg hlampos.le (hq x)) hx.2
      have hBq : ∀ x ∈ B, 0 < q x := by
        intro x hx
        exact lt_of_le_of_ne (hq x) (Ne.symm (cQ_finite_supp α hα1 p q htop x (hBp x hx).ne'))
      have hQb0 : 0 ≤ Qb := Finset.sum_nonneg (fun x hx => (hBq x hx).le)
      have hPpos : ε < P := by nlinarith [mul_nonneg hlampos.le hQb0]
      have hBne : B.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hPdef, hne, Finset.sum_empty] at hPpos
        linarith
      have hQbpos : 0 < Qb := Finset.sum_pos hBq hBne
      have hP1 : P ≤ 1 := by
        rw [← hp1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => hp x)
      have hJ := jensen_block α hα1.le B p q hp hBq hQbpos
      have hAB : ∑ x ∈ B, p x ^ α * q x ^ (1 - α) ≤ A := by
        rw [hAsum]
        calc ∑ x ∈ B, p x ^ α * q x ^ (1 - α) = ∑ x ∈ B, f x :=
              Finset.sum_congr rfl (fun x hx => by simp only [hfdef, if_neg (hBp x hx).ne'])
          _ ≤ ∑ x, f x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => hf0 x)
      set u := lam * Qb with hudef
      have hu0 : 0 < u := mul_pos hlampos hQbpos
      have hu1 : u ≤ 1 - ε := by linarith
      have hstrict : (ε + u) ^ α * Qb ^ (1 - α) < P ^ α * Qb ^ (1 - α) := by
        apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos hQbpos _)
        exact Real.rpow_lt_rpow (by linarith) (by linarith) (by linarith)
      have hQpow : Qb ^ (1 - α) = u ^ (1 - α) * lam ^ (α - 1) := by
        have : Qb = u / lam := by rw [hudef]; field_simp
        rw [this, Real.div_rpow hu0.le hlampos.le, div_eq_mul_inv, ← Real.rpow_neg hlampos.le, neg_sub]
      have hkey := key_ineq ε u α hε0 hε1 hu0 hu1 hα1
      have hlow : A ≤ (ε + u) ^ α * Qb ^ (1 - α) := by
        rw [hQpow, ← mul_assoc]
        have hm := mul_le_mul_of_nonneg_right hkey (Real.rpow_nonneg hlampos.le (α - 1))
        refine le_trans (le_of_eq ?_) hm
        rw [hlampow, hKdef]
        have : (1 - ε) ^ (1 - α) * (1 - ε) ^ (α - 1) = 1 := by
          rw [← Real.rpow_add h1e, show 1 - α + (α - 1) = (0 : ℝ) by ring, Real.rpow_zero]
        field_simp
        nlinarith [this]
      linarith
    set p' : ι → ℝ := fun x => min (p x) (lam * q x) with hp'def
    have hp'0 : ∀ x, 0 ≤ p' x := fun x => le_min (hp x) (mul_nonneg hlampos.le (hq x))
    have hmem : p' ∈ smoothSet ε p := by
      refine ⟨hp'0, ?_, ?_⟩
      · calc ∑ x, p' x ≤ ∑ x, p x := Finset.sum_le_sum (fun x _ => min_le_left _ _)
          _ = 1 := hp1
      · have hnn : ∀ x, 0 ≤ (p - p') x := fun x => by
          simp only [Pi.sub_apply]; linarith [min_le_left (p x) (lam * q x)]
        rw [cPlusNorm_nonneg_eq _ hnn]
        have : ∀ x, (p - p') x = max (p x - lam * q x) 0 := by
          intro x; simp only [Pi.sub_apply, hp'def]
          rcases le_total (p x) (lam * q x) with h | h
          · rw [min_eq_left h, max_eq_right (by linarith)]; ring
          · rw [min_eq_right h, max_eq_left (by linarith)]
        simp only [this]
        exact hclaim
    have h1 : cDmaxT ε p q ≤ cDmax p' q := by unfold cDmaxT cSmoothInf; exact iInf₂_le _ hmem
    refine h1.trans ((cDmax_le_of p' q lam hlampos.le (fun x => min_le_right _ _)).trans (le_of_eq ?_))
    unfold cD
    rw [hA, ENNReal.log_ofReal_of_pos hlampos, ENNReal.log_ofReal_of_pos hApos, ← EReal.coe_mul,
      ← EReal.coe_add]
    congr 1
    rw [hlamdef, Real.log_rpow hKpos, hKdef, Real.log_div (mul_pos hApos (Real.rpow_pos_of_pos h1e _)).ne' hε0.ne',
      Real.log_mul hApos.ne' (Real.rpow_pos_of_pos h1e _).ne', Real.log_rpow h1e,
      show Real.log (1 / ε) = -Real.log ε by rw [one_div, Real.log_inv],
      show Real.log (1 / (1 - ε)) = -Real.log (1 - ε) by rw [one_div, Real.log_inv]]
    field_simp
    ring

end Cl

end L10

namespace L11

open L9 L10

/-- the scalar inequality behind Gou's bound -/
theorem scalar_ineq (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) (s : ℝ) (hs : 0 ≤ s) :
    let t := α / (2 * (α - 1))
    let a := 2 / (α * t ^ (α - 1))
    min s 1 ^ 2 + 2 * max (s - 1) 0 ≤ a * s ^ α := by
  intro t a
  have hα0 : 0 < α - 1 := by linarith
  have ht1 : 1 ≤ t := by
    show 1 ≤ α / (2 * (α - 1)); rw [le_div_iff₀ (by linarith)]; linarith
  have htpos : 0 < t := by linarith
  have htp : 0 < t ^ (α - 1) := Real.rpow_pos_of_pos htpos _
  have hapos : 0 < a := div_pos two_pos (mul_pos (by linarith) htp)
  -- a ≥ 1 : α t^(α-1) ≤ 2 (Bernoulli, concave case)
  have hbern : t ^ (α - 1) ≤ 1 + (α - 1) * (t - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := t - 1) (by linarith) (p := α - 1) hα0.le (by linarith)
    simpa using this
  have ha1 : 1 ≤ a := by
    show 1 ≤ 2 / (α * t ^ (α - 1))
    rw [le_div_iff₀ (mul_pos (by linarith) htp), one_mul]
    have e : 1 + (α - 1) * (t - 1) = 2 - α / 2 := by
      show 1 + (α - 1) * (α / (2 * (α - 1)) - 1) = 2 - α / 2
      field_simp; ring
    have h1 : α * t ^ (α - 1) ≤ α * (2 - α / 2) := by
      rw [← e]; exact mul_le_mul_of_nonneg_left hbern (by linarith)
    nlinarith [sq_nonneg (α - 2)]
  -- tangent line at t : a s^α ≥ 2 s - 1
  have htan : 2 * s - 1 ≤ a * s ^ α := by
    have hb := one_add_mul_self_le_rpow_one_add (s := s / t - 1) (by
      have : 0 ≤ s / t := div_nonneg hs htpos.le
      linarith) (p := α) hα1.le
    rw [show 1 + (s / t - 1) = s / t by ring, Real.div_rpow hs htpos.le] at hb
    have htα : 0 < t ^ α := Real.rpow_pos_of_pos htpos _
    rw [le_div_iff₀ htα] at hb
    -- a * t^α = 2 t / α  and  a * α * t^(α-1) = 2
    have e1 : a * t ^ α = 2 * t / α := by
      show 2 / (α * t ^ (α - 1)) * t ^ α = 2 * t / α
      have : t ^ α = t ^ (α - 1) * t := by
        rw [← Real.rpow_add_one htpos.ne']; congr 1; ring
      rw [this]; field_simp
    have e2 : 2 * t / α - 2 * t = -1 := by
      show 2 * (α / (2 * (α - 1))) / α - 2 * (α / (2 * (α - 1))) = -1
      field_simp; ring
    have e3 : a * ((1 + α * (s / t - 1)) * t ^ α) = 2 * s - 1 := by
      rw [mul_comm (1 + α * (s / t - 1)) _, ← mul_assoc, e1]
      have : 2 * t / α * (1 + α * (s / t - 1)) = 2 * s + (2 * t / α - 2 * t) := by
        field_simp; ring
      rw [this, e2]; ring
    have := mul_le_mul_of_nonneg_left hb hapos.le
    rw [e3] at this
    exact this
  rcases le_total s 1 with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), mul_zero, add_zero]
    rcases eq_or_lt_of_le hs with hs0 | hs0
    · rw [← hs0, Real.zero_rpow (by linarith)]; norm_num
    have : s ^ (2 : ℝ) ≤ s ^ α := Real.rpow_le_rpow_of_exponent_ge hs0 h (by linarith)
    rw [Real.rpow_two] at this
    calc s ^ 2 ≤ s ^ α := this
      _ ≤ a * s ^ α := le_mul_of_one_le_left (Real.rpow_nonneg hs _) ha1
  · rw [min_eq_right h, max_eq_left (by linarith)]
    linarith

theorem pointwise (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) (pv qv lam : ℝ) (hp : 0 ≤ pv) (hq : 0 < qv)
    (hlam : 0 < lam) :
    min pv (lam * qv) ^ 2 / qv + 2 * lam * max (pv - lam * qv) 0 ≤
      (2 / (α * (α / (2 * (α - 1))) ^ (α - 1))) * lam ^ (2 - α) * (pv ^ α * qv ^ (1 - α)) := by
  have hlq : 0 < lam * qv := mul_pos hlam hq
  set s := pv / (lam * qv) with hsdef
  have hs : 0 ≤ s := div_nonneg hp hlq.le
  have hpv : pv = s * (lam * qv) := by rw [hsdef]; field_simp
  have key := scalar_ineq α hα1 hα2 s hs
  simp only at key
  set a := 2 / (α * (α / (2 * (α - 1))) ^ (α - 1))
  have e1 : min pv (lam * qv) = lam * qv * min s 1 := by
    rw [hpv, mul_min_of_nonneg _ _ hlq.le, mul_one, mul_comm s]
  have e2 : max (pv - lam * qv) 0 = lam * qv * max (s - 1) 0 := by
    rw [hpv, mul_max_of_nonneg _ _ hlq.le, mul_zero]; congr 1; ring
  have e3 : lam ^ (2 - α) * (pv ^ α * qv ^ (1 - α)) = lam ^ 2 * qv * s ^ α := by
    rw [hpv, Real.mul_rpow hs hlq.le, Real.mul_rpow hlam.le hq.le]
    have h1 : lam ^ (2 - α) * lam ^ α = lam ^ 2 := by
      rw [← Real.rpow_add hlam]; norm_num
    have h2 : qv ^ α * qv ^ (1 - α) = qv := by
      rw [← Real.rpow_add hq]; norm_num
    calc lam ^ (2 - α) * (s ^ α * (lam ^ α * qv ^ α) * qv ^ (1 - α))
        = (lam ^ (2 - α) * lam ^ α) * (qv ^ α * qv ^ (1 - α)) * s ^ α := by ring
      _ = lam ^ 2 * qv * s ^ α := by rw [h1, h2]
  rw [e1, e2, mul_assoc a, e3]
  have hpos : 0 < lam ^ 2 * qv := mul_pos (pow_pos hlam 2) hq
  have : (lam * qv * min s 1) ^ 2 / qv + 2 * lam * (lam * qv * max (s - 1) 0) =
      lam ^ 2 * qv * (min s 1 ^ 2 + 2 * max (s - 1) 0) := by
    field_simp
  rw [this]
  calc lam ^ 2 * qv * (min s 1 ^ 2 + 2 * max (s - 1) 0) ≤ lam ^ 2 * qv * (a * s ^ α) :=
        mul_le_mul_of_nonneg_left key hpos.le
    _ = a * (lam ^ 2 * qv * s ^ α) := by ring

theorem amgm_max (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) (K c lam : ℝ) (hK : 0 < K) (hc : 0 < c)
    (hlam : 0 ≤ lam) :
    K * lam ^ (2 - α) - c * lam ≤ (α - 1) / (2 - α) * c * (K * (2 - α) / c) ^ (1 / (α - 1)) := by
  have hα0 : 0 < α - 1 := by linarith
  have h2α : 0 < 2 - α := by linarith
  set M := (K * (2 - α) / c) ^ (1 / (α - 1)) with hM
  have hMpos : 0 < M := Real.rpow_pos_of_pos (div_pos (mul_pos hK h2α) hc) _
  have hMpow : M ^ (α - 1) = K * (2 - α) / c := by
    rw [hM, ← Real.rpow_mul (div_pos (mul_pos hK h2α) hc).le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hg := Real.geom_mean_le_arith_mean2_weighted h2α.le hα0.le hlam hMpos.le (by ring)
  -- K lam^(2-α) = (c/(2-α)) lam^(2-α) M^(α-1)
  have e : K * lam ^ (2 - α) = c / (2 - α) * (lam ^ (2 - α) * M ^ (α - 1)) := by
    rw [hMpow]; field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_left hg (div_pos hc h2α).le
  have e2 : c / (2 - α) * ((2 - α) * lam + (α - 1) * M) = c * lam + (α - 1) / (2 - α) * c * M := by
    field_simp
  linarith

section Cl
variable {ι : Type*} [Fintype ι]

theorem exists_level (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 ≤ q x)
    (hpq : ∀ x, p x ≠ 0 → q x ≠ 0) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ lam : ℝ, 0 < lam ∧ ∑ x, max (p x - lam * q x) 0 = ε := by
  set e : ℝ → ℝ := fun lam => ∑ x, max (p x - lam * q x) 0 with hedef
  have hcont : Continuous e := by
    apply continuous_finset_sum
    intro x _
    exact (continuous_const.sub (continuous_id.mul continuous_const)).max continuous_const
  set Λ := ∑ x, (if q x = 0 then 0 else p x / q x) with hΛ
  have hterm : ∀ x, 0 ≤ (if q x = 0 then 0 else p x / q x) := by
    intro x; split_ifs
    · exact le_rfl
    · exact div_nonneg (hp x) (hq x)
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg (fun x _ => hterm x)
  have hle : ∀ x, p x ≤ Λ * q x := by
    intro x
    by_cases hqx : q x = 0
    · have : p x = 0 := by by_contra h; exact hpq x h hqx
      rw [this, hqx, mul_zero]
    · have hqpos : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm hqx)
      have h1 : p x / q x ≤ Λ := by
        have := Finset.single_le_sum (f := fun x => if q x = 0 then 0 else p x / q x)
          (fun x _ => hterm x) (Finset.mem_univ x)
        simpa [hqx] using this
      rwa [div_le_iff₀ hqpos] at h1
  have heΛ : e Λ = 0 := by
    simp only [hedef]
    exact Finset.sum_eq_zero (fun x _ => max_eq_right (by linarith [hle x]))
  have he0 : e 0 = 1 := by
    simp only [hedef, zero_mul, sub_zero]
    rw [← hp1]
    exact Finset.sum_congr rfl (fun x _ => max_eq_left (hp x))
  have hmem : ε ∈ Set.Icc (e Λ) (e 0) := by rw [heΛ, he0]; exact ⟨hε0.le, hε1.le⟩
  obtain ⟨lam, hlam, hval⟩ := intermediate_value_Icc' hΛ0 hcont.continuousOn hmem
  refine ⟨lam, ?_, hval⟩
  rcases eq_or_lt_of_le hlam.1 with h | h
  · exfalso; rw [← h, he0] at hval; linarith
  · exact h

/-- (78), classical form, `α < 2` -/
theorem c78 (p q : ι → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 ≤ q x) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    cD2T ε p q ≤ cD α p q + (((2 - α) / (α - 1) * Real.log (1 / ε) +
        (2 - α) / (α - 1) * Real.log ((2 - α) / α) + 2 * Real.log (2 * (α - 1) / α) : ℝ) : EReal) := by
  have hα0 : 0 < α - 1 := by linarith
  have h2α : 0 < 2 - α := by linarith
  by_cases htop : cQ α p q = ⊤
  · unfold cD
    rw [htop, ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hα0), EReal.top_add_coe]
    exact le_top
  · set A := (cQ α p q).toReal with hAdef
    have hA : cQ α p q = ENNReal.ofReal A := (ENNReal.ofReal_toReal htop).symm
    have hApos : 0 < A := ENNReal.toReal_pos (cQ_pos α hα1 p q hp hp1 hq htop) htop
    set f : ι → ℝ := fun x => if p x = 0 then 0 else p x ^ α * q x ^ (1 - α) with hfdef
    have hf0 : ∀ x, 0 ≤ f x := by
      intro x; simp only [hfdef]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.rpow_nonneg (hp x) _) (Real.rpow_nonneg (hq x) _)
    have hAsum : A = ∑ x, f x := by
      rw [hAdef, cQ_eq_real α hα1 p q hp hq htop, ENNReal.toReal_ofReal (Finset.sum_nonneg (fun x _ => hf0 x))]
    have hpq : ∀ x, p x ≠ 0 → q x ≠ 0 := cQ_finite_supp α hα1 p q htop
    obtain ⟨lam, hlampos, hlame⟩ := exists_level p q hp hp1 hq hpq ε hε0 hε1
    set p' : ι → ℝ := fun x => min (p x) (lam * q x) with hp'def
    have hp'0 : ∀ x, 0 ≤ p' x := fun x => le_min (hp x) (mul_nonneg hlampos.le (hq x))
    have hmem : p' ∈ smoothSet ε p := by
      refine ⟨hp'0, ?_, ?_⟩
      · calc ∑ x, p' x ≤ ∑ x, p x := Finset.sum_le_sum (fun x _ => min_le_left _ _)
          _ = 1 := hp1
      · have hnn : ∀ x, 0 ≤ (p - p') x := fun x => by
          simp only [Pi.sub_apply]; linarith [min_le_left (p x) (lam * q x)]
        rw [cPlusNorm_nonneg_eq _ hnn]
        have : ∀ x, (p - p') x = max (p x - lam * q x) 0 := by
          intro x; simp only [Pi.sub_apply, hp'def]
          rcases le_total (p x) (lam * q x) with h | h
          · rw [min_eq_left h, max_eq_right (by linarith)]; ring
          · rw [min_eq_right h, max_eq_left (by linarith)]
        simp only [this]
        exact le_of_eq hlame
    have hp'q : ∀ x, q x = 0 → p' x = 0 := by
      intro x hqx
      have : p x = 0 := by by_contra h; exact hpq x h hqx
      simp only [hp'def, this, hqx, mul_zero, min_self]
    set a := 2 / (α * (α / (2 * (α - 1))) ^ (α - 1)) with hadef
    have hapos : 0 < a := div_pos two_pos (mul_pos (by linarith)
      (Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _))
    set Q2 := ∑ x, (if q x = 0 then 0 else p' x ^ 2 / q x) with hQ2
    have hQ2le : Q2 + 2 * lam * ε ≤ a * lam ^ (2 - α) * A := by
      rw [← hlame, Finset.mul_sum, hQ2, ← Finset.sum_add_distrib, hAsum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun x _ => ?_)
      by_cases hqx : q x = 0
      · have hpx : p x = 0 := by by_contra h; exact hpq x h hqx
        simp only [hfdef, hpx, hqx, if_true, mul_zero, sub_zero, max_self, add_zero, le_refl]
      · have hqpos : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm hqx)
        have hfx : f x = p x ^ α * q x ^ (1 - α) := by
          simp only [hfdef]
          split_ifs with h
          · rw [h, Real.zero_rpow (by linarith), zero_mul]
          · rfl
        rw [if_neg hqx, hfx]
        exact pointwise α hα1 hα2 (p x) (q x) lam (hp x) hqpos hlampos
    have hF := amgm_max α hα1 hα2 (a * A) (2 * ε) lam (mul_pos hapos hApos) (by linarith) hlampos.le
    set F := (α - 1) / (2 - α) * (2 * ε) * (a * A * (2 - α) / (2 * ε)) ^ (1 / (α - 1)) with hFdef
    have hQ2F : Q2 ≤ F := by
      have : a * A * lam ^ (2 - α) = a * lam ^ (2 - α) * A := by ring
      rw [this] at hF
      linarith
    have hXpos : 0 < a * A * (2 - α) / (2 * ε) := div_pos (mul_pos (mul_pos hapos hApos) h2α) (by linarith)
    have hFpos : 0 < F := mul_pos (mul_pos (div_pos hα0 h2α) (by linarith)) (Real.rpow_pos_of_pos hXpos _)
    have h1 : cD2T ε p q ≤ cD 2 p' q := by unfold cD2T cSmoothInf; exact iInf₂_le _ hmem
    refine h1.trans ?_
    rw [cD_two, cQ2_eq' p' q hq hp'q]
    refine (ENNReal.log_le_log (ENNReal.ofReal_le_ofReal hQ2F)).trans (le_of_eq ?_)
    unfold cD
    rw [hA, ENNReal.log_ofReal_of_pos hFpos, ENNReal.log_ofReal_of_pos hApos, ← EReal.coe_mul,
      ← EReal.coe_add]
    congr 1
    -- logarithmic bookkeeping
    have ht : 0 < α / (2 * (α - 1)) := div_pos (by linarith) (by linarith)
    have hlogt : Real.log (α / (2 * (α - 1))) = Real.log α - Real.log 2 - Real.log (α - 1) := by
      rw [Real.log_div (by linarith) (by positivity), Real.log_mul (by norm_num) hα0.ne']; ring
    have hloga : Real.log a = Real.log 2 - Real.log α - (α - 1) * Real.log (α / (2 * (α - 1))) := by
      rw [hadef, Real.log_div (by norm_num) (mul_pos (by linarith) (Real.rpow_pos_of_pos ht _)).ne',
        Real.log_mul (by linarith) (Real.rpow_pos_of_pos ht _).ne', Real.log_rpow ht]; ring
    rw [hFdef, Real.log_mul (mul_pos (div_pos hα0 h2α) (by linarith)).ne' (Real.rpow_pos_of_pos hXpos _).ne',
      Real.log_mul (div_pos hα0 h2α).ne' (by linarith), Real.log_rpow hXpos,
      Real.log_div (mul_pos (mul_pos hapos hApos) h2α).ne' (by linarith),
      Real.log_mul (mul_pos hapos hApos).ne' h2α.ne', Real.log_mul hapos.ne' hApos.ne',
      Real.log_mul (by norm_num) hε0.ne', Real.log_div hα0.ne' h2α.ne', hloga, hlogt,
      show Real.log (1 / ε) = -Real.log ε by rw [one_div, Real.log_inv],
      Real.log_div h2α.ne' (by linarith),
      Real.log_div (mul_pos two_pos hα0).ne' (by linarith), Real.log_mul (by norm_num) hα0.ne']
    field_simp
    ring

end Cl

end L11

/-- **Lemma 11** ([Gou26, Theorem 1]; Regula–Tomamichel, arXiv:2603.04493v5, Lemma 11, p. 22). For a
quantum state `ρ`, an operator `σ ≥ 0`, `ε ∈ (0, 1)` and `α ∈ (1, 2]` (78):
`D_2^{ε,𝕄}(ρ‖σ) ≤ D_α^𝕄(ρ‖σ) + (2-α)/(α-1) log 1/ε - α/(α-1) h((2-α)/α)
  = D_α^𝕄(ρ‖σ) + (2-α)/(α-1) log 1/ε + (2-α)/(α-1) log (2-α)/α + 2 log 2(α-1)/α`,
with `h(a) = -a log a - (1 - a) log(1 - a)` the binary entropy (natural `log`, `0 log 0 = 0`, which
`Real.log 0 = 0` gives at `α = 2`). -/
theorem solution {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε α : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα1 : 1 < α) (hα2 : α ≤ 2) :
    let h : ℝ → ℝ := fun a => -a * Real.log a - (1 - a) * Real.log (1 - a)
    D2εM ε ρ σ ≤ DαM α ρ σ + (((2 - α) / (α - 1) * Real.log (1 / ε) -
        α / (α - 1) * h ((2 - α) / α) : ℝ) : EReal) ∧
    DαM α ρ σ + (((2 - α) / (α - 1) * Real.log (1 / ε) -
        α / (α - 1) * h ((2 - α) / α) : ℝ) : EReal) =
      DαM α ρ σ + (((2 - α) / (α - 1) * Real.log (1 / ε) +
        (2 - α) / (α - 1) * Real.log ((2 - α) / α) +
        2 * Real.log (2 * (α - 1) / α) : ℝ) : EReal)
:= by
  intro h
  have hα0 : 0 < α - 1 := by linarith
  have hid : (2 - α) / (α - 1) * Real.log (1 / ε) - α / (α - 1) * h ((2 - α) / α) =
      (2 - α) / (α - 1) * Real.log (1 / ε) + (2 - α) / (α - 1) * Real.log ((2 - α) / α) +
        2 * Real.log (2 * (α - 1) / α) := by
    simp only [h]
    rw [show 1 - (2 - α) / α = 2 * (α - 1) / α by field_simp; ring]
    field_simp
    ring
  refine ⟨?_, by rw [hid]⟩
  rw [hid]
  have hpm : ∀ {n : ℕ} (M : Fin n → Matrix d d ℂ), IsPOVM M →
      (∀ i, 0 ≤ measMap M ρ i) ∧ (∑ i, measMap M ρ i = 1) ∧ (∀ i, 0 ≤ measMap M σ i) := by
    intro n M hM
    refine ⟨fun i => L9.trace_psd_mul_nonneg (M i) ρ (hM.1 i) hρ.1, ?_,
      fun i => L9.trace_psd_mul_nonneg (M i) σ (hM.1 i) hσ⟩
    simp only [measMap]; rw [L9.povm_sum ρ M hM, hρ.2, Complex.one_re]
  have hleDα : ∀ {n : ℕ} (M : Fin n → Matrix d d ℂ), IsPOVM M →
      cD α (measMap M ρ) (measMap M σ) ≤ DαM α ρ σ := by
    intro n M hM
    unfold DαM measured
    exact le_iSup_of_le n (le_iSup_of_le M (le_iSup_of_le hM le_rfl))
  unfold D2εM measured
  refine iSup_le (fun n => iSup_le (fun M => iSup_le (fun hM => ?_)))
  obtain ⟨hp0, hp1, hq0⟩ := hpm M hM
  rcases eq_or_lt_of_le hα2 with h2 | h2
  · subst h2
    have hC : ((2 - 2) / (2 - 1) * Real.log (1 / ε) + (2 - 2) / (2 - 1) * Real.log ((2 - 2) / 2) +
        2 * Real.log (2 * (2 - 1) / 2) : ℝ) = 0 := by norm_num
    rw [hC, EReal.coe_zero, add_zero]
    have hpmem : measMap M ρ ∈ smoothSet ε (measMap M ρ) := ⟨hp0, le_of_eq hp1, by
      have : measMap M ρ - measMap M ρ = 0 := sub_self _
      rw [this]; unfold cPlusNorm; simp; exact hε0.le⟩
    have : cD2T ε (measMap M ρ) (measMap M σ) ≤ cD 2 (measMap M ρ) (measMap M σ) := by
      unfold cD2T cSmoothInf; exact iInf₂_le _ hpmem
    exact this.trans (hleDα M hM)
  · exact (L11.c78 _ _ hp0 hp1 hq0 ε hε0 hε1 α hα1 h2).trans (add_le_add (hleDα M hM) le_rfl)
