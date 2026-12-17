-- Prove2me | solution 1 for FTInterfacesQLDPC.lemma_34
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:19:02.343486+00:00
-- url     : https://prove2.me/submissions/a3ce7471-6541-477a-90ca-3eb42372d1eb

import Mathlib
import Definitions.hex_27.hex_50.Def_FTInterfacesQLDPC_Setting

open FTInterfacesQLDPC

namespace FTI34

lemma poly_bound (p : Polynomial ℝ) (x : ℝ) (hx : 1 ≤ x) :
    |p.eval x| ≤ (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|) * x ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply pow_le_pow_right₀ hx
  have := Finset.mem_range.mp hi
  omega

end FTI34

open FTI34 in
/-- Lemma 34 (arXiv:2602.16948v2, p. 45), with the threshold of Lemma 26 taken at most `1/c`.
Let `τ_r(δ) = λ p₃(m_{r-1}) (c δ)^{c' m_{r-1}}` be the failure bound of eq. (57) for `Γ_{r,r-1}`
(constants `λ, c, c' > 0`, polynomial `p₃`, threshold `δ_th > 0` with `c δ_th ≤ 1`). Then there is
`r̄(δ, δ̄) ∈ ℕ`, positive, non-decreasing in `δ ∈ (0, δ_th)` and non-increasing in `δ̄ > 0`, such
that `τ_r(δ) ≤ δ̄^{2^{r - r̄}}` for all `r > r̄(δ, δ̄)`. -/
theorem solution (S : Setting) (hS : S.Holds) (p₃ : Polynomial ℝ) (lam c c' δth : ℝ)
    (hlam : 0 < lam) (hc : 0 < c) (hc' : 0 < c') (hδth : 0 < δth) (hcδ : c * δth ≤ 1) :
    ∃ rbar : ℝ → ℝ → ℕ,
      (∀ δ, 0 < δ → δ < δth → ∀ δbar, 0 < δbar → 0 < rbar δ δbar ∧
        ∀ r : ℕ, rbar δ δbar < r →
          lam * p₃.eval (S.fam.m (r - 1) : ℝ) * (c * δ) ^ (c' * S.fam.m (r - 1)) ≤
            δbar ^ (2 ^ (r - rbar δ δbar))) ∧
      (∀ δbar, 0 < δbar → MonotoneOn (fun δ => rbar δ δbar) (Set.Ioo 0 δth)) ∧
      (∀ δ, 0 < δ → δ < δth → AntitoneOn (fun δbar => rbar δ δbar) (Set.Ioi 0)) := by
  classical
  obtain ⟨hstand, -, -⟩ := hS
  obtain ⟨-, -, -, -, -, -, hm1, -, -, hm2, -⟩ := hstand
  have hmk : ∀ k, 1 ≤ k → S.fam.m k = 2 ^ (k - 1) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simpa using hm1
      · rw [hm2 (k + 1) (by omega), Nat.add_sub_cancel, ih h, ← pow_succ']
        congr 1; omega
  set Good : ℝ → ℝ → ℕ → Prop := fun δ δbar R => 0 < R ∧ ∀ r : ℕ, R < r →
      lam * p₃.eval (S.fam.m (r - 1) : ℝ) * (c * δ) ^ (c' * S.fam.m (r - 1)) ≤
        δbar ^ (2 ^ (r - R)) with hGood
  have hex : ∀ δ, 0 < δ → δ < δth → ∀ δbar, 0 < δbar → ∃ R, Good δ δbar R := by
    intro δ hδ hδ' δbar hδbar
    set a := c * δ with ha
    have ha0 : 0 < a := mul_pos hc hδ
    have ha1 : a < 1 := by
      have : c * δ < c * δth := mul_lt_mul_of_pos_left hδ' hc
      linarith
    set g := a ^ c' with hg
    have hg0 : 0 < g := Real.rpow_pos_of_pos ha0 _
    have hg1 : g < 1 := Real.rpow_lt_one ha0.le ha1 hc'
    set h := (1 + g) / 2 with hh
    have hh0 : 0 < h := by rw [hh]; linarith
    have hh1 : h < 1 := by rw [hh]; linarith
    have hgh : g < h := by rw [hh]; linarith
    set q := g / h with hq
    have hq0 : 0 < q := div_pos hg0 hh0
    have hq1 : q < 1 := by rw [hq, div_lt_one hh0]; exact hgh
    set d := p₃.natDegree with hd
    set C := ∑ i ∈ Finset.range (p₃.natDegree + 1), |p₃.coeff i| with hC
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one d
      (show |q| < 1 by rw [abs_of_pos hq0]; exact hq1)
    have hε : (0 : ℝ) < 1 / (lam * C + 1) := by positivity
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 hlim).2 _ hε)
    obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one hδbar hh1
    -- the bound for large `m`
    have hbig : ∀ m : ℕ, M₀ ≤ m → 1 ≤ m →
        lam * p₃.eval (m : ℝ) * a ^ (c' * m) ≤ h ^ m := by
      intro m hm hm1'
      have hx : (1 : ℝ) ≤ m := by exact_mod_cast hm1'
      rw [Real.rpow_mul_natCast ha0.le, ← hg]
      have hpb := poly_bound p₃ (m : ℝ) hx
      have hgm : g ^ m = q ^ m * h ^ m := by
        rw [← mul_pow, hq, div_mul_cancel₀ _ hh0.ne']
      have hsmall := hM₀ m hm
      have hhm : 0 < h ^ m := pow_pos hh0 m
      have hqm : 0 < q ^ m := pow_pos hq0 m
      have hmd : 0 ≤ (m : ℝ) ^ d := by positivity
      calc lam * p₃.eval (m : ℝ) * g ^ m ≤ lam * |p₃.eval (m : ℝ)| * g ^ m := by
            apply mul_le_mul_of_nonneg_right _ (pow_pos hg0 m).le
            exact mul_le_mul_of_nonneg_left (le_abs_self _) hlam.le
        _ ≤ lam * (C * (m : ℝ) ^ d) * g ^ m := by
            apply mul_le_mul_of_nonneg_right _ (pow_pos hg0 m).le
            exact mul_le_mul_of_nonneg_left hpb hlam.le
        _ = (lam * C) * ((m : ℝ) ^ d * q ^ m) * h ^ m := by rw [hgm]; ring
        _ ≤ (lam * C) * (1 / (lam * C + 1)) * h ^ m := by
            apply mul_le_mul_of_nonneg_right _ hhm.le
            exact mul_le_mul_of_nonneg_left hsmall.le (by positivity)
        _ ≤ 1 * h ^ m := by
            apply mul_le_mul_of_nonneg_right _ hhm.le
            rw [mul_one_div, div_le_one (by positivity)]
            linarith
        _ = h ^ m := one_mul _
    refine ⟨M₀ + n₁ + 2, by omega, fun r hr => ?_⟩
    have hr1 : S.fam.m (r - 1) = 2 ^ (r - 2) := by
      rw [hmk (r - 1) (by omega)]; congr 1
    rw [hr1]
    set R := M₀ + n₁ + 2 with hR
    have hm_big : M₀ ≤ 2 ^ (r - 2) := by
      have := Nat.lt_two_pow_self (n := r - 2)
      omega
    have hm_one : 1 ≤ 2 ^ (r - 2) := Nat.one_le_two_pow
    have h1 := hbig (2 ^ (r - 2)) hm_big hm_one
    push_cast at h1 ⊢
    refine h1.trans ?_
    -- `h^{2^{r-2}} ≤ δbar^{2^{r-R}}`
    have hsplit : (2 : ℕ) ^ (r - 2) = 2 ^ (R - 2) * 2 ^ (r - R) := by
      rw [← pow_add]; congr 1; omega
    have hbase : h ^ (2 ^ (R - 2)) ≤ δbar := by
      have hle : n₁ ≤ 2 ^ (R - 2) := by
        have := Nat.lt_two_pow_self (n := R - 2)
        omega
      exact (pow_le_pow_of_le_one hh0.le hh1.le hle).trans hn₁.le
    calc h ^ (2 ^ (r - 2)) = (h ^ (2 ^ (R - 2))) ^ (2 ^ (r - R)) := by
          rw [← pow_mul, ← hsplit]
      _ ≤ δbar ^ (2 ^ (r - R)) := pow_le_pow_left₀ (pow_pos hh0 _).le hbase _
  refine ⟨fun δ δbar => if hh : ∃ R, Good δ δbar R then Nat.find hh else 1, ?_, ?_, ?_⟩
  · intro δ hδ hδ' δbar hδbar
    have h := hex δ hδ hδ' δbar hδbar
    simp only [dif_pos h]
    exact Nat.find_spec h
  · intro δbar hδbar δ₁ hδ₁ δ₂ hδ₂ h12
    have h1 := hex δ₁ hδ₁.1 hδ₁.2 δbar hδbar
    have h2 := hex δ₂ hδ₂.1 hδ₂.2 δbar hδbar
    simp only [dif_pos h1, dif_pos h2]
    apply Nat.find_mono
    rintro R ⟨hR0, hR⟩
    refine ⟨hR0, fun r hr => ?_⟩
    have hR' := hR r hr
    have hpos : 0 < δbar ^ (2 ^ (r - R)) := pow_pos hδbar _
    have hc1 : 0 < c * δ₁ := mul_pos hc hδ₁.1
    have he : 0 ≤ c' * (S.fam.m (r - 1) : ℝ) := by positivity
    rcases le_or_gt 0 (p₃.eval (S.fam.m (r - 1) : ℝ)) with hp | hp
    · refine le_trans ?_ hR'
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hlam.le hp)
      exact Real.rpow_le_rpow hc1.le (mul_le_mul_of_nonneg_left h12 hc.le) he
    · have : lam * p₃.eval (S.fam.m (r - 1) : ℝ) * (c * δ₁) ^ (c' * S.fam.m (r - 1)) ≤ 0 := by
        apply mul_nonpos_of_nonpos_of_nonneg
        · exact mul_nonpos_of_nonneg_of_nonpos hlam.le hp.le
        · exact (Real.rpow_pos_of_pos hc1 _).le
      linarith
  · intro δ hδ hδ' δbar₁ hb₁ δbar₂ hb₂ h12
    have h1 := hex δ hδ hδ' δbar₁ hb₁
    have h2 := hex δ hδ hδ' δbar₂ hb₂
    simp only [dif_pos h1, dif_pos h2]
    apply Nat.find_mono
    rintro R ⟨hR0, hR⟩
    exact ⟨hR0, fun r hr => (hR r hr).trans (pow_le_pow_left₀ (le_of_lt hb₁) h12 _)⟩
