-- Prove2me | solution 1 for LeakageSpectral.Shannon.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:59:19.519685+00:00
-- url     : https://prove2.me/submissions/a3539762-c96a-4a37-a113-399243fb8d70

import Mathlib
import Definitions.hex_66.hex_fa.Def_LeakageSpectral_Shannon_Divergences
universe u
namespace LeakageSpectral.Shannon
theorem LSK_klFun_le_sq (t : ℝ) (ht : -1 ≤ t) :
    InformationTheory.klFun (1 + t) ≤ t ^ 2 := by
  rw [InformationTheory.klFun_apply]
  rcases eq_or_lt_of_le ht with h | h
  · subst h; norm_num
  · have hx : 0 < 1 + t := by linarith
    have hl := Real.log_le_sub_one_of_pos hx
    nlinarith [mul_le_mul_of_nonneg_left hl hx.le]
theorem LSK_klFun_small (t : ℝ) (ht : |t| ≤ 1 / 2) :
    |InformationTheory.klFun (1 + t) - t ^ 2 / 2| ≤ 12 * |t| ^ 3 := by
  have hlt : |(-t)| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  set e := Real.log (1 + t) - t + t ^ 2 / 2 with he
  have h1 : |e| ≤ |t| ^ 3 / (1 - |t|) := by
    have : e = 0 + (-t) ^ (0 + 1) / (↑0 + 1) + (-t) ^ (1 + 1) / (↑1 + 1) + Real.log (1 + t) := by
      rw [he]; push_cast; ring
    rw [this]; simpa [add_comm] using h
  have h2 : |t| ^ 3 / (1 - |t|) ≤ 2 * |t| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg t) 3]
  have hkl : InformationTheory.klFun (1 + t) - t ^ 2 / 2 = -t ^ 3 / 2 + (1 + t) * e := by
    rw [InformationTheory.klFun_apply, he]; ring
  rw [hkl]
  have ht3 : |t ^ 3| = |t| ^ 3 := abs_pow t 3
  have h1t : |1 + t| ≤ 3 / 2 := by
    rw [abs_le] at ht ⊢; constructor <;> linarith
  calc |-t ^ 3 / 2 + (1 + t) * e| ≤ |-t ^ 3 / 2| + |(1 + t) * e| := abs_add_le _ _
    _ = |t| ^ 3 / 2 + |1 + t| * |e| := by
        rw [abs_div, abs_neg, ht3, abs_mul]; norm_num
    _ ≤ |t| ^ 3 / 2 + 3 / 2 * (2 * |t| ^ 3) := by
        gcongr
        exact h1.trans h2
    _ ≤ 12 * |t| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg t) 3]
theorem LSK_klFun_sub_sq_le (t : ℝ) (ht : |t| ≤ 1) :
    |InformationTheory.klFun (1 + t) - t ^ 2 / 2| ≤ 12 * |t| ^ 3 := by
  rcases le_or_gt |t| (1 / 2) with hs | hb
  · exact LSK_klFun_small t hs
  · have htm : -1 ≤ t := by rw [abs_le] at ht; linarith
    have hu := LSK_klFun_le_sq t htm
    have hx : 0 ≤ 1 + t := by linarith
    have hn := InformationTheory.klFun_nonneg hx
    have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    rw [abs_le]
    have : |t| ^ 2 ≤ 2 * |t| ^ 3 := by nlinarith [abs_nonneg t]
    constructor <;> nlinarith [abs_nonneg t]
theorem LSK3_real {X : Type*} (P Q : X → ℝ) (hP0 : ∀ x, 0 ≤ P x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hPs : Summable P) (hQs : Summable Q) (hsum : ∑' x, P x = ∑' x, Q x) (hQ1 : ∑' x, Q x = 1)
    (hsupp : ∀ x, Q x = 0 → P x = 0) (R : ℝ) (hR1 : R < 1) (hR0 : 0 ≤ R)
    (hr : ∀ x, Q x ≠ 0 → |P x / Q x - 1| ≤ R) :
    |discreteKLBits P Q - chiSquareDiv P Q / (2 * Real.log 2)| ≤ 24 * R ^ 3 ∧
      ∃ E : ℝ, |E| ≤ 24 * R ∧
        discreteKLBits P Q = chiSquareDiv P Q / (2 * Real.log 2) * (1 + E) := by
  set t : X → ℝ := fun x => P x / Q x - 1 with htdef
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlpos : 0 < Real.log 2 := by linarith
  have hKL : ∀ x, P x * Real.logb 2 (P x / Q x) =
      (Q x * InformationTheory.klFun (1 + t x) + (P x - Q x)) / Real.log 2 := by
    intro x
    rcases eq_or_lt_of_le (hQ0 x) with h | h
    · have hp := hsupp x h.symm
      rw [hp, ← h]; simp
    · have hp : P x = Q x * (1 + t x) := by
        simp only [htdef]; field_simp; ring
      rw [Real.logb, InformationTheory.klFun_apply]
      have : 1 + t x = P x / Q x := by simp only [htdef]; ring
      rw [this]; field_simp; rw [hp]; field_simp; ring
  have hchi : ∀ x, (P x - Q x) ^ 2 / Q x = Q x * t x ^ 2 := by
    intro x
    rcases eq_or_lt_of_le (hQ0 x) with h | h
    · have hp := hsupp x h.symm
      rw [hp, ← h]; simp
    · simp only [htdef]; field_simp
  have htb : ∀ x, Q x ≠ 0 → |t x| ≤ R := fun x hx => hr x hx
  have hc0 : ∀ x, 0 ≤ Q x * t x ^ 2 := fun x => mul_nonneg (hQ0 x) (sq_nonneg _)
  have hcle : ∀ x, Q x * t x ^ 2 ≤ R ^ 2 * Q x := by
    intro x
    by_cases h : Q x = 0
    · rw [h]; simp
    · have := htb x h
      have : t x ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      nlinarith [hQ0 x]
  have herr : ∀ x, |Q x * InformationTheory.klFun (1 + t x) - Q x * t x ^ 2 / 2| ≤
      12 * R * (Q x * t x ^ 2) := by
    intro x
    by_cases h : Q x = 0
    · rw [h]; simp
    · have h1 := htb x h
      have h2 := LSK_klFun_sub_sq_le (t x) (by linarith)
      have : Q x * InformationTheory.klFun (1 + t x) - Q x * t x ^ 2 / 2 =
          Q x * (InformationTheory.klFun (1 + t x) - t x ^ 2 / 2) := by ring
      rw [this, abs_mul, abs_of_nonneg (hQ0 x)]
      have h3 : 12 * |t x| ^ 3 ≤ 12 * R * t x ^ 2 := by
        have : |t x| ^ 3 = |t x| * t x ^ 2 := by rw [← sq_abs (t x)]; ring
        rw [this]; nlinarith [sq_nonneg (t x), abs_nonneg (t x)]
      calc Q x * |InformationTheory.klFun (1 + t x) - t x ^ 2 / 2| ≤ Q x * (12 * R * t x ^ 2) :=
            mul_le_mul_of_nonneg_left (h2.trans h3) (hQ0 x)
        _ = 12 * R * (Q x * t x ^ 2) := by ring
  have habd : ∀ x, ‖Q x * InformationTheory.klFun (1 + t x)‖ ≤ Q x := by
    intro x
    by_cases h : Q x = 0
    · rw [h]; simp
    · have h1 := htb x h
      have htm : -1 ≤ t x := by rw [abs_le] at h1; linarith
      have hu := LSK_klFun_le_sq (t x) htm
      have hn := InformationTheory.klFun_nonneg (show 0 ≤ 1 + t x by linarith)
      have : t x ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (t x)]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hQ0 x) hn)]
      nlinarith [hQ0 x]
  have hsa : Summable fun x => Q x * InformationTheory.klFun (1 + t x) :=
    Summable.of_norm_bounded hQs habd
  have hsc : Summable fun x => Q x * t x ^ 2 :=
    Summable.of_nonneg_of_le hc0 (fun x => (hcle x).trans (le_of_eq rfl)) (hQs.mul_left (R ^ 2))
  set A := ∑' x, Q x * InformationTheory.klFun (1 + t x) with hA
  set χ := ∑' x, Q x * t x ^ 2 with hχ
  have hKLeq : discreteKLBits P Q = A / Real.log 2 := by
    unfold discreteKLBits
    simp_rw [hKL]
    rw [tsum_div_const, Summable.tsum_add hsa (hPs.sub hQs), Summable.tsum_sub hPs hQs, hsum]
    simp [hA]
  have hchieq : chiSquareDiv P Q = χ := by
    unfold chiSquareDiv; simp_rw [hchi]; rfl
  have hD : |A - χ / 2| ≤ 12 * R * χ := by
    have hs2 : Summable fun x => Q x * t x ^ 2 / 2 := hsc.div_const 2
    have : A - χ / 2 = ∑' x, (Q x * InformationTheory.klFun (1 + t x) - Q x * t x ^ 2 / 2) := by
      rw [Summable.tsum_sub hsa hs2, tsum_div_const]
    rw [this]
    have hsd : Summable fun x => Q x * InformationTheory.klFun (1 + t x) - Q x * t x ^ 2 / 2 :=
      hsa.sub hs2
    calc |∑' x, (Q x * InformationTheory.klFun (1 + t x) - Q x * t x ^ 2 / 2)|
        ≤ ∑' x, |Q x * InformationTheory.klFun (1 + t x) - Q x * t x ^ 2 / 2| := by
          have := norm_tsum_le_tsum_norm hsd.norm
          simpa [Real.norm_eq_abs] using this
      _ ≤ ∑' x, 12 * R * (Q x * t x ^ 2) :=
          Summable.tsum_le_tsum herr hsd.abs (hsc.mul_left _)
      _ = 12 * R * χ := by rw [tsum_mul_left]
  have hχ0 : 0 ≤ χ := tsum_nonneg hc0
  have hχR : χ ≤ R ^ 2 := by
    calc χ ≤ ∑' x, R ^ 2 * Q x := Summable.tsum_le_tsum hcle hsc (hQs.mul_left _)
      _ = R ^ 2 := by rw [tsum_mul_left, hQ1, mul_one]
  rw [hKLeq, hchieq]
  constructor
  · have : A / Real.log 2 - χ / (2 * Real.log 2) = (A - χ / 2) / Real.log 2 := by
      field_simp
    rw [this, abs_div, abs_of_pos hlpos, div_le_iff₀ hlpos]
    have h1 : 12 * R * χ ≤ 12 * R * R ^ 2 := by
      apply mul_le_mul_of_nonneg_left hχR; positivity
    have h3 : 0 ≤ R ^ 3 := by positivity
    nlinarith
  · by_cases hz : χ = 0
    · refine ⟨0, by simp [hR0], ?_⟩
      rw [hz] at hD
      have : A - 0 / 2 = 0 := by
        have := abs_nonneg (A - 0 / 2); rw [mul_zero] at hD; exact abs_eq_zero.mp (le_antisymm hD this)
      have hA0 : A = 0 := by linarith
      rw [hA0, hz]; simp
    · have hpos : 0 < χ := lt_of_le_of_ne hχ0 (Ne.symm hz)
      refine ⟨2 * (A - χ / 2) / χ, ?_, ?_⟩
      · rw [abs_div, abs_mul, abs_of_pos hpos, div_le_iff₀ hpos]
        norm_num
        nlinarith
      · field_simp; ring
end LeakageSpectral.Shannon
open LeakageSpectral.Shannon in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type u} (p q : PMF X), p.support ⊆ q.support →
      ∀ R : ℝ, R < 1 → (∀ x ∈ q.support, |(p x).toReal / (q x).toReal - 1| ≤ R) →
        |discreteKLBits (fun x => (p x).toReal) (fun x => (q x).toReal) -
            chiSquareDiv (fun x => (p x).toReal) (fun x => (q x).toReal) / (2 * Real.log 2)| ≤ C * R ^ 3 ∧
        ∃ E : ℝ, |E| ≤ C * R ∧
          discreteKLBits (fun x => (p x).toReal) (fun x => (q x).toReal) =
            chiSquareDiv (fun x => (p x).toReal) (fun x => (q x).toReal) / (2 * Real.log 2) * (1 + E) := by
  refine ⟨24, by norm_num, ?_⟩
  intro X p q hsub R hR hr
  have hne : ∀ x, (q x ≠ 0 ↔ (q x).toReal ≠ 0) := fun x => by
    rw [ENNReal.toReal_ne_zero]; simp [PMF.apply_ne_top]
  have hR0 : 0 ≤ R := by
    obtain ⟨x, hx⟩ := q.support_nonempty
    exact (abs_nonneg _).trans (hr x hx)
  have hPs : Summable fun x => (p x).toReal := ENNReal.summable_toReal (PMF.tsum_coe_ne_top p)
  have hQs : Summable fun x => (q x).toReal := ENNReal.summable_toReal (PMF.tsum_coe_ne_top q)
  have hP1 : ∑' x, (p x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun x => PMF.apply_ne_top p x), PMF.tsum_coe]; simp
  have hQ1 : ∑' x, (q x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun x => PMF.apply_ne_top q x), PMF.tsum_coe]; simp
  refine LSK3_real _ _ (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) hPs hQs
    (hP1.trans hQ1.symm) hQ1 ?_ R hR hR0 ?_
  · intro x hx
    by_contra hp
    have hp' : p x ≠ 0 := fun h => hp (by simp [h])
    have := hsub ((PMF.mem_support_iff p x).2 hp')
    exact ((hne x).1 ((PMF.mem_support_iff q x).1 this)) hx
  · intro x hx
    exact hr x ((PMF.mem_support_iff q x).2 ((hne x).2 hx))
