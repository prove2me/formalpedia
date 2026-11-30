-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.hard_instance_concentration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:44:13.105854+00:00
-- url     : https://prove2.me/submissions/c3df7cbe-2fdf-4035-86b4-bcb96b2ebabc

import Mathlib
import Definitions.hex_35.hex_97.Def_WangRenyiEntropy_Noninteger_HardInstance
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CONCAux
open WangRenyiEntropy.Noninteger
instance hardPrior_prob {M : ℝ} (m : ℕ) (ν : BoundedLaw M) :
    IsProbabilityMeasure (hardPrior m ν) := by
  unfold hardPrior; infer_instance
lemma ae_mem {M : ℝ} (ν : BoundedLaw M) : ∀ᵐ x ∂(ν.law : Measure ℝ), x ∈ Set.Icc 0 M := by
  rw [ae_iff]
  have : (ν.law : Measure ℝ) (Set.Icc 0 M)ᶜ = 0 := by
    rw [measure_compl measurableSet_Icc (measure_ne_top _ _), ν.supported]; simp
  exact this
lemma memLp_of_bdd {M : ℝ} (ν : BoundedLaw M) {g : ℝ → ℝ} (hg : Measurable g) (B : ℝ)
    (hB : ∀ x ∈ Set.Icc 0 M, |g x| ≤ B) : MemLp g 2 (ν.law : Measure ℝ) :=
  MemLp.of_bound hg.aestronglyMeasurable B (by
    filter_upwards [ae_mem ν] with x hx
    simpa [Real.norm_eq_abs] using hB x hx)
lemma sum_facts {M : ℝ} (ν : BoundedLaw M) (m : ℕ) {g : ℝ → ℝ}
    (hg : MemLp g 2 (ν.law : Measure ℝ)) :
    MemLp (fun U : Fin m → ℝ => ∑ i, g (U i)) 2 (hardPrior m ν) ∧
    (∫ U, ∑ i, g (U i) ∂(hardPrior m ν)) = m * ∫ x, g x ∂(ν.law : Measure ℝ) ∧
    Var[fun U : Fin m → ℝ => ∑ i, g (U i); hardPrior m ν] =
      m * Var[g; (ν.law : Measure ℝ)] := by
  have hcomp : ∀ i : Fin m, MemLp (fun U : Fin m → ℝ => g (U i)) 2 (hardPrior m ν) :=
    fun i => hg.comp_measurePreserving (measurePreserving_eval (fun _ => (ν.law : Measure ℝ)) i)
  refine ⟨memLp_finsetSum _ (fun i _ => hcomp i), ?_, ?_⟩
  · rw [integral_finsetSum _ (fun i _ => (hcomp i).integrable one_le_two)]
    have : ∀ i : Fin m, ∫ U, g (U i) ∂(hardPrior m ν) = ∫ x, g x ∂(ν.law : Measure ℝ) :=
      fun i => integral_comp_eval (μ := fun _ : Fin m => (ν.law : Measure ℝ)) hg.1
    simp [this]
  · have h := variance_sum_pi (μ := fun _ : Fin m => (ν.law : Measure ℝ)) (X := fun _ => g)
      (fun _ => hg)
    have he : (∑ i : Fin m, fun ω : Fin m → ℝ => g (ω i)) = fun U => ∑ i, g (U i) := by
      ext U; simp [Finset.sum_apply]
    rw [he] at h
    change Var[fun U : Fin m → ℝ => ∑ i, g (U i); Measure.pi fun _ => (ν.law : Measure ℝ)] = _
    rw [h]; simp
lemma dev_sq {M : ℝ} (ν : BoundedLaw M) (m : ℕ) {g : ℝ → ℝ}
    (hg : MemLp g 2 (ν.law : Measure ℝ)) :
    (∫ U, (∑ i, g (U i) - m * ∫ x, g x ∂(ν.law : Measure ℝ)) ^ 2 ∂(hardPrior m ν)) ≤
      m * ∫ x, g x ^ 2 ∂(ν.law : Measure ℝ) := by
  obtain ⟨h1, h2, h3⟩ := sum_facts ν m hg
  rw [← h2, ← variance_eq_integral h1.aemeasurable, h3]
  gcongr
  exact variance_le_expectation_sq hg.1
lemma rpow_lip {α : ℝ} (hα : 0 < α) {x y : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hy : y ∈ Set.Icc (1 / 2 : ℝ) 1) :
    |x ^ α - y ^ α| ≤ α * (2 : ℝ) ^ (max (1 - α) 0) * |x - y| := by
  have hpos : ∀ z ∈ Set.Icc (1 / 2 : ℝ) 1, 0 < z := fun z hz => by linarith [hz.1]
  have hdiff : ∀ z ∈ Set.Icc (1 / 2 : ℝ) 1, DifferentiableAt ℝ (fun z : ℝ => z ^ α) z :=
    fun z hz => (Real.hasDerivAt_rpow_const (Or.inl (hpos z hz).ne')).differentiableAt
  have hbound : ∀ z ∈ Set.Icc (1 / 2 : ℝ) 1,
      ‖deriv (fun z : ℝ => z ^ α) z‖ ≤ α * (2 : ℝ) ^ (max (1 - α) 0) := by
    intro z hz
    rw [(Real.hasDerivAt_rpow_const (Or.inl (hpos z hz).ne')).deriv, Real.norm_eq_abs,
      abs_of_nonneg (by have := Real.rpow_nonneg (hpos z hz).le (α - 1); positivity)]
    gcongr
    rcases le_or_gt 1 α with h | h
    · rw [max_eq_right (by linarith), Real.rpow_zero]
      exact Real.rpow_le_one (hpos z hz).le hz.2 (by linarith)
    · rw [max_eq_left (by linarith)]
      calc z ^ (α - 1) ≤ (1 / 2 : ℝ) ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hz.1 (by linarith)
        _ = 2 ^ (1 - α) := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
            ring_nf
  have := (convex_Icc (1 / 2 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le hdiff hbound hy hx
  simpa [Real.norm_eq_abs] using this
lemma log_close {F f θε : ℝ} (hf : 0 < f) (hF : 0 < F) (hθε : θε ≤ 1 / 2)
    (h : |F - f| ≤ θε * f) : |Real.log F - Real.log f| ≤ 2 * θε := by
  rw [← Real.log_div hF.ne' hf.ne']
  set y := F / f
  have hy1 : |y - 1| ≤ θε := by
    have : y - 1 = (F - f) / f := by simp [y]; field_simp
    rw [this, abs_div, abs_of_pos hf, div_le_iff₀ hf]; exact h
  have hy0 : 1 / 2 ≤ y := by
    have := (abs_le.mp hy1).1; linarith
  have hypos : 0 < y := by linarith
  rw [abs_le]; constructor
  · have h2 : Real.log y⁻¹ ≤ y⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hypos)
    rw [Real.log_inv] at h2
    have h3 : y⁻¹ - 1 = (1 - y) / y := by field_simp
    have h4 : (1 - y) / y ≤ 2 * θε := by
      rw [div_le_iff₀ hypos]
      have := (abs_le.mp hy1).2; have := (abs_le.mp hy1).1
      nlinarith [abs_nonneg (y - 1)]
    linarith
  · have := Real.log_le_sub_one_of_pos hypos
    have := (abs_le.mp hy1).2
    have : 0 ≤ θε := le_trans (abs_nonneg _) hy1
    linarith
end CONCAux
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CONCAux
open WangRenyiEntropy.Noninteger
lemma F_eq (d m s : ℕ) (hs : 1 ≤ s) (hms : m + s ≤ d) (t α : ℝ) (ht : 0 ≤ t) (hα : 0 < α)
    (U : Fin m → ℝ) (hU : ∀ j, 0 ≤ U j) (hR : 1 / 2 ≤ hardRemainder t U) :
    ∑ i, Real.rpow (hardVec d m s t U i) α =
      t ^ α * ∑ i, (U i) ^ α + (s : ℝ) ^ (1 - α) * (hardRemainder t U) ^ α := by
  set R := hardRemainder t U
  have key : ∀ i : Fin d, Real.rpow (hardVec d m s t U i) α =
      (fun k : ℕ => if h : k < m then (t * U ⟨k, h⟩) ^ α
        else if k < m + s then (R / s) ^ α else 0) i := by
    intro i
    have hc : (∀ j, 0 ≤ U j) ∧ 1 / 2 ≤ hardRemainder t U := ⟨hU, hR⟩
    simp only [hardVec]
    rw [if_pos hc]
    split_ifs <;> simp [Real.rpow_eq_pow, Real.zero_rpow hα.ne', R]
  rw [Finset.sum_congr rfl (fun i _ => key i), Fin.sum_univ_eq_sum_range
    (fun k : ℕ => if h : k < m then (t * U ⟨k, h⟩) ^ α
        else if k < m + s then (R / s) ^ α else 0) d]
  obtain ⟨r, rfl⟩ : ∃ r, d = m + s + r := ⟨d - (m + s), by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have e1 : ∑ x ∈ Finset.range m, (fun k : ℕ => if h : k < m then (t * U ⟨k, h⟩) ^ α
        else if k < m + s then (R / s) ^ α else 0) x = t ^ α * ∑ i, (U i) ^ α := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [dif_pos i.2]
    rw [Real.mul_rpow ht (hU i)]
  have e2 : ∑ x ∈ Finset.range s, (fun k : ℕ => if h : k < m then (t * U ⟨k, h⟩) ^ α
        else if k < m + s then (R / s) ^ α else 0) (m + x) = (s : ℝ) * (R / s) ^ α := by
    rw [Finset.sum_congr rfl (g := fun _ => (R / s) ^ α)]
    · simp
    · intro x hx
      have : x < s := Finset.mem_range.mp hx
      simp only [dif_neg (show ¬ m + x < m by omega), if_pos (show m + x < m + s by omega)]
  have e3 : ∑ x ∈ Finset.range r, (fun k : ℕ => if h : k < m then (t * U ⟨k, h⟩) ^ α
        else if k < m + s then (R / s) ^ α else 0) (m + s + x) = 0 := by
    refine Finset.sum_eq_zero (fun x _ => ?_)
    simp only [dif_neg (show ¬ m + s + x < m by omega), if_neg (show ¬ m + s + x < m + s by omega)]
  rw [e1, e2, e3, add_zero]
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  have hR0 : 0 ≤ R := by linarith
  congr 1
  rw [Real.div_rpow hR0 hspos.le, Real.rpow_sub hspos, Real.rpow_one]
  field_simp
lemma sq_rpow {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : (x ^ y) ^ 2 = x ^ (2 * y) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; ring_nf
end CONCAux
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open WangRenyiEntropy.Noninteger CONCAux
lemma two_sq (X Y : ℝ) : (X + Y) ^ 2 ≤ 2 * X ^ 2 + 2 * Y ^ 2 := by
  nlinarith [sq_nonneg (X - Y)]
lemma pointwise (α : ℝ) (hα : 0 < α) (hα1 : α ≠ 1) (d m s : ℕ) (hs : 1 ≤ s) (hms : m + s ≤ d)
    (t ε μ a : ℝ) (ht : 0 < t) (hε : 0 < ε) (hε16 : ε ≤ 1 / 16) (hμ0 : 0 ≤ μ) (ha0 : 0 ≤ a)
    (hER : 4 / 5 ≤ 1 - m * t * μ) (U : Fin m → ℝ) (hnn : ∀ j, 0 ≤ U j)
    (hdev : |∑ i, U i - m * μ| < 3 / (10 * t))
    (hZU : 2 * t ^ (2 * α) * (∑ i, U i ^ α - m * a) ^ 2 +
      2 * ((s : ℝ) ^ (2 - 2 * α) * α ^ 2 * (4 : ℝ) ^ (max (1 - α) 0) * t ^ 2) *
        (∑ i, U i - m * μ) ^ 2
      < ((min |1 - α| 1 / 4) * ε * ((m : ℝ) * t ^ α * a +
          (s : ℝ) ^ (1 - α) * (1 - m * t * μ) ^ α)) ^ 2) :
    |Real.log (∑ i, Real.rpow (hardVec d m s t U i) α) / (1 - α) - hardLevel α m s t μ a| ≤ ε := by
  have h1α : 0 < |1 - α| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hα1))
  set θ := min |1 - α| 1 / 4 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθle : θ ≤ |1 - α| / 4 := by rw [hθ]; gcongr; exact min_le_left _ _
  have hθle1 : θ ≤ 1 / 4 := by rw [hθ]; gcongr; exact min_le_right _ _
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  set f := (m : ℝ) * t ^ α * a + (s : ℝ) ^ (1 - α) * (1 - m * t * μ) ^ α with hf
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hER1 : 1 - m * t * μ ≤ 1 := by
    have : 0 ≤ m * t * μ := by positivity
    linarith
  have hflb : (4 / 5 : ℝ) ^ α * (s : ℝ) ^ (1 - α) ≤ f := by
    have h1 : 0 ≤ (m : ℝ) * t ^ α * a := by positivity
    have h2 : (4 / 5 : ℝ) ^ α ≤ (1 - m * t * μ) ^ α :=
      Real.rpow_le_rpow (by norm_num) hER hα.le
    have h3 : 0 ≤ (s : ℝ) ^ (1 - α) := Real.rpow_nonneg hspos.le _
    have := mul_le_mul_of_nonneg_right h2 h3
    linarith
  have hfpos : 0 < f := lt_of_lt_of_le (by positivity) hflb
  set κ := (s : ℝ) ^ (2 - 2 * α) * α ^ 2 * (4 : ℝ) ^ (max (1 - α) 0) * t ^ 2 with hκ
  have hdev' : t * (∑ i, U i - m * μ) < 3 / 10 := by
    have := (abs_lt.mp hdev).2
    rw [lt_div_iff₀ (by positivity)] at this
    have e : (∑ i, U i - m * μ) * (10 * t) = 10 * (t * (∑ i, U i - m * μ)) := by ring
    linarith
  have hR : 1 / 2 ≤ hardRemainder t U := by
    unfold hardRemainder
    have : t * ∑ i, U i = t * (∑ i, U i - m * μ) + m * t * μ := by ring
    linarith
  have hFeq := F_eq d m s hs hms t α ht.le hα U hnn hR
  have hS0 : 0 ≤ ∑ i, U i := Finset.sum_nonneg (fun i _ => hnn i)
  have hR1 : hardRemainder t U ≤ 1 := by
    unfold hardRemainder; have : 0 ≤ t * ∑ i, U i := by positivity
    linarith
  have hlip := rpow_lip hα ⟨hR, hR1⟩ ⟨by linarith, hER1⟩
  have hRE : hardRemainder t U - (1 - m * t * μ) = -(t * (∑ i, U i - m * μ)) := by
    unfold hardRemainder; ring
  rw [hRE, abs_neg, abs_mul, abs_of_pos ht] at hlip
  set F := t ^ α * ∑ i, (U i) ^ α + (s : ℝ) ^ (1 - α) * (hardRemainder t U) ^ α with hF
  have hFf : F - f = t ^ α * (∑ i, U i ^ α - m * a) +
      (s : ℝ) ^ (1 - α) * ((hardRemainder t U) ^ α - (1 - m * t * μ) ^ α) := by
    rw [hF, hf]; ring
  set X := t ^ α * |∑ i, U i ^ α - m * a| with hX
  set Y := (s : ℝ) ^ (1 - α) * (α * (2 : ℝ) ^ (max (1 - α) 0) * (t * |∑ i, U i - m * μ|))
    with hY
  have htα : 0 ≤ t ^ α := Real.rpow_nonneg ht.le _
  have hsα : 0 ≤ (s : ℝ) ^ (1 - α) := Real.rpow_nonneg hspos.le _
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have habs : |F - f| ≤ X + Y := by
    rw [hFf]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg htα, abs_of_nonneg hsα]
    exact add_le_add le_rfl (by rw [hY]; exact mul_le_mul_of_nonneg_left hlip hsα)
  have hX2 : X ^ 2 = t ^ (2 * α) * (∑ i, U i ^ α - m * a) ^ 2 := by
    rw [hX, mul_pow, sq_abs, sq_rpow ht.le]
  have h4 : ((2 : ℝ) ^ (max (1 - α) 0)) ^ 2 = (4 : ℝ) ^ (max (1 - α) 0) := by
    rw [sq, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have hs2 : ((s : ℝ) ^ (1 - α)) ^ 2 = (s : ℝ) ^ (2 - 2 * α) := by
    rw [sq_rpow hspos.le]; ring_nf
  have hY2 : Y ^ 2 = κ * (∑ i, U i - m * μ) ^ 2 := by
    rw [hY, hκ]
    have : ((s : ℝ) ^ (1 - α) * (α * (2 : ℝ) ^ (max (1 - α) 0) * (t * |∑ i, U i - m * μ|))) ^ 2
        = ((s : ℝ) ^ (1 - α)) ^ 2 * α ^ 2 * ((2 : ℝ) ^ (max (1 - α) 0)) ^ 2 * t ^ 2 *
          |∑ i, U i - m * μ| ^ 2 := by ring
    rw [this, h4, hs2, sq_abs]
  have hsq : |F - f| ^ 2 ≤ 2 * t ^ (2 * α) * (∑ i, U i ^ α - m * a) ^ 2 +
      2 * κ * (∑ i, U i - m * μ) ^ 2 := by
    have h1 : |F - f| ^ 2 ≤ (X + Y) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    have h2 : (X + Y) ^ 2 ≤ 2 * X ^ 2 + 2 * Y ^ 2 := two_sq X Y
    have h3 : 2 * X ^ 2 + 2 * Y ^ 2 = 2 * t ^ (2 * α) * (∑ i, U i ^ α - m * a) ^ 2 +
        2 * κ * (∑ i, U i - m * μ) ^ 2 := by rw [hX2, hY2]; ring
    linarith
  have hlt : |F - f| < θ * ε * f := by
    have hpos : 0 ≤ θ * ε * f := by positivity
    exact lt_of_pow_lt_pow_left₀ 2 hpos (lt_of_le_of_lt hsq hZU)
  have hFpos : 0 < F := by
    have h1 : 0 ≤ t ^ α * ∑ i, (U i) ^ α :=
      mul_nonneg htα (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hnn i) _))
    have h2 : 0 < (s : ℝ) ^ (1 - α) * (hardRemainder t U) ^ α :=
      mul_pos (Real.rpow_pos_of_pos hspos _) (Real.rpow_pos_of_pos (by linarith) _)
    rw [hF]; linarith
  have hθε : θ * ε ≤ 1 / 2 := by
    have := mul_le_mul hθle1 hε16 hε.le (by norm_num)
    linarith
  have hlog := log_close hfpos hFpos hθε (by linarith)
  have hgoal : |Real.log F / (1 - α) - Real.log f / (1 - α)| ≤ ε := by
    rw [← sub_div, abs_div, div_le_iff₀ h1α]
    have h5 := mul_le_mul_of_nonneg_right hθle hε.le
    have h6 := mul_pos h1α hε
    linarith
  have hlev : hardLevel α m s t μ a = Real.log f / (1 - α) := by
    unfold hardLevel; rw [hf]; simp only [Real.rpow_eq_pow]
  have hsumF : (∑ i, Real.rpow (hardVec d m s t U i) α) = F := by rw [hFeq]
  rw [hsumF, hlev]
  exact hgoal
set_option maxHeartbeats 1000000 in
theorem solution (α : ℝ) (hα : 0 < α) (hα1 : α ≠ 1) (K : ℕ)
    (ν : BoundedLaw ((K : ℝ) ^ 2)) (hμ2 : moment ν 2 ≤ 2) (hμ2α : moment ν (2 * α) ≤ 2)
    (d m s : ℕ) (hs : 1 ≤ s) (hms : m + s ≤ d) (t ε : ℝ) (ht : 0 < t) (hε : 0 < ε)
    (hε16 : ε ≤ 1 / 16) (hER : 4 / 5 ≤ 1 - m * t * moment ν 1) :
    hardPrior m ν {U | ε < |Real.log (∑ i, Real.rpow (hardVec d m s t U i) α) / (1 - α) -
        hardLevel α m s t (moment ν 1) (moment ν α)|} ≤
      ENNReal.ofReal (concBound α m s t ε) := by
  set μ := moment ν 1 with hμ
  set a := moment ν α with ha
  have hid : MemLp (fun x : ℝ => x) 2 (ν.law : Measure ℝ) :=
    memLp_of_bdd ν measurable_id ((K : ℝ) ^ 2) (fun x hx => by
      rw [abs_of_nonneg hx.1]; exact hx.2)
  have hpw : MemLp (fun x : ℝ => x ^ α) 2 (ν.law : Measure ℝ) :=
    memLp_of_bdd ν (measurable_id.pow_const α) (((K : ℝ) ^ 2) ^ α) (fun x hx => by
      rw [abs_of_nonneg (Real.rpow_nonneg hx.1 _)]
      exact Real.rpow_le_rpow hx.1 hx.2 hα.le)
  have hμeq : ∫ x, x ∂(ν.law : Measure ℝ) = μ := by
    rw [hμ]; unfold WangRenyiEntropy.Noninteger.moment; congr 1; funext x; simp [Real.rpow_eq_pow]
  have haeq : ∫ x, x ^ α ∂(ν.law : Measure ℝ) = a := rfl
  have h2 : ∫ x, x ^ 2 ∂(ν.law : Measure ℝ) ≤ 2 := by
    have : ∫ x, x ^ 2 ∂(ν.law : Measure ℝ) = moment ν 2 := by
      unfold WangRenyiEntropy.Noninteger.moment; congr 1; funext x; simp [Real.rpow_eq_pow]
    linarith
  have h2α : ∫ x, (x ^ α) ^ 2 ∂(ν.law : Measure ℝ) ≤ 2 := by
    have : ∫ x, (x ^ α) ^ 2 ∂(ν.law : Measure ℝ) = moment ν (2 * α) := by
      unfold WangRenyiEntropy.Noninteger.moment
      refine integral_congr_ae ?_
      filter_upwards [ae_mem ν] with x hx
      simp only [Real.rpow_eq_pow]
      exact sq_rpow hx.1 α
    linarith
  have hμ0 : 0 ≤ μ := by
    rw [← hμeq]; exact integral_nonneg_of_ae (by filter_upwards [ae_mem ν] with x hx using hx.1)
  have ha0 : 0 ≤ a := by
    rw [← haeq]
    exact integral_nonneg_of_ae (by
      filter_upwards [ae_mem ν] with x hx using Real.rpow_nonneg hx.1 _)
  have hdS := dev_sq ν m hid
  have hdSα := dev_sq ν m hpw
  rw [hμeq] at hdS
  rw [haeq] at hdSα
  obtain ⟨hSmem, hSint, hSvar⟩ := sum_facts ν m hid
  obtain ⟨hSαmem, -, -⟩ := sum_facts ν m hpw
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnull : hardPrior m ν {U | ¬ ∀ j, 0 ≤ U j} = 0 := by
    have : ∀ᵐ U ∂(hardPrior m ν), ∀ j, 0 ≤ U j := by
      rw [ae_all_iff]; intro j
      have := (measurePreserving_eval (fun _ : Fin m => (ν.law : Measure ℝ)) j
        ).quasiMeasurePreserving.ae (ae_mem ν)
      filter_upwards [this] with U hU using hU.1
    rwa [ae_iff] at this
  have hvar : Var[fun U : Fin m → ℝ => ∑ i, U i; hardPrior m ν] ≤ 2 * m := by
    rw [hSvar]
    have := variance_le_expectation_sq (μ := (ν.law : Measure ℝ)) hid.1
    have h' : (ν.law : Measure ℝ)[(fun x : ℝ => x) ^ 2] ≤ 2 := by
      simpa [Pi.pow_apply] using h2
    nlinarith
  have hB : hardPrior m ν {U | 3 / (10 * t) ≤ |∑ i, U i - m * μ|} ≤
      ENNReal.ofReal (24 * m * t ^ 2) := by
    have hcheb := meas_ge_le_variance_div_sq hSmem (c := 3 / (10 * t)) (by positivity)
    rw [hSint, hμeq] at hcheb
    refine le_trans hcheb (ENNReal.ofReal_le_ofReal ?_)
    have hmt : (0 : ℝ) ≤ m * t ^ 2 := by positivity
    calc Var[fun U : Fin m → ℝ => ∑ i, U i; hardPrior m ν] / (3 / (10 * t)) ^ 2
        = Var[fun U : Fin m → ℝ => ∑ i, U i; hardPrior m ν] * (100 * t ^ 2 / 9) := by
          field_simp; ring
      _ ≤ (2 * m) * (100 * t ^ 2 / 9) := by gcongr
      _ = (200 / 9) * (m * t ^ 2) := by ring
      _ ≤ 24 * m * t ^ 2 := by nlinarith
  have h1α : 0 < |1 - α| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hα1))
  set θ := min |1 - α| 1 / 4 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθle : θ ≤ |1 - α| / 4 := by rw [hθ]; gcongr; exact min_le_left _ _
  have hθle1 : θ ≤ 1 / 4 := by rw [hθ]; gcongr; exact min_le_right _ _
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs
  set f := (m : ℝ) * t ^ α * a + (s : ℝ) ^ (1 - α) * (1 - m * t * μ) ^ α with hf
  have hER1 : 1 - m * t * μ ≤ 1 := by
    have : 0 ≤ m * t * μ := by positivity
    linarith
  have hflb : (4 / 5 : ℝ) ^ α * (s : ℝ) ^ (1 - α) ≤ f := by
    have h1 : 0 ≤ (m : ℝ) * t ^ α * a := by positivity
    have h2 : (4 / 5 : ℝ) ^ α ≤ (1 - m * t * μ) ^ α :=
      Real.rpow_le_rpow (by norm_num) hER hα.le
    have h3 : 0 ≤ (s : ℝ) ^ (1 - α) := Real.rpow_nonneg hspos.le _
    nlinarith
  have hfpos : 0 < f := lt_of_lt_of_le (by positivity) hflb
  set κ := (s : ℝ) ^ (2 - 2 * α) * α ^ 2 * (4 : ℝ) ^ (max (1 - α) 0) * t ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  set Z : (Fin m → ℝ) → ℝ := fun U => 2 * t ^ (2 * α) * (∑ i, U i ^ α - m * a) ^ 2 +
      2 * κ * (∑ i, U i - m * μ) ^ 2 with hZ
  have hZint : Integrable Z (hardPrior m ν) := by
    have i1 : Integrable (fun U : Fin m → ℝ => (∑ i, U i ^ α - m * a) ^ 2) (hardPrior m ν) :=
      (hSαmem.sub (memLp_const ((m : ℝ) * a))).integrable_sq
    have i2 : Integrable (fun U : Fin m → ℝ => (∑ i, U i - m * μ) ^ 2) (hardPrior m ν) :=
      (hSmem.sub (memLp_const ((m : ℝ) * μ))).integrable_sq
    exact (i1.const_mul (2 * t ^ (2 * α))).add (i2.const_mul (2 * κ))
  have hZ0 : 0 ≤ᵐ[hardPrior m ν] Z := Filter.Eventually.of_forall (fun U => by
    simp only [hZ, Pi.zero_apply]; positivity)
  have hZE : ∫ U, Z U ∂(hardPrior m ν) ≤ 4 * m * t ^ (2 * α) + 4 * κ * m := by
    have i1 : Integrable (fun U : Fin m → ℝ => (∑ i, U i ^ α - m * a) ^ 2) (hardPrior m ν) :=
      (hSαmem.sub (memLp_const ((m : ℝ) * a))).integrable_sq
    have i2 : Integrable (fun U : Fin m → ℝ => (∑ i, U i - m * μ) ^ 2) (hardPrior m ν) :=
      (hSmem.sub (memLp_const ((m : ℝ) * μ))).integrable_sq
    simp only [hZ]
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
    have ht2 : 0 ≤ t ^ (2 * α) := by positivity
    have e1 : ∫ U, (∑ i, U i ^ α - m * a) ^ 2 ∂(hardPrior m ν) ≤ m * 2 :=
      le_trans hdSα (mul_le_mul_of_nonneg_left h2α hm0)
    have e2 : ∫ U, (∑ i, U i - m * μ) ^ 2 ∂(hardPrior m ν) ≤ m * 2 :=
      le_trans hdS (mul_le_mul_of_nonneg_left h2 hm0)
    have f1 := mul_le_mul_of_nonneg_left e1 (by positivity : (0:ℝ) ≤ 2 * t ^ (2 * α))
    have f2 := mul_le_mul_of_nonneg_left e2 (by positivity : (0:ℝ) ≤ 2 * κ)
    linarith
  set c := (θ * ε * f) ^ 2 with hc
  have hcpos : 0 < c := by positivity
  have hMk : hardPrior m ν {U | c ≤ Z U} ≤
      ENNReal.ofReal ((∫ U, Z U ∂(hardPrior m ν)) / c) := by
    have h := mul_meas_ge_le_integral_of_nonneg hZ0 hZint c
    rw [← ENNReal.ofReal_toReal (measure_ne_top (hardPrior m ν) {U | c ≤ Z U})]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ hcpos]
    rw [measureReal_def] at h
    linarith
  have hsub : {U : Fin m → ℝ | ε < |Real.log (∑ i, Real.rpow (hardVec d m s t U i) α) / (1 - α) -
        hardLevel α m s t μ a|} ⊆
      ({U | ¬ ∀ j, 0 ≤ U j} ∪ {U | 3 / (10 * t) ≤ |∑ i, U i - m * μ|}) ∪ {U | c ≤ Z U} := by
    intro U hU
    by_contra hcon
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, not_le] at hcon hU
    obtain ⟨⟨hnn, hdev⟩, hZU⟩ := hcon
    have := pointwise α hα hα1 d m s hs hms t ε μ a ht hε hε16 hμ0 ha0 hER U hnn hdev hZU
    linarith
  calc hardPrior m ν {U | ε < |Real.log (∑ i, Real.rpow (hardVec d m s t U i) α) / (1 - α) -
        hardLevel α m s t μ a|}
      ≤ hardPrior m ν (({U | ¬ ∀ j, 0 ≤ U j} ∪ {U | 3 / (10 * t) ≤ |∑ i, U i - m * μ|}) ∪
          {U | c ≤ Z U}) := measure_mono hsub
    _ ≤ hardPrior m ν {U | ¬ ∀ j, 0 ≤ U j} +
          hardPrior m ν {U | 3 / (10 * t) ≤ |∑ i, U i - m * μ|} +
          hardPrior m ν {U | c ≤ Z U} :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ 0 + ENNReal.ofReal (24 * m * t ^ 2) +
          ENNReal.ofReal ((∫ U, Z U ∂(hardPrior m ν)) / c) := by
        rw [hnull]; gcongr
    _ ≤ ENNReal.ofReal (concBound α m s t ε) := by
        rw [zero_add, ← ENNReal.ofReal_add (by positivity)
          (div_nonneg (integral_nonneg_of_ae hZ0) hcpos.le)]
        apply ENNReal.ofReal_le_ofReal
        unfold concBound
        simp only [Real.rpow_eq_pow]
        rw [← hθ]
        gcongr
        set w := (s : ℝ) ^ (2 - 2 * α) with hw
        have hw0 : 0 < w := Real.rpow_pos_of_pos hspos _
        set q := (4 / 5 : ℝ) ^ (2 * α) with hq
        have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
        have hq' : (5 / 4 : ℝ) ^ (2 * α) = q⁻¹ := by
          rw [hq, ← Real.inv_rpow (by norm_num)]; norm_num
        have hf2 : q * w ≤ f ^ 2 := by
          have : q * w = ((4 / 5 : ℝ) ^ α * (s : ℝ) ^ (1 - α)) ^ 2 := by
            rw [mul_pow, sq_rpow (by norm_num), sq_rpow hspos.le, hq, hw]; ring_nf
          rw [this]
          exact pow_le_pow_left₀ (by positivity) hflb 2
        have hnum : 0 ≤ 4 * m * t ^ (2 * α) + 4 * κ * m := by positivity
        calc (∫ U, Z U ∂(hardPrior m ν)) / c
            ≤ (4 * m * t ^ (2 * α) + 4 * κ * m) / c := by gcongr
          _ ≤ (4 * m * t ^ (2 * α) + 4 * κ * m) / (θ ^ 2 * ε ^ 2 * (q * w)) := by
              apply div_le_div_of_nonneg_left hnum (by positivity)
              rw [hc, mul_pow, mul_pow]
              gcongr
          _ = 4 * (5 / 4 : ℝ) ^ (2 * α) / θ ^ 2 * (m * t ^ (2 * α) / (w * ε ^ 2) +
                α ^ 2 * (4 : ℝ) ^ (max (1 - α) 0) * m * t ^ 2 / ε ^ 2) := by
              rw [hq', hκ]
              field_simp
