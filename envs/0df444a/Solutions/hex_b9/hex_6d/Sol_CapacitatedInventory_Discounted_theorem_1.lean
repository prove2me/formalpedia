-- Prove2me | solution 1 for CapacitatedInventory.Discounted.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @naimengye
-- created : 2026-11-25T18:36:52.412988+00:00
-- url     : https://prove2.me/submissions/1f076aba-ae9a-49ff-9dfb-1528db7866ec

import Mathlib
import Definitions.hex_10.hex_11.Def_CapacitatedInventory_Discounted_Model

section  -- helper module InvT1
open MeasureTheory Filter
open scoped ENNReal

namespace CapacitatedInventory.Discounted.T1

lemma G_bound (M : Data) (hM : M.Standing) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y, M.G y ≤ A * (1 + |y| ^ M.p) := by
  obtain ⟨C, hC⟩ := hM.G_growth.bound
  rw [Filter.Eventually, mem_cocompact] at hC
  obtain ⟨K, hK, hKs⟩ := hC
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hM.G_contDiff.continuous.continuousOn
  refine ⟨|B| + |C|, by positivity, fun y => ?_⟩
  have hyp : 0 ≤ |y| ^ M.p := by positivity
  by_cases hy : y ∈ K
  · have := hB y hy
    have h1 : M.G y ≤ ‖M.G y‖ := le_abs_self _
    have : B ≤ |B| := le_abs_self _
    nlinarith [abs_nonneg C, abs_nonneg B]
  · have := hKs hy
    simp only [Set.mem_setOf_eq, Real.norm_eq_abs, abs_pow, abs_abs] at this
    have h1 : M.G y ≤ |M.G y| := le_abs_self _
    have : C ≤ |C| := le_abs_self _
    nlinarith [abs_nonneg C, abs_nonneg B]

lemma state_bound (b : ℝ) (π : ℕ → ℝ → ℝ) (hπ : IsPolicySeq b π) (x : ℝ) (ω : ℕ → ℝ) :
    ∀ t, |stateSeq dynamics π x ω t| ≤ |x| + t * b + ∑ j ∈ Finset.range t, |ω j| := by
  intro t
  induction t with
  | zero => simp [stateSeq]
  | succ t ih =>
    simp only [stateSeq, dynamics, Finset.sum_range_succ]
    have hf := (hπ t).2 (stateSeq dynamics π x ω t)
    simp only [feasibleSet, Set.mem_Icc] at hf
    set z := stateSeq dynamics π x ω t
    have h1 : |π t z| ≤ |z| + b := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le z, le_abs_self z, hf.1, hf.2]
    have h2 : |π t z - ω t| ≤ |π t z| + |ω t| := abs_sub _ _
    push_cast
    linarith


lemma pow3 (n : ℕ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ (n + 1) ≤ 3 ^ n * (a ^ (n + 1) + b ^ (n + 1) + c ^ (n + 1)) := by
  have := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin 3))) (f := ![a, b, c])
    (by intro i _; fin_cases i <;> simp [ha, hb, hc]) n
  simpa [Fin.sum_univ_three, add_assoc] using this

lemma stage_real (p n : ℕ) (hp : p = n + 1) (c A b x z y Gy : ℝ) (t : ℕ) (ω : ℕ → ℝ)
    (hc : 0 ≤ c) (hA : 0 ≤ A) (hb : 0 ≤ b) (hG : Gy ≤ A * (1 + |y| ^ p))
    (hzy : z ≤ y) (hyz : y ≤ z + b)
    (hz : |z| ≤ |x| + t * b + ∑ j ∈ Finset.range t, |ω j|) :
    c * (y - z) + Gy ≤ c * b + A + A * 3 ^ n * (|x| ^ p + (((t : ℝ) + 1) * b) ^ p) +
      A * 3 ^ n * (t : ℝ) ^ n * ∑ j ∈ Finset.range t, |ω j| ^ p := by
  subst hp
  set S := ∑ j ∈ Finset.range t, |ω j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hy : |y| ≤ |x| + ((t : ℝ) + 1) * b + S := by
    have : |y| ≤ |z| + b := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le z, le_abs_self z]
    linarith
  have h1 : c * (y - z) ≤ c * b := mul_le_mul_of_nonneg_left (by linarith) hc
  have h2 : |y| ^ (n + 1) ≤ (|x| + ((t : ℝ) + 1) * b + S) ^ (n + 1) :=
    pow_le_pow_left₀ (abs_nonneg _) hy _
  have h3 := pow3 n |x| (((t : ℝ) + 1) * b) S (abs_nonneg _) (by positivity) hS
  have h4 : S ^ (n + 1) ≤ (t : ℝ) ^ n * ∑ j ∈ Finset.range t, |ω j| ^ (n + 1) := by
    have := pow_sum_le_card_mul_sum_pow (s := Finset.range t) (f := fun j => |ω j|)
      (fun j _ => abs_nonneg _) n
    simpa using this
  have hA3 : 0 ≤ A * 3 ^ n := by positivity
  have h5 : A * |y| ^ (n + 1) ≤ A * (3 ^ n * (|x| ^ (n + 1) + (((t : ℝ) + 1) * b) ^ (n + 1) +
      (t : ℝ) ^ n * ∑ j ∈ Finset.range t, |ω j| ^ (n + 1))) := by
    apply mul_le_mul_of_nonneg_left _ hA
    calc |y| ^ (n + 1) ≤ _ := h2
      _ ≤ _ := h3
      _ ≤ _ := by gcongr
  nlinarith

end CapacitatedInventory.Discounted.T1

open CapacitatedInventory.Discounted CapacitatedInventory.Discounted.T1 in
theorem CapacitatedInventory.Discounted.T1.cost_bound (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, ∀ π : ℕ → ℝ → ℝ, IsPolicySeq b π → ∀ x : ℝ,
      cost M π x ≤ ENNReal.ofReal (K * (1 + |x| ^ M.p)) := by
  obtain ⟨A, hA0, hA⟩ := G_bound M hM
  obtain ⟨n, hn⟩ : ∃ n, M.p = n + 1 := ⟨M.p - 1, by have := hM.p_pos; omega⟩
  haveI := hM.μ_prob
  set m := ∫ d, |d| ^ M.p ∂M.μ with hm_def
  have hm0 : 0 ≤ m := integral_nonneg (fun _ => by positivity)
  have hmint : Integrable (fun d : ℝ => |d| ^ M.p) M.μ := by
    have := (hM.moments M.p le_rfl).abs
    simpa [abs_pow] using this
  have hα0 : 0 ≤ M.α := hM.α_pos.le
  have hα1 : ‖M.α‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hα0]; exact hM.α_lt_one
  set K0 := M.c * b + A + A * 3 ^ n * (1 + b ^ M.p + m) with hK0
  have hc := hM.c_nonneg
  have hK00 : 0 ≤ K0 := by positivity
  have hsum : Summable (fun t : ℕ => M.α ^ t * ((t : ℝ) + 1) ^ M.p) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one M.p hα1
    have h2 := (summable_nat_add_iff 1).mpr h
    have h3 := h2.mul_left (M.α⁻¹)
    refine h3.congr fun t => ?_
    push_cast
    rw [pow_succ]
    field_simp [hM.α_pos.ne']
  refine ⟨K0 * ∑' t : ℕ, M.α ^ t * ((t : ℝ) + 1) ^ M.p, fun π hπ x => ?_⟩
  let F : ℕ → (ℕ → ℝ) → ℝ := fun t ω =>
    M.c * b + A + A * 3 ^ n * (|x| ^ M.p + (((t : ℝ) + 1) * b) ^ M.p) +
      A * 3 ^ n * (t : ℝ) ^ n * ∑ j ∈ Finset.range t, |ω j| ^ M.p
  let g : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun t ω => ENNReal.ofReal (M.α ^ t) * ENNReal.ofReal (F t ω)
  have hpt : ∀ ω t, ENNReal.ofReal M.α ^ t *
      stageCost M (stateSeq dynamics π x ω t) (π t (stateSeq dynamics π x ω t)) ≤ g t ω := by
    intro ω t
    rw [← ENNReal.ofReal_pow hα0]
    simp only [g]
    gcongr
    unfold stageCost
    apply ENNReal.ofReal_le_ofReal
    have hf := (hπ t).2 (stateSeq dynamics π x ω t)
    simp only [feasibleSet, Set.mem_Icc] at hf
    exact stage_real M.p n hn M.c A b x _ _ _ t ω hc hA0 hb.le (hA _) hf.1 hf.2
      (state_bound b π hπ x ω t)
  have hgm : ∀ t, Measurable (g t) := by
    intro t
    apply Measurable.const_mul
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.const_add
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro j _
    fun_prop
  have hjint : ∀ j, Integrable (fun ω : ℕ → ℝ => |ω j| ^ M.p) (iidSeqLaw M.μ) := by
    intro j
    have := (integrable_map_measure (g := fun d : ℝ => |d| ^ M.p) (f := fun ω : ℕ → ℝ => ω j)
      (μ := iidSeqLaw M.μ) (by fun_prop) (measurable_pi_apply j).aemeasurable).mp
    apply this
    unfold iidSeqLaw
    rw [Measure.infinitePi_map_eval]
    exact hmint
  have hjval : ∀ j, ∫ ω, |ω j| ^ M.p ∂(iidSeqLaw M.μ) = m := by
    intro j
    rw [hm_def]
    conv_rhs => rw [← Measure.infinitePi_map_eval (fun _ : ℕ => M.μ) j]
    rw [integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)]
    rfl
  have : IsProbabilityMeasure (iidSeqLaw M.μ) := by unfold iidSeqLaw; infer_instance
  have hgi : ∀ t, ∫⁻ ω, g t ω ∂(iidSeqLaw M.μ) ≤
      ENNReal.ofReal (M.α ^ t * ((t : ℝ) + 1) ^ M.p) * ENNReal.ofReal (K0 * (1 + |x| ^ M.p)) := by
    intro t
    have hFint : Integrable (F t) (iidSeqLaw M.μ) :=
      (integrable_const _).add ((integrable_finsetSum _ fun j _ => hjint j).const_mul _)
    have hFnn : 0 ≤ᵐ[iidSeqLaw M.μ] F t := Filter.Eventually.of_forall fun ω => by
      simp only [F]; positivity
    have hFm : Measurable (F t) := by
      apply Measurable.const_add
      apply Measurable.const_mul
      apply Finset.measurable_sum
      intro j _
      fun_prop
    simp only [g]
    rw [lintegral_const_mul _ hFm.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hFint hFnn]
    have hval : ∫ ω, F t ω ∂(iidSeqLaw M.μ) =
        M.c * b + A + A * 3 ^ n * (|x| ^ M.p + (((t : ℝ) + 1) * b) ^ M.p) +
          A * 3 ^ n * (t : ℝ) ^ n * (t * m) := by
      simp only [F]
      rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun j _ => hjint j).const_mul _),
        integral_const, integral_const_mul, integral_finsetSum _ fun j _ => hjint j]
      simp [hjval]
    rw [hval, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc (M.α ^ t)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα0 t)
    have hu : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ M.p := one_le_pow₀ (by linarith [t.cast_nonneg (α := ℝ)])
    have htp : (t : ℝ) ^ n * t ≤ ((t : ℝ) + 1) ^ M.p := by
      rw [hn, pow_succ]; gcongr <;> linarith
    have hX : 0 ≤ |x| ^ M.p := by positivity
    have hbp : (((t : ℝ) + 1) * b) ^ M.p = ((t : ℝ) + 1) ^ M.p * b ^ M.p := mul_pow _ _ _
    rw [hbp]
    set u := ((t : ℝ) + 1) ^ M.p
    have hA3 : 0 ≤ A * 3 ^ n := by positivity
    have hbp0 : 0 ≤ b ^ M.p := by positivity
    have e1 : A * 3 ^ n * (t : ℝ) ^ n * (t * m) ≤ A * 3 ^ n * u * m := by
      have : (t : ℝ) ^ n * (t * m) ≤ u * m := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right htp hm0
      nlinarith
    have e2 : u * K0 * (1 + |x| ^ M.p) = u * K0 + u * K0 * |x| ^ M.p := by ring
    have e3 : (M.c * b + A) ≤ u * (M.c * b + A) := by nlinarith [mul_nonneg hc hb.le]
    have e4 : A * 3 ^ n * |x| ^ M.p ≤ u * K0 * |x| ^ M.p := by
      have : A * 3 ^ n ≤ u * K0 := by
        rw [hK0]; nlinarith [mul_nonneg hc hb.le, mul_nonneg hA3 hbp0, mul_nonneg hA3 hm0]
      exact mul_le_mul_of_nonneg_right this hX
    have e5 : u * K0 = u * (M.c * b + A) + u * (A * 3 ^ n) + u * (A * 3 ^ n * b ^ M.p) +
        u * (A * 3 ^ n * m) := by rw [hK0]; ring
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ u) hA3]
  calc cost M π x ≤ ∫⁻ ω, ∑' t, g t ω ∂(iidSeqLaw M.μ) :=
        lintegral_mono fun ω => ENNReal.tsum_le_tsum (hpt ω)
    _ = ∑' t, ∫⁻ ω, g t ω ∂(iidSeqLaw M.μ) := lintegral_tsum fun t => (hgm t).aemeasurable
    _ ≤ ∑' t : ℕ, ENNReal.ofReal (M.α ^ t * ((t : ℝ) + 1) ^ M.p) *
          ENNReal.ofReal (K0 * (1 + |x| ^ M.p)) := ENNReal.tsum_le_tsum hgi
    _ = ENNReal.ofReal (K0 * (∑' t : ℕ, M.α ^ t * ((t : ℝ) + 1) ^ M.p) * (1 + |x| ^ M.p)) := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun t => by positivity) hsum,
          ← ENNReal.ofReal_mul (tsum_nonneg fun t => by positivity)]
        congr 1; ring
end

open MeasureTheory
open scoped ENNReal

theorem solution (M : CapacitatedInventory.Discounted.Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, ∀ π : ℕ → ℝ → ℝ, CapacitatedInventory.Discounted.IsPolicySeq b π → ∀ x : ℝ,
      CapacitatedInventory.Discounted.cost M π x ≤ ENNReal.ofReal (K * (1 + |x| ^ M.p)) :=
  CapacitatedInventory.Discounted.T1.cost_bound M hM b hb
