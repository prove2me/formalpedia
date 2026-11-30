-- Prove2me | solution 1 for Roberts1997.RWM.speed_maximizer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:10:48.124238+00:00
-- url     : https://prove2.me/submissions/9c600de0-210e-4dba-9b44-d1c456e58710

import Definitions.hex_eb.hex_1f.Def_Roberts1997_RWM_Speed

section Part1

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace Roberts1997.RWM.F

noncomputable def phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

lemma phi_eq (x : ℝ) : phi x = Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * π) := by
  simp [phi, gaussianPDFReal, div_eq_inv_mul]

lemma phi_cont : Continuous phi := by
  have : phi = fun x => Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * π) := funext phi_eq
  rw [this]; fun_prop

lemma Phi_real (x : ℝ) : Phi x = (gaussianReal 0 1).real (Set.Iic x) := by
  rw [← cdf_eq_real]; rfl

lemma Phi_eq_integral (x : ℝ) : Phi x = ∫ t in Set.Iic x, phi t := by
  rw [Phi_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal]
  · rfl
  · exact setIntegral_nonneg measurableSet_Iic (fun t _ => gaussianPDFReal_nonneg _ _ _)

lemma Iio_eq_Iic (t : ℝ) :
    (gaussianReal 0 1).real (Set.Iio t) = (gaussianReal 0 1).real (Set.Iic t) := by
  have h0 : (gaussianReal 0 1) ({t} : Set ℝ) = 0 :=
    (nullSingletonClass_gaussianReal one_ne_zero).measure_singleton t
  have hreal0 : (gaussianReal 0 1).real ({t} : Set ℝ) = 0 := by
    simp [measureReal_def, h0]
  rw [← Set.Iio_union_right, measureReal_union (by simp) (measurableSet_singleton t), hreal0,
    add_zero]

lemma Phi_neg (t : ℝ) : Phi (-t) = 1 - Phi t := by
  have hneg : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hpre : Neg.neg ⁻¹' Set.Ici t = Set.Iic (-t) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
    constructor <;> intro h <;> linarith
  have h1 : (gaussianReal 0 1).real (Set.Iic (-t)) = (gaussianReal 0 1).real (Set.Ici t) := by
    rw [← hpre, ← map_measureReal_apply (f := Neg.neg) (by fun_prop) measurableSet_Ici, hneg]
  have h2 : (gaussianReal 0 1).real (Set.Ici t)
      + (gaussianReal 0 1).real (Set.Iio t) = 1 := by
    rw [← Set.compl_Ici, measureReal_add_measureReal_compl measurableSet_Ici]
    simp
  rw [Phi_real, h1, Phi_real]
  rw [Iio_eq_Iic] at h2
  linarith

lemma Phi_zero : Phi 0 = 1 / 2 := by
  have := Phi_neg 0
  rw [neg_zero] at this
  linarith

lemma phi_integrableOn (s : Set ℝ) : IntegrableOn phi s :=
  (integrable_gaussianPDFReal 0 1).integrableOn

lemma Phi_eq (x : ℝ) : Phi x = 1 / 2 + ∫ t in (0 : ℝ)..x, phi t := by
  rw [← intervalIntegral.integral_Iic_sub_Iic (phi_integrableOn _) (phi_integrableOn _),
    ← Phi_eq_integral, ← Phi_eq_integral, Phi_zero]
  ring

lemma hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (phi x) x := by
  have h := (phi_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have : Phi = fun x => 1 / 2 + ∫ t in (0 : ℝ)..x, phi t := funext Phi_eq
  rw [this]
  exact h.const_add _

lemma Phi_cont : Continuous Phi :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Phi x).continuousAt

lemma Phi_mono : Monotone Phi := fun a b h => by
  rw [Phi_real, Phi_real]
  exact measureReal_mono (Set.Iic_subset_Iic.2 h)

lemma hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have : phi = fun x => Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * π) := funext phi_eq
  rw [this]
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    have h := (((hasDerivAt_id x).pow 2).neg).div_const 2
    exact h.congr_deriv (by simp; ring)
  have h2 := (h1.exp).div_const (Real.sqrt (2 * π))
  exact h2.congr_deriv (by ring)

lemma phi_pos (x : ℝ) : 0 < phi x := gaussianPDFReal_pos _ _ _ one_ne_zero

lemma Phi_neg_eq (s : ℝ) :
    Phi (-s) = 1 / 2 - (∫ t in (0 : ℝ)..s, Real.exp (-t ^ 2 / 2)) / Real.sqrt (2 * π) := by
  rw [Phi_neg, Phi_eq]
  have : (fun t => phi t) = fun t => Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * π) := funext phi_eq
  rw [this, intervalIntegral.integral_div]
  ring

end Roberts1997.RWM.F

end Part1

section Part2

open MeasureTheory Real Finset

namespace Roberts1997.RWM.F

noncomputable def P (t : ℝ) : ℝ := ∑ i ∈ range 10, (-t ^ 2 / 2) ^ i / (i.factorial : ℝ)

noncomputable def Q (s : ℝ) : ℝ :=
  ∑ i ∈ range 10, (-1) ^ i / (2 ^ i * (i.factorial : ℝ) * (2 * i + 1)) * s ^ (2 * i + 1)

lemma hasDerivAt_Q (t : ℝ) : HasDerivAt Q (P t) t := by
  unfold Q P
  have h := HasDerivAt.fun_sum (u := range 10)
    (A := fun i s => (-1 : ℝ) ^ i / (2 ^ i * (i.factorial : ℝ) * (2 * i + 1)) * s ^ (2 * i + 1))
    (fun i _ => (hasDerivAt_pow (2 * i + 1) t).const_mul
      ((-1 : ℝ) ^ i / (2 ^ i * (i.factorial : ℝ) * (2 * i + 1))))
  refine h.congr_deriv (Finset.sum_congr rfl fun i _ => ?_)
  have hf : (i.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
  rw [div_pow, neg_pow (t ^ 2), ← pow_mul]
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp

lemma P_cont : Continuous P := by unfold P; fun_prop

lemma exp_close (t : ℝ) (ht : t ^ 2 / 2 ≤ 1) :
    |Real.exp (-t ^ 2 / 2) - P t| ≤ (t ^ 2 / 2) ^ 10 * (11 / (3628800 * 10)) := by
  have hx : |(-t ^ 2 / 2)| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
  have := Real.exp_bound hx (n := 10) (by norm_num)
  have habs : |(-t ^ 2 / 2)| = t ^ 2 / 2 := by
    rw [abs_of_nonpos (by nlinarith [sq_nonneg t])]; ring
  rw [habs] at this
  simpa [P, Nat.factorial] using this

noncomputable def J (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, Real.exp (-t ^ 2 / 2)

lemma J_close (s : ℝ) (hs0 : 0 ≤ s) (hs : s ^ 2 / 2 ≤ 1) :
    |J s - Q s| ≤ (s ^ 2 / 2) ^ 10 * (11 / (3628800 * 10)) * s := by
  have hQ : ∫ t in (0 : ℝ)..s, P t = Q s - Q 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_Q t)
      (P_cont.intervalIntegrable _ _)
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hsub : J s - Q s = ∫ t in (0 : ℝ)..s, (Real.exp (-t ^ 2 / 2) - P t) := by
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (P_cont.intervalIntegrable _ _), hQ, hQ0, J]; ring
  rw [hsub]
  have := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := s) (C := (s ^ 2 / 2) ^ 10 * (11 / (3628800 * 10)))
    (f := fun t => Real.exp (-t ^ 2 / 2) - P t) (by
      intro t ht
      rw [Set.uIoc_of_le hs0] at ht
      have ht2 : t ^ 2 / 2 ≤ s ^ 2 / 2 := by nlinarith [ht.1, ht.2]
      have hb := exp_close t (ht2.trans hs)
      rw [Real.norm_eq_abs]
      refine hb.trans ?_
      gcongr)
  simpa [Real.norm_eq_abs, abs_of_nonneg hs0] using this

lemma sqrt2pi_lo : (2.506628 : ℝ) < Real.sqrt (2 * π) := by
  rw [Real.lt_sqrt (by norm_num)]; nlinarith [Real.pi_gt_d6]

lemma sqrt2pi_hi : Real.sqrt (2 * π) < 2.506629 := by
  rw [Real.sqrt_lt' (by norm_num)]; nlinarith [Real.pi_lt_d6]

lemma Q119 : 0.9599804849 ≤ Q 1.19 ∧ Q 1.19 ≤ 0.959980485 := by
  constructor <;> norm_num [Q, Finset.sum_range_succ, Nat.factorial]

lemma Q1192 : 0.9609645204 ≤ Q 1.192 ∧ Q 1.192 ≤ 0.9609645205 := by
  constructor <;> norm_num [Q, Finset.sum_range_succ, Nat.factorial]

lemma P119 : 0.4926038307 ≤ P 1.19 ∧ P 1.19 ≤ 0.4926038308 := by
  constructor <;> norm_num [P, Finset.sum_range_succ, Nat.factorial]

lemma P1192 : 0.4914318445 ≤ P 1.192 ∧ P 1.192 ≤ 0.4914318446 := by
  constructor <;> norm_num [P, Finset.sum_range_succ, Nat.factorial]

end Roberts1997.RWM.F

end Part2

section Part3

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology

namespace Roberts1997.RWM.F

lemma phi_neg (s : ℝ) : phi (-s) = phi s := by
  rw [phi_eq, phi_eq, neg_sq]

lemma phi_eq_J (s : ℝ) : phi s = Real.exp (-s ^ 2 / 2) / Real.sqrt (2 * π) := phi_eq s

lemma Phi_neg_J (s : ℝ) : Phi (-s) = 1 / 2 - J s / Real.sqrt (2 * π) := Phi_neg_eq s

/-! ### Certified values -/

lemma J119 : 0.959980473 ≤ J 1.19 ∧ J 1.19 ≤ 0.959980497 := by
  have h := J_close 1.19 (by norm_num) (by norm_num)
  have he : ((1.19:ℝ) ^ 2 / 2) ^ 10 * (11 / (3628800 * 10)) * 1.19 ≤ 1.2e-8 := by norm_num
  have hq := Q119
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2, hq.1, hq.2]

lemma J1192 : 0.960964508 ≤ J 1.192 ∧ J 1.192 ≤ 0.960964533 := by
  have h := J_close 1.192 (by norm_num) (by norm_num)
  have he : ((1.192:ℝ) ^ 2 / 2) ^ 10 * (11 / (3628800 * 10)) * 1.192 ≤ 1.2e-8 := by norm_num
  have hq := Q1192
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2, hq.1, hq.2]

lemma E119 : Real.exp (-(1.19 : ℝ) ^ 2 / 2) ≤ 0.4926038405 := by
  have h := exp_close 1.19 (by norm_num)
  have he : ((1.19:ℝ) ^ 2 / 2) ^ 10 * (11 / (3628800 * 10)) ≤ 1e-8 := by norm_num
  have hp := P119
  rw [abs_le] at h
  linarith [h.1, h.2, hp.1, hp.2]

lemma E1192 : 0.491431834 ≤ Real.exp (-(1.192 : ℝ) ^ 2 / 2) := by
  have h := exp_close 1.192 (by norm_num)
  have he : ((1.192:ℝ) ^ 2 / 2) ^ 10 * (11 / (3628800 * 10)) ≤ 1e-8 := by norm_num
  have hp := P1192
  rw [abs_le] at h
  linarith [h.1, h.2, hp.1, hp.2]

lemma Phi119 : 0.117022 ≤ Phi (-1.19) ∧ Phi (-1.19) ≤ 0.117024 := by
  rw [Phi_neg_J]
  have hJ := J119
  have h1 := sqrt2pi_lo
  have h2 := sqrt2pi_hi
  have hr : 0 < Real.sqrt (2 * π) := by linarith
  constructor
  · rw [show (0.117022 : ℝ) ≤ 1 / 2 - J 1.19 / √(2 * π) ↔ J 1.19 / √(2 * π) ≤ 1/2 - 0.117022
      by constructor <;> intro h <;> linarith, div_le_iff₀ hr]
    nlinarith
  · rw [show 1 / 2 - J 1.19 / √(2 * π) ≤ (0.117024 : ℝ) ↔ 1/2 - 0.117024 ≤ J 1.19 / √(2 * π)
      by constructor <;> intro h <;> linarith, le_div_iff₀ hr]
    nlinarith

lemma Phi1192 : 0.116629 ≤ Phi (-1.192) ∧ Phi (-1.192) ≤ 0.116632 := by
  rw [Phi_neg_J]
  have hJ := J1192
  have h1 := sqrt2pi_lo
  have h2 := sqrt2pi_hi
  have hr : 0 < Real.sqrt (2 * π) := by linarith
  constructor
  · rw [show (0.116629 : ℝ) ≤ 1 / 2 - J 1.192 / √(2 * π) ↔ J 1.192 / √(2 * π) ≤ 1/2 - 0.116629
      by constructor <;> intro h <;> linarith, div_le_iff₀ hr]
    nlinarith
  · rw [show 1 / 2 - J 1.192 / √(2 * π) ≤ (0.116632 : ℝ) ↔ 1/2 - 0.116632 ≤ J 1.192 / √(2 * π)
      by constructor <;> intro h <;> linarith, le_div_iff₀ hr]
    nlinarith

lemma phi119 : phi 1.19 ≤ 0.196522 := by
  rw [phi_eq, div_le_iff₀ (by linarith [sqrt2pi_lo])]
  nlinarith [E119, sqrt2pi_lo]

lemma phi1192 : 0.196051 ≤ phi 1.192 := by
  rw [phi_eq, le_div_iff₀ (by linarith [sqrt2pi_lo])]
  nlinarith [E1192, sqrt2pi_hi]

/-! ### The functions `F` and `G` -/

noncomputable def Fs (s : ℝ) : ℝ := s ^ 2 * Phi (-s)

noncomputable def Gs (s : ℝ) : ℝ := 2 * Phi (-s) - s * phi s

lemma hasDerivAt_Phineg (s : ℝ) : HasDerivAt (fun s => Phi (-s)) (-phi s) s := by
  have h := (hasDerivAt_Phi (-s)).comp s (hasDerivAt_neg s)
  rw [phi_neg] at h
  exact h.congr_deriv (by ring)

lemma hasDerivAt_Fs (s : ℝ) : HasDerivAt Fs (s * Gs s) s := by
  have h := ((hasDerivAt_pow 2 s).mul (hasDerivAt_Phineg s))
  exact h.congr_deriv (by simp [Gs]; ring)

lemma hasDerivAt_Gs (s : ℝ) : HasDerivAt Gs (phi s * (s ^ 2 - 3)) s := by
  have h := ((hasDerivAt_Phineg s).const_mul 2).sub ((hasDerivAt_id s).mul (hasDerivAt_phi s))
  exact h.congr_deriv (by simp; ring)

lemma Fs_cont : Continuous Fs := by
  unfold Fs; exact (continuous_pow 2).mul (Phi_cont.comp continuous_neg)

lemma Gs_cont : Continuous Gs := by
  unfold Gs; exact (continuous_const.mul (Phi_cont.comp continuous_neg)).sub
    (continuous_id.mul phi_cont)

lemma G119 : 0 < Gs 1.19 := by
  unfold Gs; nlinarith [Phi119.1, phi119]

lemma G1192 : Gs 1.192 < 0 := by
  unfold Gs; nlinarith [Phi1192.2, phi1192]

lemma sqrt3_gt : (1.2 : ℝ) < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma Gs_antitone : AntitoneOn Gs (Icc 0 (Real.sqrt 3)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) Gs_cont.continuousOn
  · exact fun x _ => (hasDerivAt_Gs x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_Gs x).deriv]
    have h3 : x ^ 2 ≤ 3 := by
      have := hx.2; have h0 := hx.1
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    exact mul_nonpos_of_nonneg_of_nonpos (phi_pos x).le (by linarith)

lemma Gs_strictMono : StrictMonoOn Gs (Ici (Real.sqrt 3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) Gs_cont.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_Gs x).deriv]
  have h3 : 3 < x ^ 2 := by
    have := hx.out
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  exact mul_pos (phi_pos x) (by linarith)

lemma Phineg_tendsto : Tendsto (fun s => Phi (-s)) atTop (𝓝 0) :=
  (tendsto_cdf_atBot (gaussianReal 0 1)).comp tendsto_neg_atTop_atBot

lemma sphi_tendsto : Tendsto (fun s => s * phi s) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => s ^ 1 * Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun s : ℝ => s ^ 1 * Real.exp (-s) / Real.sqrt (2 * π)) atTop (𝓝 0) := by
    simpa using h1.div_const (Real.sqrt (2 * π))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
  · filter_upwards [eventually_ge_atTop 0] with s hs
    exact mul_nonneg hs (phi_pos s).le
  · filter_upwards [eventually_ge_atTop 2] with s hs
    rw [phi_eq, pow_one, mul_div_assoc]
    have hr : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
    gcongr
    nlinarith

lemma Gs_tendsto : Tendsto Gs atTop (𝓝 0) := by
  have := (Phineg_tendsto.const_mul 2).sub sphi_tendsto
  unfold Gs
  simpa using this

lemma Gs_neg_large (s : ℝ) (hs : Real.sqrt 3 ≤ s) : Gs s < 0 := by
  have h1 : Gs s < Gs (s + 1) := Gs_strictMono hs (by simp only [mem_Ici]; linarith) (by linarith)
  have h2 : Gs (s + 1) ≤ 0 := by
    apply ge_of_tendsto Gs_tendsto
    filter_upwards [eventually_ge_atTop (s + 1)] with x hx
    exact Gs_strictMono.monotoneOn (by simp only [mem_Ici]; linarith)
      (by simp only [mem_Ici]; linarith) hx
  linarith

lemma Fs_strictMono : StrictMonoOn Fs (Icc 0 1.19) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) Fs_cont.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_Fs x).deriv]
  have hG : Gs 1.19 ≤ Gs x :=
    Gs_antitone ⟨hx.1.le, by linarith [hx.2, sqrt3_gt]⟩ ⟨by norm_num, by linarith [sqrt3_gt]⟩
      hx.2.le
  exact mul_pos hx.1 (by linarith [G119])

lemma Fs_strictAnti : StrictAntiOn Fs (Ici 1.192) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) Fs_cont.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  have hx' : (1.192 : ℝ) < x := hx
  rw [(hasDerivAt_Fs x).deriv]
  have hG : Gs x < 0 := by
    rcases le_or_gt x (Real.sqrt 3) with h | h
    · have := Gs_antitone ⟨by norm_num, by linarith [sqrt3_gt]⟩ ⟨by linarith, h⟩ hx'.le
      linarith [G1192]
    · exact Gs_neg_large x h.le
  exact mul_neg_of_pos_of_neg (by linarith) hG

/-- Location of the maximisers of `F` on `(0, ∞)`. -/
lemma Fs_max_loc (s : ℝ) (hs : 0 < s) (hmax : ∀ t, 0 < t → Fs t ≤ Fs s) :
    1.19 ≤ s ∧ s ≤ 1.192 := by
  constructor
  · by_contra h
    push Not at h
    have := Fs_strictMono ⟨hs.le, h.le⟩ ⟨by norm_num, le_rfl⟩ h
    linarith [hmax 1.19 (by norm_num)]
  · by_contra h
    push Not at h
    have := Fs_strictAnti (le_refl (1.192 : ℝ)) (show (1.192 : ℝ) ≤ s from h.le) h
    linarith [hmax 1.192 (by norm_num)]

lemma Fs_max_exists : ∃ s, 0 < s ∧ ∀ t, 0 < t → Fs t ≤ Fs s := by
  obtain ⟨sm, hsm, hmax⟩ := (isCompact_Icc (a := (1.19 : ℝ)) (b := 1.192)).exists_isMaxOn
    (nonempty_Icc.2 (by norm_num)) Fs_cont.continuousOn
  refine ⟨sm, by linarith [hsm.1], fun t ht => ?_⟩
  rcases lt_or_ge t 1.19 with h1 | h1
  · have := Fs_strictMono ⟨ht.le, h1.le⟩ ⟨by norm_num, le_rfl⟩ h1
    have : Fs 1.19 ≤ Fs sm := hmax (show (1.19 : ℝ) ∈ Icc (1.19 : ℝ) 1.192 by norm_num)
    linarith
  rcases le_or_gt t 1.192 with h2 | h2
  · exact hmax ⟨h1, h2⟩
  · have := Fs_strictAnti (le_refl (1.192 : ℝ)) (show (1.192 : ℝ) ≤ t from h2.le) h2
    have : Fs 1.192 ≤ Fs sm := hmax (show (1.192 : ℝ) ∈ Icc (1.19 : ℝ) 1.192 by norm_num)
    linarith

end Roberts1997.RWM.F

end Part3

section Part4

open Real Set

namespace Roberts1997.RWM.F

lemma speed_key (I : ℝ) (hI : 0 < I) (l : ℝ) :
    speedI I l = 8 / I * Fs (l * Real.sqrt I / 2) := by
  unfold speedI Fs
  rw [show -(l * Real.sqrt I) / 2 = -(l * Real.sqrt I / 2) by ring, div_pow, mul_pow,
    Real.sq_sqrt hI.le]
  field_simp
  try ring

end Roberts1997.RWM.F

open Roberts1997.RWM Roberts1997.RWM.F in
theorem solution (I : ℝ) (hI : 0 < I) :
    (∃ lhat : ℝ, 0 < lhat ∧ IsMaxOn (speedI I) (Set.Ioi 0) lhat) ∧
    ∀ lhat : ℝ, 0 < lhat → IsMaxOn (speedI I) (Set.Ioi 0) lhat →
      (2.375 ≤ lhat * Real.sqrt I ∧ lhat * Real.sqrt I < 2.385) ∧
      (0.225 ≤ accRateI I lhat ∧ accRateI I lhat < 0.235) ∧
      (1.25 ≤ speedI I lhat * I ∧ speedI I lhat * I < 1.35) := by
  have hc : 0 < Real.sqrt I := Real.sqrt_pos.2 hI
  constructor
  · obtain ⟨sm, hsm, hmax⟩ := Fs_max_exists
    refine ⟨2 * sm / Real.sqrt I, by positivity, isMaxOn_iff.2 fun l hl => ?_⟩
    have hl' : (0 : ℝ) < l := hl
    rw [speed_key I hI, speed_key I hI]
    have e : 2 * sm / Real.sqrt I * Real.sqrt I / 2 = sm := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (hmax _ (by positivity)) (by positivity)
  · intro lhat hl hmax
    have hmax' := isMaxOn_iff.1 hmax
    set s := lhat * Real.sqrt I / 2 with hs
    have hspos : 0 < s := by positivity
    have hmaxF : ∀ t, 0 < t → Fs t ≤ Fs s := by
      intro t ht
      have h := hmax' (2 * t / Real.sqrt I) (show (0 : ℝ) < 2 * t / Real.sqrt I by positivity)
      rw [speed_key I hI, speed_key I hI] at h
      have e : 2 * t / Real.sqrt I * Real.sqrt I / 2 = t := by field_simp
      rw [e] at h
      exact le_of_mul_le_mul_left h (by positivity)
    obtain ⟨h1, h2⟩ := Fs_max_loc s hspos hmaxF
    have hls : lhat * Real.sqrt I = 2 * s := by rw [hs]; ring
    have hacc : accRateI I lhat = 2 * Phi (-s) := by
      unfold accRateI; rw [show -(lhat * Real.sqrt I) / 2 = -s by rw [hs]; ring]
    have hsp : speedI I lhat * I = 8 * (s ^ 2 * Phi (-s)) := by
      rw [speed_key I hI]
      show 8 / I * Fs s * I = _
      unfold Fs; field_simp
    have hP1 : Phi (-1.192) ≤ Phi (-s) := Phi_mono (by linarith)
    have hP2 : Phi (-s) ≤ Phi (-1.19) := Phi_mono (by linarith)
    have hA := Phi119
    have hB := Phi1192
    have hs2a : (1.19 : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith
    have hs2b : s ^ 2 ≤ (1.192 : ℝ) ^ 2 := by nlinarith
    have hPpos : 0 ≤ Phi (-s) := by linarith
    refine ⟨⟨by rw [hls]; linarith, by rw [hls]; linarith⟩,
      ⟨by rw [hacc]; linarith, by rw [hacc]; linarith⟩,
      ⟨by rw [hsp]; nlinarith, by rw [hsp]; nlinarith⟩⟩

end Part4
