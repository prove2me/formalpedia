-- Prove2me | solution 2 for CODATA2022.bose_einstein_integral_cube
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T05:32:32.64731+00:00
-- url     : https://prove2.me/submissions/7532842d-f2c6-472f-9ba6-4a5e8b51e892

import Mathlib
import Theorems.hex_5a.hex_f2.Thm_NullConeRadiative_spherical_real_frequency_sublevels
import Theorems.hex_67.hex_6f.Thm_NullConeRadiative_heat_trace_of_cubic_count
import Theorems.hex_4d.hex_ae.Thm_NullConeRadiative_spherical_entropy_chernoff_asymptotic

open Real Set Filter MeasureTheory
open scoped Topology

private noncomputable def planckMoment : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), x ^ 3 / (Real.exp x - 1)

-- The Mellin reduction is adapted from LG's accepted solution 00ad9650-2267-4703-8a6c-5d520291dfdf.
-- Here it leaves the resulting series unevaluated.
private theorem bose_geometric (t : ℝ) (ht : 0 < t) :
    HasSum (fun i : ℕ => Real.exp (-((i : ℝ) + 1) * t)) (1 / (Real.exp t - 1)) := by
  have h1 : Real.exp (-t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hg := (hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le h1).mul_left (Real.exp (-t))
  have hne : Real.exp t - 1 ≠ 0 := by
    have : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    linarith
  have hfun : (fun i : ℕ => Real.exp (-((i : ℝ) + 1) * t)) =
      fun i : ℕ => Real.exp (-t) * Real.exp (-t) ^ i := by
    funext i
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  rw [hfun]
  have hval : 1 / (Real.exp t - 1) = Real.exp (-t) * (1 - Real.exp (-t))⁻¹ := by
    rw [Real.exp_neg]
    have hpos := Real.exp_pos t
    have h1' : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    have : 1 - (Real.exp t)⁻¹ ≠ 0 := by
      rw [sub_ne_zero]; intro h
      have := congrArg (·⁻¹) h; simp at this; linarith
    field_simp
  rw [hval]; exact hg

private theorem moment_hasSum :
    HasSum (fun i : ℕ => (6 : ℝ) * (1 / ((i : ℝ) + 1) ^ 4)) planckMoment := by
  unfold planckMoment
  have hs : (0 : ℝ) < (4 : ℂ).re := by norm_num
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ), HasSum (fun i : ℕ => (fun _ => (1 : ℂ)) i *
      (Real.exp (-((fun i : ℕ => (i : ℝ) + 1) i) * t) : ℂ))
      ((fun t : ℝ => ((1 / (Real.exp t - 1) : ℝ) : ℂ)) t) := by
    intro t ht
    simp only [one_mul]
    exact Complex.hasSum_ofReal.mpr (bose_geometric t ht)
  have hsum : Summable fun i : ℕ => ‖(fun _ => (1 : ℂ)) i‖ /
      ((fun i : ℕ => (i : ℝ) + 1) i) ^ (4 : ℂ).re := by
    simp only [norm_one]
    have h4 : (4 : ℂ).re = 4 := by norm_num
    rw [h4]
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 4))
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hM := hasSum_mellin (a := fun _ => (1 : ℂ)) (p := fun i : ℕ => (i : ℝ) + 1)
    (F := fun t : ℝ => ((1 / (Real.exp t - 1) : ℝ) : ℂ)) (s := 4)
    (fun i => Or.inr (by positivity)) hs hF hsum
  have hmel : mellin (fun t : ℝ => ((1 / (Real.exp t - 1) : ℝ) : ℂ)) 4 =
      ((∫ x in Set.Ioi (0 : ℝ), x ^ 3 / (Real.exp x - 1) : ℝ) : ℂ) := by
    unfold mellin
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have h3 : (4 : ℂ) - 1 = ((3 : ℕ) : ℂ) := by norm_num
    simp only [smul_eq_mul]
    rw [h3, Complex.cpow_natCast]
    push_cast
    ring
  rw [hmel] at hM
  have heq : (fun i : ℕ => Complex.Gamma 4 * (fun _ => (1 : ℂ)) i /
      (((fun i : ℕ => (i : ℝ) + 1) i : ℝ) : ℂ) ^ (4 : ℂ)) =
      (fun i : ℕ => (((6 : ℝ) * (1 / ((i : ℝ) + 1) ^ 4) : ℝ) : ℂ)) := by
    funext i
    have hG : Complex.Gamma 4 = 6 := by
      have := Complex.Gamma_nat_eq_factorial 3
      rw [show ((3 : ℕ) : ℂ) + 1 = 4 by norm_num] at this
      rw [this]; norm_num [Nat.factorial]
    have h4 : (4 : ℂ) = ((4 : ℕ) : ℂ) := by norm_num
    rw [hG, h4, Complex.cpow_natCast]
    push_cast
    ring
  rw [heq] at hM
  exact Complex.hasSum_ofReal.mp hM

private theorem planckMoment_pos : 0 < planckMoment := by
  have h := moment_hasSum.summable.sum_le_tsum ({0} : Finset ℕ) (fun i _ => by positivity)
  rw [moment_hasSum.tsum_eq] at h
  have h6 : 6 ≤ planckMoment := by simpa using h
  linarith

-- Adapt the accepted spherical trace argument, retaining the Mellin moment as the coefficient.
private theorem thermal_unevaluated :
    let Mode := (_ : ℕ) × (q : ℕ) × (Fin (2*(q+2)+1) × Fin 2)
    let ω := fun i : Mode => Real.sqrt (((i.1:ℝ)+1)^2 + ((i.2.1:ℝ)+1)*((i.2.1:ℝ)+4))
    let b := fun (t : ℝ) (i : Mode) => -Real.log (1-Real.exp (-(t*ω i)))
    (∀ t > 0, Summable (b t)) ∧
      Tendsto (fun t : ℝ => t^3 * ∑' i, b t i) (𝓝[>] 0) (𝓝 ((4/3 : ℝ) * planckMoment)) := by
  classical
  intro Mode ω b
  obtain ⟨gap,S,mem,count⟩ := NullConeRadiative.spherical_real_frequency_sublevels
  obtain ⟨heat,limit⟩ := NullConeRadiative.heat_trace_of_cubic_count ω gap S mem count
  let H := fun t : ℝ => ∑' i, exp (-(t*ω i))
  let d := fun n : ℕ => (n:ℝ)+1
  have pos (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hz : HasSum (fun n : ℕ => 1/(d n)^4) (planckMoment/6) := by
    apply (moment_hasSum.div_const (6 : ℝ)).congr_fun
    intro n
    dsimp [d]
    ring
  let A := fun (t : ℝ) (n : ℕ) => H (d n*t)/d n
  have hpos (t : ℝ) : 0 ≤ H t := tsum_nonneg (fun i => (exp_pos _).le)
  have bound (t : ℝ) (ht : 0 < t) (n : ℕ) : t^3*A t n ≤ 1800/(d n)^4 := by
    have h : (d n*t)^3 * H (d n*t) ≤ 1800 := (heat _ (mul_pos (pos n) ht)).2
    dsimp only [A]
    apply (le_div_iff₀ (pow_pos (pos n) 4)).mpr
    calc
      _ = (d n*t)^3*H (d n*t) := by field_simp [(pos n).ne'] <;> ring
      _ ≤ _ := h
  have expansion (t : ℝ) (ht : 0 < t) :
      Summable (b t) ∧ (∑' i, b t i) = ∑' n, A t n := by
    let f := fun (n : ℕ) (i : Mode) => exp (-(d n*t*ω i))/d n
    have row (n : ℕ) : HasSum (f n) (A t n) := ((heat _ (mul_pos (pos n) ht)).1.hasSum).div_const _
    have col (i : Mode) : HasSum (fun n => f n i) (b t i) := by
      have hi : 0 < ω i := lt_of_lt_of_le zero_lt_one (gap i)
      have h := Real.hasSum_pow_div_log_of_abs_lt_one (x:=exp (-(t*ω i)))
        (by rw [abs_of_pos (exp_pos _),Real.exp_lt_one_iff]; exact neg_neg_of_pos (mul_pos ht hi))
      apply h.congr_fun
      intro n
      dsimp [f,d]
      rw [←Real.exp_nat_mul]
      push_cast
      congr 2 <;> ring
    have normsum : Summable (fun n => t^3*A t n) := by
      apply Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_pos ht _).le (div_nonneg (hpos _) (pos n).le)) (bound t ht)
      simpa only [←mul_div_assoc,mul_one] using hz.summable.mul_left 1800
    have sumA : Summable (A t) := by
      exact (summable_mul_left_iff (pow_ne_zero 3 ht.ne')).mp normsum
    have full : Summable (Function.uncurry f) := (summable_prod_of_nonneg (f:=Function.uncurry f)
      (fun z => div_nonneg (exp_pos _).le (pos z.1).le)).mpr
      ⟨fun n => (row n).summable,sumA.congr (fun n => (row n).tsum_eq.symm)⟩
    constructor
    · have h := full.prod_symm.prod
      change Summable (fun i : Mode => ∑' n, f n i) at h
      simpa only [(col _).tsum_eq] using h
    · simpa only [(row _).tsum_eq,(col _).tsum_eq] using full.tsum_comm
  refine ⟨fun t ht => (expansion t ht).1,?_⟩
  have positive_t : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have each (n : ℕ) : Tendsto (fun t => t^3*A t n) (𝓝[>] 0) (𝓝 (8/(d n)^4)) := by
    have scal : Tendsto (fun t : ℝ => d n*t) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨by
          have id0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
          simpa only [mul_zero] using id0.const_mul (d n),
       positive_t.mono fun t ht => mul_pos (pos n) ht⟩
    have h := (limit.comp scal).div_const ((d n)^4)
    convert h using 1
    ext t; dsimp [Function.comp_def,A,H]; field_simp [(pos n).ne'] <;> ring
  have hlim := tendsto_tsum_of_dominated_convergence (f:=fun t n => t^3*A t n)
    (bound:=fun n => 1800/(d n)^4)
    (by simpa only [←mul_div_assoc,mul_one] using hz.summable.mul_left 1800) each
    (positive_t.mono fun t ht n => by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_pos ht _).le (div_nonneg (hpos _) (pos n).le))]
      exact bound t ht n)
  have total : (∑' n, 8/(d n)^4) = (4/3 : ℝ) * planckMoment := by
    have h := (hz.mul_left 8).tsum_eq
    simp only [←mul_div_assoc,mul_one] at h
    rw [h]; ring
  rw [total] at hlim
  apply hlim.congr'
  filter_upwards [positive_t] with t ht
  rw [tsum_mul_left,(expansion t ht).2]

private theorem scaled_envelope (B : ℝ → ℝ) (Q A r : ℝ)
    (hQ : 0 < Q) (hA : 0 < A) (hr : 0 < r) (hr4 : Q*r^4 = 3*A)
    (hB : ∀ t > 0, 0 ≤ B t)
    (thermal : Tendsto (fun t : ℝ => t^3*B t) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun R : ℝ => sInf ((fun t : ℝ => Q*R^4*t+B t) '' Ioi 0)/R^3)
      atTop (𝓝 (4*Q*r/3)) := by
  let C := 4*Q*r/3
  have hC : 0 < C := by dsimp [C]; positivity
  have optimal (x : ℝ) (hx : 0 < x) : C*x^3 ≤ Q*x^4 + A := by
    have h : 0 ≤ Q*((x-r)^2*(3*x^2+2*r*x+r^2)) := by positivity
    dsimp [C]; nlinarith only [h,hr4]
  have nonempty (R : ℝ) : (((fun t : ℝ => Q*R^4*t+B t) '' Ioi 0)).Nonempty :=
    ⟨_,(1 : ℝ),Set.mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1),rfl⟩
  have posR : ∀ᶠ R in (atTop : Filter ℝ), 0 < R := eventually_gt_atTop 0
  apply tendsto_order.mpr
  constructor
  · intro L hL
    obtain ⟨m,hlm,hmC⟩ := exists_between (max_lt hL hC)
    have hm : 0 < m := (le_max_right _ _).trans_lt hlm
    have hLm : L < m := (le_max_left _ _).trans_lt hlm
    let k := m/C
    have hk : 0 < k := div_pos hm hC
    have hk1 : k < 1 := (div_lt_one hC).mpr hmC
    have hkC : k*C=m := div_mul_cancel₀ _ hC.ne'
    have close : ∀ᶠ t in 𝓝[>] (0:ℝ), k*A < t^3*B t :=
      thermal.eventually_const_lt (by nlinarith only [mul_pos (sub_pos.mpr hk1) hA])
    obtain ⟨δ,hδ,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp close
    change 0 < δ at hδ
    filter_upwards [posR,eventually_ge_atTop (C/(Q*δ))] with R hR hlarge
    apply hLm.trans_le
    apply (le_div_iff₀ (pow_pos hR 3)).mpr
    apply le_csInf (nonempty R)
    rintro _ ⟨t,ht,rfl⟩
    change 0 < t at ht
    by_cases near : t < δ
    · have hsmall : k*A ≤ t^3*B t := le_of_lt (small ⟨ht,near⟩)
      have contracted := mul_le_mul_of_nonneg_right hk1.le
        (mul_nonneg hQ.le (pow_nonneg (mul_pos hR ht).le 4))
      apply le_of_mul_le_mul_right ?_ (pow_pos ht 3)
      calc
        m*R^3*t^3 = k*(C*(R*t)^3) := by rw [←hkC]; ring
        _ ≤ k*(Q*(R*t)^4 + A) := mul_le_mul_of_nonneg_left (optimal _ (mul_pos hR ht)) hk.le
        _ ≤ (Q*R^4*t + B t)*t^3 := by nlinarith only [contracted,hsmall]
    · have base : C ≤ R*(Q*δ) := (div_le_iff₀ (mul_pos hQ hδ)).mp hlarge
      have larger := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_not_gt near) hQ.le) hR.le
      have h := mul_le_mul_of_nonneg_right (hmC.le.trans (base.trans larger)) (pow_pos hR 3).le
      nlinarith only [h,hB t ht]
  · intro U hU
    have down : Tendsto (fun R : ℝ => r/R) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_id.const_div_atTop r,posR.mono (fun R h => div_pos hr h)⟩
    have evaluated := ((thermal.comp down).div_const (r^3)).const_add (Q*r)
    have optimum : Q*r + A/r^3 = C := by
      dsimp [C]; field_simp [hr.ne']; nlinarith only [hr4]
    rw [optimum] at evaluated
    filter_upwards [posR,evaluated.eventually_lt_const hU] with R hR trial
    have bounded : BddBelow ((fun t : ℝ => Q*R^4*t+B t) '' Ioi 0) := by
      refine ⟨0,?_⟩
      rintro _ ⟨t,ht,rfl⟩
      exact add_nonneg (mul_nonneg (mul_nonneg hQ.le (pow_pos hR 4).le) (le_of_lt ht)) (hB t ht)
    have upper := csInf_le bounded (mem_image_of_mem (fun t : ℝ => Q*R^4*t+B t) (div_pos hr hR))
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right upper (pow_pos hR 3).le)
    change Q*r + ((r/R)^3*B (r/R))/r^3 < U at trial
    calc
      (Q*R^4*(r/R)+B (r/R))/R^3 = Q*r + ((r/R)^3*B (r/R))/r^3 := by
        field_simp [hR.ne',hr.ne']
      _ < U := trial

private theorem envelope_unevaluated :
    let Mode := (_ : ℕ) × (q : ℕ) × (Fin (2*(q+2)+1) × Fin 2)
    let ω := fun i : Mode => Real.sqrt (((i.1:ℝ)+1)^2 + ((i.2.1:ℝ)+1)*((i.2.1:ℝ)+4))
    let Q : ℝ := 2/Real.pi
    let b := fun (t : ℝ) (i : Mode) => -Real.log (1-Real.exp (-(t*ω i)))
    let B := fun t : ℝ => ∑' i, b t i
    let V := fun s : ℝ => sInf ((fun β : ℝ => β*Q + B (β/s)) '' Ioi 0)

    Tendsto (fun s : ℝ => V s / s^((3:ℝ)/4)) atTop
      (𝓝 ((4/3 : ℝ)*(4*planckMoment)^((1:ℝ)/4)*(2/Real.pi)^((3:ℝ)/4))) := by
  classical
  intro Mode ω Q b B V
  have hQ : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨gap, _, _, _⟩ := NullConeRadiative.spherical_real_frequency_sublevels
  obtain ⟨_, thermal⟩ := thermal_unevaluated
  have positive (i : Mode) : 0 < ω i := zero_lt_one.trans_le (gap i)
  have nonnegative (t : ℝ) (ht : 0 < t) : 0 ≤ B t := by
    apply tsum_nonneg
    intro i
    have hlt : exp (-(t*ω i)) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ht (positive i)))
    exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr hlt.le) (by linarith [(exp_pos (-(t*ω i)))]))
  let A := (4/3 : ℝ)*planckMoment
  have hA : 0 < A := mul_pos (by norm_num) planckMoment_pos
  let r := (3*A/Q)^((1:ℝ)/4)
  have hp : 0 < 3*A/Q := by positivity
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  have fourth (x : ℝ) (hx : 0 ≤ x) : (x^((1:ℝ)/4))^(4:ℕ)=x := by
    simpa only [one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hx (show (4:ℕ) ≠ 0 by decide)
  have hr4 : Q*r^4 = 3*A := by dsimp [r]; rw [fourth _ hp.le]; field_simp [hQ.ne']
  have limit := (scaled_envelope B Q A r hQ hA hr hr4 nonnegative thermal).comp
    (tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num))
  have coefficient : 4*Q*r/3 = (4/3:ℝ)*(4*planckMoment)^((1:ℝ)/4)*Q^((3:ℝ)/4) := by
    have h3 : 3*A = 4*planckMoment := by dsimp [A]; ring
    have hqpow : Q/Q^((1:ℝ)/4)=Q^((3:ℝ)/4) := by
      rw [show (3:ℝ)/4 = 1-1/4 by norm_num,Real.rpow_sub hQ,Real.rpow_one]
    dsimp only [r]; rw [h3,Real.div_rpow (mul_nonneg (by norm_num) planckMoment_pos.le) hQ.le,←hqpow]; ring
  rw [coefficient] at limit
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have cubic : (s^((1:ℝ)/4))^(3:ℕ) = s^((3:ℝ)/4) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hs.le]; norm_num
  change sInf _ / (s^((1:ℝ)/4))^3 = V s / s^((3:ℝ)/4)
  rw [cubic]; congr 1
  dsimp [V]; congr 1; ext v; constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨t*s,mul_pos ht hs,?_⟩
    rw [fourth _ hs.le]
    change (t*s)*Q + B ((t*s)/s) = Q*s*t + B t
    rw [mul_div_cancel_right₀ _ hs.ne']; ring
  · rintro ⟨β,hβ,rfl⟩
    refine ⟨β/s,div_pos hβ hs,?_⟩
    rw [fourth _ hs.le]; field_simp [hs.ne'] <;> ring

theorem solution :
    (∫ x in Set.Ioi (0 : ℝ), x ^ 3 / (Real.exp x - 1)) = Real.pi ^ 4 / 15 := by
  have published := NullConeRadiative.spherical_entropy_chernoff_asymptotic.2
  have equal := tendsto_nhds_unique envelope_unevaluated published
  have fourth (x : ℝ) (hx : 0 ≤ x) : (x^((1:ℝ)/4))^(4:ℕ)=x := by
    simpa only [one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hx (show (4:ℕ) ≠ 0 by decide)
  have right_ne : (2/Real.pi : ℝ)^((3:ℝ)/4) ≠ 0 := by positivity
  have left_ne : (4/3 : ℝ) ≠ 0 := by norm_num
  have roots := mul_left_cancel₀ left_ne (mul_right_cancel₀ right_ne equal)
  have powers := congrArg (fun x : ℝ => x ^ (4 : ℕ)) roots
  have hM : 0 ≤ 4 * planckMoment := mul_nonneg (by norm_num) planckMoment_pos.le
  rw [fourth _ hM, fourth _ (by positivity)] at powers
  change planckMoment = _
  linarith
