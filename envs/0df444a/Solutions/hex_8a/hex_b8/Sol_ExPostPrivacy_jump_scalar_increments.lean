-- Prove2me | solution 1 for ExPostPrivacy.jump_scalar_increments
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:25:34.649062+00:00
-- url     : https://prove2.me/submissions/1c0ed9e1-43c0-4ddb-8876-7fa2d817aea0

import Definitions.hex_dd.hex_24.Def_ExPostPrivacy_Jumps

open MeasureTheory ProbabilityTheory ExPostPrivacy Finset
open scoped ProbabilityTheory ENNReal NNReal
private theorem lap_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (fun x : ℝ => Real.exp (-|x| / t) / (2*t)) := by
  apply Integrable.div_const
  have h : IntegrableOn (fun x : ℝ => Real.exp (-|x| / t)) (Set.Iic 0) := by
    apply (integrableOn_exp_mul_Iic (inv_pos.mpr ht) 0).congr_fun _ measurableSet_Iic
    intro x hx
    dsimp only
    rw [abs_of_nonpos (Set.mem_Iic.mp hx),neg_neg,div_eq_mul_inv,mul_comm]
  have k : IntegrableOn (fun x : ℝ => Real.exp (-|x| / t)) (Set.Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr ht)) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.mp hx),div_eq_mul_inv,neg_mul,neg_mul,mul_comm]
  simpa using h.union k

private theorem lap_integral (t : ℝ) (ht : 0 < t) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x| / t) / (2*t))) = 1 := by
  let f := fun x : ℝ => Real.exp (-|x| / t) / (2*t)
  have hl : (∫ x in Set.Iic (0 : ℝ), f x) = 1/2 := by
    have he : Set.EqOn f (fun x : ℝ => Real.exp (t⁻¹*x)/(2*t)) (Set.Iic 0) := by
      intro x hx
      dsimp only [f]
      rw [abs_of_nonpos (Set.mem_Iic.mp hx),neg_neg,div_eq_mul_inv x,mul_comm x]
    rw [setIntegral_congr_fun measurableSet_Iic he,integral_div,
      integral_exp_mul_Iic (inv_pos.mpr ht)]
    simp only [mul_zero,Real.exp_zero,one_div,inv_inv]
    field_simp
  have hu : (∫ x in Set.Ioi (0 : ℝ), f x) = 1/2 := by
    have he : Set.EqOn f (fun x : ℝ => Real.exp (-t⁻¹*x)/(2*t)) (Set.Ioi 0) := by
      intro x hx
      dsimp only [f]
      rw [abs_of_pos (Set.mem_Ioi.mp hx),div_eq_mul_inv (-x),neg_mul,neg_mul,mul_comm x]
    rw [setIntegral_congr_fun measurableSet_Ioi he,integral_div,
      integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr ht))]
    simp only [mul_zero,Real.exp_zero,neg_div_neg_eq,one_div,inv_inv]
    field_simp
  have he : (∫ x, f x) = 1 := by
    rw [← integral_add_compl measurableSet_Iic (lap_integrable t ht),Set.compl_Iic,hl,hu]
    norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal (lap_integrable t ht)
    (ae_of_all _ (fun x => by positivity)), he,ENNReal.ofReal_one]


private theorem lap_prob {t : ℝ} (ht : 0 < t) : IsProbabilityMeasure (PrivLearn.Generic.laplace t) := by
  constructor
  rw [PrivLearn.Generic.laplace, withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact lap_integral _ ht

private noncomputable def D (t w : ℝ) := 1+(t*w)^2

private theorem D_pos (t w : ℝ) : 0 < D t w := by unfold D; positivity

private theorem lap_char (t : ℝ) (ht : 0 < t) (L : StrongDual ℝ ℝ) :
    charFunDual (PrivLearn.Generic.laplace t) L = ((D t (L 1))⁻¹ : ℝ) := by
  let a := (t : ℂ)⁻¹ + (L 1 : ℂ) * Complex.I
  let b := -(t : ℂ)⁻¹ + (L 1 : ℂ) * Complex.I
  have ha : 0 < a.re := by simp [a,← Complex.ofReal_inv,ht]
  have hb : b.re < 0 := by simp [b,← Complex.ofReal_inv,ht]
  have hl (x : ℝ) : L x = x * L 1 := by
    simpa using L.map_smul x (1 : ℝ)
  let f := fun x : ℝ => Complex.exp ((-((|x| : ℝ) : ℂ) / (t : ℂ)) + (L x : ℂ)*Complex.I)
  have e₁ : Set.EqOn (fun x : ℝ => Complex.exp (a*x)) f (Set.Iic (0 : ℝ)) := by
    intro x hx
    dsimp only [f,a]
    rw [hl x,abs_of_nonpos (Set.mem_Iic.mp hx),Complex.ofReal_neg,Complex.ofReal_mul]
    congr 1
    ring
  have e₂ : Set.EqOn (fun x : ℝ => Complex.exp (b*x)) f (Set.Ioi (0 : ℝ)) := by
    intro x hx
    dsimp only [f,b]
    rw [hl x,abs_of_pos (Set.mem_Ioi.mp hx),Complex.ofReal_mul]
    congr 1
    ring
  have hf : Integrable f := by
    have h₁ := (integrableOn_exp_mul_complex_Iic ha 0).congr_fun e₁ measurableSet_Iic
    have h₂ := (integrableOn_exp_mul_complex_Ioi hb 0).congr_fun e₂ measurableSet_Ioi
    simpa using h₁.union h₂
  have hne : (∫ x, f x) = a⁻¹ - b⁻¹ := by
    rw [← integral_add_compl measurableSet_Iic hf,Set.compl_Iic,
      setIntegral_congr_fun measurableSet_Iic e₁.symm,setIntegral_congr_fun measurableSet_Ioi e₂.symm,
      integral_exp_mul_complex_Iic ha,integral_exp_mul_complex_Ioi hb]
    simp [neg_div,sub_eq_add_neg]
  have he : charFunDual (PrivLearn.Generic.laplace t) L = (∫ x, f x) / (2*(t : ℂ)) := by
    rw [charFunDual_apply, PrivLearn.Generic.laplace,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) _,← integral_div]
    refine integral_congr_ae (ae_of_all _ (fun x => ?_))
    dsimp only
    rw [ENNReal.toReal_ofReal (by positivity),Complex.real_smul]
    dsimp only [f]
    rw [Complex.exp_add,Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg,
      Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  have hna : a ≠ 0 := by intro h; rw [h] at ha; simp at ha
  have hnb : b ≠ 0 := by intro h; rw [h] at hb; simp at hb
  have hnt : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hD : (D t (L 1) : ℂ) ≠ 0 := by exact_mod_cast (D_pos _ _).ne'
  rw [he,hne,Complex.ofReal_inv]
  field_simp
  unfold a b D
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem poisson_pow (r : ℝ≥0) (z : ℂ) :
    (∫ n, z^n ∂poissonMeasure r) = Complex.exp (r * (z-1)) := by
  rw [integral_poissonMeasure r]
  have h (n : ℕ) : (Real.exp (-r) * (r : ℝ)^n / n.factorial) • z^n =
      (Real.exp (-r) : ℂ) * (((r : ℂ) * z)^n / n.factorial) := by
    rw [Complex.real_smul,mul_pow]
    push_cast
    ring
  simp_rw [h]
  rw [tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp ((r : ℂ)*z)).tsum_eq,
    ← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp,← Complex.exp_add]
  push_cast
  ring_nf

private noncomputable def pack (m : Measure (ℝ × ℝ)) : Kernel ℕ Marks where
  toFun n := (Measure.pi (fun _ : Fin n => m)).map (Sigma.mk n)
  measurable' := measurable_of_countable _

private theorem pack_meas (n : ℕ) :
    Measurable (Sigma.mk (β := fun n => Fin n → ℝ × ℝ) n) := by
  exact Measurable.of_le_map (iInf_le _ n)

private instance (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m] : IsMarkovKernel (pack m) := by
  exact ⟨fun n => Measure.isProbabilityMeasure_map (pack_meas n).aemeasurable⟩

private noncomputable def compound (m : Measure (ℝ × ℝ)) (r : ℝ≥0) : Measure Marks :=
  (pack m ∘ₖ Kernel.const Unit (poissonMeasure r)) ()

private instance (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m] (r : ℝ≥0) :
    IsProbabilityMeasure (compound m r) := by unfold compound;infer_instance

private noncomputable def accum {d : ℕ} (X : ℝ × ℝ → Vec d) (z : Marks) : Vec d :=
  ∑ i : Fin z.1, X (z.2 i)

private theorem accum_meas {d : ℕ} {X : ℝ × ℝ → Vec d} (hX : Measurable X) :
    Measurable (accum X) := by
  apply Measurable.of_comap_le
  apply le_iInf
  intro n
  rw [← MeasurableSpace.comap_le_iff_le_map,MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  change Measurable (fun z : Fin n → ℝ × ℝ => ∑ i, X (z i))
  fun_prop

private noncomputable def ch {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ E) (x : E) := Complex.exp ((L x : ℂ)*Complex.I)

private theorem int_ch {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : StrongDual ℝ E) {f : Ω → E} (hf : Measurable f) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (fun x => ch L (f x)) μ := by
  refine Integrable.of_bound (C := 1) (by apply Measurable.aestronglyMeasurable;unfold ch;fun_prop) ?_
  exact ae_of_all _ (fun x => by simp [ch])

private theorem compound_char {d : ℕ} (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m] (r : ℝ≥0)
    {X : ℝ × ℝ → Vec d} (hX : Measurable X) (L : StrongDual ℝ (Vec d)) :
    charFunDual ((compound m r).map (accum X)) L =
      Complex.exp ((r : ℂ) * (∫ z, ch L (X z) - 1 ∂m)) := by
  rw [integral_sub (int_ch _ hX m) (integrable_const _),integral_const]
  simp only [probReal_univ,one_smul]
  rw [← poisson_pow,charFunDual_apply,integral_map (accum_meas hX).aemeasurable (by fun_prop)]
  change (∫ z, ch L (accum X z) ∂(pack m ∘ₖ Kernel.const Unit (poissonMeasure r)) ()) = _
  rw [Kernel.integral_comp (int_ch L (accum_meas hX) _)]
  apply integral_congr_ae
  refine ae_of_all _ (fun n => ?_)
  change (∫ z, ch L (accum X z) ∂(Measure.pi (fun _ : Fin n => m)).map (Sigma.mk n)) = _
  rw [integral_map (pack_meas n).aemeasurable (int_ch L (accum_meas hX) _).aestronglyMeasurable]
  change (∫ z, ch L (∑ i, X (z i)) ∂(Measure.pi (fun _ : Fin n => m))) =
    (∫ z, ch L (X z) ∂m)^n
  have hprod (z : Fin n → ℝ × ℝ) :
      ch L (∑ i, X (z i)) = ∏ i, ch L (X (z i)) := by
    simp [ch,map_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod (f := fun _ z => ch L (X z))]
  simp

private noncomputable def shape (η U w u : ℝ) := (D (jumpTime η U u) w)⁻¹ - 1

private theorem jump_deriv (η U w u : ℝ) :
    HasDerivAt (fun v => -Real.log (D (jumpTime η U v) w))
      (2*Real.log (U/η) * shape η U w u) u := by
  have h := (((hasDerivAt_id' u).mul_const (Real.log (U/η))).exp).const_mul η
  have k := (((h.mul_const w).pow 2).const_add 1).log (D_pos _ _).ne'
  convert! k.neg using 1
  unfold shape D jumpTime
  simp only [Nat.cast_ofNat, Nat.reduceSub,pow_one,Pi.pow_apply]
  have ha : 0 < 1 + (η * Real.exp (u * Real.log (U/η)) * w)^2 := by positivity
  field_simp
  ring

private theorem shape_integral (η U t w : ℝ) (hη : 0 < η) (ht : η ≤ t) (ht' : t ≤ U) :
    2 * Real.log (U/η) *
      (∫ u in Set.Icc (0 : ℝ) 1, if jumpTime η U u ≤ t then shape η U w u else 0) =
      Real.log (D η w) - Real.log (D t w) := by
  rcases (ht.trans ht').eq_or_lt with he|hu
  · have := ht.antisymm (ht'.trans he.ge)
    subst U
    subst t
    simp [hη.ne']
  have hl := Real.log_pos ((one_lt_div hη).mpr hu)
  have ht0 := hη.trans_le ht
  let q := Real.log (t/η) / Real.log (U/η)
  have hq : 0 ≤ q := div_nonneg (Real.log_nonneg ((one_le_div hη).mpr ht)) hl.le
  have hq' : q ≤ 1 := (div_le_one hl).mpr
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ht' hη.le))
  have he (u : ℝ) : jumpTime η U u ≤ t ↔ u ≤ q := by
    unfold q jumpTime
    rw [le_div_iff₀ hl,mul_comm η,← le_div_iff₀ hη, Real.le_log_iff_exp_le (by positivity)]
  have he' : jumpTime η U q = t := by
    unfold jumpTime q
    rw [div_mul_cancel₀ _ hl.ne',Real.exp_log (by positivity),mul_div_cancel₀ _ hη.ne']
  have hi : Set.Iic q ∩ Set.Icc 0 1 = Set.Icc 0 q := by
    ext u
    simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Iic]
    constructor
    · exact fun h => ⟨h.2.1,h.1⟩
    · exact fun h => ⟨h.2,h.1,h.2.trans hq'⟩
  have hc : Continuous (fun u => 2*Real.log (U/η) * shape η U w u) := by
    unfold shape
    have hm : Continuous (fun u => D (jumpTime η U u) w) := by unfold D jumpTime;fun_prop
    exact continuous_const.mul ((hm.inv₀ (fun _ => (D_pos ..).ne')).sub continuous_const)
  have hk := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => jump_deriv η U w u) (hc.intervalIntegrable 0 q)
  rw [intervalIntegral.integral_of_le hq,he'] at hk
  simp only [jumpTime,zero_mul,Real.exp_zero,mul_one] at hk
  have hh : (fun u => if jumpTime η U u ≤ t then shape η U w u else 0) =
      (Set.Iic q).indicator (shape η U w) := by
    funext u
    simp only [he,Set.indicator,Set.mem_Iic]
  rw [hh,setIntegral_indicator measurableSet_Iic,Set.inter_comm,hi,integral_Icc_eq_integral_Ioc,
    ← integral_const_mul,hk]
  ring

private noncomputable def mark : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (PrivLearn.Generic.laplace 1)

private instance mark_prob : IsProbabilityMeasure mark := by
  have hl := lap_prob (show (0 : ℝ) < 1 by norm_num)
  have hv : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    constructor
    simp
  unfold mark
  infer_instance

private noncomputable def A (η U t : ℝ) (z : ℝ × ℝ) :=
  if jumpTime η U z.1 ≤ t then jumpTime η U z.1 * z.2 else 0

private theorem A_meas (η U t : ℝ) : Measurable (A η U t) := by
  unfold A jumpTime
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const

private theorem scaled_lap (r : ℝ) (L : StrongDual ℝ ℝ) :
    (∫ z, ch L (r*z) ∂PrivLearn.Generic.laplace 1) = ((D r (L 1))⁻¹ : ℝ) := by
  let M := L.comp (r • ContinuousLinearMap.id ℝ ℝ)
  change charFunDual (PrivLearn.Generic.laplace 1) M = _
  rw [lap_char 1 zero_lt_one]
  simp [D,M]

private theorem mark_integral (η U t : ℝ) (hη : 0 < η) (ht : η ≤ t) (ht' : t ≤ U)
    (L : StrongDual ℝ ℝ) :
    ((2*Real.log (U/η) : ℝ) : ℂ) * (∫ z, ch L (A η U t z)-1 ∂mark) =
    ((Real.log (D η (L 1)) - Real.log (D t (L 1)) : ℝ) : ℂ) := by
  have hl := lap_prob (show (0 : ℝ) < 1 by norm_num)
  have hi : Integrable (fun z => ch L (A η U t z)-1) mark := (int_ch L (A_meas η U t) mark).sub (integrable_const 1)
  have h (u : ℝ) :
      (∫ z, ch L (A η U t (u,z))-1 ∂PrivLearn.Generic.laplace 1) =
      ((if jumpTime η U u ≤ t then shape η U (L 1) u else 0 : ℝ) : ℂ) := by
    by_cases he : jumpTime η U u ≤ t
    · simp only [A,if_pos he]
      rw [integral_sub (int_ch _ (by fun_prop) _) (integrable_const _),scaled_lap,integral_const]
      simp [shape]
    · simp [A,he,ch]
  unfold mark at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [h]
  rw [integral_complex_ofReal,← Complex.ofReal_mul,shape_integral η U t _ hη ht ht']

private theorem mark_factor (η U t : ℝ) (hη : 0 < η) (ht : η ≤ t) (ht' : t ≤ U)
    (L : StrongDual ℝ ℝ) :
    Complex.exp (((2*Real.log (U/η) : ℝ) : ℂ) * (∫ z, ch L (A η U t z)-1 ∂mark)) =
      ((D η (L 1) / D t (L 1) : ℝ) : ℂ) := by
  rw [mark_integral η U t hη ht ht',← Complex.ofReal_exp,Real.exp_sub,
    Real.exp_log (D_pos _ _),Real.exp_log (D_pos _ _)]

private theorem step_char (s t : ℝ) (ht : 0 < t) (hst : t ≤ s) (L : StrongDual ℝ ℝ) :
    charFunDual (lapStep s t) L = ((D t (L 1) / D s (L 1) : ℝ) : ℂ) := by
  have hs := ht.trans_le hst
  have h : 0 ≤ 1 - (t/s)^2 :=
    sub_nonneg.mpr (pow_le_one₀ (by positivity) ((div_le_one hs).mpr hst))
  have h₁ := lap_prob hs
  have hsfin (r : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
      IsFiniteMeasure (ENNReal.ofReal r • μ) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have h₂ : IsFiniteMeasure (ENNReal.ofReal ((t/s)^2) • Measure.dirac (0 : ℝ)) := hsfin _ _
  have h₃ : IsFiniteMeasure (ENNReal.ofReal (1 - (t/s)^2) • PrivLearn.Generic.laplace s) :=
    hsfin _ _
  have k (μ : Measure ℝ) [IsFiniteMeasure μ] :
      Integrable (fun v => Complex.exp ((L v : ℂ)*Complex.I)) μ := int_ch L measurable_id μ
  have hl : (∫ v, Complex.exp ((L v : ℂ)*Complex.I) ∂PrivLearn.Generic.laplace s)
      = ((D s (L 1))⁻¹ : ℝ) := lap_char s hs L
  rw [lapStep,charFunDual_apply,integral_add_measure (k _) (k _),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal h,
    ENNReal.toReal_ofReal (sq_nonneg _),integral_dirac,hl]
  simp only [map_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,Complex.real_smul,mul_one,
    ← Complex.ofReal_mul,← Complex.ofReal_add]
  congr 1
  have hD := D_pos s (L 1)
  field_simp
  unfold D
  ring

private theorem diff_factor (η U s t : ℝ) (hη : 0 < η) (ht : η ≤ t) (hst : t ≤ s) (hs : s ≤ U)
    (L : StrongDual ℝ ℝ) :
    Complex.exp (((2*Real.log (U/η) : ℝ) : ℂ) *
        (∫ z, ch L (A η U s z - A η U t z)-1 ∂mark)) =
      charFunDual (lapStep s t) L := by
  have he (z : ℝ × ℝ) : ch L (A η U s z - A η U t z)-1 =
      (ch L (A η U s z)-1) - (ch L (A η U t z)-1) := by
    by_cases h : jumpTime η U z.1 ≤ t
    · simp [A,h,h.trans hst,ch]
    · simp [A,h,ch]
  have hi (r : ℝ) : Integrable (fun z => ch L (A η U r z)-1) mark :=
    (int_ch L (A_meas η U r) mark).sub (integrable_const _)
  simp_rw [he]
  rw [integral_sub (hi s) (hi t),mul_sub,Complex.exp_sub,
    mark_factor η U s hη (ht.trans hst) hs,mark_factor η U t hη ht (hst.trans hs),
    step_char s t (hη.trans_le ht) hst,← Complex.ofReal_div]
  congr 1
  have h₁ := D_pos η (L 1)
  have h₂ := D_pos s (L 1)
  have h₃ := D_pos t (L 1)
  field_simp

private noncomputable def block (η U : ℝ) (g : Schedule) (n : ℕ) (z : ℝ × ℝ) : Vec (n+1) :=
  fun i => if i.val = n then A η U (g.t n) z else
    A η U (g.t i.val) z - A η U (g.t (i.val+1)) z

private theorem block_meas (η U : ℝ) (g : Schedule) (n : ℕ) :
    Measurable (block η U g n) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i.val = n
  · simp only [block,if_pos h]
    exact A_meas _ _ _
  · simp only [block,if_neg h]
    exact (A_meas _ _ _).sub (A_meas _ _ _)

private theorem block_zero (η U : ℝ) (g : Schedule) (n : ℕ) (z : ℝ × ℝ)
    (i j : Fin (n+1)) (hij : i < j) (hj : block η U g n z j ≠ 0) :
    block η U g n z i = 0 := by
  have h : jumpTime η U z.1 ≤ g.t j.val := by
    by_contra he
    have he' : ¬jumpTime η U z.1 ≤ g.t (j.val+1) := fun h => he (h.trans (g.dec (Nat.le_succ _)))
    apply hj
    by_cases h : j.val = n
    · simp [block,A,← h,he]
    · simp [block,A,h,he,he']
  have hi : i.val ≠ n := by omega
  have h₁ := h.trans (g.dec (show i.val+1 ≤ j.val by omega))
  have h₂ := h₁.trans (g.dec (Nat.le_succ _))
  simp [block,A,hi,h₁,h₂]

private noncomputable def proj {n : ℕ} (L : StrongDual ℝ (Vec (n+1))) (i : Fin (n+1)) :
    StrongDual ℝ ℝ := L.comp (.single ℝ (fun _ => ℝ) i)

private theorem block_sum (η U : ℝ) (g : Schedule) (n : ℕ) (z : ℝ × ℝ)
    (L : StrongDual ℝ (Vec (n+1))) :
    ch L (block η U g n z) - 1 =
      ∑ i, (ch (proj L i) (block η U g n z i) - 1) := by
  by_cases h : ∃ i, block η U g n z i ≠ 0
  · obtain ⟨i,hi⟩ := h
    have hz (j : Fin (n+1)) (hji : j ≠ i) : block η U g n z j = 0 := by
      rcases lt_or_gt_of_ne hji with e|e
      · exact block_zero η U g n z j i e hi
      · by_contra hj
        exact hi (block_zero η U g n z i j e hj)
    have he : L (block η U g n z) = proj L i (block η U g n z i) := by
      change _ = L (Pi.single i (block η U g n z i))
      congr 1
      funext j
      by_cases hj : j = i
      · simp [hj]
      · simp [Pi.single_eq_of_ne hj,hz j hj]
    rw [sum_eq_single i]
    · simp only [ch,he]
    · intro j _ hji
      simp [hz _ hji,ch]
    · simp
  · push Not at h
    have he : block η U g n z = 0 := funext h
    simp [he,ch]

private noncomputable def laws (g : Schedule) (n : ℕ) (i : Fin (n+1)) :=
  if i.val = n then PrivLearn.Generic.laplace (g.t n) else lapStep (g.t i.val) (g.t (i.val+1))

private theorem laws_prob (g : Schedule) (n : ℕ) (i : Fin (n+1)) :
    IsProbabilityMeasure (laws g n i) := by
  unfold laws
  split_ifs
  · exact lap_prob (g.pos n)
  have hs := lap_prob (g.pos i.val)
  have h : 0 ≤ 1 - (g.t (i.val+1) / g.t i.val)^2 :=
    sub_nonneg.mpr (pow_le_one₀ (div_nonneg (g.pos _).le (g.pos _).le)
      ((div_le_one (g.pos _)).mpr (g.dec (Nat.le_succ _))))
  constructor
  rw [lapStep,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    measure_univ,measure_univ,mul_one,mul_one,← ENNReal.ofReal_add (sq_nonneg _) h]
  simp

private theorem factor (η U : ℝ) (hη : 0 < η) (g : Schedule)
    (hg : ∀ n, η ≤ g.t n ∧ g.t n ≤ U) (n : ℕ) (i : Fin (n+1)) (L : StrongDual ℝ ℝ) :
    (if i = Fin.last n then charFunDual (PrivLearn.Generic.laplace η) L else 1) *
      Complex.exp (((2*Real.log (U/η) : ℝ) : ℂ) * (∫ z, ch L (block η U g n z i)-1 ∂mark)) =
      charFunDual (laws g n i) L := by
  by_cases h : i = Fin.last n
  · subst i
    simp only [laws,block,Fin.val_last,if_true]
    rw [mark_factor η U _ hη (hg n).1 (hg n).2,lap_char η hη,lap_char _ (g.pos _),
      ← Complex.ofReal_mul,div_eq_mul_inv,inv_mul_cancel_left₀]
    exact (D_pos ..).ne'
  · have hi : i.val ≠ n := fun he => h (Fin.ext he)
    simp only [laws,block,if_neg hi,if_neg h,one_mul]
    exact diff_factor η U _ _ hη (hg _).1 (g.dec (Nat.le_succ _)) (hg _).2 L

private noncomputable def base (n : ℕ) : ℝ →L[ℝ] Vec (n+1) :=
  .single ℝ (fun _ => ℝ) (Fin.last n)

private noncomputable def seed (η U : ℝ) (g : Schedule) (n : ℕ) (p : JumpSeed) : Vec (n+1) :=
  base n p.1 + accum (block η U g n) p.2

private theorem seed_meas (η U : ℝ) (g : Schedule) (n : ℕ) : Measurable (seed η U g n) := by
  exact ((base n).measurable.comp measurable_fst).add
    ((accum_meas (block_meas η U g n)).comp measurable_snd)

private theorem seed_law (η U : ℝ) (hη : 0 < η) (hU : η ≤ U) (g : Schedule)
    (hg : ∀ n, η ≤ g.t n ∧ g.t n ≤ U) (n : ℕ) :
    (jumpLaw η U).map (seed η U g n) = Measure.pi (laws g n) := by
  let r := (2*Real.log (U/η)).toNNReal
  have hr : (r : ℝ) = 2*Real.log (U/η) :=
    Real.coe_toNNReal _ (mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hη).mpr hU)))
  let X := block η U g n
  have hx : Measurable X := block_meas .. 
  have h₀ := lap_prob hη
  have hp : IsProbabilityMeasure (jumpLaw η U) :=
    (inferInstance : IsProbabilityMeasure ((PrivLearn.Generic.laplace η).prod (compound mark r)))
  have hi : ∀ i, IsProbabilityMeasure (laws g n i) := laws_prob g n
  have hs : (jumpLaw η U).map (seed η U g n) =
      (((PrivLearn.Generic.laplace η).map (base n)).prod
        ((compound mark r).map (accum X))).map (fun p => p.1 + p.2) := by
    rw [Measure.map_prod_map _ _ (base n).measurable (accum_meas hx),
      Measure.map_map (by fun_prop) ((base n).measurable.prodMap (accum_meas hx))]
    rfl
  have hb : IsProbabilityMeasure ((PrivLearn.Generic.laplace η).map (base n)) :=
    Measure.isProbabilityMeasure_map (base n).measurable.aemeasurable
  have hc : IsProbabilityMeasure ((compound mark r).map (accum X)) :=
    Measure.isProbabilityMeasure_map (accum_meas hx).aemeasurable
  apply charFunDual_eq_pi_iff.mp
  intro L
  rw [hs,charFunDual_map_add_prod_eq_mul,Pi.mul_apply,charFunDual_map,
    compound_char mark r hx L,hr]
  have hsum : (∫ z, ch L (X z)-1 ∂mark) =
      ∑ i, (∫ z, ch (proj L i) (X z i)-1 ∂mark) := by
    unfold X
    simp_rw [block_sum]
    apply integral_finsetSum
    intro i _
    exact (int_ch _ ((measurable_pi_apply i).comp hx) mark).sub (integrable_const _)
  have hprod :
      charFunDual (PrivLearn.Generic.laplace η) (L.comp (base n)) =
      ∏ i, (if i = Fin.last n then charFunDual (PrivLearn.Generic.laplace η) (proj L i) else 1) := by
    rw [prod_eq_single (Fin.last n)]
    · rw [if_pos rfl];rfl
    · intro i _ hi
      rw [if_neg hi]
    · simp
  rw [hprod,hsum,Finset.mul_sum,Complex.exp_sum,← prod_mul_distrib]
  exact prod_congr rfl (fun i _ => factor η U hη g hg n i (proj L i))

private theorem seed_eq (η U : ℝ) (g : Schedule) (n : ℕ) (i : Fin (n+1)) (z : JumpSeed) :
    seed η U g n z i =
      if i.val = n then jumps η U (g.t n).toNNReal z
      else jumps η U (g.t i.val).toNNReal z - jumps η U (g.t (i.val+1)).toNNReal z := by
  unfold seed accum
  rw [Pi.add_apply,Finset.sum_apply]
  change Pi.single (M := fun _ => ℝ) (Fin.last n) z.1 i + _ = _
  by_cases hi : i.val = n
  · have he : i = Fin.last n := Fin.ext hi
    subst i
    simp [block,A,jumps,Real.coe_toNNReal _ (g.pos n).le]
  · have he : i ≠ Fin.last n := fun h => hi (congrArg Fin.val h)
    simp only [Pi.single_eq_of_ne he,zero_add,block,if_neg hi,A,jumps,
      Real.coe_toNNReal _ (g.pos _).le,sum_sub_distrib]
    abel

theorem solution (η U : ℝ) (hη : 0 < η) (hU : η ≤ U) :
    IsProbabilityMeasure (jumpLaw η U) ∧
    ∀ (g : Schedule), (∀ n, η ≤ g.t n ∧ g.t n ≤ U) →
    ∀ n : ℕ, let f := fun (i : Fin (n+1)) (z : JumpSeed) =>
      if i.val = n then jumps η U (g.t n).toNNReal z
      else jumps η U (g.t i.val).toNNReal z - jumps η U (g.t (i.val+1)).toNNReal z
    iIndepFun f (jumpLaw η U) ∧
    ∀ i : Fin (n+1), (jumpLaw η U).map (f i) =
      if i.val = n then PrivLearn.Generic.laplace (g.t n)
      else lapStep (g.t i.val) (g.t (i.val+1)) := by
  have h₀ := lap_prob hη
  have hp : IsProbabilityMeasure (jumpLaw η U) :=
    (inferInstance : IsProbabilityMeasure ((PrivLearn.Generic.laplace η).prod
      (compound mark (2*Real.log (U/η)).toNNReal)))
  refine ⟨hp,?_⟩
  intro g hg n f
  have hi : ∀ i, IsProbabilityMeasure (laws g n i) := laws_prob g n
  have he : f = (fun i z => seed η U g n z i) :=
    funext fun i => funext fun z => (seed_eq η U g n i z).symm
  rw [he]
  have hs := seed_law η U hη hU g hg n
  have hm := seed_meas η U g n
  have hl (i : Fin (n+1)) :
      (jumpLaw η U).map (fun z => seed η U g n z i) = laws g n i := by
    have hc := congrArg (Measure.map (Function.eval i)) hs
    rw [Measure.map_map (measurable_pi_apply i) hm] at hc
    exact hc.trans (measurePreserving_eval (laws g n) i).map_eq
  refine ⟨?_,hl⟩
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((measurable_pi_apply i).comp hm).aemeasurable)).mpr
  exact hs.trans (congrArg Measure.pi (funext hl)).symm
