-- Prove2me | solution 1 for ExPostPrivacy.weighted_walk_step
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:07:25.019372+00:00
-- url     : https://prove2.me/submissions/3bf75e06-d679-4151-9f63-ca6a1da7edb1

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive

open MeasureTheory ProbabilityTheory ExPostPrivacy
open scoped ENNReal NNReal

private theorem vectorPDF {d : ℕ} (s : ℝ≥0) (hs : 0 < s) (a : Vec d) :
    Measure.pi (fun i => gaussianReal (a i) s) =
      (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).withDensity
        (fun x => ENNReal.ofReal (normalAt a s x)) := by
  have hprod (x : Vec d) : normalAt a s x = ∏ i, gaussianPDFReal (a i) s (x i) := by
    simp only [normalAt, gaussianPDFReal, square, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Finset.sum_div,
      Finset.sum_neg_distrib, Pi.sub_apply]
  apply Measure.pi_eq
  intro S hS
  simp_rw [hprod, withDensity_apply _ (MeasurableSet.univ_pi hS), Measure.restrict_pi_pi,
    gaussianReal_apply_eq_integral _ hs.ne']
  have hi (i : Fin d) : Integrable (gaussianPDFReal (a i) s) (volume.restrict (S i)) :=
    (integrable_gaussianPDFReal _ _).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
     (ae_of_all _ (fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _)),
     integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  exact fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _)

private theorem standard_scale {d : ℕ} (s : ℝ≥0) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (fun z => Real.sqrt (s : ℝ) • z) =
    Measure.pi (fun _ : Fin d => gaussianReal 0 s) := by
  let f := fun (_ : Fin d) (x : ℝ) => Real.sqrt (s : ℝ) * x
  change (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (fun z i => f i (z i)) = _
  rw [Measure.pi_map_pi (f := f) (fun i => (show Measurable (f i) by unfold f; fun_prop).aemeasurable)]
  congr 1
  funext i
  simp [f, gaussianReal_map_const_mul]

private theorem standard_shift {d : ℕ} (s : ℝ≥0) (a : Vec d) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 s)).map (fun z => a + z) =
    Measure.pi (fun i => gaussianReal (a i) s) := by
  let f := fun (i : Fin d) (x : ℝ) => a i + x
  change (Measure.pi (fun _ : Fin d => gaussianReal 0 s)).map (fun z i => f i (z i)) = _
  rw [Measure.pi_map_pi (f := f) (fun i => (show Measurable (f i) by unfold f; fun_prop).aemeasurable)]
  congr 1
  funext i
  simp [f, gaussianReal_map_const_add]

private theorem normal_M {d : ℕ} (a : Vec d) (s : ℝ) :
    Measurable (normalAt a s) := by
  unfold normalAt square
  fun_prop

private noncomputable def γ (d : ℕ) := Measure.pi (fun _ : Fin d => gaussianReal 0 1)

private instance (d : ℕ) : IsProbabilityMeasure (γ d) := by unfold γ; infer_instance

private theorem draw {d : ℕ} (a : Vec d) (v : ℝ) (hv : 0 < v) :
    (γ d).map (fun z => a + Real.sqrt v • z) =
      (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).withDensity
        (fun x => ENNReal.ofReal (normalAt a v x)) := by
  let t : ℝ≥0 := ⟨v,hv.le⟩
  rw [show (γ d).map (fun z => a + Real.sqrt v • z) =
      ((γ d).map (fun z => Real.sqrt (t:ℝ) • z)).map (fun z => a + z) by
       rw [Measure.map_map (by fun_prop) (by fun_prop)];rfl]
  unfold γ
  rw [standard_scale,standard_shift,vectorPDF t hv]
  rfl

private theorem bridge_identity {d : ℕ} (a x y : Vec d) (s t : ℝ)
    (ht : 0 < t) (hst : t < s) :
    normalAt a s x * normalAt (a + (t/s) • (x-a)) ((s-t)*t/s) y =
      normalAt x (s-t) y * normalAt a t y := by
  have hs := ht.trans hst
  have hst' := sub_pos.mpr hst
  have h₁ :
      (Real.sqrt (2*Real.pi*s))⁻¹ ^ d * (Real.sqrt (2*Real.pi*((s-t)*t/s)))⁻¹ ^ d =
      (Real.sqrt (2*Real.pi*(s-t)))⁻¹ ^ d * (Real.sqrt (2*Real.pi*t))⁻¹ ^ d := by
    rw [← mul_pow,← mul_pow,← mul_inv,← mul_inv,← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    congr 3
    field_simp
  have h₂ :
      -(square (x-a)) / (2*s) + -(square (y - (a + (t/s) • (x-a)))) / (2*((s-t)*t/s)) =
      -(square (y-x)) / (2*(s-t)) + -(square (y-a)) / (2*t) := by
    simp only [square, ← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  unfold normalAt
  rw [mul_mul_mul_comm,h₁,← Real.exp_add,h₂,Real.exp_add,mul_mul_mul_comm]

private theorem step_integral {d : ℕ} (a x : Vec d) (s t c : ℝ)
    (ht : 0 < t) (hst : t ≤ s) (f : Vec d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, ENNReal.ofReal (normalAt a s x / c) *
      f (a + (t/s) • (x-a) + Real.sqrt ((s-t)*t/s) • z) ∂γ d) =
    (∫⁻ z, ENNReal.ofReal (normalAt a t (x + Real.sqrt (s-t) • z) / c) *
      f (x + Real.sqrt (s-t) • z) ∂γ d) := by
  rcases hst.eq_or_lt with h|h
  · subst t
    simp [ht.ne']
  let v := (s-t)*t/s
  have hs := ht.trans h
  have hu := sub_pos.mpr h
  have hv : 0 < v := by unfold v; positivity
  let m := a + (t/s) • (x-a)
  let F := fun y => ENNReal.ofReal (normalAt a s x / c) * f y
  let G := fun y => ENNReal.ofReal (normalAt a t y / c) * f y
  have hF : Measurable F := measurable_const.mul hf
  have hG : Measurable G := ((normal_M a t).div measurable_const).ennreal_ofReal.mul hf
  have hl := lintegral_map (μ := γ d) (g := fun z => m + Real.sqrt v • z) hF (by fun_prop)
  have hr := lintegral_map (μ := γ d) (g := fun z => x + Real.sqrt (s-t) • z) hG (by fun_prop)
  refine Eq.trans hl.symm (Eq.trans ?_ hr)
  rw [draw _ _ hv,draw _ _ hu,
    lintegral_withDensity_eq_lintegral_mul _ (normal_M _ _).ennreal_ofReal hF,
    lintegral_withDensity_eq_lintegral_mul _ (normal_M _ _).ennreal_ofReal hG]
  apply lintegral_congr
  intro y
  have hmv : 0 < normalAt m v y := by unfold normalAt; positivity
  have hxu : 0 < normalAt x (s-t) y := by unfold normalAt; positivity
  simp only [Pi.mul_apply,F,G, ← mul_assoc,← ENNReal.ofReal_mul hmv.le,← ENNReal.ofReal_mul hxu.le]
  rw [← mul_div_assoc,← mul_div_assoc, mul_comm (normalAt m v y), bridge_identity a x y s t ht h]

private noncomputable def extendTrace {d : ℕ} (n : ℕ) (y : Trace d) (x : Vec d) : Trace d :=
  fun i => if i ≤ n then y i else x

private theorem extendTrace_meas {d : ℕ} (n : ℕ) :
    Measurable (fun p : Trace d × Vec d => extendTrace n p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i ≤ n
  · simpa [extendTrace,h] using
      (show Measurable (fun p : Trace d × Vec d => p.1 i) by fun_prop)
  · simpa [extendTrace,h] using (show Measurable (fun p : Trace d × Vec d => p.2) by fun_prop)

private noncomputable def step {d : ℕ} (T : Clock d) (n : ℕ)
    (p : Trace d × Vec d) : Trace d :=
  extendTrace n p.1 (p.1 n + Real.sqrt ((T.time n p.1:ℝ) - T.time (n+1) p.1) • p.2)

private theorem step_meas {d : ℕ} (T : Clock d) (n : ℕ) : Measurable (step T n) := by
  have hm := T.meas
  let f := fun p : Trace d × Vec d =>
    (p.1,p.1 n + Real.sqrt ((T.time n p.1:ℝ) - T.time (n+1) p.1) • p.2)
  exact (extendTrace_meas n).comp (show Measurable f by unfold f; fun_prop)

private theorem walk_meas {d : ℕ} (T : Clock d) (n : ℕ) :
    Measurable (fun z => walk T z n) := by
  induction n with
  | zero =>
    simp only [walk]
    fun_prop
  | succ k ih =>
    exact (step_meas T k).comp (ih.prodMk (measurable_pi_apply (k+1)))

private theorem walk_congr {d : ℕ} (T : Clock d) (n : ℕ) (z z' : Trace d)
    (h : ∀ i ≤ n, z i = z' i) : walk T z n = walk T z' n := by
  induction n with
  | zero => simp [walk,h]
  | succ k ih =>
    rw [walk,walk,ih (fun i hi => h i (Nat.le_succ_of_le hi)),h _ le_rfl]

private theorem reference_step {d : ℕ} (T : Clock d) (n : ℕ) :
    referenceLaw T (n+1) = ((referenceLaw T n).prod (γ d)).map (step T n) := by
  let U := Fin (n+1) → Vec d
  let V := Fin (n+2) → Vec d
  let α := Measure.pi (fun _ : Fin (n+1) => γ d)
  let β := Measure.pi (fun _ : Fin (n+2) => γ d)
  have hi : IsProbabilityMeasure α := by unfold α; infer_instance
  let split := fun u : V => ((fun i : Fin (n+1) => u i.castSucc),u (Fin.last (n+1)))
  have hm : Measurable split := by unfold split;fun_prop
  have he : β.map split = α.prod (γ d) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ => Vec d) (Fin.last (n+1))
    have hh : β.map e = (γ d).prod α :=
      (measurePreserving_piFinSuccAbove (fun _ => γ d) (Fin.last (n+1))).map_eq
    rw [← Measure.prod_swap,← hh,Measure.map_map measurable_swap e.measurable]
    congr 1
    funext u
    apply Prod.ext
    · funext i
      change u i.castSucc = u ((Fin.last (n+1)).succAbove i)
      rw [Fin.succAbove_last]
    · rfl
  let f := fun u : U => walk T (fun i => u (Fin.ofNat (n+1) i)) n
  have hf : Measurable f := (walk_meas T n).comp (measurable_pi_lambda _
    (fun i => measurable_pi_apply (Fin.ofNat (n+1) i)))
  change β.map (fun u => walk T (fun i => u (Fin.ofNat (n+2) i)) (n+1)) =
    ((α.map f).prod (γ d)).map (step T n)
  have hp : (α.map f).prod (γ d) = (α.prod (γ d)).map (Prod.map f id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map α (γ d) hf measurable_id
  rw [hp,← he,Measure.map_map (hf.prodMap measurable_id) hm,
    Measure.map_map (step_meas T n) ((hf.prodMap measurable_id).comp hm)]
  congr 1
  funext u
  have ho : walk T (fun i => u (Fin.ofNat (n+2) i)) n = f (split u).1 := by
    apply walk_congr
    intro i hi'
    change u (Fin.ofNat (n+2) i) = u (Fin.ofNat (n+1) i).castSucc
    congr 1
    apply Fin.ext
    change i % (n+2) = i % (n+1)
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have hl : Fin.ofNat (n+2) (n+1) = Fin.last (n+1) := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by omega)
  rw [walk,ho,hl]
  rfl

private noncomputable def walkWeight {d : ℕ} (T : Clock d) (a : Vec d) (n : ℕ)
    (y : Trace d) : ℝ≥0∞ :=
  ENNReal.ofReal (normalAt a (T.time n y) (y n) / normalAt 0 (T.time 0 y) (y 0))

private theorem weight_meas {d : ℕ} (T : Clock d) (a : Vec d) (n : ℕ) :
    Measurable (walkWeight T a n) := by
  have hm := T.meas
  unfold walkWeight normalAt square
  fun_prop

private noncomputable def bridgeStep {d : ℕ} (T : Clock d) (a : Vec d) (n : ℕ)
    (p : Trace d × Vec d) : Trace d :=
  let y := p.1
  let s : ℝ := T.time n y
  let t : ℝ := T.time (n+1) y
  extendTrace n y (a + (t/s) • (y n - a) + Real.sqrt ((s-t)*t/s) • p.2)

private theorem bridgeStep_meas {d : ℕ} (T : Clock d) (a : Vec d) (n : ℕ) :
    Measurable (bridgeStep T a n) := by
  have hm := T.meas
  let f := fun p : Trace d × Vec d =>
    let s : ℝ := T.time n p.1
    let t : ℝ := T.time (n+1) p.1
    (p.1, a + (t/s) • (p.1 n - a) + Real.sqrt ((s-t)*t/s) • p.2)
  exact (extendTrace_meas n).comp (show Measurable f by unfold f; fun_prop)

private theorem extend_weight {d : ℕ} (T : Clock d) (a : Vec d) (n : ℕ)
    (y : Trace d) (x : Vec d) :
    walkWeight T a (n+1) (extendTrace n y x) =
      ENNReal.ofReal (normalAt a (T.time (n+1) y) x / normalAt 0 (T.time 0 y) (y 0)) := by
  have hs : T.time (n+1) (extendTrace n y x) = T.time (n+1) y :=
    T.past _ _ _ fun i hi => by simp [extendTrace,Nat.le_of_lt_succ hi]
  have h0 : T.time 0 (extendTrace n y x) = T.time 0 y :=
    T.past _ _ _ fun i hi => by omega
  unfold walkWeight
  rw [hs,h0]
  simp [extendTrace]

theorem solution {d : ℕ} (T : Clock d) (a : Vec d) (n : ℕ) :
    let γ := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
    (((referenceLaw T n).withDensity (fun y => ENNReal.ofReal
        (normalAt a (T.time n y) (y n) / normalAt 0 (T.time 0 y) (y 0)))).prod γ).map
      (fun p : Trace d × Vec d =>
        let y := p.1
        let s : ℝ := T.time n y
        let t : ℝ := T.time (n+1) y
        fun i => if i ≤ n then y i else
          a + (t/s) • (y n - a) + Real.sqrt ((s-t)*t/s) • p.2) =
      (referenceLaw T (n+1)).withDensity (fun y => ENNReal.ofReal
        (normalAt a (T.time (n+1) y) (y (n+1)) / normalAt 0 (T.time 0 y) (y 0))) := by
  change (((referenceLaw T n).withDensity (walkWeight T a n)).prod (γ d)).map (bridgeStep T a n) =
    (referenceLaw T (n+1)).withDensity (walkWeight T a (n+1))
  rw [reference_step,prod_withDensity_left (weight_meas T a n)]
  refine Measure.ext_of_lintegral _ (fun φ hφ => ?_)
  have h₁ : Measurable (fun z => φ (bridgeStep T a n z)) := hφ.comp (bridgeStep_meas T a n)
  have h₂ : Measurable (fun z : Trace d × Vec d => walkWeight T a n z.1) :=
    (weight_meas T a n).comp measurable_fst
  have h₃ : Measurable (walkWeight T a (n+1) * φ) := (weight_meas T a (n+1)).mul hφ
  rw [lintegral_map hφ (bridgeStep_meas T a n),
    lintegral_withDensity_eq_lintegral_mul _ h₂ h₁,
    lintegral_withDensity_eq_lintegral_mul _ (weight_meas T a (n+1)) hφ,
    lintegral_map h₃ (step_meas T n),
    lintegral_prod _ (h₂.mul h₁).aemeasurable,
    lintegral_prod (fun z => (walkWeight T a (n+1) * φ) (step T n z)) (h₃.comp (step_meas T n)).aemeasurable]
  apply lintegral_congr
  intro y
  have ht := NNReal.coe_pos.mpr (T.pos (n+1) y)
  have hst := NNReal.coe_le_coe.mpr (T.dec y (Nat.le_succ n))
  have hf : Measurable (fun x => φ (extendTrace n y x)) :=
    hφ.comp ((extendTrace_meas n).comp (measurable_const.prodMk measurable_id))
  simp only [Pi.mul_apply,step,bridgeStep,extend_weight]
  exact step_integral a (y n) (T.time n y) (T.time (n+1) y)
    (normalAt 0 (T.time 0 y) (y 0)) ht hst _ hf
