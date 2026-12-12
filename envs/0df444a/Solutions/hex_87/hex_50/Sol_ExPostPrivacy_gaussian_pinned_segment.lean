-- Prove2me | solution 1 for ExPostPrivacy.gaussian_pinned_segment
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:18:33.160314+00:00
-- url     : https://prove2.me/submissions/8ee712d7-8d0b-466f-9a00-241014ee024f

import Definitions.hex_34.hex_82.Def_ExPostPrivacy_Bridges
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
open MeasureTheory ProbabilityTheory Filter Topology ExPostPrivacy
open scoped ENNReal NNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}

private theorem pin_process {B : ℝ≥0 → Ω → Vec d} (hB : VectorBM B μ)
    {A : Ω → Vec d} (hg : HasGaussianLaw A μ) (b : Vec d)
    (hind : IndepFun A (fun w t => B t w) μ) (T : ℝ≥0) :
    IsGaussianProcess (fun t : Set.Iic T => pinned T A b B t.val) μ := by
  have : IsProbabilityMeasure μ := hB.1
  constructor
  intro I
  let c := fun t : I => (t.val.val:ℝ) / T
  let U : Vec d →L[ℝ] (I → Vec d) :=
    { toFun := fun x t => (1 - c t) • x
      map_add' := by intro x y; ext t i; simp [mul_add]
      map_smul' := by intro r x; ext t i; simp; ring
      cont := by fun_prop }
  let Q := fun (i : Fin d) (w : Ω) (t : I) => B t.val.val w i - c t * B T w i
  have hQ (i : Fin d) : HasGaussianLaw (Q i) μ := by
    have hv : IsGaussianProcess
        (fun (u : Set.Iic T) w => B u.val w i - (u.val:ℝ) / T * B T w i) μ := by
      apply (hB.2.2.1 i).isGaussianProcess.of_isGaussianProcess
      intro u
      refine ⟨{u.val,T},
        { toFun := fun y => y ⟨u.val,by simp⟩ - (u.val:ℝ) / T * y ⟨T,by simp⟩
          map_add' := by intro x y; simp; ring
          map_smul' := by intro r x; simp; ring
          cont := by fun_prop }, fun _ => rfl⟩
    exact hv.hasGaussianLaw I
  have hi : iIndepFun Q μ := hB.2.2.2.comp (γ := fun _ => I → ℝ)
    (fun _ z t => z t.val.val - c t * z T) (by intro; fun_prop)
  let F : (Fin d → I → ℝ) →L[ℝ] (I → Vec d) :=
    { toFun := fun x t i => x i t
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl
      cont := by fun_prop }
  let Y := fun w t i => Q i w t
  have hY : HasGaussianLaw Y μ := (hi.hasGaussianLaw hQ).map F
  have hI : IndepFun (U ∘ A) Y μ := hind.comp U.continuous.measurable
    (ψ := fun z : ℝ≥0 → Vec d => fun (t : I) i => z t.val.val i - c t * z T i) (by fun_prop)
  let b' := fun t : I => c t • b
  have hb : HasGaussianLaw (fun _ : Ω => b') μ := by
    constructor
    rw [Measure.map_const, measure_univ, one_smul]
    infer_instance
  have hh := iIndepFun.hasGaussianLaw_fun_add
    (iIndepFun.hasGaussianLaw_fun_add (hg.map U) hY hI) hb (indepFun_const_right _ _)
  refine hh.congr (ae_of_all _ fun w => ?_)
  funext t i
  simp only [Function.comp_apply, Finset.restrict, pinned, interpolate, U, b', Y, Q, c,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

private theorem linear_expansion {ι : Type} [Fintype ι] (L : StrongDual ℝ (ι → Vec d)) :
    ∃ c : ι × Fin d → ℝ, ∀ x, L x = ∑ p : ι × Fin d, c p * x p.1 p.2 := by
  classical
  let e := fun p : ι × Fin d => (Pi.single p.1 (Pi.single p.2 (1:ℝ)) : ι → Vec d)
  refine ⟨fun p => L (e p), fun x => ?_⟩
  have h : x = ∑ p : ι × Fin d, x p.1 p.2 • e p := by
    funext i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (i,j)]
    · simp [e]
    · intro p _ hp
      by_cases h : p.1 = i
      · have h' : p.2 ≠ j := fun hj => hp (Prod.ext h hj)
        simp [e, h, h'.symm]
      · simp [e, Ne.symm h]
    · simp
  calc
    L x = L (∑ p : ι × Fin d, x p.1 p.2 • e p) := congrArg L h
    _ = _ := by simp [map_sum, mul_comm]

private theorem gauss_ext {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {ι : Type} [Fintype ι] {X : Ω → ι → Vec d} {Y : Ξ → ι → Vec d}
    (hx : HasGaussianLaw X μ) (hy : HasGaussianLaw Y ν)
    (hm : (∫ w, X w ∂μ) = ∫ v, Y v ∂ν)
    (hc : ∀ s t i j, covariance (fun w => X w s i) (fun w => X w t j) μ =
      covariance (fun v => Y v s i) (fun v => Y v t j) ν) : μ.map X = ν.map Y := by
  have : IsProbabilityMeasure μ := hx.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hy.isProbabilityMeasure
  apply Measure.ext_of_charFunDual
  funext L
  rw [hx.charFunDual_map_eq_fun, hy.charFunDual_map_eq_fun, L.integral_comp_comm hx.integrable,
    L.integral_comp_comm hy.integrable, hm]
  suffices h : Var[fun w => L (X w); μ] = Var[fun w => L (Y w); ν] by rw [h]
  obtain ⟨c,h⟩ := linear_expansion L
  let U := fun (p : ι × Fin d) w => c p * X w p.1 p.2
  let V := fun (p : ι × Fin d) w => c p * Y w p.1 p.2
  have hu (p : ι × Fin d) : MemLp (U p) 2 μ :=
    ((((hx.eval p.1).eval p.2).memLp_two).const_mul (c p))
  have hv (p : ι × Fin d) : MemLp (V p) 2 ν :=
    ((((hy.eval p.1).eval p.2).memLp_two).const_mul (c p))
  have ex : (fun w => L (X w)) = fun w => ∑ p, U p w := funext fun w => h _
  have ey : (fun v => L (Y v)) = fun v => ∑ p, V p v := funext fun v => h _
  change Var[⇑L ∘ X; μ] = Var[⇑L ∘ Y; ν]
  rw [← covariance_self (hx.map L).aemeasurable, ← covariance_self (hy.map L).aemeasurable]
  change covariance (fun w => L (X w)) (fun w => L (X w)) μ = covariance (fun w => L (Y w)) (fun w => L (Y w)) ν
  rw [ex, ey, covariance_fun_sum_fun_sum hu hu, covariance_fun_sum_fun_sum hv hv]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  unfold U V
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
    covariance_const_mul_right, hc]

private theorem pin_cont {B : ℝ≥0 → Ω → Vec d} (hB : VectorBM B μ) (A : Ω → Vec d) (b : Vec d)
    (T : ℝ≥0) : ∀ᵐ w ∂μ, ContinuousOn (fun t => pinned T A b B t w) (Set.Iic T) := by
  have h : ∀ᵐ w ∂μ, ∀ i, Continuous (fun t => B t w i) :=
    ae_all_iff.mpr (fun i => (hB.2.2.1 i).cont)
  filter_upwards [h] with w hw
  have hb : Continuous (fun t => B t w) := continuous_pi hw
  unfold pinned interpolate
  apply Continuous.continuousOn
  fun_prop
theorem solution {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ≥0 → Ω → Vec d) (hB : VectorBM B μ)
    (A : Ω → Vec d) (hA : Measurable A) (hg : HasGaussianLaw A μ) (b : Vec d)
    (hind : IndepFun A (fun w t => B t w) μ) (T : ℝ≥0) (hT : 0 < T) :
    determinedGaussian μ T (pinned T A b B) := by
  have hX := pin_process hB hg b hind T
  refine ⟨hX,pin_cont hB A b T, ?_⟩
  intro Ξ inst ν Y hY hm he hc
  have : IsProbabilityMeasure μ := hB.1
  have : IsProbabilityMeasure ν := hY.isProbabilityMeasure
  let X := pinned T A b B
  let f := fun w (u : Set.Iic T) => X u.val w
  let g := fun v (u : Set.Iic T) => Y u.val v
  have hf : Measurable f := by
    apply measurable_pi_lambda
    intro u
    have hb (t : ℝ≥0) : Measurable (B t) := hB.2.1.comp (measurable_const.prodMk measurable_id)
    unfold f X pinned interpolate
    fun_prop
  have hg' : Measurable g := measurable_pi_lambda _ (fun u => hm _ u.property)
  let P := fun I : Finset (Set.Iic T) => (μ.map f).map I.restrict
  apply IsProjectiveLimit.unique (P := P) (fun _ => rfl)
  intro I
  change (ν.map g).map I.restrict = (μ.map f).map I.restrict
  rw [Measure.map_map I.measurable_restrict hf, Measure.map_map I.measurable_restrict hg']
  symm
  apply gauss_ext (hX.hasGaussianLaw I) (hY.hasGaussianLaw I)
  · funext i
    change (∫ w, fun j : I => pinned T A b B j.val.val w ∂μ) i = (∫ w, fun j : I => Y j.val.val w ∂ν) i
    rw [eval_integral (fun j : I => (hX.hasGaussianLaw_eval j.val).integrable),
      eval_integral (fun j : I => (hY.hasGaussianLaw_eval j.val).integrable)]
    exact he _ i.val.property
  · intro s t i j
    exact hc _ s.val.property _ t.val.property i j
