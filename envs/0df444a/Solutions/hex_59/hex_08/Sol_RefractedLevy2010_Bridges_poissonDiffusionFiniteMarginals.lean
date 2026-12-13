-- Prove2me | solution 1 for RefractedLevy2010.Bridges.poissonDiffusionFiniteMarginals
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:42:06.846267+00:00
-- url     : https://prove2.me/submissions/42056d11-d90b-4980-93cf-a7731743cc9f

import Mathlib
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Theorems.hex_90.hex_04.Thm_ManyServerQED_Scheduling_poisson_integer_grid_donsker
import Theorems.hex_41.hex_18.Thm_RefractedLevy2010_Bridges_poissonInterpolantDonskerRescaling
import Theorems.hex_68.hex_d7.Thm_RefractedLevy2010_Bridges_poissonScaledUniformMesh

open MeasureTheory ProbabilityTheory Set Filter
open BellWilliams2001.ThresholdPolicy DurrettProbability
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N : Ω → ℝ → ℝ) (hN : ManyServerQED.Scheduling.IsPoissonProcess P N 1)
    (B : ℝ≥0 → Ω' → ℝ) (hB : IsBrownianReal B Q) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (I : Finset ℝ≥0) :
    TendstoInDistribution
      (fun (n : ℕ) ω (i : I) => (N ω ((n:ℝ)^2*(i:ℝ≥0))-(n:ℝ)^2*(i:ℝ≥0))/(n:ℝ))
      atTop (fun ω (i : I) => B i ω) (fun _ => P) Q := by
  classical
  let Z (n : ℕ) (ω : Ω) (t : ℝ) (_ : Fin 1) :=
    (N ω ((n:ℝ)^2*t)-(n:ℝ)^2*t)/(n:ℝ)
  let L (n : ℕ) (ω : Ω) (t : ℝ) (_ : Fin 1) :=
    let u := (n:ℝ)^2*t
    let k : ℝ := (⌊u⌋₊ : ℕ)
    let v := u-k
    ((1-v)*(N ω k-k)+v*(N ω (k+1)-(k+1)))/(n:ℝ)
  let Y (n : ℕ) (ω : Ω) (i : I) := Z n ω (i:ℝ≥0) 0
  let K (n : ℕ) (ω : Ω) (i : I) := L n ω (i:ℝ≥0) 0
  let T := I.sup (fun t => ⌈(t:ℝ)⌉₊)+1
  have hT : 0<T := Nat.succ_pos _
  have hT' : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
  have htT (i : I) : ((i:ℝ≥0):ℝ) ≤ T :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Finset.le_sup (f := fun t : ℝ≥0 => ⌈(t:ℝ)⌉₊) i.property).trans (Nat.le_succ _)))
  let τ (i : I) : Icc (0:ℝ) 1 :=
    ⟨((i:ℝ≥0):ℝ)/T, div_nonneg (by positivity) hT'.le,(div_le_one hT').mpr (htT i)⟩
  let E (f : PathSpace) (i : I) : ℝ := Real.sqrt T * f (τ i)
  have hEc : Continuous E := continuous_pi fun i =>
    continuous_const.mul (continuous_eval_const (τ i))
  let C (j : ℕ) (ω : Ω) := N ω ((j:ℝ)+1)-N ω j-1
  have hNstar : Tendsto (fun n : ℕ => n^2*T) atTop atTop := by
    apply StrictMono.tendsto_atTop
    intro i j h
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)) hT
  have d := ManyServerQED.Scheduling.poisson_integer_grid_donsker N hN hB hBc
  have d' : TendstoInDistribution (fun n => walkPath C (n^2*T)) atTop (brownianPath B) (fun _ => P) Q :=
    ⟨fun n => d.forall_aemeasurable _,d.aemeasurable_limit,d.tendsto.comp hNstar⟩
  have hB' : IsBrownianReal (fun t ω => (√((T:ℝ≥0)⁻¹:ℝ≥0))⁻¹ * B ((T:ℝ≥0)⁻¹*t) ω) Q :=
    hB.smul (inv_ne_zero (by positivity : (T:ℝ≥0) ≠ 0))
  have hBE : (E ∘ brownianPath B) =
      fun ω (i : I) => (√((T:ℝ≥0)⁻¹:ℝ≥0))⁻¹*B ((T:ℝ≥0)⁻¹*(i:ℝ≥0)) ω := by
    funext ω i
    have ht : (⟨(τ i : ℝ),(τ i).2.1⟩ : ℝ≥0) = (T:ℝ≥0)⁻¹ * (i:ℝ≥0) := by
      apply NNReal.eq
      change ((i:ℝ≥0):ℝ)/(T:ℝ)=(T:ℝ)⁻¹*((i:ℝ≥0):ℝ)
      ring
    simp only [Function.comp_apply,E,brownianPath,toPath,dif_pos (hBc ω),ContinuousMap.coe_mk,ht]
    rw [NNReal.coe_inv,NNReal.coe_natCast,Real.sqrt_inv,inv_inv]
  have hmL : ∀ n,AEMeasurable (K n) P := by
    intro n
    apply Measurable.aemeasurable
    apply measurable_pi_lambda
    intro i
    dsimp only [K,L]
    exact (((hN.meas _).sub_const _).const_mul _ |>.add (((hN.meas _).sub_const _).const_mul _)).div_const _
  have hLim : TendstoInDistribution K atTop (fun ω (i : I) => B i ω) (fun _ => P) Q := by
    have d'' := d'.continuous_comp hEc
    have hSame : ∀ᶠ n in atTop,K n=E ∘ walkPath C (n^2*T) := by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      funext ω i
      exact RefractedLevy2010.Bridges.poissonInterpolantDonskerRescaling N hN T n hT hn
        ω (i:ℝ≥0) ⟨(i:ℝ≥0).2,htT i⟩
    refine ⟨hmL,(hB.hasLaw I).aemeasurable,?_⟩
    have hμ : Q.map (E ∘ brownianPath B) = Q.map (fun ω (i : I) => B i ω) := by
      rw [hBE]
      exact (hB'.hasLaw I).map_eq.trans (hB.hasLaw I).map_eq.symm
    have hμ' : (⟨Q.map (E ∘ brownianPath B), Measure.isProbabilityMeasure_map
        d''.aemeasurable_limit⟩ : ProbabilityMeasure (I → ℝ)) =
      ⟨Q.map (fun ω (i : I) => B i ω), Measure.isProbabilityMeasure_map (hB.hasLaw I).aemeasurable⟩ :=
      Subtype.ext hμ
    rw [← hμ']
    refine d''.tendsto.congr' ?_
    filter_upwards [hSame] with n hn
    exact Subtype.ext (congrArg (fun f => P.map f) hn.symm)
  have hErr := RefractedLevy2010.Bridges.poissonScaledUniformMesh P N hN
  refine tendstoInDistribution_of_tendstoInMeasure_sub Y _ hLim ?_ ?_
  · rw [tendstoInMeasure_iff_dist]
    intro e he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hErr T hT'.le (e/2) (by positivity))
      (fun _ => zero_le) (fun n => measure_mono ?_)
    intro ω hω
    change e ≤ dist (Y n ω-K n ω) 0 at hω
    change ENNReal.ofReal (e/2)<supDist (Z n ω) (L n ω) T
    apply lt_of_not_ge
    intro H
    have hl : e/2 < e := by linarith
    apply hω.not_gt
    refine lt_of_le_of_lt ?_ hl
    apply (dist_pi_le_iff (by positivity : 0≤e/2)).mpr
    intro i
    have ht : ENNReal.ofReal (∑ j,|Z n ω i j-L n ω i j|) ≤ supDist (Z n ω) (L n ω) T := by
      unfold supDist
      exact le_iSup_of_le ((i:ℝ≥0):ℝ)
        (le_iSup (fun _h : ((i:ℝ≥0):ℝ) ∈ Icc 0 (T:ℝ) =>
          ENNReal.ofReal (∑ j,|Z n ω i j-L n ω i j|)) ⟨(i:ℝ≥0).2,htT i⟩)
    have hv := ht.trans H
    simp only [Fin.sum_univ_one] at hv
    change ENNReal.ofReal |Y n ω i-K n ω i| ≤ ENNReal.ofReal (e/2) at hv
    simpa only [Real.dist_eq,Pi.sub_apply,Pi.zero_apply,sub_zero] using
      (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤e/2)).mp hv
  · intro n
    exact (measurable_pi_lambda _ (fun i => ((hN.meas _).sub_const _).div_const _)).aemeasurable
