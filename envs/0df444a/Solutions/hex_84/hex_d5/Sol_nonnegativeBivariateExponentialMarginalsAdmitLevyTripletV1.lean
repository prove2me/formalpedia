-- Prove2me | solution 1 for nonnegativeBivariateExponentialMarginalsAdmitLevyTripletV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:05:52.352982+00:00
-- url     : https://prove2.me/submissions/72ba3e0f-0726-413e-92a3-a0475225b578

import Mathlib
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Ultrafilter
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false
/-- Two bounded finite-measure families on a compact carrier have a common
weak cluster filter. Any limit already known for a sum of continuous integrals
is realized by the limiting pair, and the same holds for differences. -/
private theorem jointCompactFiniteMeasurePairRealizesContinuousTestLimitsV1
    {S I : Type} [MeasurableSpace S] [TopologicalSpace S] [T2Space S]
    [BorelSpace S] [CompactSpace S]
    (l : Filter I) [l.NeBot]
    (A B : I → FiniteMeasure S) (CA CB : NNReal)
    (hA : ∀ᶠ i in l, (A i).mass ≤ CA)
    (hB : ∀ᶠ i in l, (B i).mass ≤ CB) :
    ∃ (a b : FiniteMeasure S), a.mass ≤ CA ∧ b.mass ≤ CB ∧
      ∀ (f g : C(S, ℝ)) (k : ℝ),
        (Tendsto (fun i => (∫ x, f x ∂(A i : Measure S)) +
          (∫ x, g x ∂(B i : Measure S))) l (𝓝 k) →
          (∫ x, f x ∂(a : Measure S)) + (∫ x, g x ∂(b : Measure S)) = k) ∧
        (Tendsto (fun i => (∫ x, f x ∂(A i : Measure S)) -
          (∫ x, g x ∂(B i : Measure S))) l (𝓝 k) →
          (∫ x, f x ∂(a : Measure S)) - (∫ x, g x ∂(b : Measure S)) = k) := by
  let S₁ : Set (FiniteMeasure S) := {v | v.mass ≤ CA}
  let S₂ : Set (FiniteMeasure S) := {v | v.mass ≤ CB}
  have c₁ : IsCompact S₁ := isCompact_setOfPred_finiteMeasure_le_of_compactSpace S CA
  have c₂ : IsCompact S₂ := isCompact_setOfPred_finiteMeasure_le_of_compactSpace S CB
  have hpair : ∀ᶠ i in l, (A i,B i) ∈ S₁ ×ˢ S₂ := hA.and hB
  obtain ⟨⟨a,b⟩,hab,hc⟩ := (c₁.prod c₂).exists_mapClusterPt_of_frequently hpair.frequently
  obtain ⟨U,hU,hTU⟩ := mapClusterPt_iff_ultrafilter.mp hc
  refine ⟨a,b,hab.1,hab.2,?_⟩
  intro f g k
  rw [nhds_prod_eq] at hTU
  have hf := (FiniteMeasure.continuous_integral_continuousMap f).continuousAt.tendsto.comp hTU.fst
  have hg := (FiniteMeasure.continuous_integral_continuousMap g).continuousAt.tendsto.comp hTU.snd
  exact ⟨fun h => tendsto_nhds_unique (hf.add hg) (h.mono_left hU),
    fun h => tendsto_nhds_unique (hf.sub hg) (h.mono_left hU)⟩

/-- Cross-density equality survives a simultaneous weak limit of
coordinate-weighted marginals on a compact metrizable carrier. -/
private theorem compactCompatibleWeightLimitsPreserveMixedLaplaceTestsV1
    {S I : Type} [MeasurableSpace S] [MetricSpace S]
    [BorelSpace S] [CompactSpace S]
    (l : Filter I) [l.NeBot]
    (A B : I → FiniteMeasure S) (CA CB : NNReal)
    (u v : C(S, NNReal))
    (hA : ∀ᶠ i in l, (A i).mass ≤ CA)
    (hB : ∀ᶠ i in l, (B i).mass ≤ CB)
    (hcompat : ∀ᶠ i in l, (A i : Measure S).withDensity (fun z => (v z : ENNReal)) =
        (B i : Measure S).withDensity (fun z => (u z : ENNReal))) :
    ∃ (a b : FiniteMeasure S),
      (a : Measure S).withDensity (fun z => (v z : ENNReal)) =
        (b : Measure S).withDensity (fun z => (u z : ENNReal)) ∧
      ∀ (f g : C(S, ℝ)) (k : ℝ),
        Tendsto (fun i => (∫ x, f x ∂(A i : Measure S)) +
          (∫ x, g x ∂(B i : Measure S))) l (𝓝 k) →
          (∫ x, f x ∂(a : Measure S)) + (∫ x, g x ∂(b : Measure S)) = k := by
  obtain ⟨a,b,_,_,hLim⟩ := jointCompactFiniteMeasurePairRealizesContinuousTestLimitsV1 l A B CA CB hA hB
  refine ⟨a,b,?_,fun f g k => (hLim f g k).1⟩
  let av := (a : Measure S).withDensity (fun z => (v z : ENNReal))
  let bu := (b : Measure S).withDensity (fun z => (u z : ENNReal))
  have hFin (mu : FiniteMeasure S) (w : C(S,NNReal)) :
      IsFiniteMeasure ((mu : Measure S).withDensity (fun z => (w z : ENNReal))) := by
    obtain ⟨c,hc⟩ := (isCompact_univ.image w.continuous).bddAbove
    have hh (z : S) : w z ≤ c := hc ⟨z,mem_univ _,rfl⟩
    apply isFiniteMeasure_withDensity
    apply ne_of_lt
    calc
      (∫⁻ z, (w z : ENNReal) ∂(mu : Measure S)) ≤ ∫⁻ _ : S, (c : ENNReal) ∂(mu : Measure S) :=
        lintegral_mono fun z => ENNReal.coe_le_coe.mpr (hh z)
      _ < ⊤ := by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  let a' : FiniteMeasure S := ⟨av,hFin a v⟩
  let b' : FiniteMeasure S := ⟨bu,hFin b u⟩
  suffices hab : a'=b' from congrArg (fun n : FiniteMeasure S => (n : Measure S)) hab
  have hWeak : Tendsto (fun _ : Unit => a') (pure ()) (𝓝 b') := by
    apply FiniteMeasure.tendsto_of_forall_integral_tendsto
    intro f
    let vF : C(S,ℝ) := ⟨fun z => (v z : ℝ) * f z,
      (NNReal.continuous_coe.comp v.continuous).mul f.continuous⟩
    let uF : C(S,ℝ) := ⟨fun z => (u z : ℝ) * f z,
      (NNReal.continuous_coe.comp u.continuous).mul f.continuous⟩
    have h0 : Tendsto (fun i => (∫ x, vF x ∂(A i : Measure S)) -
        (∫ x, uF x ∂(B i : Measure S))) l (𝓝 0) := by
      apply (tendsto_const_nhds (x := (0:ℝ))).congr'
      filter_upwards [hcompat] with i hi
      change 0 = (∫ x, v x • f x ∂(A i : Measure S)) -
        (∫ x, u x • f x ∂(B i : Measure S))
      rw [← integral_withDensity_eq_integral_smul v.continuous.measurable (fun z => f z),
        ← integral_withDensity_eq_integral_smul u.continuous.measurable (fun z => f z),hi,sub_self]
    have h := sub_eq_zero.mp ((hLim vF uF 0).2 h0)
    have he : (∫ x, f x ∂av) = (∫ x, f x ∂bu) := by
      rw [show av = (a : Measure S).withDensity (fun z => (v z : ENNReal)) from rfl,
        show bu = (b : Measure S).withDensity (fun z => (u z : ENNReal)) from rfl,
        integral_withDensity_eq_integral_smul v.continuous.measurable,
        integral_withDensity_eq_integral_smul u.continuous.measurable]
      exact h
    exact he ▸ tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds hWeak

private theorem smallTimeLaplaceDefectIdentifiesExponentV1 (k : ℝ) :
    Tendsto (fun t : ℝ => (1-Real.exp (-t*k))/t) (nhdsWithin 0 (Ioi 0)) (𝓝 k) := by
  let F : ℝ → ℝ := fun t => 1-Real.exp (-t*k)
  have hInner : HasDerivAt (fun t : ℝ => -t*k) (-k) 0 := by
    have hi : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
    have h₁ : HasDerivAt (fun t : ℝ => t*k) k 0 := by simpa only [one_mul] using hi.mul_const k
    have hh : -(fun t : ℝ => t*k) = fun t : ℝ => -t*k := by funext t; simp [neg_mul]
    exact hh ▸ h₁.neg
  have hDeriv : HasDerivAt F k 0 := by
    have h := (hasDerivAt_const (x := (0:ℝ)) (c := (1:ℝ))).sub hInner.exp
    have hh : (fun _ : ℝ => (1:ℝ)) - (fun t : ℝ => Real.exp (-t*k)) = F := rfl
    rw [hh] at h
    simpa using h
  have h0 : F 0 = 0 := by simp [F]
  have hCont := (continuousAt_dslope_same.mpr hDeriv.differentiableAt).continuousWithinAt
    (s := Ioi (0:ℝ))
  have hL : Tendsto (dslope F 0) (nhdsWithin 0 (Ioi 0)) (𝓝 k) := by
    simpa only [dslope_same,hDeriv.deriv] using hCont.tendsto
  refine hL.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  rw [dslope_of_ne _ ht0,slope_def_field,sub_zero,h0,sub_zero]

/-- Extract compatible compact coordinate weights from the very short
joint probability marginals of a positive bivariate convolution semigroup. -/
private theorem compactSmallTimeLaplaceLawsHaveCompatibleCoordinateWeightsV1
    {S : Type} [MeasurableSpace S] [MetricSpace S] [BorelSpace S] [CompactSpace S]
    (X Y : C(S,ℝ))
    (hX : ∀ z, X z ∈ Icc (0:ℝ) 1) (hY : ∀ z, Y z ∈ Icc (0:ℝ) 1)
    (P : ℝ → ProbabilityMeasure S) (k : ℝ → ℝ → ℝ)
    (hLap : ∀ t a b : ℝ, 0 < t → 0 ≤ a → 0 ≤ b →
      ∫ z, X z^a * Y z^b ∂(P t : Measure S) = Real.exp (-t*k a b)) :
    ∃ A B : FiniteMeasure S,
      (A : Measure S).withDensity (fun z => ENNReal.ofReal (1-Y z)) =
        (B : Measure S).withDensity (fun z => ENNReal.ofReal (1-X z)) ∧
      ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
        ∀ (f g : C(S,ℝ)),
          (∀ z, (1-X z)*f z = 1-X z^a) →
          (∀ z, (1-Y z)*g z = 1-Y z^b) →
          (∫ z, f z ∂(A : Measure S)) + (∫ z, X z^a * g z ∂(B : Measure S)) = k a b := by
  let u : C(S,NNReal) := ⟨fun z => (1-X z).toNNReal,
    continuous_real_toNNReal.comp (continuous_const.sub X.continuous)⟩
  let v : C(S,NNReal) := ⟨fun z => (1-Y z).toNNReal,
    continuous_real_toNNReal.comp (continuous_const.sub Y.continuous)⟩
  have hu (z : S) : (u z:ℝ) = 1-X z := Real.coe_toNNReal _ (sub_nonneg.mpr (hX z).2)
  have hv (z : S) : (v z:ℝ) = 1-Y z := Real.coe_toNNReal _ (sub_nonneg.mpr (hY z).2)
  let M (w : C(S,NNReal)) (t : ℝ) : Measure S :=
    ENNReal.ofReal (1/t) • (P t : Measure S).withDensity (fun z => (w z : ENNReal))
  have hF (w : C(S,NNReal)) (t : ℝ) : IsFiniteMeasure (M w t) := by
    have hD : IsFiniteMeasure ((P t : Measure S).withDensity (fun z => (w z : ENNReal))) := by
      obtain ⟨c,hc⟩ := (isCompact_univ.image w.continuous).bddAbove
      apply isFiniteMeasure_withDensity
      apply ne_of_lt
      calc
        (∫⁻ z, (w z : ENNReal) ∂(P t : Measure S)) ≤ ∫⁻ _ : S, (c : ENNReal) ∂(P t : Measure S) :=
          lintegral_mono fun z => ENNReal.coe_le_coe.mpr (hc ⟨z,mem_univ _,rfl⟩)
        _ < ⊤ := by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
    letI := hD
    refine ⟨?_⟩
    change (ENNReal.ofReal (1/t) • (P t : Measure S).withDensity (fun z => (w z : ENNReal))) univ < ⊤
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let A (t : ℝ) : FiniteMeasure S := ⟨M u t,hF u t⟩
  let B (t : ℝ) : FiniteMeasure S := ⟨M v t,hF v t⟩
  have hInts (w : C(S,NNReal)) (t : ℝ) (ht : 0 < t) (f : S → ℝ) :
      (∫ z, f z ∂M w t) = (1/t)*(∫ z, (w z : ℝ)*f z ∂(P t : Measure S)) := by
    change (∫ z, f z ∂(ENNReal.ofReal (1/t) • (P t : Measure S).withDensity
      (fun z => (w z : ENNReal)))) = _
    rw [integral_smul_measure,ENNReal.toReal_ofReal (one_div_nonneg.mpr ht.le),
      integral_withDensity_eq_integral_smul w.continuous.measurable]
    rfl
  have hMassInt (a : FiniteMeasure S) : (a.mass : ℝ) = ∫ _ : S, (1:ℝ) ∂(a : Measure S) := by
    rw [integral_const,smul_eq_mul,mul_one]
    rfl
  have hMpair (t : ℝ) (ht : 0 < t) :
      ((A t).mass : ℝ) = (1-Real.exp (-t*k 1 0))/t ∧
      ((B t).mass : ℝ) = (1-Real.exp (-t*k 0 1))/t := by
    have hI (C : C(S,ℝ)) : Integrable C (P t : Measure S) :=
      C.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI1 : Integrable (fun _ : S => (1:ℝ)) (P t : Measure S) := integrable_const _
    have h1 : (∫ z, X z ∂(P t : Measure S)) = Real.exp (-t*k 1 0) := by
      simpa only [Real.rpow_one,Real.rpow_zero,mul_one] using hLap t 1 0 ht zero_le_one le_rfl
    have h2 : (∫ z, Y z ∂(P t : Measure S)) = Real.exp (-t*k 0 1) := by
      simpa only [Real.rpow_one,Real.rpow_zero,one_mul] using hLap t 0 1 ht le_rfl zero_le_one
    constructor
    · rw [hMassInt,show (A t : Measure S) = M u t from rfl,hInts u t ht]
      simp_rw [hu,mul_one]
      rw [integral_sub hI1 (hI X),h1]
      simp [div_eq_mul_inv,mul_comm]
    · rw [hMassInt,show (B t : Measure S) = M v t from rfl,hInts v t ht]
      simp_rw [hv,mul_one]
      rw [integral_sub hI1 (hI Y),h2]
      simp [div_eq_mul_inv,mul_comm]
  let l := nhdsWithin (0:ℝ) (Ioi 0)
  have hE (f : ℝ → ℝ) (w : ℝ)
      (h : ∀ t, 0 < t → f t = (1-Real.exp (-t*w))/t) :
        Tendsto f l (𝓝 w) := by
    apply (smallTimeLaplaceDefectIdentifiesExponentV1 w).congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht
    exact (h t ht).symm
  have hMA := hE (fun t => ((A t).mass:ℝ)) (k 1 0) fun t ht => (hMpair t ht).1
  have hMB := hE (fun t => ((B t).mass:ℝ)) (k 0 1) fun t ht => (hMpair t ht).2
  let C₁ : NNReal := (|k 1 0|+1).toNNReal
  let C₂ : NNReal := (|k 0 1|+1).toNNReal
  have HC₁ : ∀ᶠ t in l, (A t).mass ≤ C₁ := by
    filter_upwards [hMA.eventually (gt_mem_nhds (show k 1 0 < (C₁:ℝ) by
      rw [Real.coe_toNNReal _ (by positivity)]
      linarith [le_abs_self (k 1 0)]))] with t ht
    exact_mod_cast (le_of_lt ht)
  have HC₂ : ∀ᶠ t in l, (B t).mass ≤ C₂ := by
    filter_upwards [hMB.eventually (gt_mem_nhds (show k 0 1 < (C₂:ℝ) by
      rw [Real.coe_toNNReal _ (by positivity)]
      linarith [le_abs_self (k 0 1)]))] with t ht
    exact_mod_cast (le_of_lt ht)
  have hUC : Measurable (fun z => (u z : ENNReal)) := measurable_coe_nnreal_ennreal.comp u.continuous.measurable
  have hVC : Measurable (fun z => (v z : ENNReal)) := measurable_coe_nnreal_ennreal.comp v.continuous.measurable
  have hComp (t : ℝ) : (A t : Measure S).withDensity (fun z => (v z : ENNReal)) =
      (B t : Measure S).withDensity (fun z => (u z : ENNReal)) := by
    change (M u t).withDensity _ = (M v t).withDensity _
    dsimp only [M]
    rw [withDensity_smul_measure,withDensity_smul_measure,← withDensity_mul _ hUC hVC,
      ← withDensity_mul _ hVC hUC,mul_comm]
  obtain ⟨a,b,hSym,hTests⟩ :=
    compactCompatibleWeightLimitsPreserveMixedLaplaceTestsV1 l A B C₁ C₂ u v HC₁ HC₂
      (Filter.Eventually.of_forall hComp)
  refine ⟨a,b,hSym,?_⟩
  intro α β hα hβ f g hf hg
  let G : C(S,ℝ) := ⟨fun z => X z^α * g z,
    (X.continuous.rpow_const (fun _ => Or.inr hα)).mul g.continuous⟩
  apply hTests f G (k α β)
  apply hE
  intro t ht
  change (∫ z, f z ∂M u t) + (∫ z, G z ∂M v t) = _
  rw [hInts u t ht,hInts v t ht, ← mul_add]
  have hI (H : S → ℝ) (hH : Continuous H) : Integrable H (P t : Measure S) :=
    hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hUF : Integrable (fun z : S => (u z:ℝ)*f z) (P t : Measure S) :=
    hI _ ((NNReal.continuous_coe.comp u.continuous).mul f.continuous)
  have hVG : Integrable (fun z : S => (v z:ℝ)*G z) (P t : Measure S) :=
    hI _ ((NNReal.continuous_coe.comp v.continuous).mul G.continuous)
  rw [← integral_add hUF hVG]
  have hP (z : S) : (u z:ℝ)*f z + (v z:ℝ)*G z = 1-X z^α * Y z^β := by
    change _ = _
    rw [hu,hv,hf]
    change (1-X z^α) + (1-Y z)*(X z^α*g z) = _
    rw [show (1-Y z)*(X z^α*g z) = X z^α*((1-Y z)*g z) by ring,hg]
    ring
  simp_rw [hP]
  have hiC : Integrable (fun _ : S => (1:ℝ)) (P t : Measure S) := integrable_const _
  have hiP : Integrable (fun z : S => X z^α*Y z^β) (P t : Measure S) :=
    hI _ ((X.continuous.rpow_const (fun _ => Or.inr hα)).mul
      (Y.continuous.rpow_const (fun _ => Or.inr hβ)))
  rw [integral_sub hiC hiP,hLap t α β ht hα hβ]
  simp [div_eq_mul_inv,mul_comm]

/-- Consistent coordinate-weighted measures are the two marginals of a
single deweighted measure, away from the common zero of the weights. -/
private theorem deweightCompatibleCoordinateMeasuresV1 {S : Type} [MeasurableSpace S]
    (A B : Measure S) (u v : S → ENNReal) (hu : Measurable u) (hv : Measurable v)
    (D : Set S) (hD : MeasurableSet D)
    (hw0 : ∀ z ∈ D, (u+v) z ≠ 0) (hwT : ∀ z ∈ D, (u+v) z ≠ ⊤)
    (hComp : A.withDensity v = B.withDensity u) :
    let M := ((A+B).restrict D).withDensity (fun z => ((u+v) z)⁻¹)
    A.restrict D = M.withDensity u ∧ B.restrict D = M.withDensity v := by
  let a := A.restrict D
  let b := B.restrict D
  let w := u+v
  have hw : Measurable w := hu.add hv
  have hWI : Measurable (fun z => (w z)⁻¹) := hw.inv
  let m := (a+b).withDensity (fun z => (w z)⁻¹)
  have hc : a.withDensity v = b.withDensity u := by
    change (A.restrict D).withDensity v = (B.restrict D).withDensity u
    simpa only [restrict_withDensity hD v, restrict_withDensity hD u] using
      congrArg (fun m : Measure S => m.restrict D) hComp
  have ha : a.withDensity w = (a+b).withDensity u := by
    rw [show w=u+v from rfl,withDensity_add_right u hv,hc,withDensity_add_measure]
  have hb : b.withDensity w = (a+b).withDensity v := by
    rw [show w=u+v from rfl,withDensity_add_left hu v,← hc,withDensity_add_measure]
  have hcancel (Q : Measure S) :
      ((Q.restrict D).withDensity w).withDensity (fun z => (w z)⁻¹) = Q.restrict D := by
    apply withDensity_inv_same hw
    · filter_upwards [ae_restrict_mem (μ := Q) hD] with z hz
      exact hw0 z hz
    · filter_upwards [ae_restrict_mem (μ := Q) hD] with z hz
      exact hwT z hz
  have hOne (Q : Measure S) (k : S → ENNReal) (hk : Measurable k)
      (hEq : (Q.restrict D).withDensity w = (a+b).withDensity k) :
      Q.restrict D = m.withDensity k := by
    rw [← hcancel Q,hEq,← withDensity_mul _ hk hWI, mul_comm, withDensity_mul _ hWI hk]
  change a = (((A+B).restrict D).withDensity (fun z => (w z)⁻¹)).withDensity u ∧
    b = (((A+B).restrict D).withDensity (fun z => (w z)⁻¹)).withDensity v
  rw [Measure.restrict_add]
  exact ⟨hOne A u hu ha,hOne B v hv hb⟩

private theorem compactLaplaceRatioContinuousV1 (a : ℝ) (ha : 0 ≤ a) :
    ∃ g : C(ℝ, ℝ), g 1 = a ∧ ∀ x : ℝ, (1-x)*g x = 1-x^a := by
  let f : ℝ → ℝ := fun x => x^a
  have hf : Continuous f := Real.continuous_rpow_const ha
  have h1 : HasDerivAt f a 1 := by
    simpa [f] using (Real.hasDerivAt_rpow_const (p := a) (x := (1:ℝ)) (Or.inl one_ne_zero))
  have hd : Continuous (dslope f 1) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 1
    · simpa only [hx] using continuousAt_dslope_same.mpr h1.differentiableAt
    · exact (continuousAt_dslope_of_ne hx).mpr hf.continuousAt
  refine ⟨⟨dslope f 1,hd⟩,?_,?_⟩
  · exact (dslope_same f 1).trans h1.deriv
  · intro x
    have h := sub_smul_dslope f 1 x
    have hh : (x-1)*dslope f 1 x = x^a-1 := by simpa [f,smul_eq_mul] using h
    change (1-x)*dslope f 1 x = 1-x^a
    linarith

/-- Split the compactified Laplace exponent into a drift atom and the jump
integral. The two coordinate weights avoid introducing an angular chart. -/
private theorem compactPositiveQuadrantExponentDeweightsToDriftAndJumpsV1
    {S : Type} [MeasurableSpace S] [MetricSpace S] [BorelSpace S] [CompactSpace S]
    (X Y : C(S,ℝ)) (o : S)
    (hX : ∀ z, X z ∈ Icc (0:ℝ) 1) (hY : ∀ z, Y z ∈ Icc (0:ℝ) 1)
    (hO : ∀ z, X z = 1 ∧ Y z = 1 ↔ z = o)
    (A B : Measure S) [IsFiniteMeasure A] [IsFiniteMeasure B]
    (hCompat : A.withDensity (fun z => ENNReal.ofReal (1-Y z)) =
      B.withDensity (fun z => ENNReal.ofReal (1-X z))) :
    let M := ((A+B).restrict {o}ᶜ).withDensity
      (fun z => (ENNReal.ofReal (1-X z) + ENNReal.ofReal (1-Y z))⁻¹)
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∃ (f g : C(S,ℝ)), f o = a ∧ g o = b ∧
        (∀ z, (1-X z)*f z = 1-X z^a) ∧
        (∀ z, (1-Y z)*g z = 1-Y z^b) ∧
        Integrable (fun z => 1-X z^a * Y z^b) M ∧
        (∫ z, f z ∂A) + (∫ z, X z^a * g z ∂B) =
          a*(A {o}).toReal + b*(B {o}).toReal +
            ∫ z, 1-X z^a * Y z^b ∂M := by
  let u (z : S) : ENNReal := ENNReal.ofReal (1-X z)
  let v (z : S) : ENNReal := ENNReal.ofReal (1-Y z)
  let D : Set S := {o}ᶜ
  let M := ((A+B).restrict D).withDensity (fun z => (u z+v z)⁻¹)
  have hu : Measurable u := ENNReal.measurable_ofReal.comp (measurable_const.sub X.continuous.measurable)
  have hv : Measurable v := ENNReal.measurable_ofReal.comp (measurable_const.sub Y.continuous.measurable)
  have hD : MeasurableSet D := (measurableSet_singleton o).compl
  have hh0 (z : S) (hz : z ∈ D) : (u+v) z ≠ 0 := by
    intro he
    have he' : u z = 0 ∧ v z = 0 := add_eq_zero.mp he
    have h₁ := ENNReal.ofReal_eq_zero.mp he'.1
    have h₂ := ENNReal.ofReal_eq_zero.mp he'.2
    have h3 : X z = 1 := le_antisymm (hX z).2 (by linarith)
    have h4 : Y z = 1 := le_antisymm (hY z).2 (by linarith)
    exact hz ((hO z).mp ⟨h3,h4⟩)
  have hhT (z : S) (_hz : z ∈ D) : (u+v) z ≠ ⊤ := by
    change ENNReal.ofReal (1-X z) + ENNReal.ofReal (1-Y z) ≠ ⊤
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩
  obtain ⟨hA,hB⟩ := deweightCompatibleCoordinateMeasuresV1 A B u v hu hv D hD hh0 hhT hCompat
  change A.restrict D = M.withDensity u at hA
  change B.restrict D = M.withDensity v at hB
  have hxo : X o = 1 := ((hO o).mpr rfl).1
  change ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → _
  intro a b ha hb
  obtain ⟨F,hF,hFmul⟩ := compactLaplaceRatioContinuousV1 a ha
  obtain ⟨G,hG,hGmul⟩ := compactLaplaceRatioContinuousV1 b hb
  let f : C(S,ℝ) := F.comp X
  let g : C(S,ℝ) := G.comp Y
  let r (z : S) : ℝ := X z^a * g z
  have hfo : f o = a := by simpa [f,hxo] using hF
  have hgo : g o = b := by simpa [g,((hO o).mpr rfl).2] using hG
  have hfM (z : S) : (1-X z)*f z = 1-X z^a := hFmul (X z)
  have hgM (z : S) : (1-Y z)*g z = 1-Y z^b := hGmul (Y z)
  have hcontR : Continuous r :=
    (X.continuous.rpow_const (fun _ => Or.inr ha)).mul g.continuous
  have hfInt : Integrable f A :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrInt : Integrable r B :=
    hcontR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrow (z : S) :
      1-X z^a*Y z^b = (u z).toReal • f z + (v z).toReal • r z := by
    change _ = (ENNReal.ofReal (1-X z)).toReal * f z +
      (ENNReal.ofReal (1-Y z)).toReal * (X z^a*g z)
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hX z).2),
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hY z).2)]
    calc
      _ = (1-X z^a) + X z^a*(1-Y z^b) := by ring
      _ = _ := by rw [← hfM, ← hgM]; ring
  have hup : ∀ᵐ z ∂M, u z < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hvp : ∀ᵐ z ∂M, v z < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  let uN (z : S) := (1-X z).toNNReal
  let vN (z : S) := (1-Y z).toNNReal
  have huN : Measurable uN := measurable_real_toNNReal.comp (measurable_const.sub X.continuous.measurable)
  have hvN : Measurable vN := measurable_real_toNNReal.comp (measurable_const.sub Y.continuous.measurable)
  have huNe : (fun z => (uN z : ENNReal)) = u := by funext z; rfl
  have hvNe : (fun z => (vN z : ENNReal)) = v := by funext z; rfl
  have hiU : Integrable (fun z => (u z).toReal • f z) M := by
    have hiN : Integrable (fun z => uN z • f z) M := by
      apply (integrable_withDensity_iff_integrable_smul₀ huN.aemeasurable).mp
      rw [huNe,← hA]
      exact hfInt.restrict
    exact hiN.congr (ae_of_all _ fun z => by
      change (uN z : ℝ)*f z = (u z).toReal*f z
      rw [← huNe,ENNReal.coe_toReal])
  have hiV : Integrable (fun z => (v z).toReal • r z) M := by
    have hiN : Integrable (fun z => vN z • r z) M := by
      apply (integrable_withDensity_iff_integrable_smul₀ hvN.aemeasurable).mp
      rw [hvNe,← hB]
      exact hrInt.restrict
    exact hiN.congr (ae_of_all _ fun z => by
      change (vN z : ℝ)*r z = (v z).toReal*r z
      rw [← hvNe,ENNReal.coe_toReal])
  have hi : Integrable (fun z => 1-X z^a*Y z^b) M :=
    (hiU.add hiV).congr (ae_of_all _ fun z => (hrow z).symm)
  refine ⟨f,g,hfo,hgo,hfM,hgM,hi,?_⟩
  have atomConst (mu : Measure S) (G : S → ℝ) :
      (∫ z in {o}, G z ∂mu) = (G o)*(mu {o}).toReal := by
    rw [setIntegral_congr_fun (measurableSet_singleton o)
      (g := fun _ => G o) (fun z hz => congrArg G (mem_singleton_iff.mp hz)),
      setIntegral_const,smul_eq_mul,mul_comm]
    rfl
  have hAtomA : ∫ z in {o}, f z ∂A = a*(A {o}).toReal := by rw [atomConst,hfo]
  have hAtomB : ∫ z in {o}, r z ∂B = b*(B {o}).toReal := by rw [atomConst]; simp [r,hxo,hgo]
  change (∫ z, f z ∂A) + (∫ z, r z ∂B) = _
  rw [← integral_add_compl (measurableSet_singleton o) hfInt,
    ← integral_add_compl (measurableSet_singleton o) hrInt,hAtomA,hAtomB]
  have hJump : (∫ z in D, f z ∂A) + (∫ z in D, r z ∂B) =
      ∫ z, 1-X z^a*Y z^b ∂M := by
    change (∫ z, f z ∂(A.restrict D)) + (∫ z, r z ∂(B.restrict D)) = _
    rw [hA,hB,integral_withDensity_eq_integral_toReal_smul hu hup,
      integral_withDensity_eq_integral_toReal_smul hv hvp,← integral_add hiU hiV]
    exact integral_congr_ae (ae_of_all _ fun z => (hrow z).symm)
  linarith

private theorem levySmallJumpWeightBoundedByLaplaceDefectV1 (r : ℝ) (hr : 0 ≤ r) :
    min 1 r ≤ 2 * (1-Real.exp (-r)) := by
  have hpos := Real.exp_pos r
  have h1 := Real.add_one_le_exp r
  have hlt : Real.exp (-r) ≤ (r+1)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ hpos (show 0 < r+1 by linarith)).2 h1
  have hLow : r/(r+1) ≤ 1-Real.exp (-r) := by
    have hh : r/(r+1) = 1-(r+1)⁻¹ := by field_simp; ring
    rw [hh]
    linarith
  by_cases h : r ≤ 1
  · rw [min_eq_right h]
    have he : r ≤ 2*(r/(r+1)) := by
      rw [← mul_div_assoc,le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg hr (sub_nonneg.mpr h)]
    linarith
  · have h' : 1 ≤ r := le_of_lt (lt_of_not_ge h)
    rw [min_eq_left h']
    have he : 1 ≤ 2*(r/(r+1)) := by
      rw [← mul_div_assoc,le_div_iff₀ (by linarith)]
      linarith
    linarith

private theorem vanishingPositiveLaplaceDefectExcludesInfiniteCoordinateV1
    {S : Type} [MeasurableSpace S] (M : Measure S)
    (X Y : S → ℝ) (hx : Measurable X) (hy : Measurable Y)
    (hX : ∀ z, X z ∈ Icc (0:ℝ) 1) (hY : ∀ z, Y z ∈ Icc (0:ℝ) 1)
    (k : ℝ → ℝ) (hLim : Tendsto k (nhdsWithin 0 (Ioi 0)) (𝓝 0))
    (hInt : ∀ a : ℝ, 0 < a → Integrable (fun z => 1-X z^a * Y z^a) M)
    (hBd : ∀ a : ℝ, 0 < a → (∫ z, 1-X z^a * Y z^a ∂M) ≤ k a) :
    M {z | X z = 0 ∨ Y z = 0} = 0 := by
  let B : Set S := {z | X z = 0 ∨ Y z = 0}
  have hB : MeasurableSet B := (hx (measurableSet_singleton 0)).union (hy (measurableSet_singleton 0))
  have hLe (a : ℝ) (ha : 0 < a) : M B ≤ ENNReal.ofReal (k a) := by
    let f (z : S) := 1-X z^a * Y z^a
    have hp (z : S) : 0 ≤ f z := by
      have hXX : X z ^ a ≤ 1 := Real.rpow_le_one (hX z).1 (hX z).2 ha.le
      have hYY : Y z ^ a ≤ 1 := Real.rpow_le_one (hY z).1 (hY z).2 ha.le
      have hm : X z ^ a * Y z ^ a ≤ 1 := by
        simpa using mul_le_mul hXX hYY (Real.rpow_nonneg (hY z).1 _) zero_le_one
      exact sub_nonneg.mpr hm
    calc
      M B = ∫⁻ z, B.indicator (fun _ => (1:ENNReal)) z ∂M := (lintegral_indicator_one hB).symm
      _ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂M := by
        apply lintegral_mono
        intro z
        by_cases hz : z ∈ B
        · rw [indicator_of_mem hz]
          have hfa : f z = 1 := by
            rcases hz with h|h <;> simp [f,h,Real.zero_rpow ha.ne']
          simp [hfa]
        · simp [indicator_of_notMem hz]
      _ = ENNReal.ofReal (∫ z, f z ∂M) :=
        (ofReal_integral_eq_lintegral_ofReal (hInt a ha) (ae_of_all _ hp)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hBd a ha)
  have hT : Tendsto (fun a : ℝ => ENNReal.ofReal (k a)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.comp hLim
  apply nonpos_iff_eq_zero.mp
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x := M B)) hT
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with a ha
  exact hLe a ha

/-- Lévy–Khintchine for joint short-time Laplace laws compactified by
coordinate exponentials. The finite drifts are the common-origin atoms of
the weighted limits; the jump measure has no mass at the origin or at
infinite coordinate values. -/
private theorem compactifiedNonnegativeBivariateLaplaceExponentHasLevyRepresentationV1
    {S : Type} [MeasurableSpace S] [MetricSpace S] [BorelSpace S] [CompactSpace S]
    (X Y : C(S,ℝ)) (o : S)
    (hX : ∀ z, X z ∈ Icc (0:ℝ) 1) (hY : ∀ z, Y z ∈ Icc (0:ℝ) 1)
    (hO : ∀ z, X z = 1 ∧ Y z = 1 ↔ z = o)
    (P : ℝ → ProbabilityMeasure S) (k : ℝ → ℝ → ℝ)
    (hLap : ∀ t a b : ℝ, 0 < t → 0 ≤ a → 0 ≤ b →
      ∫ z, X z^a * Y z^b ∂(P t : Measure S) = Real.exp (-t*k a b))
    (hLim : Tendsto (fun a : ℝ => k a a) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    ∃ (dT dH : ℝ) (M : Measure S),
      0 ≤ dT ∧ 0 ≤ dH ∧ M {o} = 0 ∧ M {z | X z = 0 ∨ Y z = 0} = 0 ∧
      SigmaFinite M ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        Integrable (fun z => 1-X z^a * Y z^b) M ∧
        k a b = a*dT + b*dH + ∫ z, 1-X z^a * Y z^b ∂M := by
  obtain ⟨A,B,hCmp,hTest⟩ :=
    compactSmallTimeLaplaceLawsHaveCompatibleCoordinateWeightsV1 X Y hX hY P k hLap
  let w (z : S) := ENNReal.ofReal (1-X z) + ENNReal.ofReal (1-Y z)
  let D : Set S := {o}ᶜ
  let N := ((A : Measure S)+(B : Measure S)).restrict D
  let M := N.withDensity (fun z => (w z)⁻¹)
  let dT := ((A : Measure S) {o}).toReal
  let dH := ((B : Measure S) {o}).toReal
  have hT : 0 ≤ dT := ENNReal.toReal_nonneg
  have hH : 0 ≤ dH := ENNReal.toReal_nonneg
  have hD : MeasurableSet D := (measurableSet_singleton o).compl
  have hZero : M {o} = 0 :=
    (withDensity_absolutelyContinuous N _) (by
      change ((A : Measure S)+(B : Measure S)).restrict D {o} = 0
      rw [Measure.restrict_apply (measurableSet_singleton o),inter_compl_self,measure_empty])
  have hFin : SigmaFinite M := by
    apply SigmaFinite.withDensity_of_ne_top
    filter_upwards [ae_restrict_mem (μ := (A : Measure S)+(B : Measure S)) hD] with z hz
    apply ENNReal.inv_ne_top.mpr
    intro h
    have he : ENNReal.ofReal (1-X z) = 0 ∧ ENNReal.ofReal (1-Y z) = 0 := add_eq_zero.mp h
    have h1 := ENNReal.ofReal_eq_zero.mp he.1
    have h2 := ENNReal.ofReal_eq_zero.mp he.2
    exact hz ((hO z).1 ⟨le_antisymm (hX z).2 (by linarith),le_antisymm (hY z).2 (by linarith)⟩)
  have hRep (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Integrable (fun z => 1-X z^a * Y z^b) M ∧
      k a b = a*dT + b*dH + ∫ z, 1-X z^a * Y z^b ∂M := by
    obtain ⟨f,g,_,_,hf,hg,hI,hQ⟩ :=
      compactPositiveQuadrantExponentDeweightsToDriftAndJumpsV1 X Y o hX hY hO
        (A : Measure S) (B : Measure S) hCmp a b ha hb
    refine ⟨hI,?_⟩
    exact (hTest a b ha hb f g hf hg).symm.trans hQ
  have hAxes : M {z | X z = 0 ∨ Y z = 0} = 0 :=
    vanishingPositiveLaplaceDefectExcludesInfiniteCoordinateV1 M X Y
      X.continuous.measurable Y.continuous.measurable hX hY (fun a => k a a) hLim
      (fun a ha => (hRep a a ha.le ha.le).1)
      (fun a ha => by rw [(hRep a a ha.le ha.le).2]; linarith [mul_nonneg ha.le hT,mul_nonneg ha.le hH])
  exact ⟨dT,dH,M,hT,hH,hZero,hAxes,hFin,hRep⟩

/-- Pull a compactified joint Laplace representation back through
coordinate logarithms, giving the standard bivariate Lévy jump measure. -/
private theorem decompactifyPositiveBivariateLevyJumpMeasureV1
    {S : Type} [MeasurableSpace S] (M : Measure S)
    (X Y : S → ℝ) (hx : Measurable X) (hy : Measurable Y)
    (hX : ∀ z, X z ∈ Icc (0:ℝ) 1) (hY : ∀ z, Y z ∈ Icc (0:ℝ) 1)
    (hOrigin : M {z | X z = 1 ∧ Y z = 1} = 0)
    (hAxis : M {z | X z = 0 ∨ Y z = 0} = 0)
    (hInt : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Integrable (fun z => 1-X z^a * Y z^b) M) :
    ∃ Pi : Measure (ℝ × ℝ),
      Pi ((Ici (0:ℝ)).prod (Ici (0:ℝ)))ᶜ = 0 ∧ Pi {(0,0)} = 0 ∧
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (min (1:ℝ) (z.1+z.2)) ∂Pi) < ⊤ ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        (∫ z : ℝ × ℝ, (1-Real.exp (-a*z.1-b*z.2)) ∂Pi) =
          (∫ z, 1-X z^a*Y z^b ∂M) := by
  classical
  let Z (z : S) := (-Real.log (X z),-Real.log (Y z))
  have hZ : Measurable Z := (Real.measurable_log.comp hx).neg.prodMk
    (Real.measurable_log.comp hy).neg
  have hPos : ∀ᵐ z ∂M, 0 < X z ∧ 0 < Y z := by
    have hn : ∀ᵐ z ∂M, ¬ (X z = 0 ∨ Y z = 0) := by
      rw [ae_iff]
      simpa only [not_not] using hAxis
    filter_upwards [hn] with z hz
    exact ⟨lt_of_le_of_ne (hX z).1 (Ne.symm fun h => hz (Or.inl h)),
      lt_of_le_of_ne (hY z).1 (Ne.symm fun h => hz (Or.inr h))⟩
  have hNonneg : ∀ᵐ z ∂M, 0 ≤ (Z z).1 ∧ 0 ≤ (Z z).2 := by
    filter_upwards [hPos] with z hz
    exact ⟨neg_nonneg.mpr (Real.log_nonpos hz.1.le (hX z).2),
      neg_nonneg.mpr (Real.log_nonpos hz.2.le (hY z).2)⟩
  have heq (a b : ℝ) :
      (fun z => 1-Real.exp (-a*(Z z).1-b*(Z z).2)) =ᵐ[M] (fun z => 1-X z^a*Y z^b) := by
    filter_upwards [hPos] with z hz
    change 1-Real.exp (-a * (-Real.log (X z)) - b * (-Real.log (Y z))) =
      1-X z^a * Y z^b
    rw [Real.rpow_def_of_pos hz.1,Real.rpow_def_of_pos hz.2,← Real.exp_add]
    congr 2
    ring
  let Pi := M.map Z
  refine ⟨Pi,?_,?_,?_,?_⟩
  · change M.map Z ((Ici (0:ℝ)).prod (Ici (0:ℝ)))ᶜ = 0
    have hB : MeasurableSet (((Ici (0:ℝ)).prod (Ici (0:ℝ)))ᶜ) :=
      (measurableSet_Ici.prod measurableSet_Ici).compl
    have hn : ∀ᵐ z ∂M, Z z ∈ (Ici (0:ℝ)).prod (Ici (0:ℝ)) := hNonneg
    exact (Measure.map_apply hZ hB).trans (ae_iff.mp hn)
  · change M.map Z {((0:ℝ),(0:ℝ))} = 0
    rw [Measure.map_apply hZ (measurableSet_singleton (0,0))]
    have hNO : ∀ᵐ z ∂M, ¬ (X z = 1 ∧ Y z = 1) := by
      rw [ae_iff]
      simpa only [not_not] using hOrigin
    have hn : ∀ᵐ z ∂M, Z z ∉ ({((0:ℝ),(0:ℝ))} : Set (ℝ × ℝ)) := by
      filter_upwards [hPos,hNO] with z hz hn
      intro h0
      have hh : Z z = ((0:ℝ),(0:ℝ)) := h0
      have he : Real.log (X z) = 0 ∧ Real.log (Y z) = 0 := by
        simpa [Z,Prod.ext_iff] using hh
      exact hn ⟨by simpa [he.1] using (Real.exp_log hz.1).symm,
        by simpa [he.2] using (Real.exp_log hz.2).symm⟩
    have h := ae_iff.mp hn
    simp only [not_not] at h
    exact h
  · have hM : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (min (1:ℝ) (z.1+z.2))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.min (measurable_fst.add measurable_snd))
    change (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (min (1:ℝ) (z.1+z.2)) ∂(M.map Z)) < ⊤
    rw [lintegral_map hM hZ]
    have hI := hInt 1 1 zero_le_one zero_le_one
    have hK : (∫⁻ z, ENNReal.ofReal (1-X z^((1:ℝ)) * Y z^((1:ℝ))) ∂M) < ⊤ := by
      have hn (z : S) : 0 ≤ 1-X z^((1:ℝ)) * Y z^((1:ℝ)) := by
        simp only [Real.rpow_one]
        apply sub_nonneg.mpr
        simpa using mul_le_mul (hX z).2 (hY z).2 (hY z).1 zero_le_one
      rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hn)]
      exact ENNReal.ofReal_lt_top
    have hK' : (∫⁻ z, ENNReal.ofReal (1-X z * Y z) ∂M) < ⊤ := by
      simpa only [Real.rpow_one] using hK
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (show (2:ENNReal) < ⊤ by simp) hK')
    have hm : Measurable (fun z => ENNReal.ofReal (1-X z*Y z)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub (hx.mul hy))
    rw [← lintegral_const_mul _ hm]
    apply lintegral_mono_ae
    filter_upwards [hNonneg,heq 1 1] with z hz he
    change ENNReal.ofReal (min 1 ((Z z).1+(Z z).2)) ≤ 2*ENNReal.ofReal (1-X z*Y z)
    simp only [Real.rpow_one,one_mul] at he
    have h2 : ENNReal.ofReal 2 = (2:ENNReal) := by norm_num
    rw [← he,← h2,← ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ))]
    have h := levySmallJumpWeightBoundedByLaplaceDefectV1 ((Z z).1+(Z z).2) (add_nonneg hz.1 hz.2)
    exact ENNReal.ofReal_le_ofReal (by simpa only [one_mul,neg_one_mul,neg_add,sub_eq_add_neg] using h)
  · intro a b ha hb
    have hF : Measurable (fun z : ℝ × ℝ => 1-Real.exp (-a*z.1-b*z.2)) :=
      measurable_const.sub (Real.continuous_exp.measurable.comp
        ((measurable_const.mul measurable_fst).sub (measurable_const.mul measurable_snd)))
    change (∫ z : ℝ × ℝ, (1-Real.exp (-a*z.1-b*z.2)) ∂(M.map Z)) = _
    rw [integral_map hZ.aemeasurable hF.aestronglyMeasurable]
    exact integral_congr_ae (heq a b)

/-- Existence of a genuine nonnegative bivariate Lévy triplet from the
joint exponential Laplace marginals. No independent-coordinate hypothesis
is used. The unkilled law does not allow mass at infinite coordinates. -/
theorem solution
    (P : ℝ → ProbabilityMeasure (NNReal × NNReal)) (k : ℝ → ℝ → ℝ)
    (hLap : ∀ t a b : ℝ, 0 < t → 0 ≤ a → 0 ≤ b →
      (∫ z : NNReal × NNReal, Real.exp (-a*(z.1:ℝ)-b*(z.2:ℝ)) ∂(P t : Measure _)) =
        Real.exp (-t*k a b))
    (hLim : Tendsto (fun a : ℝ => k a a) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    ∃ (dT dH : ℝ) (Pi : Measure (ℝ × ℝ)),
      0 ≤ dT ∧ 0 ≤ dH ∧ Pi ((Ici (0:ℝ)).prod (Ici (0:ℝ)))ᶜ = 0 ∧ Pi {(0,0)} = 0 ∧
        (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (min (1:ℝ) (z.1+z.2)) ∂Pi) < ⊤ ∧
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
          k a b = dT*a + dH*b +
            ∫ z : ℝ × ℝ, (1-Real.exp (-a*z.1-b*z.2)) ∂Pi := by
  let J := Icc (0:ℝ) 1
  let S := J × J
  let X : C(S,ℝ) := ⟨fun z => z.1.1,continuous_subtype_val.comp continuous_fst⟩
  let Y : C(S,ℝ) := ⟨fun z => z.2.1,continuous_subtype_val.comp continuous_snd⟩
  let o : S := (⟨1,zero_le_one,le_rfl⟩,⟨1,zero_le_one,le_rfl⟩)
  have hX (z : S) : X z ∈ J := z.1.2
  have hY (z : S) : Y z ∈ J := z.2.2
  have hO (z : S) : X z = 1 ∧ Y z = 1 ↔ z = o := by
    constructor
    · rintro ⟨h1,h2⟩
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · rintro rfl
      exact ⟨rfl,rfl⟩
  let e (r : NNReal) : J := ⟨Real.exp (-(r:ℝ)),(Real.exp_nonneg _),
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr NNReal.zero_le_coe)⟩
  let E (z : NNReal × NNReal) : S := (e z.1,e z.2)
  have he : Measurable e :=
    (Real.continuous_exp.measurable.comp NNReal.continuous_coe.measurable.neg).subtype_mk
  have hE : Measurable E := (he.comp measurable_fst).prodMk (he.comp measurable_snd)
  let Q (t : ℝ) : ProbabilityMeasure S := ⟨(P t : Measure _).map E,⟨by
    rw [Measure.map_apply hE MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩
  have hQ (t a b : ℝ) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (∫ z, X z^a * Y z^b ∂(Q t : Measure S)) = Real.exp (-t*k a b) := by
    have hF : Measurable (fun z => X z^a * Y z^b) :=
      ((X.continuous.rpow_const (fun _ => Or.inr ha)).mul
        (Y.continuous.rpow_const (fun _ => Or.inr hb))).measurable
    change (∫ z, X z^a * Y z^b ∂((P t : Measure _).map E)) = _
    rw [integral_map hE.aemeasurable hF.aestronglyMeasurable,← hLap t a b ht ha hb]
    apply integral_congr_ae
    filter_upwards [] with z
    change Real.exp (-(z.1:ℝ))^a * Real.exp (-(z.2:ℝ))^b =
      Real.exp (-a*(z.1:ℝ)-b*(z.2:ℝ))
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp,Real.log_exp,← Real.exp_add]
    congr 1
    ring
  obtain ⟨dT,dH,M,hT,hH,hM,hAxes,_,hR⟩ :=
    compactifiedNonnegativeBivariateLaplaceExponentHasLevyRepresentationV1 X Y o hX hY hO Q k hQ hLim
  have hOrigin : M {z | X z = 1 ∧ Y z = 1} = 0 := by
    have he : {z : S | X z = 1 ∧ Y z = 1} = {o} := by
      ext z
      exact hO z
    rw [he]
    exact hM
  obtain ⟨Pi,hSupp,hZero,hFin,hEq⟩ :=
    decompactifyPositiveBivariateLevyJumpMeasureV1 M X Y X.continuous.measurable Y.continuous.measurable
      hX hY hOrigin hAxes (fun a b ha hb => (hR a b ha hb).1)
  refine ⟨dT,dH,Pi,hT,hH,hSupp,hZero,hFin,?_⟩
  intro a b ha hb
  rw [hEq a b ha hb,(hR a b ha hb).2]
  ring
