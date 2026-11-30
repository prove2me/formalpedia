-- Prove2me | solution 1 for IdentifiableAlignment.ldd_lp_stability
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T00:43:55.930359+00:00
-- url     : https://prove2.me/submissions/39c53ce5-56a5-4878-b70a-e55d234d477a

import Mathlib
import Definitions.hex_29.hex_34.Def_IdentifiableAlignment_Basic

section
open MeasureTheory Set Filter
namespace AetherTailMoment

theorem integral_ge_triangle {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) {q K : ℝ}
    (hq : 0 ≤ q) (hK : 0 < K) (hf : Integrable f μ)
    (hn : 0 ≤ᵐ[μ] f)
    (tail : ∀ t ∈ Icc (0 : ℝ) (q/K), q-K*t ≤ μ.real {x | t ≤ f x}) :
    q^2/(2*K) ≤ ∫ x, f x ∂μ := by
  let B := q/K
  have hB : 0 ≤ B := div_nonneg hq hK.le
  let g := fun x => min (f x) B
  have hg : Integrable g μ := hf.inf (integrable_const B)
  have nonneg : 0 ≤ᵐ[μ] g := hn.mono fun x hx => le_min hx hB
  have eq := hg.integral_eq_integral_Ioc_meas_le nonneg
    (Eventually.of_forall fun x => min_le_right (f x) B)
  have anti : Antitone (fun t : ℝ => μ.real {x | t ≤ g x}) :=
    fun a b hab => measureReal_mono fun x hx => hab.trans hx
  have low : IntervalIntegrable (fun t : ℝ => q-K*t) volume 0 B :=
    (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable ..
  have comp : (∫ t in (0:ℝ)..B, q-K*t) ≤ ∫ t in (0:ℝ)..B, μ.real {x | t ≤ g x} := by
    apply intervalIntegral.integral_mono_on hB low anti.intervalIntegrable
    intro t ht
    have he : {x | t ≤ g x} = {x | t ≤ f x} := by ext x; simp [g, ht.2]
    rw [he]
    exact tail t ht
  have val : (∫ t in (0:ℝ)..B, q-K*t) = q^2/(2*K) := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => q) (g := fun t : ℝ => K*t) (continuous_const.intervalIntegrable ..)
      ((continuous_const.mul continuous_id).intervalIntegrable ..),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [sub_zero, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    dsimp [B]
    field_simp
    <;> ring
  rw [val, intervalIntegral.integral_of_le hB, ← eq] at comp
  exact comp.trans (integral_mono_ae hg hf (Eventually.of_forall fun x => min_le_left (f x) B))

theorem second_moment_from_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) {q K : ℝ}
    (hq : 0 ≤ q) (hK : 0 < K) (mass : μ.real univ = q)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ)
    (mean : q^2/K ≤ ∫ x, f x ∂μ) :
    q^3/K^2 ≤ ∫ x, f x^2 ∂μ := by
  let a := q/K
  have ha : 0 ≤ a := div_nonneg hq hK.le
  have h := integral_nonneg (μ := μ) (f := fun x => (f x-a)^2) fun x => sq_nonneg _
  have eq : (fun x => (f x-a)^2) = fun x => (f x)^2 - (2*a)*f x + a^2 := by funext x; ring
  rw [eq, integral_add (f := fun x => f x ^ 2 - (2*a)*f x) (g := fun _ : Ω => a^2) (hf2.sub (hf.const_mul (2*a))) (integrable_const _),
    integral_sub (f := fun x => f x^2) (g := fun x => (2*a)*f x) hf2 (hf.const_mul (2*a)),integral_const_mul,integral_const,mass,smul_eq_mul] at h
  have hm := mul_le_mul_of_nonneg_left mean (show 0 ≤ 2*a by positivity)
  have iden : 2*a*(q^2/K)-q*a^2 = q^3/K^2 := by dsimp [a]; ring
  linarith

theorem crossing_cost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f g : Ω → ℝ) {K : ℝ} (hK : 0 < K)
    (mf : Measurable f) (mg : Measurable g) (hf : Integrable f μ) (hg : Integrable g μ)
    (fn : 0 ≤ᵐ[μ] f) (gn : 0 ≤ᵐ[μ] g)
    (sq : Integrable (fun x => (f x + g x)^2) μ)
    (left : ∀ t ∈ Icc (0:ℝ) (μ.real univ/K), μ.real {x | f x < t} ≤ K*t)
    (right : ∀ t ∈ Icc (0:ℝ) (μ.real univ/K), μ.real {x | g x < t} ≤ K*t) :
    (μ.real univ)^3/K^2 ≤ ∫ x, (f x+g x)^2 ∂μ := by
  let q := μ.real univ
  have qn : 0 ≤ q := ENNReal.toReal_nonneg
  have lower (F : Ω → ℝ) (mF : Measurable F) (iF : Integrable F μ) (nF : 0 ≤ᵐ[μ] F)
      (near : ∀ t ∈ Icc (0:ℝ) (q/K), μ.real {x | F x < t} ≤ K*t) :
      q^2/(2*K) ≤ ∫ x, F x ∂μ := by
    apply integral_ge_triangle μ F qn hK iF nF
    intro t ht
    have e := measureReal_add_measureReal_compl (μ := μ) (measurableSet_lt mF (measurable_const (a := t)))
    have e' : {x | F x < t}ᶜ = {x | t ≤ F x} := by ext x; simp
    rw [e'] at e
    change _ + _ = q at e
    linarith [near t ht]
  apply second_moment_from_mean μ (fun x => f x + g x) qn hK rfl (hf.add hg) sq
  rw [integral_add hf hg]
  have a := lower f mf hf fn left
  have b := lower g mg hg gn right
  have eq : q^2/K = 2*(q^2/(2*K)) := by ring
  linarith

end AetherTailMoment
end

open MeasureTheory ProbabilityTheory Set Filter Topology Bundle
open scoped ENNReal ContDiff Manifold

namespace IdentifiableAlignment

theorem _root_.solution {d : ℕ} [NeZero d] {M Za Zb : Type*}
    [MetricSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : M => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ConnectedSpace M]
    [MetricSpace Za] [ChartedSpace (EuclideanHalfSpace d) Za] [IsManifold (𝓡∂ d) ∞ Za]
    [RiemannianBundle (fun x : Za => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : Za => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) Za] [MeasurableSpace Za] [BorelSpace Za]
    [MetricSpace Zb] [ChartedSpace (EuclideanHalfSpace d) Zb] [IsManifold (𝓡∂ d) ∞ Zb]
    [RiemannianBundle (fun x : Zb => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : Zb => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) Zb] [MeasurableSpace Zb] [BorelSpace Zb]
    (P : Measure M) [IsProbabilityMeasure P] (hP : HasSmoothPosDensity d P)
    (fa : Za ≃ₘ^∞⟮𝓡∂ d, 𝓡∂ d⟯ M) (fb : Zb ≃ₘ^∞⟮𝓡∂ d, 𝓡∂ d⟯ M)
    (hfa : IsModelCoordinates fa) (hfb : IsModelCoordinates fb)
    (K : ℝ) (hK : IsLddLipschitz P K) :
    (∀ η : Measure (Za × Zb), IsProbabilityMeasure η → ∀ t : ℝ, 0 < t →
      t ≤ Metric.diam (univ : Set M) → 0 < margin P t →
      η {p | t ≤ dist p.2 (alignMap fa fb p.1)} ≤
        ENNReal.ofReal (K ^ 2 / margin P t ^ 3) * lddLP (latentLaw P fa) (latentLaw P fb) η) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (za : Fin n → Za) (zb : Fin n → Zb) (η : Measure (Za × Zb)),
      IsOptimalCoupling (lddLP (empMeasure za) (empMeasure zb)) (empMeasure za) (empMeasure zb) η →
      lddLP (latentLaw P fa) (latentLaw P fb) η ≤ (ENNReal.ofReal (2 * Metric.diam (univ : Set M)) *
        (w1 (empMeasure za) (latentLaw P fa) + w1 (empMeasure zb) (latentLaw P fb) +
          2 * lddEstError (latentLaw P fa) (empMeasure za) (latentLaw P fb) (empMeasure zb))) ∧
      levyProkhorovEDist η (inducedCoupling (latentLaw P fa) (alignMap fa fb)) ≤
        (⨅ t ∈ {t : ℝ | 0 < t ∧ t ≤ Metric.diam (univ : Set M) ∧ 0 < margin P t},
          max (ENNReal.ofReal t) (ENNReal.ofReal (K ^ 2 / margin P t ^ 3) * (ENNReal.ofReal (2 * Metric.diam (univ : Set M)) *
        (w1 (empMeasure za) (latentLaw P fa) + w1 (empMeasure zb) (latentLaw P fb) +
          2 * lddEstError (latentLaw P fa) (empMeasure za) (latentLaw P fb) (empMeasure zb))))) +
        levyProkhorovEDist (empMeasure za) (latentLaw P fa)) := by
  classical
  letI : CompactSpace Za := fa.symm.toHomeomorph.compactSpace
  letI : CompactSpace Zb := fb.symm.toHomeomorph.compactSpace
  have hKnonneg : 0 ≤ K := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    have h := hK x 0 1 le_rfl zero_le_one
    simpa using (abs_nonneg _).trans h
  have hrad (x : M) (r u : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u) :
      ldd P x (r + u) - ldd P x r ≤ K * u := by
    have h := hK x (r+u) r (add_nonneg hr hu) hr
    simpa [abs_of_nonneg hu] using (le_abs_self _).trans h
  have hatom (x : M) : P {x} = 0 := by
    clear * - hP x
    obtain ⟨ρ, _, rfl⟩ := hP
    have : NullSingletonClass (μH[(d : ℝ)] : Measure M) :=
      Measure.nullSingletonClass_hausdorff M (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
    exact withDensity_absolutelyContinuous _ _ (measure_singleton x)
  have zeroCDF (x : M) : ldd P x 0 = 0 := by simp [ldd, hatom]
  have fullCDF (x : M) : ldd P x (Metric.diam (univ : Set M)) = 1 := by
    have he : Metric.closedBall x (Metric.diam (univ : Set M)) = univ :=
      eq_univ_of_forall fun y => Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ y) (mem_univ x)
    simp [ldd, he]
  have posK : 0 < K := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    apply lt_of_le_of_ne hKnonneg
    intro h
    have H := hK x (Metric.diam (univ : Set M)) 0 Metric.diam_nonneg le_rfl
    simp [← h, fullCDF, zeroCDF] at H <;> norm_num at H
  have inc (x : M) (a b : ℝ) (hab : a ≤ b) :
      ldd P x b - ldd P x a ≤ K * (b-a) := by
    by_cases ha : 0 ≤ a
    · simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using (le_abs_self _).trans (hK x b a (ha.trans hab) ha)
    have hzero : ldd P x a = 0 := by simp [ldd, lt_of_not_ge ha]
    rw [hzero, sub_zero]
    by_cases hb : 0 ≤ b
    · have H := hK x b 0 hb le_rfl
      rw [zeroCDF, sub_zero, sub_zero, abs_of_nonneg hb] at H
      exact ((le_abs_self _).trans H).trans (mul_le_mul_of_nonneg_left (by linarith) hKnonneg)
    · simp [ldd, lt_of_not_ge hb, mul_nonneg hKnonneg (sub_nonneg.mpr hab)]
  have cdf (x : M) (a : ℝ) : (distLaw P x).real (Iic a) = ldd P x a := by
    rw [measureReal_def, distLaw, Measure.map_apply (by fun_prop) measurableSet_Iic]
    have he : (fun y : M => dist x y) ⁻¹' Iic a = Metric.closedBall x a := by
      ext y
      simp [Metric.mem_closedBall, dist_comm]
    rw [he] <;> rfl
  have strip (x : M) (a b : ℝ) (hab : a ≤ b) :
      (distLaw P x).real (Ioc a b) ≤ K * (b-a) := by
    haveI : IsFiniteMeasure (distLaw P x) := by unfold distLaw; infer_instance
    have he : Ioc a b = Iic b \ Iic a := by ext z; simp [and_comm]
    rw [he, measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic, cdf, cdf]
    exact inc x a b hab
  have crossing (x y : M) (r : ℝ) (γ : Measure (ℝ × ℝ))
      (hc : γ ∈ couplings (distLaw P x) (distLaw P y)) :
      ENNReal.ofReal ((max (ldd P x r - ldd P y r) 0)^3/K^2) ≤
        ∫⁻ p, ENNReal.ofReal ((p.1-p.2)^2) ∂γ := by
    clear * - hc strip cdf posK
    let E := {p : ℝ × ℝ | p.1 ≤ r ∧ r < p.2}
    let μ := γ.restrict E
    let q := γ.real E
    let B := q/K
    let clip := fun z : ℝ => min (max z 0) B
    have hE : MeasurableSet E :=
      (measurableSet_le measurable_fst measurable_const).inter (measurableSet_lt measurable_const measurable_snd)
    haveI : IsFiniteMeasure (γ.map Prod.fst) := by rw [hc.1]; unfold distLaw; infer_instance
    haveI : IsFiniteMeasure γ := Measure.isFiniteMeasure_of_map measurable_fst.aemeasurable
    haveI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    have mass : μ.real univ = q := measureReal_restrict_apply_univ E
    have hB : 0 ≤ B := div_nonneg ENNReal.toReal_nonneg posK.le
    have cn (z : ℝ) : 0 ≤ clip z := le_min (le_max_right _ _) hB
    have cb (z : ℝ) : clip z ≤ B := min_le_right _ _
    have fstMass (S : Set ℝ) (hs : MeasurableSet S) :
        γ.real (Prod.fst ⁻¹' S) = (distLaw P x).real S := by
      rw [← map_measureReal_apply measurable_fst hs, hc.1]
    have sndMass (S : Set ℝ) (hs : MeasurableSet S) :
        γ.real (Prod.snd ⁻¹' S) = (distLaw P y).real S := by
      rw [← map_measureReal_apply measurable_snd hs, hc.2]
    have gap : ldd P x r - ldd P y r ≤ q := by
      have incl : Prod.fst ⁻¹' Iic r ⊆ E ∪ Prod.snd ⁻¹' Iic r := by
        intro p hp
        by_cases h : r < p.2
        · exact Or.inl ⟨hp,h⟩
        · exact Or.inr (le_of_not_gt h)
      have H := (measureReal_mono (μ := γ) incl).trans (measureReal_union_le _ _)
      rw [fstMass _ measurableSet_Iic, sndMass _ measurableSet_Iic, cdf, cdf] at H
      exact sub_le_iff_le_add.mpr H
    let f := fun p : ℝ × ℝ => clip (r-p.1)
    let g := fun p : ℝ × ℝ => clip (p.2-r)
    have mf : Measurable f := by dsimp [f, clip]; fun_prop
    have mg : Measurable g := by dsimp [g, clip]; fun_prop
    have intClip (F : ℝ × ℝ → ℝ) (mF : Measurable F)
        (hn : ∀ p, 0 ≤ F p) (hb : ∀ p, F p ≤ B) : Integrable F μ :=
      (integrable_const B).mono' mF.aestronglyMeasurable (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hn p)]; exact hb p)
    have sq : Integrable (fun p => (f p + g p)^2) μ := by
      apply (integrable_const ((B+B)^2)).mono' ((mf.add mg).pow_const 2).aestronglyMeasurable
      apply Eventually.of_forall
      intro p
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (add_nonneg (cn _) (cn _)) (add_le_add (cb _) (cb _)) _
    have cc : q^3/K^2 ≤ ∫ p, (f p + g p)^2 ∂μ := by
      rw [← mass]
      apply AetherTailMoment.crossing_cost μ f g posK mf mg
        (intClip f mf (fun _ => cn _) (fun _ => cb _))
        (intClip g mg (fun _ => cn _) (fun _ => cb _))
        (Eventually.of_forall fun _ => cn _) (Eventually.of_forall fun _ => cn _) sq
      · intro t ht
        rw [mass] at ht
        change (γ.restrict E).real _ ≤ _
        rw [measureReal_restrict_apply' hE]
        have incl : {p | f p < t} ∩ E ⊆ Prod.fst ⁻¹' Ioc (r-t) r := by
          intro p hp
          have hh := hp.1
          change min (max (r-p.1) 0) B < t at hh
          have h := (min_lt_iff.mp hh).resolve_right (not_lt.mpr ht.2)
          exact ⟨by linarith [le_max_left (r-p.1) 0], hp.2.1⟩
        refine (measureReal_mono (μ := γ) incl).trans ?_
        rw [fstMass _ measurableSet_Ioc]
        simpa using strip x (r-t) r (by linarith [ht.1])
      · intro t ht
        rw [mass] at ht
        change (γ.restrict E).real _ ≤ _
        rw [measureReal_restrict_apply' hE]
        have incl : {p | g p < t} ∩ E ⊆ Prod.snd ⁻¹' Ioc r (r+t) := by
          intro p hp
          have hh := hp.1
          change min (max (p.2-r) 0) B < t at hh
          have h := (min_lt_iff.mp hh).resolve_right (not_lt.mpr ht.2)
          exact ⟨hp.2.2, by linarith [le_max_left (p.2-r) 0]⟩
        refine (measureReal_mono (μ := γ) incl).trans ?_
        rw [sndMass _ measurableSet_Ioc]
        simpa using strip y r (r+t) (by linarith [ht.1])
    have hq : max (ldd P x r - ldd P y r) 0 ≤ q := max_le gap ENNReal.toReal_nonneg
    refine (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (le_max_right _ _) hq 3) (sq_nonneg K)).trans cc)).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal sq (Eventually.of_forall fun _ => sq_nonneg _)]
    have pointwise : ∀ᵐ p ∂μ, ENNReal.ofReal ((f p+g p)^2) ≤ ENNReal.ofReal ((p.1-p.2)^2) := by
      filter_upwards [ae_restrict_mem (μ := γ) hE] with p hp
      apply ENNReal.ofReal_le_ofReal
      have h1 : f p ≤ r-p.1 := (min_le_left _ _).trans
        (le_of_eq (max_eq_left (sub_nonneg.mpr hp.1)))
      have h2 : g p ≤ p.2-r := (min_le_left _ _).trans
        (le_of_eq (max_eq_left (sub_nonneg.mpr hp.2.le)))
      have hh : f p + g p ≤ p.2-p.1 := by linarith
      calc
        _ ≤ (p.2-p.1)^2 := pow_le_pow_left₀ (add_nonneg (cn _) (cn _)) hh _
        _ = _ := by ring
    exact (lintegral_mono_ae pointwise).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
  have cdfCost (x y : M) (r : ℝ) :
      ENNReal.ofReal ((max (ldd P x r - ldd P y r) 0)^3/K^2) ≤
        w2sq (distLaw P x) (distLaw P y) :=
    le_iInf₂ fun γ hc => crossing x y r γ hc
  have swapCost (α β : Measure ℝ) : w2sq β α ≤ w2sq α β := by
    apply le_iInf₂
    intro γ hc
    have hs : γ.map Prod.swap ∈ couplings β α := by
      constructor
      · rw [Measure.map_map measurable_fst measurable_swap]; exact hc.2
      · rw [Measure.map_map measurable_snd measurable_swap]; exact hc.1
    refine (iInf₂_le (γ.map Prod.swap) hs).trans ?_
    rw [lintegral_map (f := fun p : ℝ × ℝ => ENNReal.ofReal ((p.1-p.2)^2)) (by fun_prop) measurable_swap]
    apply lintegral_mono
    intro p
    exact le_of_eq (congrArg ENNReal.ofReal (show (p.2-p.1)^2 = (p.1-p.2)^2 by ring))
  let F := fun u : ℝ => ENNReal.ofReal ((max u 0)^3/K^2)
  have Fmono : Monotone F := by
    intro a b h
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 h) _) (sq_nonneg _)
  have supcost (x y : M) : F (lddSupDist P x y) ≤ w2sq (distLaw P x) (distLaw P y) := by
    clear * - Fmono cdfCost swapCost x y
    let D := fun r => |ldd P x r - ldd P y r|
    have hb : BddAbove (range D) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨r,rfl⟩
      have h (z : M) : ldd P z r ≤ 1 := measureReal_le_one
      exact abs_le.mpr ⟨by linarith [h y, show 0 ≤ ldd P x r from ENNReal.toReal_nonneg],
        by linarith [h x, show 0 ≤ ldd P y r from ENNReal.toReal_nonneg]⟩
    change F (⨆ r, D r) ≤ _
    rw [Monotone.map_ciSup_of_continuousAt (f := F) (ENNReal.continuous_ofReal.continuousAt.comp (by fun_prop)) Fmono hb]
    apply iSup_le
    intro r
    by_cases h : 0 ≤ ldd P x r - ldd P y r
    · simpa only [D, abs_of_nonneg h, F] using cdfCost x y r
    · rw [show D r = ldd P y r - ldd P x r by dsimp [D]; rw [abs_of_neg (lt_of_not_ge h)]; ring]
      exact (cdfCost y x r).trans (swapCost _ _)
  have H : Isometry (⇑fa) ∧ Isometry (⇑fb) := by
    clear * - hfa hfb
    constructor
    · have speed (c : unitInterval → Za) (hc' : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 c) (t : unitInterval) :
          ‖mfderiv (𝓡∂ 1) (𝓡∂ d) (⇑fa ∘ c) t 1‖ₑ = ‖mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1‖ₑ := by
        rw [mfderiv_comp_apply t (fa.mdifferentiable (by simp) _) (hc'.mdifferentiable (by simp) t)]
        apply enorm_eq_iff_norm_eq.mpr
        let v := mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1
        have h := hfa (c t) v v
        let w := mfderiv (𝓡∂ d) (𝓡∂ d) fa (c t) v
        change inner ℝ v v = inner ℝ w w at h
        simp only [real_inner_self_eq_norm_sq] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm
      intro x y
      simp only [IsRiemannianManifold.out (I := 𝓡∂ d), Manifold.riemannianEDist]
      apply le_antisymm <;> apply le_iInf <;> intro γ <;> apply le_iInf <;> intro hγ
      · let δ := γ.map fa.continuous
        have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fa.contMDiff.of_le (by simp)).comp hγ
        refine (iInf₂_le δ hδ).trans ?_
        exact lintegral_mono fun t => (speed γ hγ t).le
      · let δ : Path x y := (γ.map fa.symm.continuous).cast (by simp) (by simp)
        have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fa.symm.contMDiff.of_le (by simp)).comp hγ
        have he : ⇑fa ∘ ⇑δ = ⇑γ := by funext t; exact fa.apply_symm_apply _
        refine (iInf₂_le δ hδ).trans ?_
        apply lintegral_mono
        intro t
        exact ((speed δ hδ t).symm.trans (congrArg (fun f : unitInterval → M =>
          ‖mfderiv (𝓡∂ 1) (𝓡∂ d) f t 1‖ₑ) he)).le
    · have speed (c : unitInterval → Zb) (hc' : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 c) (t : unitInterval) :
          ‖mfderiv (𝓡∂ 1) (𝓡∂ d) (⇑fb ∘ c) t 1‖ₑ = ‖mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1‖ₑ := by
        rw [mfderiv_comp_apply t (fb.mdifferentiable (by simp) _) (hc'.mdifferentiable (by simp) t)]
        apply enorm_eq_iff_norm_eq.mpr
        let v := mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1
        have h := hfb (c t) v v
        let w := mfderiv (𝓡∂ d) (𝓡∂ d) fb (c t) v
        change inner ℝ v v = inner ℝ w w at h
        simp only [real_inner_self_eq_norm_sq] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm
      intro x y
      simp only [IsRiemannianManifold.out (I := 𝓡∂ d), Manifold.riemannianEDist]
      apply le_antisymm <;> apply le_iInf <;> intro γ <;> apply le_iInf <;> intro hγ
      · let δ := γ.map fb.continuous
        have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fb.contMDiff.of_le (by simp)).comp hγ
        refine (iInf₂_le δ hδ).trans ?_
        exact lintegral_mono fun t => (speed γ hγ t).le
      · let δ : Path x y := (γ.map fb.symm.continuous).cast (by simp) (by simp)
        have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fb.symm.contMDiff.of_le (by simp)).comp hγ
        have he : ⇑fb ∘ ⇑δ = ⇑γ := by funext t; exact fb.apply_symm_apply _
        refine (iInf₂_le δ hδ).trans ?_
        apply lintegral_mono
        intro t
        exact ((speed δ hδ t).symm.trans (congrArg (fun f : unitInterval → M =>
          ‖mfderiv (𝓡∂ 1) (𝓡∂ d) f t 1‖ₑ) he)).le
  have lawA (x : Za) : distLaw (latentLaw P fa) x = distLaw P (fa x) := by
    unfold distLaw latentLaw
    rw [Measure.map_map (g := fun y => dist x y) (by fun_prop) fa.symm.continuous.measurable]
    congr 1
    funext y
    simpa using (H.1.dist_eq x (fa.symm y)).symm
  have lawB (x : Zb) : distLaw (latentLaw P fb) x = distLaw P (fb x) := by
    unfold distLaw latentLaw
    rw [Measure.map_map (g := fun y => dist x y) (by fun_prop) fb.symm.continuous.measurable]
    congr 1
    funext y
    simpa using (H.2.dist_eq x (fb.symm y)).symm
  have population : ∀ (η : Measure (Za × Zb)) (t : ℝ), 0 < margin P t →
      η {p | t ≤ dist p.2 (alignMap fa fb p.1)} ≤
        ENNReal.ofReal (K ^ 2 / margin P t ^ 3) * lddLP (latentLaw P fa) (latentLaw P fb) η := by
    clear * - H lawA lawB Fmono supcost posK
    intro η t hm
    let E := {p : Za × Zb | t ≤ dist p.2 (alignMap fa fb p.1)}
    have me : MeasurableSet E := isClosed_le continuous_const
      (continuous_snd.dist ((fb.symm.continuous.comp fa.continuous).comp continuous_fst)) |>.measurableSet
    let C := ENNReal.ofReal (margin P t ^ 3 / K^2)
    have bound (p : Za × Zb) (hp : p ∈ E) : C ≤ lddCost (latentLaw P fa) (latentLaw P fb) p.1 p.2 := by
      have sep : t ≤ dist (fa p.1) (fb p.2) := by
        change t ≤ dist p.2 (fb.symm (fa p.1)) at hp
        rw [← H.2.dist_eq, fb.apply_symm_apply, dist_comm] at hp
        exact hp
      have nonneg (a b : M) : 0 ≤ lddSupDist P a b := by
        apply Real.iSup_nonneg
        intro r
        exact abs_nonneg _
      have h := ciInf_le (f := fun p : {p : M × M // t ≤ dist p.1 p.2} =>
        lddSupDist P p.1.1 p.1.2) (show BddBelow _ from ⟨0, by rintro _ ⟨z,rfl⟩; exact nonneg _ _⟩)
        (⟨(fa p.1,fb p.2), sep⟩)
      unfold lddCost
      rw [lawA, lawB]
      exact (show C = F (margin P t) by simp [C,F,max_eq_left hm.le]).le.trans
        ((Fmono h).trans (supcost _ _))
    have Hmass : C * η E ≤ lddLP (latentLaw P fa) (latentLaw P fb) η := by
      rw [← setLIntegral_const, ← lintegral_indicator me]
      apply lintegral_mono
      intro p
      by_cases hp : p ∈ E
      · simpa [hp] using bound p hp
      · simp [hp]
    let A := ENNReal.ofReal (K^2 / margin P t^3)
    have inv : A * C = 1 := by
      dsimp [A,C]
      rw [← ENNReal.ofReal_mul (by positivity)]
      have h : K^2 / margin P t^3 * (margin P t^3 / K^2) = 1 := by field_simp [posK.ne', hm.ne']
      simp [h]
    calc
      η E = A * (C * η E) := by rw [← mul_assoc, inv, one_mul]
      _ ≤ _ := mul_le_mul_right Hmass _
  have syncCost (x y : M) : w2sq (distLaw P x) (distLaw P y) ≤ ENNReal.ofReal (dist x y ^ 2) := by
    clear * - P x y
    let T := fun z : M => (dist x z, dist y z)
    have mt : Measurable T := by dsimp [T]; fun_prop
    have hc : P.map T ∈ couplings (distLaw P x) (distLaw P y) := by
      constructor
      · rw [Measure.map_map measurable_fst mt] <;> rfl
      · rw [Measure.map_map measurable_snd mt] <;> rfl
    refine (iInf₂_le (P.map T) hc).trans ?_
    rw [lintegral_map (f := fun p : ℝ × ℝ => ENNReal.ofReal ((p.1-p.2)^2)) (by fun_prop) mt]
    calc
      _ ≤ ∫⁻ _ : M, ENNReal.ofReal (dist x y ^ 2) ∂P := by
        apply lintegral_mono
        intro z
        apply ENNReal.ofReal_le_ofReal
        simpa [T, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le x y z) 2
      _ = _ := by simp
  have glue
      (α : Measure (ℝ × ℝ)) (β : Measure (ℝ × ℝ)) [IsFiniteMeasure α] [IsFiniteMeasure β]
      (same : α.fst = β.fst) : ∃ γ : Measure (ℝ × ℝ × ℝ),
      γ.map (Prod.map id Prod.fst) = α ∧ γ.map (Prod.map id Prod.snd) = β := by
    clear * - α β same
    let κ := α.condKernel.prod β.condKernel
    refine ⟨α.fst.compProd κ, ?_, ?_⟩
    · rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq]
      simpa only [κ, Kernel.fst_prod] using α.disintegrate α.condKernel
    · rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, same]
      simpa only [κ, Kernel.snd_prod] using β.disintegrate β.condKernel
  let energy := fun (p : ℝ × ℝ) => edist p.1 p.2 ^ (2 : ℝ)
  let root := ENNReal.orderIsoRpow (1/2 : ℝ) (by norm_num)
  have energy_eq (p : ℝ × ℝ) : energy p = ENNReal.ofReal ((p.1-p.2)^2) := by
    dsimp [energy]
    rw [ENNReal.rpow_two, edist_dist, ← ENNReal.ofReal_pow dist_nonneg, Real.dist_eq, sq_abs]
  have w2form (μ ν : Measure ℝ) :
      w2 μ ν = ⨅ γ ∈ couplings μ ν, root (∫⁻ p, energy p ∂γ) := by
    unfold w2 w2sq
    simp_rw [← energy_eq]
    change root (⨅ γ ∈ couplings μ ν, ∫⁻ p, energy p ∂γ) = _
    simp only [OrderIso.map_iInf]
  have viaCommon (μ α β : Measure ℝ) [IsFiniteMeasure μ] :
      w2 α β ≤ w2 μ α + w2 μ β := by
    clear * - w2form glue μ α β
    rw [w2form μ α, w2form μ β]
    apply ENNReal.le_iInf₂_add_iInf₂
    intro a ha b hb
    haveI : IsFiniteMeasure (a.map Prod.fst) := by rw [ha.1]; infer_instance
    haveI : IsFiniteMeasure (b.map Prod.fst) := by rw [hb.1]; infer_instance
    haveI : IsFiniteMeasure a := Measure.isFiniteMeasure_of_map measurable_fst.aemeasurable
    haveI : IsFiniteMeasure b := Measure.isFiniteMeasure_of_map measurable_fst.aemeasurable
    obtain ⟨γ,hga,hgb⟩ := glue a b (ha.1.trans hb.1.symm)
    have ml : Measurable (Prod.map (id : ℝ → ℝ) (Prod.fst : ℝ × ℝ → ℝ)) :=
      measurable_id.prodMap measurable_fst
    have mr : Measurable (Prod.map (id : ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ)) :=
      measurable_id.prodMap measurable_snd
    have hab : γ.map Prod.snd ∈ couplings α β := by
      constructor
      · rw [Measure.map_map measurable_fst measurable_snd, ← ha.2, ← hga,
          Measure.map_map measurable_snd ml] <;> rfl
      · rw [Measure.map_map measurable_snd measurable_snd, ← hb.2, ← hgb,
          Measure.map_map measurable_snd mr] <;> rfl
    rw [w2form]
    refine (iInf₂_le _ hab).trans ?_
    have me : Measurable energy := by dsimp [energy]; fun_prop
    rw [← hga, ← hgb, lintegral_map me measurable_snd, lintegral_map me ml, lintegral_map me mr]
    let f := fun p : ℝ × ℝ × ℝ => edist p.1 p.2.1
    let g := fun p : ℝ × ℝ × ℝ => edist p.1 p.2.2
    have mf : Measurable f := by dsimp [f]; fun_prop
    have mg : Measurable g := by dsimp [g]; fun_prop
    refine (root.monotone (lintegral_mono (g := fun p => (f p + g p) ^ (2:ℝ)) ?_)).trans
      (ENNReal.lintegral_Lp_add_le mf.aemeasurable mg.aemeasurable (by norm_num : (1:ℝ) ≤ 2))
    intro p
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    simpa [f,g,edist_comm p.2.1 p.1] using edist_triangle p.2.1 p.1 p.2.2
  let R := Metric.diam (univ : Set M)
  let L := ENNReal.ofReal R
  have Dbound (u v : M) : dist u v ≤ R :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ u) (mem_univ v)
  have sqW (α β : Measure ℝ) : w2 α β ^ 2 = w2sq α β := by
    unfold w2
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have rootSq (t : ℝ≥0∞) : root (t^2) = t := by
    change (t^2) ^ (1/2:ℝ) = _
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have diamW (μ : Measure Za) (ν : Measure Zb) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (x : Za) (y : Zb) : w2 (distLaw μ x) (distLaw ν y) ≤ L := by
    clear * - H μ ν x y Dbound energy_eq w2form rootSq
    let T := fun p : Za × Zb => (dist x p.1, dist y p.2)
    have mt : Measurable T := by dsimp [T]; fun_prop
    have hc : (μ.prod ν).map T ∈ couplings (distLaw μ x) (distLaw ν y) := by
      constructor
      · rw [Measure.map_map measurable_fst mt]
        unfold distLaw
        conv_rhs => rw [← Measure.fst_prod (μ := μ) (ν := ν)]
        rw [Measure.fst, Measure.map_map (by fun_prop) measurable_fst] <;> rfl
      · rw [Measure.map_map measurable_snd mt]
        unfold distLaw
        conv_rhs => rw [← Measure.snd_prod (μ := μ) (ν := ν)]
        rw [Measure.snd, Measure.map_map (by fun_prop) measurable_snd] <;> rfl
    rw [w2form]
    refine (iInf₂_le _ hc).trans ((root.monotone ?_).trans (rootSq L).le)
    rw [lintegral_map (by dsimp [energy]; fun_prop) mt]
    calc
      _ ≤ ∫⁻ _ : Za × Zb, L^2 ∂μ.prod ν := by
        apply lintegral_mono
        intro p
        change energy (T p) ≤ ENNReal.ofReal R ^ 2
        rw [energy_eq, ← ENNReal.ofReal_pow (show 0 ≤ R from Metric.diam_nonneg)]
        apply ENNReal.ofReal_le_ofReal
        have hx := (H.1.dist_eq x p.1).ge.trans (Dbound _ _)
        have hy := (H.2.dist_eq y p.2).ge.trans (Dbound _ _)
        change (dist x p.1 - dist y p.2)^2 ≤ R^2
        have ha : |dist x p.1 - dist y p.2| ≤ R := abs_le.mpr
          ⟨by linarith [dist_nonneg (x := x) (y := p.1)], by linarith [dist_nonneg (x := y) (y := p.2)]⟩
        simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2
      _ = _ := by simp
  have squareChange (u v e : ℝ≥0∞) (hu : u ≤ L) (hv : v ≤ L) (h : u ≤ v+e) :
      u^2 ≤ v^2 + 2*L*e := by
    clear * - hu hv h
    by_cases he : e = ⊤
    · subst e
      by_cases hL : L = 0
      · simpa [hL, nonpos_iff_eq_zero.mp (hu.trans hL.le)] using (zero_le (v^2))
      · simp [hL]
    have hL : L ≠ ⊤ := ENNReal.ofReal_ne_top
    have fu := ne_top_of_le_ne_top hL hu
    have fv := ne_top_of_le_ne_top hL hv
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (show v^2 ≠ ⊤ by finiteness) (show 2*L*e ≠ ⊤ by finiteness)]
    simp only [ENNReal.toReal_pow,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fv,he⟩) h
    rw [ENNReal.toReal_add fv he] at h'
    have h1 := ENNReal.toReal_mono hL hu
    have h2 := ENNReal.toReal_mono hL hv
    nlinarith only [mul_nonneg (show 0 ≤ e.toReal-(u.toReal-v.toReal) by linarith)
      (add_nonneg (ENNReal.toReal_nonneg (a := u)) (ENNReal.toReal_nonneg (a := v))),
      mul_nonneg (show 0 ≤ 2*L.toReal-(u.toReal+v.toReal) by linarith) (ENNReal.toReal_nonneg (a := e))]
  have symW (α β : Measure ℝ) : w2 α β = w2 β α :=
    congrArg root (le_antisymm (swapCost β α) (swapCost α β))
  have compareLP (μ μ' : Measure Za) (ν ν' : Measure Zb)
      [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
      (δ : ℝ≥0∞) (err : ∀ x y, w2 (distLaw μ' x) (distLaw μ x) +
        w2 (distLaw ν' y) (distLaw ν y) ≤ δ)
      (ξ : Measure (Za × Zb)) [IsProbabilityMeasure ξ] :
      lddLP μ ν ξ ≤ lddLP μ' ν' ξ + 2*L*δ := by
    clear * - ξ err viaCommon sqW squareChange diamW symW
    unfold lddLP
    calc
      _ ≤ ∫⁻ p, lddCost μ' ν' p.1 p.2 + 2*L*δ ∂ξ := by
        apply lintegral_mono
        intro p
        haveI : IsFiniteMeasure (distLaw μ' p.1) := by unfold distLaw; infer_instance
        haveI : IsFiniteMeasure (distLaw ν' p.2) := by unfold distLaw; infer_instance
        have h₁ := viaCommon (distLaw μ' p.1) (distLaw μ p.1) (distLaw ν p.2)
        have h₂ := viaCommon (distLaw ν' p.2) (distLaw μ' p.1) (distLaw ν p.2)
        rw [symW (distLaw ν' p.2) (distLaw μ' p.1)] at h₂
        have h := h₁.trans (add_le_add_right h₂ _)
        change w2sq (distLaw μ p.1) (distLaw ν p.2) ≤ w2sq (distLaw μ' p.1) (distLaw ν' p.2) + 2*L*δ
        rw [← sqW, ← sqW]
        apply squareChange _ _ _ (diamW _ _ _ _) (diamW _ _ _ _)
        refine h.trans ?_
        exact le_trans (le_of_eq (by ac_rfl : _ = w2 (distLaw μ' p.1) (distLaw ν' p.2) +
          (w2 (distLaw μ' p.1) (distLaw μ p.1) + w2 (distLaw ν' p.2) (distLaw ν p.2))))
          (add_le_add_right (err _ _) _)
      _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
  letI : Nonempty Za := Nonempty.map fa.symm inferInstance
  letI : Nonempty Zb := Nonempty.map fb.symm inferInstance
  have glueModel
      (α : Measure (M × Za)) (β : Measure (M × Zb)) [IsFiniteMeasure α] [IsFiniteMeasure β]
      (same : α.fst = β.fst) : ∃ γ : Measure (M × Za × Zb),
      γ.map (Prod.map id Prod.fst) = α ∧ γ.map (Prod.map id Prod.snd) = β := by
    clear * - α β same
    let κ := α.condKernel.prod β.condKernel
    refine ⟨α.fst.compProd κ, ?_, ?_⟩
    · rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq]
      simpa only [κ, Kernel.fst_prod] using α.disintegrate α.condKernel
    · rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, same]
      simpa only [κ, Kernel.snd_prod] using β.disintegrate β.condKernel
  let G := fun x : Za => (x, alignMap fa fb x)
  have alignIso : Isometry (alignMap fa fb) := by
    intro u v
    change edist (alignMap fa fb u) (alignMap fa fb v) = edist u v
    rw [← H.2.edist_eq (alignMap fa fb u) (alignMap fa fb v)]
    simpa [alignMap] using H.1.edist_eq u v
  have gIso : Isometry G := by
    intro u v
    change max (edist u v) (edist (alignMap fa fb u) (alignMap fa fb v)) = _
    simp [alignIso.edist_eq]
  have graphLP (μ ν : Measure Za) :
      levyProkhorovEDist (μ.map G) (ν.map G) ≤ levyProkhorovEDist μ ν := by
    clear * - gIso μ ν
    apply levyProkhorovEDist_le_of_forall
    intro ε S he hfin hs
    have incl : Metric.thickening ε.toReal (G ⁻¹' S) ⊆ G ⁻¹' Metric.thickening ε.toReal S := by
      intro x hx
      obtain ⟨y,hy,hd⟩ := Metric.mem_thickening_iff.mp hx
      exact Metric.mem_thickening_iff.mpr ⟨G y,hy,(gIso.dist_eq x y).trans_lt hd⟩
    simp only [Measure.map_apply gIso.continuous.measurable hs,
      Measure.map_apply gIso.continuous.measurable Metric.isOpen_thickening.measurableSet]
    exact ⟨(left_measure_le_of_levyProkhorovEDist_lt he (gIso.continuous.measurable hs)).trans
      (add_le_add_left (measure_mono incl) _),
      (right_measure_le_of_levyProkhorovEDist_lt he (gIso.continuous.measurable hs)).trans
      (add_le_add_left (measure_mono incl) _)⟩
  have projectionLP (η : Measure (Za × Zb)) (t : ℝ) (ht : 0 < t) :
      levyProkhorovEDist η ((η.map Prod.fst).map G) ≤
        max (ENNReal.ofReal t) (η {p | t ≤ dist p.2 (alignMap fa fb p.1)}) := by
    clear * - η ht gIso
    let T : Za × Zb → Za × Zb := G ∘ Prod.fst
    let E := {p : Za × Zb | t ≤ dist p.2 (alignMap fa fb p.1)}
    have mt : Measurable T := gIso.continuous.measurable.comp measurable_fst
    rw [Measure.map_map gIso.continuous.measurable measurable_fst]
    apply levyProkhorovEDist_le_of_forall
    intro ε S hε hfin hs
    have htε := (ENNReal.ofReal_lt_iff_lt_toReal ht.le hfin.ne).mp ((le_max_left _ _).trans_lt hε)
    have hE : η E ≤ ε := (le_max_right _ _).trans hε.le
    have near (p : Za × Zb) (hp : p ∉ E) : dist p (T p) < ε.toReal := by
      change max (dist p.1 p.1) (dist p.2 (alignMap fa fb p.1)) < _
      simpa [dist_nonneg] using (show dist p.2 (alignMap fa fb p.1) < ε.toReal from
        (lt_of_not_ge hp).trans htε)
    rw [Measure.map_apply mt Metric.isOpen_thickening.measurableSet, Measure.map_apply mt hs]
    constructor
    · have incl : S ⊆ T ⁻¹' Metric.thickening ε.toReal S ∪ E := by
        intro p hp
        by_cases he : p ∈ E
        · exact Or.inr he
        · left
          change T p ∈ Metric.thickening ε.toReal S
          apply (Metric.mem_thickening_iff (x := T p) (E := S) (δ := ε.toReal)).2
          exact ⟨p,hp,(dist_comm (T p) p).trans_lt (near p he)⟩
      exact (measure_mono incl).trans ((measure_union_le _ _).trans (add_le_add_right hE _))
    · have incl : T ⁻¹' S ⊆ Metric.thickening ε.toReal S ∪ E := by
        intro p hp
        by_cases he : p ∈ E
        · exact Or.inr he
        · left
          apply (Metric.mem_thickening_iff (x := p) (E := S) (δ := ε.toReal)).2
          exact ⟨T p,hp,near p he⟩
      exact (measure_mono incl).trans ((measure_union_le _ _).trans (add_le_add_right hE _))
  constructor
  · intro η _ t _ _ hm
    exact population η t hm
  · intro n hn za zb η ho
    let B := ENNReal.ofReal (2 * Metric.diam (univ : Set M)) *
      (w1 (empMeasure za) (latentLaw P fa) + w1 (empMeasure zb) (latentLaw P fb) +
        2 * lddEstError (latentLaw P fa) (empMeasure za) (latentLaw P fb) (empMeasure zb))
    suffices risk : lddLP (latentLaw P fa) (latentLaw P fb) η ≤ B by
      refine ⟨risk, (levyProkhorovEDist_triangle _ ((empMeasure za).map G) _).trans
        (add_le_add ?_ (graphLP _ _))⟩
      apply le_iInf₂
      intro t ht
      have pr := projectionLP η t ht.1
      rw [ho.1.1] at pr
      exact pr.trans (max_le_max_left _ ((population η t ht.2.2).trans
        (mul_le_mul_right risk _)))
    let μ := latentLaw P fa
    let ν := latentLaw P fb
    let μ' := empMeasure za
    let ν' := empMeasure zb
    let δ := lddEstError μ μ' ν ν'
    have hn0 : n ≠ 0 := by omega
    have weight : (n : ℝ≥0∞)⁻¹ * n = 1 := ENNReal.inv_mul_cancel (by exact_mod_cast hn0) (by finiteness)
    haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map fa.symm.continuous.measurable.aemeasurable
    haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map fb.symm.continuous.measurable.aemeasurable
    haveI : IsProbabilityMeasure μ' := ⟨by simp [μ', empMeasure, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, weight]⟩
    haveI : IsProbabilityMeasure ν' := ⟨by simp [ν', empMeasure, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, weight]⟩
    have probξ (ξ : Measure (Za × Zb)) (hc : ξ ∈ couplings μ' ν') : IsProbabilityMeasure ξ := by
      haveI : IsProbabilityMeasure (ξ.map Prod.fst) := by rw [hc.1]; infer_instance
      exact Measure.isProbabilityMeasure_of_map Prod.fst
    haveI : IsProbabilityMeasure η := probξ η ho.1
    have err (x : Za) (y : Zb) : w2 (distLaw μ' x) (distLaw μ x) + w2 (distLaw ν' y) (distLaw ν y) ≤ δ :=
      add_le_add (le_iSup (fun z => w2 (distLaw μ' z) (distLaw μ z)) x)
        (le_iSup (fun z => w2 (distLaw ν' z) (distLaw ν z)) y)
    have opt (ξ : Measure (Za × Zb)) (hc : ξ ∈ couplings μ' ν') :
        lddLP μ ν η ≤ lddLP μ ν ξ + 2*L*δ + 2*L*δ := by
      haveI : IsProbabilityMeasure ξ := probξ ξ hc
      refine (compareLP μ μ' ν ν' δ err η).trans (add_le_add_left ((ho.2 ξ hc).trans ?_) _)
      apply compareLP
      intro x y
      change w2 (distLaw μ x) (distLaw μ' x) + w2 (distLaw ν y) (distLaw ν' y) ≤ δ
      rw [symW (distLaw μ x) (distLaw μ' x), symW (distLaw ν y) (distLaw ν' y)]
      exact err x y
    have hR : 0 < R := by
      apply lt_of_le_of_ne Metric.diam_nonneg
      intro he
      obtain ⟨x⟩ := (inferInstance : Nonempty M)
      have h : ldd P x R = 1 := fullCDF x
      change (0 : ℝ) = R at he
      rw [← he, zeroCDF] at h
      norm_num at h
    have posL : 0 < L := ENNReal.ofReal_pos.mpr hR
    let k := 2*L
    have kn : k ≠ 0 := mul_ne_zero (by norm_num) posL.ne'
    have kf : k ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    change lddLP μ ν η ≤ ENNReal.ofReal (2*R) * (w1 μ' μ + w1 ν' ν + 2*δ)
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    change lddLP μ ν η ≤ k * (w1 μ' μ + w1 ν' ν + 2*δ)
    unfold w1
    rw [mul_add, mul_add]
    simp only [ENNReal.mul_iInf_of_ne kn kf, ENNReal.iInf_add, ENNReal.add_iInf]
    apply le_iInf
    intro b
    apply le_iInf
    intro hb
    apply le_iInf
    intro a
    apply le_iInf
    intro ha
    haveI : IsFiniteMeasure (a.map Prod.fst) := by rw [ha.1]; infer_instance
    haveI : IsFiniteMeasure (b.map Prod.fst) := by rw [hb.1]; infer_instance
    haveI : IsFiniteMeasure a := Measure.isFiniteMeasure_of_map measurable_fst.aemeasurable
    haveI : IsFiniteMeasure b := Measure.isFiniteMeasure_of_map measurable_fst.aemeasurable
    let U := fun p : Za × Za => (fa p.2,p.1)
    let V := fun p : Zb × Zb => (fb p.2,p.1)
    have mU : Measurable U := (fa.continuous.measurable.comp measurable_snd).prodMk measurable_fst
    have mV : Measurable V := (fb.continuous.measurable.comp measurable_snd).prodMk measurable_fst
    have aM : (a.map U).fst = P := by
      unfold Measure.fst
      rw [Measure.map_map measurable_fst mU]
      change a.map (fa ∘ Prod.snd) = _
      rw [← Measure.map_map fa.continuous.measurable measurable_snd, ha.2]
      change (P.map fa.symm).map fa = P
      rw [Measure.map_map fa.continuous.measurable fa.symm.continuous.measurable]
      simpa [Function.comp_def, id_def] using (Measure.map_id (μ := P))
    have bM : (b.map V).fst = P := by
      unfold Measure.fst
      rw [Measure.map_map measurable_fst mV]
      change b.map (fb ∘ Prod.snd) = _
      rw [← Measure.map_map fb.continuous.measurable measurable_snd, hb.2]
      change (P.map fb.symm).map fb = P
      rw [Measure.map_map fb.continuous.measurable fb.symm.continuous.measurable]
      simpa [Function.comp_def, id_def] using (Measure.map_id (μ := P))
    obtain ⟨γ,hga,hgb⟩ := glueModel (a.map U) (b.map V) (aM.trans bM.symm)
    have ml : Measurable (Prod.map (id : M → M) (Prod.fst : Za × Zb → Za)) :=
      measurable_id.prodMap measurable_fst
    have mr : Measurable (Prod.map (id : M → M) (Prod.snd : Za × Zb → Zb)) :=
      measurable_id.prodMap measurable_snd
    let ξ := γ.map Prod.snd
    have hc : ξ ∈ couplings μ' ν' := by
      constructor
      · rw [← ha.1]
        change (γ.map Prod.snd).map Prod.fst = _
        rw [Measure.map_map measurable_fst measurable_snd]
        change γ.map (Prod.snd ∘ Prod.map id Prod.fst) = _
        rw [← Measure.map_map measurable_snd ml, hga, Measure.map_map measurable_snd mU] <;> rfl
      · rw [← hb.1]
        change (γ.map Prod.snd).map Prod.snd = _
        rw [Measure.map_map measurable_snd measurable_snd]
        change γ.map (Prod.snd ∘ Prod.map id Prod.snd) = _
        rw [← Measure.map_map measurable_snd mr, hgb, Measure.map_map measurable_snd mV] <;> rfl
    let da := fun p : M × Za => edist (fa p.2) p.1
    let db := fun p : M × Zb => edist p.1 (fb p.2)
    have ma : Measurable da := by dsimp [da]; fun_prop
    have mb : Measurable db := by dsimp [db]; fun_prop
    have ia : (∫⁻ p, da (Prod.map id Prod.fst p) ∂γ) = ∫⁻ p, edist p.1 p.2 ∂a := by
      rw [← lintegral_map ma ml, hga, lintegral_map ma mU]
      simp [da,U,H.1.edist_eq]
    have ib : (∫⁻ p, db (Prod.map id Prod.snd p) ∂γ) = ∫⁻ p, edist p.1 p.2 ∂b := by
      rw [← lintegral_map mb mr, hgb, lintegral_map mb mV]
      simp [db,V,H.2.edist_eq,edist_comm]
    have pc : lddLP μ ν ξ ≤ k*((∫⁻ p, edist p.1 p.2 ∂a) + ∫⁻ p, edist p.1 p.2 ∂b) := by
      calc
        _ ≤ ∫⁻ p : Za × Zb, k * edist (fa p.1) (fb p.2) ∂ξ := by
          apply lintegral_mono
          intro p
          change w2sq (distLaw (latentLaw P fa) _) (distLaw (latentLaw P fb) _) ≤ _
          rw [lawA,lawB]
          refine (syncCost _ _).trans ?_
          change _ ≤ k * edist (fa p.1) (fb p.2)
          rw [edist_dist]
          change _ ≤ 2 * ENNReal.ofReal R * _
          let u := dist (fa p.1) (fb p.2)
          have hd : u ≤ R := Dbound _ _
          have hu : 0 ≤ u := dist_nonneg
          have h : u^2 ≤ (2*R)*u := by
            nlinarith only [mul_nonneg (sub_nonneg.mpr hd) hu, sq_nonneg u]
          simpa only [ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (show 0 ≤ R from Metric.diam_nonneg)),
            ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h
        _ ≤ _ := by
          dsimp only [ξ]
          rw [lintegral_map (by fun_prop) measurable_snd, ← ia, ← ib]
          let f := da ∘ Prod.map (id : M → M) (Prod.fst : Za × Zb → Za)
          let g := db ∘ Prod.map (id : M → M) (Prod.snd : Za × Zb → Zb)
          change _ ≤ k * ((∫⁻ p, f p ∂γ) + ∫⁻ p, g p ∂γ)
          calc
            _ ≤ ∫⁻ p, k * (f p + g p) ∂γ := lintegral_mono fun p =>
              mul_le_mul_right (edist_triangle (fa p.2.1) p.1 (fb p.2.2)) k
            _ = _ := by rw [lintegral_const_mul' k _ kf, lintegral_add_left (f := f) (ma.comp ml) g]
    refine (opt ξ hc).trans ((add_le_add_left (add_le_add_left pc _) _).trans ?_)
    dsimp only [k]
    exact le_of_eq (by ring)

end IdentifiableAlignment
