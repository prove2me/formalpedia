-- Prove2me | solution 1 for IdentifiableVAE.alternative_identifiability
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:00:09.638551+00:00
-- url     : https://prove2.me/submissions/03bb19bb-aac1-4797-b1f8-d78d5614cf52

import Mathlib
import Definitions.hex_72.hex_9b.Def_IdentifiableVAE_Basic

open MeasureTheory

namespace IdentifiableVAE

theorem _root_.solution {n d m k : ℕ} (hk : 1 ≤ k) (hnd : n ≤ d)
    (U : Set (Fin m → ℝ)) (hU : IsOpen U)
    (Pε : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Pε] (hPε : Pε ≪ volume)
    (θ : Param n d m k) (hθ : IsParam θ U) (h1 : CharFunZeroNull Pε)
    (h3 : ∀ i j, (∀ᵐ t ∂(volume : Measure ℝ), DifferentiableAt ℝ (θ.T i j) t) ∧
      ∀ᵐ t ∂(volume : Measure ℝ), deriv (θ.T i j) t ≠ 0)
    (h4 : DifferentiableOn ℝ θ.lam U ∧ ∃ u₀ ∈ U, (fderiv ℝ θ.lam u₀).IsInvertible) :
    IdentifiableUpTo Pε U {θ' | IsParam θ' U ∧ DifferentiableOn ℝ θ'.lam U} SimAE θ := by
  classical
  intro η hη laws
  obtain ⟨hη, hdη⟩ := hη
  have finitePrior (ξ : Param n d m k) (hξ : IsParam ξ U) (u) (hu : u ∈ U) :
      IsFiniteMeasure (priorMeasure ξ u) := by
    apply isFiniteMeasure_withDensity_ofReal
    exact (Integrable.fintype_prod (fun i => (hξ.integrable_factor u hu i).div_const
      (normConst ξ u i))).hasFiniteIntegral
  have signal (u) (hu : u ∈ U) :
      (priorMeasure θ u).map θ.f = (priorMeasure η u).map η.f := by
    let := finitePrior θ hθ u hu
    let := finitePrior η hη u hu
    apply Measure.ext_of_charFun
    apply Measure.eq_of_ae_eq (μ := volume) _ continuous_charFun continuous_charFun
    have hn : ∀ᵐ t ∂volume, charFun Pε t ≠ 0 := by simpa [ae_iff, CharFunZeroNull] using h1
    filter_upwards [hn] with t ht
    have hh := congrArg (fun μ => charFun μ t) (laws u hu)
    simp only [obsLaw, charFun_conv] at hh
    exact mul_right_cancel₀ ht hh
  have normPos (ξ : Param n d m k) (hξ : IsParam ξ U) (u) (hu : u ∈ U) (i) :
      0 < normConst ξ u i := by
    have hp (t) : 0 < unnormFactor ξ u i t := mul_pos (hξ.pos_Q i t) (Real.exp_pos _)
    apply (integral_pos_iff_support_of_nonneg (fun t => (hp t).le) (hξ.integrable_factor u hu i)).2
    have hs : Function.support (unnormFactor ξ u i) = Set.univ :=
      Set.eq_univ_of_forall fun t => (hp t).ne'
    simp [hs]
  have dominates (u) (hu : u ∈ U) : volume ≪ priorMeasure θ u := by
    apply withDensity_absolutelyContinuous'
    · have hm (i) : Measurable (unnormFactor θ u i) := by
        unfold unnormFactor expoTerm
        exact (hθ.measurable_Q i).mul (Real.measurable_exp.comp
          (Finset.measurable_fun_sum _ fun j _ => (hθ.measurable_T i j).mul_const _))
      unfold priorDensity
      apply Measurable.aemeasurable
      exact ENNReal.measurable_ofReal.comp (Finset.measurable_fun_prod _ fun i _ =>
        ((hm i).comp (measurable_pi_apply i)).div_const _)
    · apply Filter.Eventually.of_forall
      intro z
      apply ENNReal.ofReal_ne_zero_iff.mpr
      exact Finset.prod_pos fun i _ => div_pos
        (mul_pos (hθ.pos_Q i _) (Real.exp_pos _)) (normPos θ hθ u hu i)
  obtain ⟨hDiff, u₀, hu₀, hInv⟩ := h4
  have h_range : ∀ᵐ z ∂volume, θ.f z ∈ Set.range η.f := by
    apply (dominates u₀ hu₀).ae_le
    apply ae_of_ae_map hθ.measurable_f.aemeasurable
    rw [signal u₀ hu₀]
    exact ae_map_mem_range _ (hη.measurable_f.measurableEmbedding hη.injective_f).measurableSet_range _
  have noAffineConstraint (L : (Fin n → Fin k → ℝ) →L[ℝ] ℝ)
      (hc : ∀ u ∈ U, L (θ.lam u) = L (θ.lam u₀)) : L = 0 := by
    obtain ⟨e, he⟩ := hInv
    have hd := (hDiff u₀ hu₀).differentiableAt (hU.mem_nhds hu₀)
    have hev : (fun u => L (θ.lam u)) =ᶠ[nhds u₀] fun _ => L (θ.lam u₀) :=
      Filter.mem_of_superset (hU.mem_nhds hu₀) fun u hu => hc u hu
    have hz := (L.hasFDerivAt.comp u₀ hd.hasFDerivAt).fderiv
    change fderiv ℝ (fun u => L (θ.lam u)) u₀ = _ at hz
    rw [hev.fderiv_eq, fderiv_const_apply] at hz
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := e.surjective y
    have hv := DFunLike.congr_fun hz v
    simpa [← he] using hv.symm
  let D := (fun u => θ.lam u - θ.lam u₀) '' U
  have spanDiff : Submodule.span ℝ D = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    apply le_antisymm _ bot_le
    intro L hL
    change L = 0
    let F : (Fin n → Fin k → ℝ) →L[ℝ] ℝ := ⟨L, L.continuous_of_finiteDimensional⟩
    have hF : F = 0 := by
      apply noAffineConstraint
      intro u hu
      have hv := ((Submodule.span ℝ D).mem_dualAnnihilator L).mp hL
        (θ.lam u - θ.lam u₀) (Submodule.subset_span ⟨u, hu, rfl⟩)
      exact sub_eq_zero.mp ((map_sub L _ _).symm.trans hv)
    exact congrArg ContinuousLinearMap.toLinearMap hF
  have logPrior (ξ : Param n d m k) (hξ : IsParam ξ U) (u) (hu : u ∈ U) (z) :
      Real.log (priorDensity ξ u z) =
      ∑ i, (Real.log (ξ.Q i (z i)) + expoTerm ξ u i (z i) - Real.log (normConst ξ u i)) := by
    unfold priorDensity
    rw [Real.log_prod]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Real.log_div, unnormFactor, Real.log_mul, Real.log_exp]
      all_goals first | exact (hξ.pos_Q i _).ne' | exact Real.exp_ne_zero _ |
        exact (normPos ξ hξ u hu i).ne' | exact (mul_pos (hξ.pos_Q i _) (Real.exp_pos _)).ne'
    · intro i _
      exact div_ne_zero (mul_ne_zero (hξ.pos_Q i _).ne' (Real.exp_ne_zero _))
        (normPos ξ hξ u hu i).ne'
  have logContrast (ξ : Param n d m k) (hξ : IsParam ξ U) (u v) (hu : u ∈ U) (hv : v ∈ U) (z) :
      Real.log (priorDensity ξ u z) - Real.log (priorDensity ξ v z) =
        (∑ i, ∑ j, ξ.T i j (z i) * (ξ.lam u i j - ξ.lam v i j)) +
        ∑ i, (Real.log (normConst ξ v i) - Real.log (normConst ξ u i)) := by
    rw [logPrior ξ hξ u hu, logPrior ξ hξ v hv, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_sub, Finset.sum_sub_distrib, expoTerm]
    ring
  let rho (ξ : Param n d m k) u z := ENNReal.ofReal (priorDensity ξ u z)
  have rhoMeas (ξ : Param n d m k) (hp : IsParam ξ U) u : Measurable (rho ξ u) := by
    apply ENNReal.measurable_ofReal.comp
    apply Finset.measurable_fun_prod
    intro i _
    apply Measurable.div_const
    have hm : Measurable (unnormFactor ξ u i) := (hp.measurable_Q i).mul (Real.measurable_exp.comp
      (Finset.measurable_fun_sum _ fun j _ => (hp.measurable_T i j).mul_const _))
    exact hm.comp (measurable_pi_apply i)
  have rhoPos (ξ : Param n d m k) (hp : IsParam ξ U) (u) (hu : u ∈ U) z : rho ξ u z ≠ 0 := by
    apply ENNReal.ofReal_ne_zero_iff.mpr
    exact Finset.prod_pos fun i _ => div_pos
      (mul_pos (hp.pos_Q i _) (Real.exp_pos _)) (normPos ξ hp u hu i)
  let sig (ξ : Param n d m k) u := (priorMeasure ξ u).map ξ.f
  have observedRatio (ξ : Param n d m k) (hp : IsParam ξ U) (u v) (hu : u ∈ U) (hv : v ∈ U) :
      ∀ᵐ z ∂priorMeasure ξ v, (sig ξ u).rnDeriv (sig ξ v) (ξ.f z) = rho ξ u z / rho ξ v z := by
    let := finitePrior ξ hp u hu
    let := finitePrior ξ hp v hv
    have hmap := (hp.measurable_f.measurableEmbedding hp.injective_f).rnDeriv_map
      (priorMeasure ξ u) (priorMeasure ξ v)
    have hden := Measure.rnDeriv_withDensity_right (priorMeasure ξ u) volume
      (rhoMeas ξ hp v).aemeasurable (Filter.Eventually.of_forall (rhoPos ξ hp v hv))
      (Filter.Eventually.of_forall fun z => ENNReal.ofReal_ne_top : ∀ᵐ z ∂volume, rho ξ v z ≠ ⊤)
    have hnum := Measure.rnDeriv_withDensity volume (rhoMeas ξ hp u)
    have hac : priorMeasure ξ v ≪ volume := withDensity_absolutelyContinuous _ _
    filter_upwards [hmap, hac.ae_le hden, hac.ae_le hnum] with z h₁ h₂ h₃
    change (priorMeasure ξ u).rnDeriv volume z = _ at h₃
    exact h₁.trans (h₂.trans (by rw [h₃, div_eq_mul_inv, mul_comm]))
  have coupled (u) (hu : u ∈ U) : ∀ᵐ z ∂volume, ∃ w, η.f w = θ.f z ∧
      rho θ u z / rho θ u₀ z = rho η u w / rho η u₀ w := by
    apply (dominates u₀ hu₀).ae_le
    have hh : ∀ᵐ x ∂sig η u₀, ∃ w, η.f w = x ∧
        (sig η u).rnDeriv (sig η u₀) x = rho η u w / rho η u₀ w := by
      apply (hη.measurable_f.measurableEmbedding hη.injective_f).ae_map_iff.mpr
      filter_upwards [observedRatio η hη u u₀ hu hu₀] with w hw using ⟨w, rfl, hw⟩
    have hs (a) (ha : a ∈ U) : sig θ a = sig η a := signal a ha
    rw [← hs u₀ hu₀, ← hs u hu] at hh
    filter_upwards [ae_of_ae_map hθ.measurable_f.aemeasurable hh,
      observedRatio θ hθ u u₀ hu hu₀] with z hz hratio
    obtain ⟨w, hw, hwr⟩ := hz
    exact ⟨w, hw, hratio.symm.trans hwr⟩
  let v := fun z => Function.invFun η.f (θ.f z)
  have pull (z w) (hw : η.f w = θ.f z) : v z = w := by
    dsimp [v]
    rw [← hw, Function.leftInverse_invFun hη.injective_f]
  let pairing := fun (q : Fin n → Fin k → ℝ) (ξ : Param n d m k) (z : Fin n → ℝ) =>
    ∑ i, ∑ j, q i j * ξ.T i j (z i)
  let P := fun q : Fin n → Fin k → ℝ => ∃ a b, ∀ᵐ z ∂volume,
    pairing q θ z = pairing a η (v z) + b
  have contrastMem (u) (hu : u ∈ U) : P (θ.lam u - θ.lam u₀) := by
    let shift := fun ξ : Param n d m k =>
      ∑ i, (Real.log (normConst ξ u₀ i) - Real.log (normConst ξ u i))
    refine ⟨η.lam u - η.lam u₀, shift η - shift θ, ?_⟩
    filter_upwards [coupled u hu] with z hz
    obtain ⟨w, hw, he⟩ := hz
    rw [pull z w hw]
    have hp (ξ : Param n d m k) (hξ : IsParam ξ U) (t) (ht : t ∈ U) (x) :
        0 < priorDensity ξ t x := ENNReal.ofReal_ne_zero_iff.mp (rhoPos ξ hξ t ht x)
    change ENNReal.ofReal _ / ENNReal.ofReal _ = ENNReal.ofReal _ / ENNReal.ofReal _ at he
    rw [← ENNReal.ofReal_div_of_pos (hp θ hθ _ hu₀ _),
      ← ENNReal.ofReal_div_of_pos (hp η hη _ hu₀ _)] at he
    have hr := congrArg (fun x => Real.log (ENNReal.toReal x)) he
    simp only [ENNReal.toReal_ofReal (div_pos (hp θ hθ _ hu _) (hp θ hθ _ hu₀ _)).le,
      ENNReal.toReal_ofReal (div_pos (hp η hη _ hu _) (hp η hη _ hu₀ _)).le,
      Real.log_div (hp θ hθ _ hu _).ne' (hp θ hθ _ hu₀ _).ne',
      Real.log_div (hp η hη _ hu _).ne' (hp η hη _ hu₀ _).ne',
      logContrast θ hθ u u₀ hu hu₀, logContrast η hη u u₀ hu hu₀] at hr
    dsimp only [pairing, Pi.sub_apply, shift]
    simp_rw [mul_comm (_ - _) _]
    linarith
  have allP (q : Fin n → Fin k → ℝ) : P q := by
    have hmem : q ∈ Submodule.span ℝ D := spanDiff ▸ Submodule.mem_top
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      exact contrastMem u hu
    | zero =>
      exact ⟨0, 0, Filter.Eventually.of_forall fun z => by simp [pairing]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,b,ha⟩ := hx
      obtain ⟨c,d,hc⟩ := hy
      refine ⟨a+c,b+d,?_⟩
      filter_upwards [ha,hc] with z h₁ h₂
      simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib] at *
      linarith
    | smul t x _ hx =>
      obtain ⟨a,b,ha⟩ := hx
      refine ⟨t • a,t*b,?_⟩
      filter_upwards [ha] with z hz
      simpa only [pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_add]
        using congrArg (t * ·) hz
  have rows (p : Fin n × Fin k) := allP (Pi.single p.1 (Pi.single p.2 1))
  choose coeff offset hrows using rows
  refine ⟨Matrix.of fun p q => coeff p q.1 q.2, offset, ?_⟩
  filter_upwards [ae_all_iff.mpr hrows, h_range] with z hz hr
  obtain ⟨w, hw⟩ := hr
  refine ⟨v z, (congrArg η.f (pull z w hw)).trans hw, ?_⟩
  funext p
  simpa [pairing, suffStat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Pi.single_apply, ite_apply] using hz p

end IdentifiableVAE
