-- Prove2me | solution 1 for IdentifiableVAE.block_permutation_identifiability_k_ge_two
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:06:26.119897+00:00
-- url     : https://prove2.me/submissions/485768ed-f721-4c41-b8e4-4e48cbc0def6

import Mathlib
import Definitions.hex_72.hex_9b.Def_IdentifiableVAE_Basic

open MeasureTheory

namespace IdentifiableVAE

theorem _root_.solution {n d m k : ℕ} (hk : 2 ≤ k) (hnd : n ≤ d)
    (U : Set (Fin m → ℝ)) (hU : IsOpen U)
    (Pε : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Pε] (hPε : Pε ≪ volume)
    (θ : Param n d m k) (hθ : IsParam θ U)
    (h1 : CharFunZeroNull Pε) (h3 : SuffStatRegular θ) (h4 : HasInvertibleL θ U)
    (h21 : TwiceDiffStats θ) (h22 : HasSecondCrossPartials θ.f) :
    IdentifiableUpTo Pε U
      {θ' | IsParam θ' U ∧ SuffStatRegular θ' ∧ TwiceDiffStats θ' ∧ HasSecondCrossPartials θ'.f}
      SimPAE θ := by
  classical
  intro η hη laws
  obtain ⟨hp, hreg, hdiff, hcross⟩ := hη
  have tangentTest (ξ : Param n d m k) (hr : SuffStatRegular ξ) (hd : TwiceDiffStats ξ)
      (i : Fin n) (a : Fin k → ℝ) (ha : a ≠ 0) :
      ∃ t : ℝ, ∑ j, a j * deriv (ξ.T i j) t ≠ 0 := by
    by_contra! hz
    let g := fun t : ℝ => ∑ j, a j * ξ.T i j t
    have hg (t : ℝ) : HasDerivAt g (∑ j, a j * deriv (ξ.T i j) t) t := by
      apply HasDerivAt.fun_sum
      intro j hj
      exact ((hd i j).1 t).hasDerivAt.const_mul _
    have heq := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
      (fun t => (hg t).deriv.trans (hz t))
    apply ha
    exact hr.2 i Set.univ (by simp) a (g 0) (fun t _ => heq t 0)
  have planeRank (γ : ℝ → ℝ × ℝ) (hγ : ContDiff ℝ 1 γ) (g : ℝ × ℝ → ℝ × ℝ)
      (hg : ContDiff ℝ 1 g) (h : ∀ᵐ x ∂volume, g x ∈ Set.range γ) (x : ℝ × ℝ) :
      (fderiv ℝ g x).range ≠ ⊤ := by
    have hnull : volume (Set.range γ) = 0 := by
      rw [← hausdorffMeasure_prod_real]
      apply hausdorffMeasure_of_dimH_lt (s := Set.range γ) (d := 2)
      exact hγ.dimH_range_le.trans_lt (by norm_num)
    let B := {x | g x ∉ Set.range γ}
    have hB : volume B = 0 := ae_iff.mp h
    have him := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hg.differentiable (by norm_num)).differentiableOn hB
    have hr : volume (Set.range g) = 0 := by
      apply measure_mono_null _ (measure_union_null hnull him)
      rintro _ ⟨y,rfl⟩
      by_cases hy : g y ∈ Set.range γ
      · exact Or.inl hy
      · exact Or.inr ⟨y,hy,rfl⟩
    intro hsur
    have hm := (hg.contDiffAt.hasStrictFDerivAt (by norm_num)).map_nhds_eq_of_surj hsur
    have hn : Set.range g ∈ nhds (g x) := by
      rw [← hm]
      exact Filter.range_mem_map
    exact (Measure.measure_pos_of_mem_nhds (μ := volume) hn).ne' hr
  have linear {k : ℕ} (θ η : Param n d m k) (hθ : IsParam θ U) (hη : IsParam η U)
      (h3 : SuffStatRegular θ) (h4 : HasInvertibleL θ U)
      (laws : ∀ u ∈ U, obsLaw Pε θ u = obsLaw Pε η u) : SimAAE θ η := by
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
    obtain ⟨u₀, us, hu₀, hus, hinj, hne, hdet⟩ := h4
    have h_range : ∀ᵐ z ∂volume, θ.f z ∈ Set.range η.f := by
      apply (dominates u₀ hu₀).ae_le
      apply ae_of_ae_map hθ.measurable_f.aemeasurable
      rw [signal u₀ hu₀]
      exact ae_map_mem_range _ (hη.measurable_f.measurableEmbedding hη.injective_f).measurableSet_range _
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
    have affineIndependentStats {N : ℕ} (ξ : Param N d m k) (reg : SuffStatRegular ξ)
        (a : Fin N × Fin k → ℝ) (b : ℝ)
        (he : ∀ᵐ z : Fin N → ℝ ∂volume, ∑ i, ∑ j, a (i,j) * ξ.T i j (z i) = b) : a = 0 := by
      cases N with
      | zero => exact Subsingleton.elim _ _
      | succ N =>
        funext ⟨i,j⟩
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => ℝ) i
        have hpair : ∀ᵐ y : (Fin N → ℝ) × ℝ ∂volume,
            ∑ l, ∑ q, a (l,q) * ξ.T l q (e.symm (y.2,y.1) l) = b := by
          have hem := (volume_preserving_piFinSuccAbove (fun _ : Fin (N+1) => ℝ) i).symm
          exact (hem.comp Measure.measurePreserving_swap).quasiMeasurePreserving.ae he
        obtain ⟨w, hw⟩ := (Measure.ae_ae_of_ae_prod hpair).exists
        let c := b - ∑ s, ∑ l, a (i.succAbove s,l) * ξ.T (i.succAbove s) l (w s)
        let E := {t : ℝ | ∑ l, a (i,l) * ξ.T i l t = c}
        have hE : ∀ᵐ t ∂volume, t ∈ E := by
          filter_upwards [hw] with t ht
          rw [Fin.sum_univ_succAbove _ i] at ht
          simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
            Fin.insertNth_apply_succAbove] at ht
          exact eq_sub_of_add_eq ht
        have hm : volume E = volume (Set.univ : Set ℝ) := by
          apply measure_congr
          filter_upwards [hE] with t ht using propext (iff_of_true ht (Set.mem_univ t))
        have ha := reg.2 i E (by rw [hm]; simp) (fun l => a (i,l)) c (fun _ ht => ht)
        exact congrFun ha j
    let L := (Matrix.of fun r p : Fin n × Fin k => θ.lam (us p) r.1 r.2 - θ.lam u₀ r.1 r.2).transpose
    have hL : IsUnit L.det := by simpa [L, isUnit_iff_ne_zero] using hdet
    have rows (p : Fin n × Fin k) := contrastMem (us p) (hus p)
    choose coeff offset hrows using rows
    let B := Matrix.of fun p q : Fin n × Fin k => coeff p q.1 q.2
    let A := L⁻¹ * B
    let c := (L⁻¹).mulVec offset
    have lin : LinRelAE θ η A c := by
      filter_upwards [ae_all_iff.mpr hrows, h_range] with z hz hr
      obtain ⟨w, hw⟩ := hr
      refine ⟨v z, (congrArg η.f (pull z w hw)).trans hw, ?_⟩
      have he : L.mulVec (suffStat θ z) = B.mulVec (suffStat η (v z)) + offset := by
        funext p
        simpa [pairing, L, B, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, suffStat] using hz p
      have he' := congrArg (L⁻¹).mulVec he
      simpa [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hL, A, c] using he'
    refine ⟨A,c,Matrix.vecMul_injective_iff_isUnit.mp ?_,lin⟩
    intro x y hxy
    change Matrix.vecMul x A = Matrix.vecMul y A at hxy
    apply sub_eq_zero.mp
    apply affineIndependentStats θ h3 (x-y) (dotProduct (x-y) c)
    filter_upwards [lin] with z hz
    obtain ⟨w, hw, he⟩ := hz
    have hzero : Matrix.vecMul (x-y) A = 0 := by rw [Matrix.sub_vecMul, hxy, sub_self]
    have hdot := congrArg (dotProduct (x-y)) he
    rw [dotProduct_add, Matrix.dotProduct_mulVec, hzero, zero_dotProduct, zero_add] at hdot
    simpa [dotProduct, Fintype.sum_prod_type, suffStat] using hdot
  obtain ⟨A,c,hA,hrel⟩ := linear θ η hθ hp h3 h4 laws
  refine ⟨A,c,hA,?_,hrel⟩
  by_cases hn : n ≤ 1
  · haveI : Subsingleton (Fin n) := ⟨fun a b => Fin.ext (by omega)⟩
    exact ⟨Equiv.refl _, fun i l a b h => (h (Subsingleton.elim _ _)).elim⟩
  have normPos (ξ : Param n d m k) (hξ : IsParam ξ U) (u) (hu : u ∈ U) (i) :
      0 < normConst ξ u i := by
    have hp (t) : 0 < unnormFactor ξ u i t := mul_pos (hξ.pos_Q i t) (Real.exp_pos _)
    apply (integral_pos_iff_support_of_nonneg (fun t => (hp t).le) (hξ.integrable_factor u hu i)).2
    have hs : Function.support (unnormFactor ξ u i) = Set.univ :=
      Set.eq_univ_of_forall fun t => (hp t).ne'
    simp [hs]
  have dominatesCompetitor (u) (hu : u ∈ U) : volume ≪ priorMeasure η u := by
    apply withDensity_absolutelyContinuous'
    · have hm (i) : Measurable (unnormFactor η u i) := by
        unfold unnormFactor expoTerm
        exact (hp.measurable_Q i).mul (Real.measurable_exp.comp
          (Finset.measurable_fun_sum _ fun j _ => (hp.measurable_T i j).mul_const _))
      unfold priorDensity
      apply Measurable.aemeasurable
      exact ENNReal.measurable_ofReal.comp (Finset.measurable_fun_prod _ fun i _ =>
        ((hm i).comp (measurable_pi_apply i)).div_const _)
    · apply Filter.Eventually.of_forall
      intro z
      apply ENNReal.ofReal_ne_zero_iff.mpr
      exact Finset.prod_pos fun i _ => div_pos
        (mul_pos (hp.pos_Q i _) (Real.exp_pos _)) (normPos η hp u hu i)
  obtain ⟨u₀, _, hu₀, _⟩ := h4
  have hsignal : (priorMeasure θ u₀).map θ.f = (priorMeasure η u₀).map η.f := by
    have finitePrior (ξ : Param n d m k) (hξ : IsParam ξ U) :
        IsFiniteMeasure (priorMeasure ξ u₀) := by
      apply isFiniteMeasure_withDensity_ofReal
      exact (Integrable.fintype_prod (fun i => (hξ.integrable_factor u₀ hu₀ i).div_const
        (normConst ξ u₀ i))).hasFiniteIntegral
    let := finitePrior θ hθ
    let := finitePrior η hp
    apply Measure.ext_of_charFun
    apply Measure.eq_of_ae_eq (μ := volume) _ continuous_charFun continuous_charFun
    have hn : ∀ᵐ t ∂volume, charFun Pε t ≠ 0 := by simpa [ae_iff, CharFunZeroNull] using h1
    filter_upwards [hn] with t ht
    have hh := congrArg (fun μ => charFun μ t) (laws u₀ hu₀)
    simp only [obsLaw, charFun_conv] at hh
    exact mul_right_cancel₀ ht hh
  have reverseRel : ∀ᵐ w ∂volume, ∃ z, suffStat θ z = A.mulVec (suffStat η w) + c := by
    have hh : ∀ᵐ x ∂(priorMeasure θ u₀).map θ.f, ∀ w, η.f w = x →
        ∃ z, suffStat θ z = A.mulVec (suffStat η w) + c := by
      apply (hθ.measurable_f.measurableEmbedding hθ.injective_f).ae_map_iff.mpr
      have hdom : priorMeasure θ u₀ ≪ volume := withDensity_absolutelyContinuous _ _
      filter_upwards [hdom.ae_le hrel] with z hz
      obtain ⟨w,hw,hr⟩ := hz
      intro w' hw'
      rw [hp.injective_f (hw'.trans hw.symm)]
      exact ⟨z,hr⟩
    rw [hsignal] at hh
    apply (dominatesCompetitor u₀ hu₀).ae_le
    filter_upwards [ae_of_ae_map hp.measurable_f.aemeasurable hh] with w hw using hw w rfl
  have resample {N : ℕ} (i : Fin N) (P : (Fin N → ℝ) → Prop) (he : ∀ᵐ z ∂volume, P z) :
      ∀ᵐ w ∂volume, ∀ᵐ t ∂volume, P (Function.update w i t) := by
    cases N with
    | zero => exact Fin.elim0 i
    | succ N =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => ℝ) i
      have hem := volume_preserving_piFinSuccAbove (fun _ : Fin (N+1) => ℝ) i
      have hpair : ∀ᵐ y : (Fin N → ℝ) × ℝ ∂volume, P (e.symm (y.2,y.1)) :=
        (hem.symm.comp Measure.measurePreserving_swap).quasiMeasurePreserving.ae he
      have hrest := Measure.ae_ae_of_ae_prod hpair
      have hd : ∀ᵐ y : ℝ × (Fin N → ℝ) ∂volume, ∀ᵐ t ∂volume, P (e.symm (t,y.2)) :=
        Measure.quasiMeasurePreserving_snd.ae hrest
      filter_upwards [hem.quasiMeasurePreserving.ae hd] with w hw
      filter_upwards [hw] with t ht
      convert ht using 1
      funext l
      refine i.succAboveCases ?_ (fun j => ?_) l <;>
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Function.update_of_ne, Fin.succAbove_ne] <;> rfl
  let F := fun (i : Fin n) (l : Fin k) (a : Fin n) (t : ℝ) =>
    ∑ j, A (i,l) (a,j) * η.T a j t
  let V := fun (i : Fin n) (l : Fin k) (a : Fin n) (t : ℝ) =>
    ∑ j, A (i,l) (a,j) * deriv (η.T a j) t
  have hFC (i l a) : ContDiff ℝ 1 (F i l a) := by
    apply ContDiff.sum
    intro j _
    exact contDiff_const.mul (contDiff_one_iff_deriv.mpr ⟨(hdiff a j).1,(hdiff a j).2.continuous⟩)
  have hFD (i l a t) : HasDerivAt (F i l a) (V i l a t) t := by
    apply HasDerivAt.fun_sum
    intro j _
    exact ((hdiff a j).1 t).hasDerivAt.const_mul _
  have updateSum (f : Fin n → ℝ → ℝ) (w : Fin n → ℝ) (a : Fin n) (t) :
      (∑ j, f j (Function.update w a t j)) =
      (∑ j, f j (w j)) + f a t - f a (w a) := by
    rw [← Finset.add_sum_erase _ (fun j => f j (Function.update w a t j)) (Finset.mem_univ a),
      ← Finset.add_sum_erase _ (fun j => f j (w j)) (Finset.mem_univ a), Function.update_self]
    have he : (∑ j ∈ Finset.univ.erase a, f j (Function.update w a t j)) =
        ∑ j ∈ Finset.univ.erase a, f j (w j) := Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [he]
    ring
  have wedge (i a b : Fin n) (hab : a ≠ b) (l r : Fin k) (s t : ℝ) :
      V i l a s * V i r b t - V i r a s * V i l b t = 0 := by
    let γ := fun x => (θ.T i l x, θ.T i r x)
    have hγ : ContDiff ℝ 1 γ := (contDiff_one_iff_deriv.mpr
      ⟨(h21 i l).1,(h21 i l).2.continuous⟩).prodMk
      (contDiff_one_iff_deriv.mpr ⟨(h21 i r).1,(h21 i r).2.continuous⟩)
    let total := fun (l : Fin k) (w : Fin n → ℝ) => (∑ j, F i l j (w j)) + c (i,l)
    have he : ∀ᵐ w ∂volume, (total l w, total r w) ∈ Set.range γ := by
      filter_upwards [reverseRel] with w hw
      obtain ⟨z,hz⟩ := hw
      refine ⟨z i, Prod.ext ?_ ?_⟩
      · simpa [γ,total,F,suffStat,Matrix.mulVec,dotProduct,Fintype.sum_prod_type] using congrFun hz (i,l)
      · simpa [γ,total,F,suffStat,Matrix.mulVec,dotProduct,Fintype.sum_prod_type] using congrFun hz (i,r)
    obtain ⟨w, hw⟩ := (resample a _ (resample b _ he)).exists
    let off := fun q => total q w - F i q a (w a) - F i q b (w b)
    let coord := fun q (p : ℝ × ℝ) => F i q a p.1 + F i q b p.2 + off q
    let g := fun p => (coord l p, coord r p)
    have hc (q) : ContDiff ℝ 1 (coord q) :=
      (((hFC i q a).comp contDiff_fst).add ((hFC i q b).comp contDiff_snd)).add contDiff_const
    have hg : ContDiff ℝ 1 g := (hc l).prodMk (hc r)
    have ht (q x y) : total q (Function.update (Function.update w a x) b y) = coord q (x,y) := by
      dsimp [total,coord,off]
      rw [updateSum, updateSum, Function.update_of_ne hab.symm]
      ring
    have mem : ∀ᵐ p ∂volume, g p ∈ Set.range γ := by
      obtain ⟨K,hK,hcover⟩ := isSigmaCompact_range hγ.continuous
      have hmeas : MeasurableSet (Set.range γ) := hcover ▸ MeasurableSet.iUnion (fun j => (hK j).measurableSet)
      apply (Measure.ae_prod_iff_ae_ae (hmeas.preimage
        hg.continuous.measurable)).mpr
      filter_upwards [hw] with x hx
      filter_upwards [hx] with y hy
      simpa only [g, ht] using hy
    have hd (q) : HasFDerivAt (coord q)
        ((ContinuousLinearMap.toSpanSingleton ℝ (V i q a s)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (ContinuousLinearMap.toSpanSingleton ℝ (V i q b t)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (s,t) := by
      have h₁ := (hFD i q a s).hasFDerivAt.comp (s,t) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have h₂ := (hFD i q b t).hasFDerivAt.comp (s,t) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      exact (h₁.add h₂).add_const (off q)
    have hdg := ((hd l).prodMk (hd r)).fderiv
    by_contra hne
    apply planeRank γ hγ g hg mem (s,t)
    apply LinearMap.range_eq_top.mpr
    intro y
    let det := V i l a s * V i r b t - V i r a s * V i l b t
    refine ⟨((y.1 * V i r b t - y.2 * V i l b t)/det,
      (V i l a s * y.2 - V i r a s * y.1)/det), ?_⟩
    change fderiv ℝ g (s,t) _ = _
    change fderiv ℝ g (s,t) = _ at hdg
    rw [hdg]
    have solve (a b c d x y : ℝ) (h : a*d-c*b ≠ 0) :
        ((x*d-y*b)/(a*d-c*b)*a + (a*y-c*x)/(a*d-c*b)*b = x) ∧
        ((x*d-y*b)/(a*d-c*b)*c + (a*y-c*x)/(a*d-c*b)*d = y) := by
      constructor <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h] <;> ring
    have hs := solve _ _ _ _ y.1 y.2 hne
    exact Prod.ext hs.1 hs.2
  have testZero (a : Fin n) (u : Fin k → ℝ) (hu : ∀ t, ∑ j, u j * deriv (η.T a j) t = 0) :
      u = 0 := by
    by_contra hnz
    obtain ⟨t,ht⟩ := tangentTest η hreg hdiff a u hnz
    exact ht (hu t)
  have minor (i a b : Fin n) (hab : a ≠ b) (l r j h : Fin k) :
      A (i,l) (a,j) * A (i,r) (b,h) - A (i,r) (a,j) * A (i,l) (b,h) = 0 := by
    have firstStep (s : ℝ) : V i l a s * A (i,r) (b,h) - V i r a s * A (i,l) (b,h) = 0 := by
      refine congrFun (testZero b (fun q => V i l a s * A (i,r) (b,q) - V i r a s * A (i,l) (b,q)) ?_) h
      intro t
      simpa only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] using
        (show V i l a s * (∑ q, A (i,r) (b,q) * deriv (η.T b q) t) -
          V i r a s * (∑ q, A (i,l) (b,q) * deriv (η.T b q) t) = 0 from wedge i a b hab l r s t)
    refine congrFun (testZero a (fun q =>
      A (i,l) (a,q) * A (i,r) (b,h) - A (i,r) (a,q) * A (i,l) (b,h)) ?_) j
    intro s
    have he := firstStep s
    dsimp [V] at he
    simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have twoRows (i a b : Fin n) (hab : a ≠ b) (l r : Fin k) (hlr : l ≠ r) (j : Fin k)
      (hcol : ∀ q : Fin n × Fin k, A (i,l) (a,j) * A (i,r) q = A (i,r) (a,j) * A (i,l) q)
      (hnz : A (i,l) (a,j) ≠ 0) : False := by
    obtain ⟨w,hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hA (Pi.single (i,r) 1)
    have he : A (i,l) (a,j) * A.mulVec w (i,r) = A (i,r) (a,j) * A.mulVec w (i,l) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [← mul_assoc, hcol, mul_assoc]
    rw [hw, Pi.single_eq_same, Pi.single_eq_of_ne (show (i,l) ≠ (i,r) by simpa using hlr)] at he
    exact hnz (by simpa using he)
  have uniqueBlock (i a b : Fin n) (l m j h : Fin k) (ha : A (i,l) (a,j) ≠ 0)
      (hb : A (i,m) (b,h) ≠ 0) : a = b := by
    by_contra hab
    have hbl : A (i,l) (b,h) ≠ 0 := by
      intro hz
      have he := minor i a b hab l m j h
      rw [hz, mul_zero, sub_zero] at he
      exact mul_ne_zero ha hb he
    haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
    obtain ⟨r,hr⟩ := exists_ne l
    apply twoRows i a b hab l r hr.symm j _ ha
    rintro ⟨d,q⟩
    by_cases hd : d = a
    · subst d
      have h₁ := sub_eq_zero.mp (minor i a b hab l r q h)
      have h₂ := sub_eq_zero.mp (minor i a b hab l r j h)
      apply mul_right_cancel₀ hbl
      calc
        _ = A (i,l) (a,j) * (A (i,r) (a,q) * A (i,l) (b,h)) := by ring
        _ = _ := by rw [← h₁]; linear_combination A (i,l) (a,q) * h₂
    · exact sub_eq_zero.mp (minor i a d (Ne.symm hd) l r j q)
  have rowBlock (i : Fin n) : ∃ a, ∃ l j : Fin k, A (i,l) (a,j) ≠ 0 := by
    by_contra! he
    let l : Fin k := ⟨0,by omega⟩
    obtain ⟨w,hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hA (fun _ => 1)
    have hv := congrFun hw (i,l)
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, he] at hv
  choose σ l j hσ using rowBlock
  have pattern (i a : Fin n) (b q : Fin k) (hne : a ≠ σ i) : A (i,b) (a,q) = 0 := by
    by_contra hnz
    exact hne (uniqueBlock i a (σ i) b (l i) q (j i) hnz (hσ i))
  have hits : Function.Surjective σ := by
    intro a
    by_contra! hm
    let q : Fin k := ⟨0,by omega⟩
    let x : Fin n × Fin k → ℝ := Pi.single (a,q) 1
    have hx : A.mulVec x = A.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext p
      simpa [x, Matrix.mulVec, dotProduct, Pi.single_apply] using
        pattern p.1 a p.2 q (fun h => hm p.1 h.symm)
    have he := congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hA hx) (a,q)
    simp [x] at he
  exact ⟨Equiv.ofBijective σ ⟨Finite.injective_iff_surjective.mpr hits,hits⟩, fun i l a b => pattern i a l b⟩

end IdentifiableVAE
