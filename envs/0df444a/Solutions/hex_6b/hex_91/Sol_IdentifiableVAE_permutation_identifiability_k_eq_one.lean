-- Prove2me | solution 1 for IdentifiableVAE.permutation_identifiability_k_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:04:33.048679+00:00
-- url     : https://prove2.me/submissions/11609a63-56be-4e0c-8ddc-7b8309e6fd32

import Mathlib
import Definitions.hex_72.hex_9b.Def_IdentifiableVAE_Basic

open MeasureTheory

namespace IdentifiableVAE

theorem _root_.solution {n d m : ℕ} (hnd : n ≤ d)
    (U : Set (Fin m → ℝ)) (hU : IsOpen U)
    (Pε : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Pε] (hPε : Pε ≪ volume)
    (θ : Param n d m 1) (hθ : IsParam θ U)
    (h1 : CharFunZeroNull Pε) (h3 : SuffStatRegular θ) (h4 : HasInvertibleL θ U)
    (hTc : ∀ i, Continuous (θ.T i 0)) (hTi : ∀ i, IsolatedTurningPoints (θ.T i 0))
    (h31 : NotMonotoneStats θ) (h32 : HasContinuousPartials θ.f) (hemb : IsC1Embedding θ.f) :
    IdentifiableUpTo Pε U
      {θ' | IsParam θ' U ∧ SuffStatRegular θ' ∧ (∀ i, Continuous (θ'.T i 0)) ∧
        (∀ i, IsolatedTurningPoints (θ'.T i 0)) ∧ NotMonotoneStats θ' ∧
        HasContinuousPartials θ'.f ∧ IsC1Embedding θ'.f ∧ Set.range θ'.f = Set.range θ.f}
      SimPAE θ := by
  classical
  intro η hη laws
  rcases hη with ⟨hp, hreg, hc, hi, hnm, hpart, hemb', hrange⟩
  have liftExists (z) : ∃ w, η.f w = θ.f z := by
    change θ.f z ∈ Set.range η.f
    rw [hrange]
    exact Set.mem_range_self z
  choose v hv using liftExists
  have hcont : Continuous v := hemb'.2.1.toIsInducing.continuous_iff.mpr (by
    have heq : η.f ∘ v = θ.f := funext hv
    rw [heq]
    exact hemb.1.continuous)
  have pointwise (A : Matrix (Fin n × Fin 1) (Fin n × Fin 1) ℝ) (c)
      (h : LinRelAE θ η A c) (z) : suffStat θ z = A.mulVec (suffStat η (v z)) + c := by
    have heq : (fun z => suffStat θ z) =ᵐ[volume] fun z => A.mulVec (suffStat η (v z)) + c := by
      filter_upwards [h] with x hx
      obtain ⟨w, hw, hs⟩ := hx
      rwa [← hp.injective_f (hw.trans (hv x).symm)]
    have statCont (ξ : Param n d m 1) (hξ : ∀ i, Continuous (ξ.T i 0)) :
        Continuous (suffStat ξ) := by
      apply continuous_pi
      intro p
      obtain ⟨i,j⟩ := p
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact (hξ i).comp (continuous_apply i)
    apply congrFun (Measure.eq_of_ae_eq heq (statCont θ hTc) _) z
    apply Continuous.add _ continuous_const
    exact continuous_const.matrix_mulVec ((statCont η hc).comp hcont)
  have extremum (i) : ∃ s, IsLocalExtr (θ.T i 0) s := by
    have hn : ¬ Function.Injective (θ.T i 0) := fun h =>
      ((hTc i).strictMono_of_inj h).elim (h31 i).1 (h31 i).2
    obtain ⟨a,b,he,hab⟩ := Function.not_injective_iff.mp hn
    obtain ⟨s,_,hs⟩ := exists_isLocalExtr_uIoo hab (hTc i).continuousOn he
    exact ⟨s,hs⟩
  have isolated (g : ℝ → ℝ) (hi : IsolatedTurningPoints g) (t : ℝ) :
      ∀ᶠ x in nhds t, IsLocalExtr g x → x = t := by
    have bracket (x : ℝ) (P : ℝ → Prop) (h : ∀ᶠ y in nhds x, P y) :
        ∃ l r, l < x ∧ x < r ∧ P l ∧ P r := by
      obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
      refine ⟨(a+x)/2, (x+b)/2, by linarith, by linarith, hs ?_, hs ?_⟩ <;>
        constructor <;> linarith
    have exclude (S : Set ℝ) (hS : IsOpen S) (hm : StrictMonoOn g S ∨ StrictAntiOn g S)
        (x) (hx : x ∈ S) : ¬ IsLocalExtr g x := by
      rintro (hmin | hmax)
      · obtain ⟨l,r,hl,hr,⟨hlS,hlv⟩,⟨hrS,hrv⟩⟩ := bracket x _ ((show ∀ᶠ y in nhds x, y ∈ S from hS.mem_nhds hx).and hmin)
        rcases hm with hm | hm
        · exact (hm hlS hx hl).not_ge hlv
        · exact (hm hx hrS hr).not_ge hrv
      · obtain ⟨l,r,hl,hr,⟨hlS,hlv⟩,⟨hrS,hrv⟩⟩ := bracket x _ ((show ∀ᶠ y in nhds x, y ∈ S from hS.mem_nhds hx).and hmax)
        rcases hm with hm | hm
        · exact (hm hx hrS hr).not_ge hrv
        · exact (hm hlS hx hl).not_ge hlv
    obtain ⟨δ,hδ,hleft,hright⟩ := hi t
    filter_upwards [Ioo_mem_nhds (show t-δ < t by linarith) (show t < t+δ by linarith)]
      with x hx he
    rcases lt_trichotomy x t with h | h | h
    · exact (exclude _ isOpen_Ioo hleft _ ⟨hx.1,h⟩ he).elim
    · exact h
    · exact (exclude _ isOpen_Ioo hright _ ⟨h,hx.2⟩ he).elim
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
  have allRows := pointwise A c hrel
  refine ⟨A,c,hA,?_,hrel⟩
  by_cases hn : n ≤ 1
  · haveI : Subsingleton (Fin n) := ⟨fun a b => Fin.ext (by omega)⟩
    exact ⟨Equiv.refl _, fun i l a b h => (h (Subsingleton.elim _ _)).elim⟩
  have sur : Function.Surjective v := by
    intro y
    have hy : η.f y ∈ Set.range θ.f := hrange ▸ Set.mem_range_self y
    obtain ⟨z,hz⟩ := hy
    exact ⟨z,hp.injective_f ((hv z).trans hz)⟩
  let e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    (Equiv.ofBijective v ⟨fun x y h => hθ.injective_f
      ((hv x).symm.trans ((congrArg η.f h).trans (hv y))), sur⟩).toHomeomorphOfIsInducing
      (hemb'.2.1.toIsInducing.of_comp_iff.mp (by
        change Topology.IsInducing (η.f ∘ v)
        rw [show η.f ∘ v = θ.f from funext hv]
        exact hemb.2.1.toIsInducing))
  let weight := fun i a : Fin n => A (i,0) (a,0)
  have eqRow (i) (y : Fin n → ℝ) : θ.T i 0 (e.symm y i) =
      (∑ a, weight i a * η.T a 0 (y a)) + c (i,0) := by
    have he : v (e.symm y) = y := e.apply_symm_apply y
    simpa [suffStat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, he, weight] using
      congrFun (allRows (e.symm y)) (i,0)
  have activeExt (i a : Fin n) (h : weight i a ≠ 0) (z : Fin n → ℝ)
      (hz : IsLocalExtr (θ.T i 0) (z i)) : IsLocalExtr (η.T a 0) (v z a) := by
    let w := v z
    let y := fun t => Function.update w a t
    have hy : Continuous y := continuous_const.update a continuous_id
    let g := fun t => θ.T i 0 (e.symm (y t) i)
    have hbase : e.symm (y (w a)) = z := by
      rw [show y (w a) = w from Function.update_eq_self a w]
      exact e.symm_apply_apply z
    have hg : IsLocalExtr g (w a) :=
      (show IsLocalExtr (θ.T i 0) (e.symm (y (w a)) i) by rwa [hbase]).comp_continuous (g := fun t => e.symm (y t) i) (b := w a)
        (((continuous_apply i).comp (e.symm.continuous.comp hy)).continuousAt)
    let b := (∑ j ∈ Finset.univ.erase a, weight i j * η.T j 0 (w j)) + c (i,0)
    have formula (t) : g t = weight i a * η.T a 0 t + b := by
      rw [show g t = θ.T i 0 (e.symm (y t) i) from rfl, eqRow]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      dsimp [y,b]
      rw [Function.update_self, add_assoc]
      congr 2
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    let undo := fun s : ℝ => (s-b) / weight i a
    have hu : Monotone undo ∨ Antitone undo := by
      rcases lt_or_gt_of_ne h with hn | hp
      · exact Or.inr fun x y hxy => div_le_div_of_nonpos_of_le hn.le (sub_le_sub_right hxy _)
      · exact Or.inl fun x y hxy => div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hp.le
    have he := hu.elim (fun hm => hg.comp_mono hm) (fun hm => hg.comp_antitone hm)
    apply he.congr
    apply Filter.Eventually.of_forall
    intro t
    change (g t - b) / weight i a = _
    rw [formula, add_sub_cancel_right, mul_div_cancel_left₀ _ h]
  choose z hz using extremum
  let D := fderiv ℝ v z
  have left := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional (hemb'.2.2 (v z))
  obtain ⟨K,hK⟩ := left
  have hθd := ((hemb.1.differentiable (by norm_num)) z).hasFDerivAt
  have hηd := ((hemb'.1.differentiable (by norm_num)) (v z)).hasFDerivAt
  have hvd := HasFDerivAt.of_comp_of_leftInverse hcont.continuousAt hηd hθd
    (Filter.Eventually.of_forall hv) hK
  have hcomp : fderiv ℝ θ.f z = (fderiv ℝ η.f (v z)).comp D := by
    rw [← show η.f ∘ v = θ.f from funext hv]
    exact (hηd.comp z hvd.differentiableAt.hasFDerivAt).fderiv
  have dSur : Function.Surjective D := LinearMap.surjective_of_injective (f := D.toLinearMap) (by
    intro x y h
    apply hemb.2.2 z
    rw [hcomp]
    exact congrArg (fderiv ℝ η.f (v z)) h)
  have vanish (i a : Fin n) (h : weight i a ≠ 0) (w : Fin n → ℝ) (hw : w i = 0) : D w a = 0 := by
    let path := fun t : ℝ => z + t • w
    have hd : HasDerivAt path w 0 := by
      simpa [path] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
    have h0 : path 0 = z := by simp [path]
    have heq : (fun t => v (path t) a) =ᶠ[nhds 0] fun _ => v z a := by
      have hc : ContinuousAt (fun t => v (path t) a) 0 :=
        (continuous_apply a).continuousAt.comp (hcont.continuousAt.comp hd.continuousAt)
      have htend : Filter.Tendsto (fun t => v (path t) a) (nhds 0) (nhds (v z a)) := by
        simpa only [h0] using hc.tendsto
      have hh := htend.eventually (isolated _ (hi a) (v z a))
      filter_upwards [hh] with t ht
      apply ht
      apply activeExt i a h
      simpa [path, hw] using hz i
    have hDv : HasFDerivAt v D (path 0) := h0 ▸ hvd.differentiableAt.hasFDerivAt
    have hcoord := ((ContinuousLinearMap.proj (R := ℝ) a : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      0 (hDv.comp_hasDerivAt 0 hd)).deriv
    change deriv (fun t => v (path t) a) 0 = D w a at hcoord
    rw [heq.deriv_eq, deriv_const] at hcoord
    exact hcoord.symm
  have disjoint (i j a : Fin n) (h : weight i a ≠ 0) (h' : weight j a ≠ 0) : i = j := by
    by_contra hij
    obtain ⟨w,hw⟩ := dSur (fun _ => 1)
    let u : Fin n → ℝ := Pi.single i (w i)
    have h₁ := vanish j a h' u (Pi.single_eq_of_ne (Ne.symm hij) _)
    have h₂ := vanish i a h (w-u) (by simp [u])
    rw [map_sub, Pi.sub_apply, h₁, sub_zero, hw] at h₂
    exact one_ne_zero h₂
  have nonemptyRow (i : Fin n) : ∃ a, weight i a ≠ 0 := by
    by_contra! hempty
    obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hA (fun _ => 1)
    have he := congrFun hx (i,0)
    change ∀ a, A (i,0) (a,0) = 0 at hempty
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hempty] at he
  choose σ hσ using nonemptyRow
  have hinj : Function.Injective σ := fun i j hij =>
    disjoint i j (σ i) (hσ i) (hij ▸ hσ j)
  let p := Equiv.ofBijective σ ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨p, ?_⟩
  intro i l a b hne
  have hl : l = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst l
  subst b
  by_contra h
  obtain ⟨j,rfl⟩ := p.surjective a
  exact hne (congrArg p (disjoint i j (p j) h (hσ j)).symm)

end IdentifiableVAE
