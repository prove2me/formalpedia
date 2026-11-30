-- Prove2me | solution 1 for ContentStyle.alignMaxEnt_global_minimum
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T20:08:09.405644+00:00
-- url     : https://prove2.me/submissions/b91959a3-f16a-4307-8421-718de616dba7

import Mathlib
import Definitions.hex_bd.hex_91.Def_ContentStyle_Basic

open MeasureTheory
open scoped ContDiff

namespace ContentStyle

theorem _root_.solution {nc ns d : ℕ} (hnc : 1 ≤ nc) (hns : 1 ≤ ns)
    (C : Set (Fin nc → ℝ)) (S : Set (Fin ns → ℝ)) (hZ : IsLatentSpace C S)
    (M : LatentModel nc ns) (f : Latent nc ns → Obs d)
    (hM : IsAugModel C S M) (hi : CondI C S f) (hii : CondII C S M) (hiii : CondIII S M) :
    (∀ g : Obs d → (Fin nc → ℝ), Set.MapsTo g (f '' (C ×ˢ S)) (cube nc) →
      0 ≤ alignMaxEntLoss C S M f g) ∧
    ∃ dm : (Fin nc → ℝ) → (Fin nc → ℝ), Measurable dm ∧ Set.MapsTo dm C (cube nc) ∧
      alignMaxEntLoss C S M f (fun x => dm (Function.invFunOn f (C ×ˢ S) x).1) = 0 := by
  classical
  have hmass : IsProbabilityMeasure (latentLaw C S M) := by
    constructor
    simpa [latentLaw, withDensity_apply _ MeasurableSet.univ] using hM.2.2.1
  have hvol : volume (cube nc) = 1 := by
    simp [cube, volume_pi_pi, Real.volume_Ioo]
  have hopen : IsOpen (cube nc) := isOpen_set_pi Set.finite_univ (fun i _ => isOpen_Ioo)
  have hunif : diffEntropy (volume.restrict (cube nc)) = 0 := by
    rw [diffEntropy, if_pos Measure.absolutelyContinuous_restrict]
    have hz : (fun x => Real.negMulLog (((volume.restrict (cube nc)).rnDeriv volume x).toReal))
        =ᵐ[volume] 0 := by
      filter_upwards [Measure.rnDeriv_restrict_self volume hopen.measurableSet] with x hx
      by_cases h : x ∈ cube nc <;> simp [hx,Set.indicator,h]
    have hp : (∫⁻ x, ENNReal.ofReal (Real.negMulLog (((volume.restrict (cube nc)).rnDeriv volume x).toReal))) = 0 :=
      lintegral_eq_zero_of_ae_eq_zero (by filter_upwards [hz] with x hx; simpa using congrArg ENNReal.ofReal hx)
    have hn : (∫⁻ x, ENNReal.ofReal (-Real.negMulLog (((volume.restrict (cube nc)).rnDeriv volume x).toReal))) = 0 :=
      lintegral_eq_zero_of_ae_eq_zero (by filter_upwards [hz] with x hx; simpa using congrArg (fun a : ℝ => ENNReal.ofReal (-a)) hx)
    simp [hp,hn]
  have hae : ∀ᵐ z ∂(latentLaw C S M), z ∈ C ×ˢ S :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hZ.1.measurableSet)
  have entropy (μ : Measure (Fin nc → ℝ)) [IsProbabilityMeasure μ]
      (hs : ∀ᵐ x ∂μ, x ∈ cube nc) : diffEntropy μ ≤ 0 := by
    unfold diffEntropy
    split_ifs with hac
    · apply EReal.sub_nonpos.mpr
      apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      let r := μ.rnDeriv volume
      let e := fun x => Real.negMulLog (r x).toReal
      let b := (cube nc).indicator (fun _ => (1 : ENNReal))
      have hb : Measurable b := measurable_const.indicator hopen.measurableSet
      have hr : Measurable r := Measure.measurable_rnDeriv _ _
      have he : Measurable e := Real.continuous_negMulLog.measurable.comp hr.ennreal_toReal
      have hpoint : ∀ᵐ x ∂volume, ENNReal.ofReal (e x) + r x ≤ b x + ENNReal.ofReal (-e x) := by
        filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae volume hs, μ.rnDeriv_lt_top volume] with x hx hf
        by_cases h : x ∈ cube nc
        · rw [show b x = 1 from Set.indicator_of_mem h _, ← ENNReal.ofReal_toReal (show r x ≠ ⊤ from hf.ne)]
          have ht : e x ≤ 1 - (r x).toReal := Real.negMulLog_le_one_sub_self ENNReal.toReal_nonneg
          by_cases hpos : 0 ≤ e x
          · rw [← ENNReal.ofReal_add hpos ENNReal.toReal_nonneg]
            exact (ENNReal.ofReal_le_ofReal (show e x + (r x).toReal ≤ 1 by linarith)).trans (by simp)
          · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hpos), zero_add, ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_add zero_le_one (neg_nonneg.mpr (le_of_not_ge hpos))]
            exact ENNReal.ofReal_le_ofReal (by linarith)
        · have hz : r x = 0 := not_ne_iff.mp (fun hn => h (hx hn))
          simp [e, b, hz, h]
      have hh := lintegral_mono_ae hpoint
      rw [lintegral_add_left (show Measurable (fun x => ENNReal.ofReal (e x)) from ENNReal.measurable_ofReal.comp he), lintegral_add_left hb] at hh
      have hi : ∫⁻ x, b x = 1 := by simp [b, lintegral_indicator hopen.measurableSet, hvol]
      rw [hi, show (∫⁻ x, r x) = μ Set.univ from Measure.lintegral_rnDeriv hac, measure_univ, add_comm (1 : ENNReal)] at hh
      exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hh
    · exact bot_le
  constructor
  · intro g hg
    unfold alignMaxEntLoss
    split_ifs with hm
    · have hs : ∀ᵐ x ∂(latentLaw C S M).map (fun z => g (f z)), x ∈ cube nc := by
        apply (ae_map_iff hm hopen.measurableSet).mpr
        filter_upwards [hae] with z hz using hg ⟨z,hz,rfl⟩
      letI := Measure.isProbabilityMeasure_map hm
      have h := entropy _ hs
      exact (EReal.sub_nonneg (Or.inr (ne_top_of_le_ne_top (by simp) h)) (Or.inl (by simp))).mpr
        (h.trans (EReal.coe_ennreal_nonneg _))
    · simp
  · let i : Fin nc := ⟨0,hnc⟩
    let coord := fun z : Latent nc ns => z.1 i
    have mc : Measurable coord := (measurable_pi_apply i).comp measurable_fst
    let μ := (latentLaw C S M).map coord
    haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map mc.aemeasurable
    have ac : latentLaw C S M ≪ volume :=
      (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
    have qc : Measure.QuasiMeasurePreserving coord volume volume :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin nc => (volume : Measure ℝ)) i).comp
        Measure.quasiMeasurePreserving_fst
    have hac : μ ≪ volume := (ac.map mc).trans qc.absolutelyContinuous
    have transport : ∃ T : ℝ → unitInterval, Measurable T ∧ μ.map T = volume := open ProbabilityTheory Filter Topology in by
      have hf : Integrable (fun t => ((μ.rnDeriv volume t).toReal)) volume :=
        Measure.integrable_toReal_rnDeriv
      have primitive (x : ℝ) :
          cdf μ x = cdf μ 0 + ∫ t in (0 : ℝ)..x, ((μ.rnDeriv volume t).toReal) := by
        rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
          Measure.setIntegral_toReal_rnDeriv hac, Measure.setIntegral_toReal_rnDeriv hac,
          cdf_eq_real, cdf_eq_real]
        ring
      have hF : Continuous (cdf μ) := by
        rw [show (cdf μ : ℝ → ℝ) = _ from funext primitive]
        exact continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) 0)
      let U := (volume : Measure ℝ).restrict (Set.Icc 0 1)
      have pushCDF : μ.map (cdf μ) = U := by
        dsimp [U]
        apply Measure.ext_of_Iic
        intro t
        rw [Measure.map_apply (monotone_cdf _).measurable measurableSet_Iic,
          Measure.restrict_apply measurableSet_Iic]
        let F : ℝ → ℝ := cdf μ
        change μ (F ⁻¹' Set.Iic t) = _
        have hc : Continuous F := hF
        have hm : Monotone F := monotone_cdf _
        rw [show Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min t 1) by
          ext x
          simp [and_left_comm, and_comm, and_assoc], Real.volume_Icc, sub_zero]
        by_cases ht : 1 ≤ t
        · rw [min_eq_right ht, show F ⁻¹' Set.Iic t = Set.univ from
              Set.eq_univ_of_forall (fun x => (cdf_le_one _ x).trans ht)]
          simp
        rw [min_eq_left (le_of_not_ge ht)]
        let S := F ⁻¹' Set.Iic t
        obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt (lt_of_not_ge ht)).exists
        have hbd : BddAbove S := ⟨b, fun x hx => le_of_not_gt fun h =>
          (not_lt_of_ge (show F x ≤ t from hx)) (hb.trans_le (hm h.le))⟩
        rcases S.eq_empty_or_nonempty with he | hn
        · have hnpos : t ≤ 0 := by
            by_contra! hp
            obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually_lt_const hp).exists
            have haS : a ∈ S := ha.le
            simpa [he] using haS
          change μ S = _
          simp [he, hnpos]
        have hmax : sSup S ∈ S := (isLUB_csSup hn hbd).mem_of_isClosed hn (isClosed_Iic.preimage hc)
        have hs : S = Set.Iic (sSup S) := Set.ext fun x =>
          ⟨fun hx => le_csSup hbd hx, fun hx => (hm hx).trans hmax⟩
        have heq : F (sSup S) = t := by
          apply le_antisymm hmax
          by_contra! h
          have hnhood := hc.continuousAt.eventually_lt_const h
          have hright : ∀ᶠ x in nhdsWithin (sSup S) (Set.Ioi (sSup S)), sSup S < x := self_mem_nhdsWithin
          have hevent : ∀ᶠ x in nhdsWithin (sSup S) (Set.Ioi (sSup S)), F x < t :=
            nhdsWithin_le_nhds hnhood
          obtain ⟨x, hlt, hx⟩ := (Filter.Eventually.and hright hevent).exists
          exact hlt.not_ge (le_csSup hbd (show x ∈ S from hx.le))
        change μ S = _
        rw [hs, ← ofReal_cdf, ← heq]
      let T (x : ℝ) : unitInterval := ⟨cdf μ x, cdf_nonneg _ _, cdf_le_one _ _⟩
      have mT : Measurable T := (monotone_cdf μ).measurable.subtype_mk
      refine ⟨T, mT, unitInterval.measurableEmbedding_coe.map_injective ?_⟩
      rw [Measure.map_map measurable_subtype_coe mT, unitInterval.measurePreserving_coe.map_eq]
      exact pushCDF
    obtain ⟨T,mT,hT⟩ := transport
    let ν := (volume : Measure (Fin nc → ℝ)).restrict (cube nc)
    haveI : IsProbabilityMeasure ν := ⟨by simp [ν,hvol]⟩
    obtain ⟨F,mF,hF⟩ := ν.exists_measurable_map_eq
    let fix := (cube nc).piecewise id (fun _ _ => (1/2 : ℝ))
    have mfix : Measurable fix := measurable_id.piecewise hopen.measurableSet measurable_const
    let dm : (Fin nc → ℝ) → (Fin nc → ℝ) := fix ∘ F ∘ T ∘ Function.eval i
    have md : Measurable dm := mfix.comp (mF.comp (mT.comp (measurable_pi_apply i)))
    refine ⟨dm, md, ?_, ?_⟩
    · intro x _
      by_cases h : F (T (x i)) ∈ cube nc
      · simpa [dm,fix,h] using h
      · change fix (F (T (x i))) ∈ cube nc
        rw [show fix (F (T (x i))) = (fun _ => 1/2) from Set.piecewise_eq_of_notMem _ _ _ h]
        intro j _
        constructor <;> norm_num
    · have hfix : ν.map fix = ν := by
        conv_rhs => rw [← Measure.map_id (μ := ν)]
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem (μ := volume) hopen.measurableSet] with x hx
        simp [fix,hx]
      have hmap : (latentLaw C S M).map (fun z => dm z.1) = ν := by
        calc
          _ = (((μ.map T).map F).map fix) := by
            simp only [μ,Measure.map_map,mT,mF,mfix,mc,Measurable.comp]
            rw [Measure.map_map mfix (mF.comp (mT.comp mc))]
            rfl
          _ = ν := by rw [hT,hF,hfix]
      let k := Function.invFunOn f (C ×ˢ S)
      have eqae : (fun z => dm (k (f z)).1) =ᵐ[latentLaw C S M] (fun z => dm z.1) := by
        filter_upwards [hae] with z hz
        simp [k, hi.2.1.leftInvOn_invFunOn hz]
      have hm := (md.comp measurable_fst).aemeasurable.congr eqae.symm
      unfold alignMaxEntLoss
      rw [if_pos hm, Measure.map_congr eqae, hmap, hunif, sub_zero]
      suffices H : pairLIntegral C S M (fun w => ENNReal.ofReal
          (sqDist (dm (k (f w.1)).1) (dm (k (f w.2)).1))) = 0 from EReal.coe_ennreal_eq_zero.mpr H
      unfold pairLIntegral
      apply Finset.sum_eq_zero
      intro A _
      apply mul_eq_zero_of_right
      apply setLIntegral_eq_zero hZ.1.measurableSet
      intro z hz
      apply mul_eq_zero_of_right
      apply lintegral_eq_zero_of_ae_eq_zero
      apply Filter.Eventually.of_forall
      intro t
      by_cases ht : merge A z.2 t ∈ S
      · have hz' : (z.1,merge A z.2 t) ∈ C ×ˢ S := ⟨hz.1,ht⟩
        simp [k,hi.2.1.leftInvOn_invFunOn hz, hi.2.1.leftInvOn_invFunOn hz',sqDist]
      · simp [(hM.2.2.2.2.2 A).2.2.2 z.2 hz.2 t ht]

end ContentStyle
