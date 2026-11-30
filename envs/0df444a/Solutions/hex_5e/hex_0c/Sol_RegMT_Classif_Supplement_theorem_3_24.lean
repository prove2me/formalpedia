-- Prove2me | solution 1 for RegMT.Classif.Supplement.theorem_3_24
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:29:16.924393+00:00
-- url     : https://prove2.me/submissions/71f2eec4-5c84-4977-a188-ef9b8565e247

import Mathlib
import Definitions.hex_47.hex_96.Def_RegMT_Classif_Supplement_RKHS

open scoped ENNReal

open RegMT
open RegMT.Classif
open RegMT.Classif.Supplement

theorem solution {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (X : Set V) (hX : MeasurableSet X) (R : RKHSData X H)
    (g : ℝ → ℝ) (hcalm : KernelCalm R g) {N : ℕ} (hN : 0 < N) (x : Fin N → X)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (∀ (Y : Set ℝ), MeasurableSet Y → ∀ y : Fin N → Y,
      ∀ ell : ℝ → ℝ → ℝ, Measurable (Function.uncurry ell) → (∀ s t, 0 ≤ ell s t) →
      (⨅ h : H, originalReg R Y (fun i => (x i : V)) (fun i => (y i : ℝ)) ell ρ h) ≤
        ⨅ h : H, liftedReg (fun i => R.feature (x i)) (fun i => (y i : ℝ)) Y ell
          (Real.sqrt 2 * g ρ) h) ∧
    (∀ y : Fin N → Bool, ∀ ell : ℝ → Bool → ℝ,
      Measurable (Function.uncurry ell) → (∀ s t, 0 ≤ ell s t) → ∀ κ : ℝ, 0 < κ →
      (⨅ h : H, originalClass R (fun i => (x i : V)) y ell κ ρ h) ≤
        ⨅ h : H, liftedClass (fun i => R.feature (x i)) y ell κ (g ρ) h) := by
          classical
          obtain ⟨hg0, hgnn, hconc, hsmooth, hderiv, hker⟩ := hcalm
          have hdiff : ∀ s, 0 ≤ s → DifferentiableWithinAt ℝ g (Set.Ici 0) s := fun s hs =>
            (hsmooth.differentiableOn (by simp)) s (Set.mem_Ici.2 hs)
          have htan : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t →
              g t ≤ g s + derivWithin g (Set.Ici 0) s * (t - s) := by
            intro s hs t ht
            rcases lt_trichotomy t s with hts | rfl | hst
            · have := hconc.derivWithin_le_slope (Set.mem_Ici.2 ht) (Set.mem_Ici.2 hs) hts (hdiff s hs)
              rw [slope_def_field, le_div_iff₀ (by linarith)] at this
              nlinarith
            · simp
            · have := hconc.slope_le_derivWithin (Set.mem_Ici.2 hs) (Set.mem_Ici.2 ht) hst (hdiff s hs)
              rw [slope_def_field, div_le_iff₀ (by linarith)] at this
              linarith
          have hgap : ∀ t s, 0 ≤ t → t ≤ s → g t + (s - t) ≤ g s := by
            intro t s ht hts
            have h1 := htan s (ht.trans hts) t ht
            have h2 := hderiv s (ht.trans hts)
            nlinarith
          have hΦ : ∀ a b : X, ‖R.feature a - R.feature b‖ ≤ g ‖(a : V) - b‖ := by
            intro a b
            have hsq : ‖R.feature a - R.feature b‖ ^ 2 =
                R.kernel a a - 2 * R.kernel a b + R.kernel b b := by
              rw [R.rkhs.1, R.rkhs.1, R.rkhs.1, norm_sub_sq_real, real_inner_self_eq_norm_sq,
                real_inner_self_eq_norm_sq]
            calc ‖R.feature a - R.feature b‖ = Real.sqrt (‖R.feature a - R.feature b‖ ^ 2) :=
                  (Real.sqrt_sq (norm_nonneg _)).symm
              _ = _ := by rw [hsq]
              _ ≤ _ := hker a b
          set c0 := derivWithin g (Set.Ici 0) 0 with hc0
          have hlip : LipschitzWith (Real.toNNReal c0) R.feature := by
            refine LipschitzWith.of_dist_le_mul fun a b => ?_
            rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
            have h1 := htan 0 le_rfl _ (norm_nonneg ((a : V) - b))
            have h2 := hderiv 0 le_rfl
            rw [Real.coe_toNNReal _ (by linarith)]
            calc _ ≤ _ := hΦ a b
              _ ≤ _ := h1
              _ = _ := by rw [hg0]; ring
          have hfcont : ContinuousOn (featureOn R) X := by
            rw [continuousOn_iff_continuous_domRestrict]
            have : X.domRestrict (featureOn R) = R.feature := by
              funext a; simp [Set.domRestrict, featureOn, a.2]
            rw [this]; exact hlip.continuous
          have hfmeas : Measurable (featureOn R) := by
            have : featureOn R = X.piecewise (featureOn R) (fun _ => (0 : H)) := by
              funext v; by_cases hv : v ∈ X <;> simp [Set.piecewise, hv, featureOn]
            rw [this]
            exact hfcont.measurable_piecewise continuousOn_const hX
          have hfX : ∀ v (hv : v ∈ X), featureOn R v = R.feature ⟨v, hv⟩ := by
            intro v hv; simp [featureOn, hv]
          refine ⟨?_, ?_⟩
          · intro Y hY y ell hell hellnn
            set T : HP V → HP H := fun z => WithLp.toLp 2 (featureOn R z.ofLp.1, z.ofLp.2) with hT_def
            have hc1 : Continuous (fun z : HP V => z.ofLp.1) :=
              continuous_fst.comp (WithLp.prod_continuous_ofLp 2 V ℝ)
            have hc2 : Continuous (fun z : HP V => z.ofLp.2) :=
              continuous_snd.comp (WithLp.prod_continuous_ofLp 2 V ℝ)
            have hc2H : Continuous (fun z : HP H => z.ofLp.2) :=
              continuous_snd.comp (WithLp.prod_continuous_ofLp 2 H ℝ)
            have hc1H : Continuous (fun z : HP H => z.ofLp.1) :=
              continuous_fst.comp (WithLp.prod_continuous_ofLp 2 H ℝ)
            have hT : Measurable T := by
              have : Measurable (fun z : HP V => (featureOn R z.ofLp.1, z.ofLp.2)) :=
                (hfmeas.comp hc1.measurable).prodMk hc2.measurable
              exact (WithLp.prod_continuous_toLp 2 H ℝ).measurable.comp this
            set SX : Set (HP V) := {z | z.ofLp.1 ∈ X} with hSX_def
            have hSX : MeasurableSet SX := hc1.measurable hX
            have hTs : ∀ i, T (pairSample (fun i => (x i : V)) (fun i => (y i : ℝ)) i) =
                pairSample (fun i => R.feature (x i)) (fun i => (y i : ℝ)) i := by
              intro i; simp [T, pairSample, hfX _ (x i).2]
            have hmapE : MeasureTheory.Measure.map T (WassersteinDRO.Duality.empiricalDistribution
                (pairSample (fun i => (x i : V)) (fun i => (y i : ℝ)))) =
                WassersteinDRO.Duality.empiricalDistribution
                  (pairSample (fun i => R.feature (x i)) (fun i => (y i : ℝ))) := by
              ext s hs
              rw [MeasureTheory.Measure.map_apply hT hs]
              simp only [WassersteinDRO.Duality.empiricalDistribution, MeasureTheory.Measure.smul_apply,
                MeasureTheory.Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [MeasureTheory.Measure.dirac_apply' _ (hT hs), MeasureTheory.Measure.dirac_apply' _ hs]
              simp only [Set.indicator, Set.mem_preimage, hTs, Pi.one_apply]
            have hEX : ∀ᵐ z ∂(WassersteinDRO.Duality.empiricalDistribution
                (pairSample (fun i => (x i : V)) (fun i => (y i : ℝ)))), z ∈ SX := by
              rw [MeasureTheory.ae_iff]
              show (WassersteinDRO.Duality.empiricalDistribution
                (pairSample (fun i => (x i : V)) (fun i => (y i : ℝ)))) SXᶜ = 0
              simp only [WassersteinDRO.Duality.empiricalDistribution, MeasureTheory.Measure.smul_apply,
                MeasureTheory.Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
              rw [Finset.sum_eq_zero fun i _ => ?_, mul_zero]
              rw [MeasureTheory.Measure.dirac_apply' _ hSX.compl]
              simp [pairSample, SX, (x i).2]
            have hf' : ∀ h : H, Measurable
                (fun z : HP H => ENNReal.ofReal (ell (inner ℝ h z.ofLp.1) z.ofLp.2)) := by
              intro h
              have hm : Measurable (fun z : HP H => (inner ℝ h z.ofLp.1, z.ofLp.2)) :=
                ((continuous_const.inner hc1H).measurable).prodMk hc2H.measurable
              exact ENNReal.measurable_ofReal.comp (hell.comp hm)
            have hS : MeasurableSet (jointSupport (Set.univ : Set H) Y) := by
              show MeasurableSet ({z : HP H | z.ofLp.1 ∈ Set.univ} ∩ {z | z.ofLp.2 ∈ Y})
              exact (hc1H.measurable MeasurableSet.univ).inter (hc2H.measurable hY)
            set cρ := derivWithin g (Set.Ici 0) ρ with hcρ
            have hcρ1 := hderiv ρ hρ
            have hA : 0 ≤ g ρ - cρ * ρ := by
              have := htan ρ hρ 0 le_rfl; rw [hg0] at this; linarith
            have hA2 : 0 ≤ √2 * (g ρ - cρ * ρ) := mul_nonneg (Real.sqrt_nonneg 2) hA
            have hc2 : 0 ≤ √2 * cρ := mul_nonneg (Real.sqrt_nonneg 2) (by linarith)
            have hpt : ∀ a b : HP V, a ∈ SX → b ∈ SX → ENNReal.ofReal ‖T a - T b‖ ≤
                ENNReal.ofReal (√2 * (g ρ - cρ * ρ)) + ENNReal.ofReal (√2 * cρ) *
                  ENNReal.ofReal ‖a - b‖ := by
              intro a b ha hb
              have ha' : a.fst ∈ X := ha
              have hb' : b.fst ∈ X := hb
              rw [← ENNReal.ofReal_mul hc2,
                ← ENNReal.ofReal_add hA2 (mul_nonneg hc2 (norm_nonneg _))]
              apply ENNReal.ofReal_le_ofReal
              have hd := WithLp.prod_norm_sq_eq_of_L2 (a - b)
              have hTd := WithLp.prod_norm_sq_eq_of_L2 (T a - T b)
              rw [WithLp.sub_fst, WithLp.sub_snd] at hd hTd
              have hTa1 : (T a).fst = R.feature ⟨a.fst, ha'⟩ := hfX _ ha'
              have hTb1 : (T b).fst = R.feature ⟨b.fst, hb'⟩ := hfX _ hb'
              have hTa2 : (T a).snd = a.snd := rfl
              have hTb2 : (T b).snd = b.snd := rfl
              rw [hTa1, hTb1, hTa2, hTb2] at hTd
              set d := ‖a - b‖ with hd_def
              set u := ‖a.fst - b.fst‖ with hu_def
              set v := ‖a.snd - b.snd‖ with hv_def
              have hu : ‖R.feature ⟨a.fst, ha'⟩ - R.feature ⟨b.fst, hb'⟩‖ ≤ g u := hΦ _ _
              have hu0 : 0 ≤ u := norm_nonneg _
              have hv0 : 0 ≤ v := norm_nonneg _
              have hd0 : 0 ≤ d := norm_nonneg _
              have hud : u ≤ d := by nlinarith
              have hvd : v ≤ d := by nlinarith
              have hgud : g u ≤ g d := by have := hgap u d hu0 hud; linarith
              have hdg : d ≤ g d := by have := hgap 0 d le_rfl hd0; rw [hg0] at this; linarith
              have hgd := htan ρ hρ d hd0
              have hG0 := norm_nonneg (R.feature ⟨a.fst, ha'⟩ - R.feature ⟨b.fst, hb'⟩)
              have hsq : ‖T a - T b‖ ^ 2 ≤ (√2 * g d) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by norm_num), hTd]; nlinarith
              have hle : ‖T a - T b‖ ≤ √2 * g d :=
                le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg 2) (hgnn d hd0)) hsq
              nlinarith [Real.sqrt_nonneg 2]
            refine iInf_mono fun h => ?_
            unfold originalReg liftedReg normRisk
            refine iSup₂_le fun Q hQ => ?_
            obtain ⟨hQ1, hQ2, hQ3⟩ := hQ
            have hQae : ∀ᵐ z ∂Q, z ∈ SX := by
              rw [MeasureTheory.ae_iff]
              exact MeasureTheory.measure_mono_null (fun z hz (hz' : z ∈ jointSupport X Y) => hz hz'.1) hQ2
            refine le_iSup₂_of_le (Q.map T) ⟨?_, ?_, ?_⟩ ?_
            · rw [MeasureTheory.Measure.map_apply hT MeasurableSet.univ]; simpa using hQ1
            · rw [MeasureTheory.Measure.map_apply hT hS.compl]
              exact MeasureTheory.measure_mono_null
                (fun z hz (hz' : z ∈ jointSupport X Y) => hz ⟨trivial, hz'.2⟩) hQ2
            · have hW := hQ3
              simp only [WassersteinDRO.Duality.wassersteinDistance] at hW ⊢
              rw [show (1:ℝ) / 1 = 1 by norm_num, ENNReal.rpow_one] at hW ⊢
              simp only [Real.rpow_one] at hW ⊢
              have hlim : Filter.Tendsto (fun r => ENNReal.ofReal (√2 * ((g ρ - cρ * ρ) + cρ * r)))
                  (nhdsWithin ρ (Set.Ioi ρ)) (nhds (ENNReal.ofReal (√2 * g ρ))) := by
                have : √2 * g ρ = √2 * ((g ρ - cρ * ρ) + cρ * ρ) := by ring
                rw [this]
                exact (ENNReal.tendsto_ofReal ((by fun_prop :
                  Continuous fun r => √2 * ((g ρ - cρ * ρ) + cρ * r)).tendsto ρ)).mono_left
                  nhdsWithin_le_nhds
              refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r (hr : ρ < r) => ?_)
              obtain ⟨π, hπ⟩ := iInf_lt_iff.1
                (hW.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hr))
              obtain ⟨⟨h1, h2⟩, hπ⟩ := iInf_lt_iff.1 hπ
              refine (iInf₂_le (π.map (Prod.map T T)) ⟨?_, ?_⟩).trans ?_
              · have hπ1 : π Set.univ = 1 := by
                  have : (π.map Prod.fst) Set.univ = 1 := by rw [h1]; exact hQ1
                  rwa [MeasureTheory.Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at this
                have hae1 : ∀ᵐ p ∂π, p.1 ∈ SX := by
                  have := hQae; rw [← h1] at this
                  exact (MeasureTheory.ae_map_iff (p := fun z => z ∈ SX) measurable_fst.aemeasurable hSX).1 this
                have hae2 : ∀ᵐ p ∂π, p.2 ∈ SX := by
                  have := hEX; rw [← h2] at this
                  exact (MeasureTheory.ae_map_iff (p := fun z => z ∈ SX) measurable_snd.aemeasurable hSX).1 this
                calc ∫⁻ p, ENNReal.ofReal ‖p.1 - p.2‖ ∂(π.map (Prod.map T T))
                    ≤ ∫⁻ p, ENNReal.ofReal ‖(Prod.map T T p).1 - (Prod.map T T p).2‖ ∂π :=
                      MeasureTheory.lintegral_map_le _ _
                  _ ≤ ∫⁻ p, (ENNReal.ofReal (√2 * (g ρ - cρ * ρ)) + ENNReal.ofReal (√2 * cρ) *
                        ENNReal.ofReal ‖p.1 - p.2‖) ∂π := by
                      refine MeasureTheory.lintegral_mono_ae ?_
                      filter_upwards [hae1, hae2] with p hp1 hp2
                      exact hpt p.1 p.2 hp1 hp2
                  _ = ENNReal.ofReal (√2 * (g ρ - cρ * ρ)) + ENNReal.ofReal (√2 * cρ) *
                        ∫⁻ p, ENNReal.ofReal ‖p.1 - p.2‖ ∂π := by
                      rw [MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const, hπ1, mul_one,
                        MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  _ ≤ ENNReal.ofReal (√2 * (g ρ - cρ * ρ)) + ENNReal.ofReal (√2 * cρ) *
                        ENNReal.ofReal r := by gcongr
                  _ = ENNReal.ofReal (√2 * ((g ρ - cρ * ρ) + cρ * r)) := by
                      rw [← ENNReal.ofReal_mul hc2,
                        ← ENNReal.ofReal_add hA2 (mul_nonneg hc2 (by linarith))]
                      ring_nf
              · rw [MeasureTheory.Measure.map_map measurable_fst (hT.prodMap hT),
                  show (Prod.fst ∘ Prod.map T T) = T ∘ Prod.fst from rfl,
                  ← MeasureTheory.Measure.map_map hT measurable_fst, h1]
              · rw [MeasureTheory.Measure.map_map measurable_snd (hT.prodMap hT),
                  show (Prod.snd ∘ Prod.map T T) = T ∘ Prod.snd from rfl,
                  ← MeasureTheory.Measure.map_map hT measurable_snd, h2, hmapE]
            · unfold expected
              rw [MeasureTheory.lintegral_map (hf' h) hT]
          · intro y ell hell hellnn κ hκ
            set T : V × Bool → H × Bool := fun z => (featureOn R z.1, z.2) with hT_def
            have hT : Measurable T := (hfmeas.comp measurable_fst).prodMk measurable_snd
            set SX : Set (V × Bool) := X ×ˢ (Set.univ : Set Bool) with hSX_def
            have hSX : MeasurableSet SX := hX.prod MeasurableSet.univ
            have hTs : ∀ i, T ((x i : V), y i) = (R.feature (x i), y i) := by
              intro i; simp [T, hfX _ (x i).2]
            have hmapE : MeasureTheory.Measure.map T (DRLogReg.Reformulation.empirical
                (fun i => (x i : V)) y) =
                DRLogReg.Reformulation.empirical (fun i => R.feature (x i)) y := by
              ext s hs
              rw [MeasureTheory.Measure.map_apply hT hs]
              simp only [DRLogReg.Reformulation.empirical, MeasureTheory.Measure.smul_apply,
                MeasureTheory.Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [MeasureTheory.Measure.dirac_apply' _ (hT hs), MeasureTheory.Measure.dirac_apply' _ hs]
              simp only [Set.indicator, Set.mem_preimage, hTs, Pi.one_apply]
            have hEX : ∀ᵐ z ∂(DRLogReg.Reformulation.empirical (fun i => (x i : V)) y), z ∈ SX := by
              rw [MeasureTheory.ae_iff]
              show (DRLogReg.Reformulation.empirical (fun i => (x i : V)) y) SXᶜ = 0
              simp only [DRLogReg.Reformulation.empirical, MeasureTheory.Measure.smul_apply,
                MeasureTheory.Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
              rw [Finset.sum_eq_zero fun i _ => ?_, mul_zero]
              rw [MeasureTheory.Measure.dirac_apply' _ hSX.compl]
              simp [SX, (x i).2]
            have hf' : ∀ h : H, Measurable
                (fun z : H × Bool => ENNReal.ofReal (ell (inner ℝ h z.1) z.2)) := by
              intro h
              have hm : Measurable (fun z : H × Bool => (inner ℝ h z.1, z.2)) :=
                (((continuous_const.inner continuous_id).measurable).comp measurable_fst).prodMk
                  measurable_snd
              exact ENNReal.measurable_ofReal.comp (hell.comp hm)
            set cρ := derivWithin g (Set.Ici 0) ρ with hcρ
            have hcρ1 := hderiv ρ hρ
            have hA : 0 ≤ g ρ - cρ * ρ := by
              have := htan ρ hρ 0 le_rfl; rw [hg0] at this; linarith
            have hc2 : 0 ≤ cρ := by linarith
            have hfld0 : ∀ a b : V × Bool, 0 ≤ DRLogReg.Reformulation.featureLabelDist κ a b := by
              intro a b
              unfold DRLogReg.Reformulation.featureLabelDist
              have := norm_nonneg (a.1 - b.1)
              have : 0 ≤ κ * |DRLogReg.Reformulation.sgn a.2 - DRLogReg.Reformulation.sgn b.2| / 2 := by
                positivity
              linarith
            have hpt : ∀ a b : V × Bool, a ∈ SX → b ∈ SX →
                ENNReal.ofReal (DRLogReg.Reformulation.featureLabelDist κ (T a) (T b)) ≤
                ENNReal.ofReal (g ρ - cρ * ρ) + ENNReal.ofReal cρ *
                  ENNReal.ofReal (DRLogReg.Reformulation.featureLabelDist κ a b) := by
              intro a b ha hb
              have ha' : a.1 ∈ X := ha.1
              have hb' : b.1 ∈ X := hb.1
              rw [← ENNReal.ofReal_mul hc2,
                ← ENNReal.ofReal_add hA (mul_nonneg hc2 (hfld0 a b))]
              apply ENNReal.ofReal_le_ofReal
              have hTa1 : (T a).1 = R.feature ⟨a.1, ha'⟩ := hfX _ ha'
              have hTb1 : (T b).1 = R.feature ⟨b.1, hb'⟩ := hfX _ hb'
              unfold DRLogReg.Reformulation.featureLabelDist
              rw [hTa1, hTb1]
              have hTa2 : (T a).2 = a.2 := rfl
              have hTb2 : (T b).2 = b.2 := rfl
              rw [hTa2, hTb2]
              set L := κ * |DRLogReg.Reformulation.sgn a.2 - DRLogReg.Reformulation.sgn b.2| / 2
              have hL : 0 ≤ L := by positivity
              set u := ‖a.1 - b.1‖ with hu_def
              have hu : ‖R.feature ⟨a.1, ha'⟩ - R.feature ⟨b.1, hb'⟩‖ ≤ g u := hΦ _ _
              have hu0 : 0 ≤ u := norm_nonneg _
              have h1 := hgap u (u + L) hu0 (by linarith)
              have h2 := htan ρ hρ (u + L) (by linarith)
              nlinarith
            refine iInf_mono fun h => ?_
            unfold originalClass liftedClass classRisk
            refine iSup₂_le fun Q hQ => iSup_le fun hQX => ?_
            obtain ⟨hQP, hQ3⟩ := hQ
            have hQae : ∀ᵐ z ∂Q, z ∈ SX := by
              rw [MeasureTheory.ae_iff]
              exact hQX
            have hQ1 : Q Set.univ = 1 := MeasureTheory.measure_univ
            refine le_iSup₂_of_le (Q.map T) ⟨MeasureTheory.Measure.isProbabilityMeasure_map hT.aemeasurable, ?_⟩
              (le_iSup_of_le (by simp only [Set.univ_prod_univ, Set.compl_univ, MeasureTheory.measure_empty]) ?_)
            · have hW := hQ3
              unfold DRLogReg.Reformulation.wasserstein at hW ⊢
              have hlim : Filter.Tendsto (fun r => ENNReal.ofReal ((g ρ - cρ * ρ) + cρ * r))
                  (nhdsWithin ρ (Set.Ioi ρ)) (nhds (ENNReal.ofReal (g ρ))) := by
                have : g ρ = (g ρ - cρ * ρ) + cρ * ρ := by ring
                conv => rhs; rw [this]
                exact (ENNReal.tendsto_ofReal ((by fun_prop :
                  Continuous fun r => (g ρ - cρ * ρ) + cρ * r).tendsto ρ)).mono_left
                  nhdsWithin_le_nhds
              refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r (hr : ρ < r) => ?_)
              obtain ⟨π, hπ⟩ := iInf_lt_iff.1
                (hW.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hr))
              obtain ⟨hπP, hπ⟩ := iInf_lt_iff.1 hπ
              obtain ⟨h1, hπ⟩ := iInf_lt_iff.1 hπ
              obtain ⟨h2, hπ⟩ := iInf_lt_iff.1 hπ
              have hm1 : (π.map (Prod.map T T)).map Prod.fst = Q.map T := by
                rw [MeasureTheory.Measure.map_map measurable_fst (hT.prodMap hT),
                  show (Prod.fst ∘ Prod.map T T) = T ∘ Prod.fst from rfl,
                  ← MeasureTheory.Measure.map_map hT measurable_fst, h1]
              have hm2 : (π.map (Prod.map T T)).map Prod.snd =
                  DRLogReg.Reformulation.empirical (fun i => R.feature (x i)) y := by
                rw [MeasureTheory.Measure.map_map measurable_snd (hT.prodMap hT),
                  show (Prod.snd ∘ Prod.map T T) = T ∘ Prod.snd from rfl,
                  ← MeasureTheory.Measure.map_map hT measurable_snd, h2, hmapE]
              have hPP : MeasureTheory.IsProbabilityMeasure (π.map (Prod.map T T)) :=
                MeasureTheory.Measure.isProbabilityMeasure_map (hT.prodMap hT).aemeasurable
              refine (iInf_le_of_le (π.map (Prod.map T T)) (iInf_le_of_le hPP
                (iInf_le_of_le hm1 (iInf_le_of_le hm2 le_rfl)))).trans ?_
              have hπ1 : π Set.univ = 1 := MeasureTheory.measure_univ
              have hae1 : ∀ᵐ p ∂π, p.1 ∈ SX := by
                have := hQae; rw [← h1] at this
                exact (MeasureTheory.ae_map_iff (p := fun z => z ∈ SX)
                  measurable_fst.aemeasurable hSX).1 this
              have hae2 : ∀ᵐ p ∂π, p.2 ∈ SX := by
                have := hEX; rw [← h2] at this
                exact (MeasureTheory.ae_map_iff (p := fun z => z ∈ SX)
                  measurable_snd.aemeasurable hSX).1 this
              calc ∫⁻ p, ENNReal.ofReal (DRLogReg.Reformulation.featureLabelDist κ p.1 p.2)
                    ∂(π.map (Prod.map T T))
                  ≤ ∫⁻ p, ENNReal.ofReal (DRLogReg.Reformulation.featureLabelDist κ
                      (Prod.map T T p).1 (Prod.map T T p).2) ∂π :=
                    MeasureTheory.lintegral_map_le _ _
                _ ≤ ∫⁻ p, (ENNReal.ofReal (g ρ - cρ * ρ) + ENNReal.ofReal cρ *
                      ENNReal.ofReal (DRLogReg.Reformulation.featureLabelDist κ p.1 p.2)) ∂π := by
                    refine MeasureTheory.lintegral_mono_ae ?_
                    filter_upwards [hae1, hae2] with p hp1 hp2
                    exact hpt p.1 p.2 hp1 hp2
                _ = ENNReal.ofReal (g ρ - cρ * ρ) + ENNReal.ofReal cρ *
                      ∫⁻ p, ENNReal.ofReal (DRLogReg.Reformulation.featureLabelDist κ p.1 p.2) ∂π := by
                    rw [MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
                      hπ1, mul_one, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                _ ≤ ENNReal.ofReal (g ρ - cρ * ρ) + ENNReal.ofReal cρ * ENNReal.ofReal r := by
                    gcongr
                _ = ENNReal.ofReal ((g ρ - cρ * ρ) + cρ * r) := by
                    rw [← ENNReal.ofReal_mul hc2,
                      ← ENNReal.ofReal_add hA (mul_nonneg hc2 (by linarith))]
            · unfold expected
              rw [MeasureTheory.lintegral_map (hf' h) hT]
