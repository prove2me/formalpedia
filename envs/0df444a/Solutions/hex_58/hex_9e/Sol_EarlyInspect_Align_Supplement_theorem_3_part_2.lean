-- Prove2me | solution 1 for EarlyInspect.Align.Supplement.theorem_3_part_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:10:09.571806+00:00
-- url     : https://prove2.me/submissions/85e7a89a-2380-46da-8af6-436be6462a49

import Mathlib
import Definitions.hex_1c.hex_16.Def_InventoryControl_newsboy
import Definitions.hex_cb.hex_0b.Def_EarlyInspect_Align_Model

open EarlyInspect
open EarlyInspect.Align

theorem solution (μ σ M t I : ℝ) (hσ : 0 < σ) (ht : 0 < t) (ht1 : t < 1) (hI : 0 ≤ I)
    (hM₁ : M < Φ (-(μ / σ)) / φ (-(μ / σ) * Real.sqrt t) * Real.sqrt t * σ)
    (hM₂ : M < Real.exp (-(1 / 2) * ((μ / σ) ^ 2 * (1 - t))) * Real.sqrt t * σ / (μ / σ)) :
    argminFrom (agentCost μ σ M t) I = {I} := by
      classical
      open MeasureTheory ProbabilityTheory InventoryControl in
      -- general facts
      have pdf_cont : ∀ (m : ℝ) (v : NNReal), Continuous (gaussianPDFReal m v) := by
        intro m v
        unfold gaussianPDFReal
        fun_prop
      have pdf_deriv : ∀ (m : ℝ) (v : NNReal) (x : ℝ),
          HasDerivAt (gaussianPDFReal m v) (gaussianPDFReal m v x * (-(x - m) / v)) x := by
        intro m v x
        have h0 : HasDerivAt (fun y : ℝ => -(y - m)^2 / (2 * (v:ℝ))) (-(2*(x-m)) / (2 * (v:ℝ))) x := by
          have := (((hasDerivAt_id' x).sub_const m).fun_pow 2).fun_neg.div_const (2 * (v:ℝ))
          convert this using 1
          all_goals first | rfl | ring
        have h := h0.exp.const_mul (Real.sqrt (2 * Real.pi * v))⁻¹
        rw [gaussianPDFReal_def]
        refine h.congr_deriv ?_
        ring
      have cdf_deriv : ∀ (m : ℝ) (v : NNReal) (S : ℝ),
          HasDerivAt (fun S => ∫ x in Set.Iic S, gaussianPDFReal m v x) (gaussianPDFReal m v S) S := by
        intro m v S
        have hint : ∀ a, IntegrableOn (gaussianPDFReal m v) (Set.Iic a) :=
          fun a => (integrable_gaussianPDFReal m v).integrableOn
        have heq : (fun S => ∫ x in Set.Iic S, gaussianPDFReal m v x) =
            fun S => (∫ x in Set.Iic 0, gaussianPDFReal m v x) + ∫ x in (0:ℝ)..S, gaussianPDFReal m v x := by
          funext S
          rw [← intervalIntegral.integral_Iic_sub_Iic (hint 0) (hint S)]
          ring
        rw [heq]
        exact ((pdf_cont m v).integral_hasStrictDerivAt 0 S).hasDerivAt.const_add _
      have real_eq : ∀ (m : ℝ) (v : NNReal), v ≠ 0 → ∀ S,
          (gaussianReal m v).real (Set.Iic S) = ∫ x in Set.Iic S, gaussianPDFReal m v x := by
        intro m v hv S
        rw [measureReal_def, gaussianReal_apply_eq_integral _ hv, ENNReal.toReal_ofReal]
        exact setIntegral_nonneg measurableSet_Iic (fun x _ => gaussianPDFReal_nonneg _ _ _)
      have hvD : (σ^2).toNNReal ≠ 0 := by
        rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
      have hvY : ((Real.sqrt t * σ)^2).toNNReal ≠ 0 := by
        rw [Ne, Real.toNNReal_eq_zero, not_le]
        have : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
        positivity
      have cD : (((σ^2).toNNReal : NNReal) : ℝ) = σ^2 := Real.coe_toNNReal _ (by positivity)
      have cY : ((((Real.sqrt t * σ)^2).toNNReal : NNReal) : ℝ) = t * σ^2 := by
        rw [Real.coe_toNNReal _ (by positivity), mul_pow, Real.sq_sqrt ht.le]
      set vD := (σ^2).toNNReal with hvD_def
      set vY := ((Real.sqrt t * σ)^2).toNNReal with hvY_def
      set ND := gaussianReal μ vD with hND
      set NY := gaussianReal (t*μ) vY with hNY
      have hF : agentCost μ σ M t = fun S => (∫ x, max (S - x) 0 ∂ND) + M * NY.real (Set.Ici S) := by
        funext S
        simp [agentCost, ND, NY, vD, vY]
      have Ici_eq : ∀ S, NY.real (Set.Ici S) = 1 - NY.real (Set.Iic S) := by
        intro S
        have := nullSingletonClass_gaussianReal (μ := t*μ) hvY
        rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, measureReal_congr Iio_ae_eq_Iic]
      have G_deriv : ∀ S, HasDerivAt (fun S => ∫ x, max (S - x) 0 ∂ND) (ND.real (Set.Iic S)) S := by
        intro S
        have := nullSingletonClass_gaussianReal (μ := μ) hvD
        have hint : Integrable (fun x : ℝ => x) ND :=
          (memLp_id_gaussianReal (μ := μ) (v := vD) 1).integrable (by norm_num)
        have hlip : ∀ a : ℝ, LipschitzWith 1 (fun x : ℝ => max (x - a) 0) := by
          intro a
          apply LipschitzWith.max_const
          apply LipschitzWith.of_dist_le_mul
          intro x y
          simp [Real.dist_eq]
        have hdiff : ∀ a : ℝ, a ≠ S → HasDerivAt (fun x : ℝ => max (x - a) 0)
            ((Set.Iic S).indicator (fun _ => (1:ℝ)) a) S := by
          intro a ha
          rcases lt_or_gt_of_ne ha with h | h
          · rw [Set.indicator_of_mem (Set.mem_Iic.mpr h.le)]
            have h1 : HasDerivAt (fun x : ℝ => x - a) 1 S := (hasDerivAt_id' S).sub_const a
            apply h1.congr_of_eventuallyEq
            filter_upwards [lt_mem_nhds h] with x hx
            exact max_eq_left (by linarith)
          · rw [Set.indicator_of_notMem (by simpa using h)]
            have h1 : HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 S := hasDerivAt_const S 0
            apply h1.congr_of_eventuallyEq
            filter_upwards [gt_mem_nhds h] with x hx
            exact max_eq_right (by linarith)
        have key := hasDerivAt_integral_of_dominated_loc_of_lip (μ := ND)
          (F := fun S x => max (S - x) 0) (F' := (Set.Iic S).indicator (fun _ => (1:ℝ)))
          (x₀ := S) (bound := fun _ => 1) (s := Set.univ) Filter.univ_mem
          (Filter.Eventually.of_forall (fun y =>
            (by fun_prop : Continuous fun x : ℝ => max (y - x) 0).aestronglyMeasurable))
          (((integrable_const S).sub hint).pos_part)
          ((measurable_const.indicator measurableSet_Iic).aestronglyMeasurable)
          (ae_of_all _ (fun a => by
            have := (hlip a).lipschitzOnWith (s := Set.univ)
            simpa using this))
          (integrable_const 1)
          (by
            filter_upwards [Measure.ae_ne ND S] with a ha
            exact hdiff a ha)
        have e : ∫ x, (Set.Iic S).indicator (fun _ => (1:ℝ)) x ∂ND = ND.real (Set.Iic S) := by
          rw [integral_indicator_const _ measurableSet_Iic]
          simp
        rw [← e]
        exact key.2
      have F_deriv : ∀ S, HasDerivAt (agentCost μ σ M t)
          (ND.real (Set.Iic S) - M * gaussianPDFReal (t*μ) vY S) S := by
        intro S
        have h2 : HasDerivAt (fun S => M * NY.real (Set.Ici S))
            (-(M * gaussianPDFReal (t*μ) vY S)) S := by
          have := ((cdf_deriv (t*μ) vY S).const_sub 1).const_mul M
          have heq : (fun S => M * NY.real (Set.Ici S)) =
              fun S => M * (1 - ∫ x in Set.Iic S, gaussianPDFReal (t*μ) vY x) := by
            funext S
            rw [Ici_eq, real_eq _ _ hvY]
          rw [heq]
          convert this using 1
          all_goals first | rfl | ring
        rw [hF]
        convert (G_deriv S).add h2 using 1
        all_goals first | rfl | ring
      have gpos : ∀ S, 0 ≤ S → 0 < ND.real (Set.Iic S) - M * gaussianPDFReal (t*μ) vY S := by
        have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
        have cdfpos : ∀ S, 0 < ND.real (Set.Iic S) := by
          intro S
          rw [measureReal_def]
          apply ENNReal.toReal_pos
          · intro h0
            have := gaussianReal_absolutelyContinuous' μ hvD h0
            simp at this
          · exact measure_ne_top _ _
        rcases le_or_gt M 0 with hM | hM
        · intro S _
          have := cdfpos S
          have := gaussianPDFReal_nonneg (t*μ) vY S
          nlinarith
        -- M > 0 case
        have hk : 0 < μ := by
          by_contra hneg
          push Not at hneg
          have h1 : μ / σ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg hσ.le
          have h2 : Real.exp (-(1 / 2) * ((μ / σ) ^ 2 * (1 - t))) * Real.sqrt t * σ / (μ / σ) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos (by positivity) h1
          linarith
        set g : ℝ → ℝ := fun S => ND.real (Set.Iic S) - M * gaussianPDFReal (t*μ) vY S with hg
        have g_deriv : ∀ S, HasDerivAt g (gaussianPDFReal μ vD S -
            M * (gaussianPDFReal (t*μ) vY S * (-(S - t*μ) / vY))) S := by
          intro S
          have heq : g = fun S => (∫ x in Set.Iic S, gaussianPDFReal μ vD x) -
              M * gaussianPDFReal (t*μ) vY S := by
            funext S
            exact congrArg (fun z => z - M * gaussianPDFReal (t*μ) vY S) (real_eq μ vD hvD S)
          rw [heq]
          exact (cdf_deriv μ vD S).sub ((pdf_deriv (t*μ) vY S).const_mul M)
        have g_mono : MonotoneOn g (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · exact fun x _ => (g_deriv x).continuousAt.continuousWithinAt
          · exact fun x _ => (g_deriv x).differentiableAt.differentiableWithinAt
          · intro x hx
            rw [interior_Ici] at hx
            have hx0 : 0 < x := hx
            rw [(g_deriv x).deriv, cY]
            have hpY0 := gaussianPDFReal_nonneg (t*μ) vY x
            have hpD0 := gaussianPDFReal_nonneg μ vD x
            rcases le_or_gt (t*μ) x with hx1 | hx1
            · have hq : -(x - t*μ)/(t*σ^2) ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
              nlinarith [mul_nonneg (mul_nonneg hM.le hpY0) (neg_nonneg.mpr hq)]
            · have hq : -(x - t*μ)/(t*σ^2) ≤ μ/σ^2 := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have : 0 < σ^2 := by positivity
                nlinarith [mul_pos hx0 this]
              set E := Real.exp (-(1 / 2) * ((μ / σ) ^ 2 * (1 - t))) with hE
              have hb : M * (μ/σ^2) ≤ E * Real.sqrt t := by
                have h := hM₂
                rw [lt_div_iff₀ (by positivity)] at h
                have e : M*(μ/σ^2) = (M*(μ/σ))/σ := by field_simp
                rw [e, div_le_iff₀ hσ]
                linarith
              have hc : E * Real.sqrt t * gaussianPDFReal (t*μ) vY x ≤ gaussianPDFReal μ vD x := by
                simp only [gaussianPDFReal_def]
                rw [cY, cD]
                have hs : Real.sqrt (2*Real.pi*(t*σ^2)) = Real.sqrt t * Real.sqrt (2*Real.pi*σ^2) := by
                  rw [← Real.sqrt_mul ht.le]; ring_nf
                rw [hs]
                have hR : 0 < Real.sqrt (2*Real.pi*σ^2) := Real.sqrt_pos.mpr (by positivity)
                have e1 : E * Real.sqrt t * ((Real.sqrt t * Real.sqrt (2*Real.pi*σ^2))⁻¹ *
                    Real.exp (-(x - t*μ)^2/(2*(t*σ^2)))) = (Real.sqrt (2*Real.pi*σ^2))⁻¹ *
                    (E * Real.exp (-(x - t*μ)^2/(2*(t*σ^2)))) := by
                  field_simp
                rw [e1, hE, ← Real.exp_add]
                apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hR.le)
                rw [Real.exp_le_exp]
                have e2 : -(x - μ)^2/(2*σ^2) - (-(1 / 2) * ((μ / σ) ^ 2 * (1 - t)) +
                    -(x - t*μ)^2/(2*(t*σ^2))) = (1-t)*x^2/(2*t*σ^2) := by
                  field_simp; ring
                have : 0 ≤ (1-t)*x^2/(2*t*σ^2) := by
                  have : 0 < 1 - t := by linarith
                  positivity
                linarith
              have i1 := mul_le_mul_of_nonneg_left hq (mul_nonneg hM.le hpY0)
              have i2 := mul_le_mul_of_nonneg_left hb hpY0
              nlinarith
        have g0 : 0 < g 0 := by
          have hmap : ND = (gaussianReal 0 1).map (fun z => σ * z + μ) := by
            have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) σ
            have e : (fun z : ℝ => σ * z + μ) = (fun x => x + μ) ∘ (fun x => σ * x) := rfl
            rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), h1, gaussianReal_map_add_const, hND]
            congr 1
            · ring
            · ext
              simp [vD, cD]
          have hΦ : ND.real (Set.Iic 0) = Φ (-(μ/σ)) := by
            rw [hmap, map_measureReal_apply (by fun_prop) measurableSet_Iic, Φ, cdf_eq_real]
            congr 1
            ext z
            simp only [Set.mem_preimage, Set.mem_Iic]
            rw [← neg_div, le_div_iff₀ hσ]
            constructor <;> intro h <;> linarith
          have hφ : gaussianPDFReal (t*μ) vY 0 * (Real.sqrt t * σ) = φ (-(μ/σ) * Real.sqrt t) := by
            simp only [φ, gaussianPDFReal_def]
            rw [cY]
            have hs : Real.sqrt (2*Real.pi*(t*σ^2)) = Real.sqrt (2*Real.pi*1) * (Real.sqrt t * σ) := by
              rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt t * σ), ← Real.sqrt_mul (by positivity)]
              congr 1
              rw [mul_pow, Real.sq_sqrt ht.le]; ring
            have he : -(0 - t*μ)^2/(2*(t*σ^2)) = -(-(μ/σ)*Real.sqrt t - 0)^2/(2*1) := by
              rw [show (-(μ/σ)*Real.sqrt t - 0)^2 = (μ/σ)^2 * (Real.sqrt t)^2 by ring,
                Real.sq_sqrt ht.le]
              field_simp
              ring
            rw [hs, he]
            simp only [NNReal.coe_one]
            have : 0 < Real.sqrt (2*Real.pi*1) := Real.sqrt_pos.mpr (by positivity)
            field_simp
          have hφpos : 0 < φ (-(μ/σ) * Real.sqrt t) := gaussianPDFReal_pos _ _ _ one_ne_zero
          have hs0 : 0 < Real.sqrt t * σ := by positivity
          have hpY : gaussianPDFReal (t*μ) vY 0 = φ (-(μ/σ) * Real.sqrt t) / (Real.sqrt t * σ) := by
            rw [← hφ]; field_simp
          have i1 := mul_lt_mul_of_pos_right hM₁ (div_pos hφpos hs0)
          have e3 : Φ (-(μ / σ)) / φ (-(μ / σ) * Real.sqrt t) * Real.sqrt t * σ *
              (φ (-(μ/σ) * Real.sqrt t) / (Real.sqrt t * σ)) = Φ (-(μ / σ)) := by
            generalize φ (-(μ/σ) * Real.sqrt t) = p at hφpos ⊢
            field_simp
          show 0 < ND.real (Set.Iic 0) - M * gaussianPDFReal (t*μ) vY 0
          rw [hΦ, hpY]
          linarith
        intro S hS
        have := g_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hS) hS
        show 0 < g S
        linarith
      have Fmono : StrictMonoOn (agentCost μ σ M t) (Set.Ici I) := by
        apply strictMonoOn_of_deriv_pos (convex_Ici I)
        · exact fun x _ => (F_deriv x).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          rw [(F_deriv x).deriv]
          exact gpos x (by have := hx.out; linarith)
      ext S
      simp only [argminFrom, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hIS, hmin⟩
        by_contra hne
        have hlt : I < S := lt_of_le_of_ne hIS (Ne.symm hne)
        have h1 := Fmono (Set.mem_Ici.mpr le_rfl) hIS hlt
        have h2 := hmin I le_rfl
        linarith
      · rintro rfl
        exact ⟨le_rfl, fun S' hS' => Fmono.monotoneOn (Set.mem_Ici.mpr le_rfl) hS' hS'⟩
