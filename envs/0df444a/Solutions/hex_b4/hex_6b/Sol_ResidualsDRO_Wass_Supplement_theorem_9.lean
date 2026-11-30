-- Prove2me | solution 1 for ResidualsDRO.Wass.Supplement.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:48:15.097441+00:00
-- url     : https://prove2.me/submissions/63318faa-6c02-4664-a5fe-fda2620c3caf

import Mathlib
import Definitions.hex_da.hex_e4.Def_ResidualsDRO_Wass_Supplement_Infinity

open MeasureTheory Filter
open scoped ENNReal Topology

open ResidualsDRO
open ResidualsDRO.Wass
open ResidualsDRO.Wass.Supplement
set_option maxHeartbeats 0

/-- Full source conclusion, at a fixed covariate satisfying the almost-everywhere hypotheses; sample sizes start at one. -/
theorem solution
    {dx dy dz : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model dx dy dz Ω) (P : Measure Ω) (x : E dx)
    (p a c₁ c₂ : ℝ) (κ : ℕ → ℝ → ℝ) (α : ℕ → ℝ)
    (h : WAssumptions M P x p a c₁ c₂ κ α)
    (h3 : A3 M p)
    (zhat : ℕ → Ω → E dz)
    (hz : WSelect M x p (radii κ p a c₁ c₂ dy α) zhat)
    : Vanishes P (fun n ω => error (wvalue M x p (radii κ p a c₁ c₂ dy α n) n ω) (vstar M x)) ∧
    Vanishes P (fun n ω => ⨅ z ∈ solutions M x, edist (zhat n ω) z) ∧
    Vanishes P (fun n ω => error (g M x (zhat n ω)) (vstar M x)) := by
      (
      have hDetG : ∀ (Y : Set (E dy)) (c : E dy → ℝ) (B : ℝ) (law : Measure (E dy)), 1 ≤ p →
          IsProbabilityMeasure law → IsClosed Y → 0 ≤ B → (∀ y ∈ Y, |c y| ≤ B * (1 + ‖y‖ ^ p)) →
          ContinuousOn c Y → Integrable (fun y : E dy => 1 + ‖y‖ ^ p) law → law Yᶜ = 0 →
          Integrable c law → ∀ η : ℝ, 0 < η → ∃ θ : ℝ, 0 < θ ∧ ∀ (Pn Q : Measure (E dy))
            (π1 π2 : Measure (E dy × E dy)), Pn Yᶜ = 0 → π2.map Prod.fst = law → π2.map Prod.snd = Pn →
            ∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π2 < ENNReal.ofReal θ →
            Q Set.univ = 1 → Q Yᶜ = 0 → Integrable c Q → π1.map Prod.fst = Q → π1.map Prod.snd = Pn →
            ∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π1 < ENNReal.ofReal θ →
            ∫ y, c y ∂Q ≤ ∫ y, c y ∂law + η / 2 := by
        intro Y c B law hp hlawP hYcl hB hcb hcont hmlaw hl2 hcl η hη
        have hYm : MeasurableSet Y := hYcl.measurableSet
        obtain ⟨T, hT⟩ : ∃ T : ℝ → E dy → ℝ, ∀ R y, T R y = if R < ‖y‖ then 1 + ‖y‖ ^ p else 0 :=
          ⟨_, fun _ _ => rfl⟩
        have hp0 : 0 < p := by linarith
        have h2p : (1 : ℝ) ≤ 2 ^ (p - 1) := Real.one_le_rpow (by norm_num) (by linarith)
        have hpow : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
          intro a b ha hb
          have := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hp
          have := NNReal.coe_le_coe.mpr this
          push_cast at this
          exact this
        have hnorm : ∀ y y' : E dy, ‖y'‖ ^ p ≤ 2 ^ (p - 1) * (‖y‖ ^ p + ‖y - y'‖ ^ p) := by
          intro y y'
          refine le_trans (Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le) (hpow _ _ (norm_nonneg _) (norm_nonneg _))
          calc ‖y'‖ = ‖y - (y - y')‖ := by congr 1; abel
            _ ≤ ‖y‖ + ‖y - y'‖ := norm_sub_le _ _
        have hT0 : ∀ R y, 0 ≤ T R y := by
          intro R y; rw [hT]; split_ifs <;> positivity
        have hUl : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Y, ∀ y' ∈ Y,
            c y' - c y ≤ ε + C * ‖y - y'‖ ^ p + B * (1 + 2 ^ (p - 1)) * T R y := by
          intro R hR ε hε
          have hK : IsCompact (Y ∩ Metric.closedBall 0 (R + 1)) :=
            (isCompact_closedBall _ _).inter_left hYcl
          have huc := hK.uniformContinuousOn_of_continuous (hcont.mono Set.inter_subset_left)
          rw [Metric.uniformContinuousOn_iff] at huc
          obtain ⟨δ0, hδ0, hδ⟩ := huc ε hε
          set δ := min δ0 1 with hδdef
          have hδpos : 0 < δ := lt_min hδ0 one_pos
          have hδp : 0 < δ ^ p := Real.rpow_pos_of_pos hδpos _
          set A0 := B * (2 + R ^ p + 2 ^ (p - 1) * R ^ p) with hA0
          have hA0nn : 0 ≤ A0 := by positivity
          refine ⟨A0 / δ ^ p + B * 2 ^ (p - 1), by positivity, fun y hy y' hy' => ?_⟩
          have hc1 := hcb y hy
          have hc2 := hcb y' hy'
          have hn := hnorm y y'
          have hdp : 0 ≤ ‖y - y'‖ ^ p := by positivity
          have hyp : 0 ≤ ‖y‖ ^ p := by positivity
          have hcd : c y' - c y ≤ B * (1 + ‖y'‖ ^ p) + B * (1 + ‖y‖ ^ p) := by
            have := abs_le.mp hc1; have := abs_le.mp hc2; linarith
          have hBn : B * ‖y'‖ ^ p ≤ B * (2 ^ (p - 1) * (‖y‖ ^ p + ‖y - y'‖ ^ p)) :=
            mul_le_mul_of_nonneg_left hn hB
          by_cases hyR : R < ‖y‖
          · have hTy : T R y = 1 + ‖y‖ ^ p := by rw [hT, if_pos hyR]
            rw [hTy]
            have hCd : B * 2 ^ (p - 1) * ‖y - y'‖ ^ p ≤ (A0 / δ ^ p + B * 2 ^ (p - 1)) * ‖y - y'‖ ^ p := by
              gcongr; have : 0 ≤ A0 / δ ^ p := by positivity
              linarith
            have hB2 : B ≤ B * 2 ^ (p - 1) := by nlinarith
            nlinarith
          · have hTy : T R y = 0 := by rw [hT, if_neg hyR]
            rw [hTy, mul_zero, add_zero]
            push_neg at hyR
            by_cases hd : ‖y - y'‖ < δ
            · have hyK : y ∈ Y ∩ Metric.closedBall 0 (R + 1) :=
                ⟨hy, by rw [mem_closedBall_zero_iff]; linarith⟩
              have hy'K : y' ∈ Y ∩ Metric.closedBall 0 (R + 1) := by
                refine ⟨hy', ?_⟩
                rw [mem_closedBall_zero_iff]
                have : ‖y'‖ ≤ ‖y‖ + ‖y - y'‖ := by
                  calc ‖y'‖ = ‖y - (y - y')‖ := by congr 1; abel
                    _ ≤ _ := norm_sub_le _ _
                have : δ ≤ 1 := min_le_right _ _
                linarith
              have := hδ y' hy'K y hyK (by rw [dist_eq_norm, norm_sub_rev]; exact lt_of_lt_of_le hd (min_le_left _ _))
              rw [Real.dist_eq] at this
              have := (abs_lt.mp this).2
              have : 0 ≤ (A0 / δ ^ p + B * 2 ^ (p - 1)) * ‖y - y'‖ ^ p := by positivity
              linarith
            · push_neg at hd
              have hdp' : δ ^ p ≤ ‖y - y'‖ ^ p := Real.rpow_le_rpow hδpos.le hd hp0.le
              have hyRp : ‖y‖ ^ p ≤ R ^ p := Real.rpow_le_rpow (norm_nonneg _) hyR hp0.le
              have hA : A0 ≤ A0 / δ ^ p * ‖y - y'‖ ^ p := by
                rw [div_mul_eq_mul_div, le_div_iff₀ hδp]
                exact mul_le_mul_of_nonneg_left hdp' hA0nn
              have hBR : B * ‖y‖ ^ p ≤ B * R ^ p := mul_le_mul_of_nonneg_left hyRp hB
              have hBR2 : B * 2 ^ (p - 1) * ‖y‖ ^ p ≤ B * 2 ^ (p - 1) * R ^ p :=
                mul_le_mul_of_nonneg_left hyRp (by positivity)
              have : c y' - c y ≤ A0 + B * 2 ^ (p - 1) * ‖y - y'‖ ^ p := by
                rw [hA0]; nlinarith
              nlinarith
        have hTl : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ y y' : E dy,
            T (2 * R) y' ≤ 2 ^ (p - 1) * T R y + C * ‖y - y'‖ ^ p := by
          intro R hR
          have hRp : 0 < R ^ p := Real.rpow_pos_of_pos hR _
          set A1 := 1 + 2 ^ (p - 1) * R ^ p with hA1
          have hA1nn : 0 ≤ A1 := by positivity
          refine ⟨A1 / R ^ p + 2 ^ (p - 1), by positivity, fun y y' => ?_⟩
          have hn := hnorm y y'
          have hdp : 0 ≤ ‖y - y'‖ ^ p := by positivity
          have hC : 2 ^ (p - 1) * ‖y - y'‖ ^ p ≤ (A1 / R ^ p + 2 ^ (p - 1)) * ‖y - y'‖ ^ p := by
            gcongr; have : 0 ≤ A1 / R ^ p := by positivity
            linarith
          by_cases hy' : 2 * R < ‖y'‖
          · rw [hT (2 * R), if_pos hy']
            by_cases hy : R < ‖y‖
            · rw [hT R, if_pos hy]
              nlinarith
            · rw [hT R, if_neg hy, mul_zero, zero_add]
              push_neg at hy
              have hd : R ≤ ‖y - y'‖ := by
                have : ‖y'‖ ≤ ‖y‖ + ‖y - y'‖ := by
                  calc ‖y'‖ = ‖y - (y - y')‖ := by congr 1; abel
                    _ ≤ _ := norm_sub_le _ _
                linarith
              have hdp' : R ^ p ≤ ‖y - y'‖ ^ p := Real.rpow_le_rpow hR.le hd hp0.le
              have hyRp : ‖y‖ ^ p ≤ R ^ p := Real.rpow_le_rpow (norm_nonneg _) hy hp0.le
              have hA : A1 ≤ A1 / R ^ p * ‖y - y'‖ ^ p := by
                rw [div_mul_eq_mul_div, le_div_iff₀ hRp]
                exact mul_le_mul_of_nonneg_left hdp' hA1nn
              have h22 : 2 ^ (p - 1) * ‖y‖ ^ p ≤ 2 ^ (p - 1) * R ^ p :=
                mul_le_mul_of_nonneg_left hyRp (by positivity)
              nlinarith
          · rw [hT (2 * R), if_neg hy']
            have := hT0 R y
            positivity
        have hTm : ∀ R, Measurable (T R) := by
          intro R
          have : T R = fun y => if R < ‖y‖ then 1 + ‖y‖ ^ p else 0 := funext (hT R)
          rw [this]
          exact Measurable.ite (measurableSet_lt measurable_const measurable_norm)
            (measurable_const.add (measurable_norm.pow_const p)) measurable_const
        have hTle : ∀ R y, T R y ≤ 1 + ‖y‖ ^ p := by
          intro R y; rw [hT]; split_ifs
          · exact le_rfl
          · positivity
        have htail : ∀ τ : ℝ, 0 < τ → ∃ R : ℝ, 0 < R ∧ ∫ y, T R y ∂law ≤ τ := by
          intro τ hτ
          have hlim : Tendsto (fun k : ℕ => ∫ y, T ((k : ℝ) + 1) y ∂law) atTop
              (𝓝 (∫ y, (0 : ℝ) ∂law)) := by
            refine tendsto_integral_of_dominated_convergence (fun y => 1 + ‖y‖ ^ p)
              (fun k => (hTm _).aestronglyMeasurable) hmlaw (fun k => ae_of_all _ (fun y => ?_))
              (ae_of_all _ (fun y => ?_))
            · rw [Real.norm_eq_abs, abs_of_nonneg (hT0 _ _)]; exact hTle _ _
            · apply tendsto_const_nhds.congr'
              filter_upwards [eventually_ge_atTop ⌈‖y‖⌉₊] with k hk
              rw [hT, if_neg]
              push_neg
              have h1 := Nat.le_ceil ‖y‖
              have h2 : (⌈‖y‖⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
              linarith
          rw [integral_zero] at hlim
          obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).2 τ hτ).exists
          exact ⟨(k : ℝ) + 1, by positivity, hk.le⟩
        have hI : ∀ (π : Measure (E dy × E dy)) (u v : E dy → ℝ) (h : E dy × E dy → ℝ),
            Integrable u (π.map Prod.fst) → Integrable v (π.map Prod.snd) → Integrable h π →
            (∀ᵐ q ∂π, u q.1 ≤ v q.2 + h q) →
            ∫ y, u y ∂(π.map Prod.fst) ≤ ∫ y, v y ∂(π.map Prod.snd) + ∫ q, h q ∂π := by
          intro π u v h hu hv hh hle
          rw [integral_map measurable_fst.aemeasurable hu.aestronglyMeasurable,
            integral_map measurable_snd.aemeasurable hv.aestronglyMeasurable]
          calc ∫ x, u x.1 ∂π ≤ ∫ x, (v x.2 + h x) ∂π := integral_mono_ae (hu.comp_measurable measurable_fst)
                ((hv.comp_measurable measurable_snd).add hh) hle
            _ = _ := integral_add (hv.comp_measurable measurable_snd) hh
        have hcost : ∀ (π : Measure (E dy × E dy)) (θ' : ℝ), 0 ≤ θ' →
            ∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π < ENNReal.ofReal θ' →
            Integrable (fun q : E dy × E dy => ‖q.1 - q.2‖ ^ p) π ∧
            ∫ q, ‖q.1 - q.2‖ ^ p ∂π ≤ θ' := by
          intro π θ' hθ' hlt
          have hmeas : Measurable (fun q : E dy × E dy => ‖q.1 - q.2‖ ^ p) :=
            ((measurable_fst.sub measurable_snd).norm).pow_const _
          have hnn : 0 ≤ᵐ[π] (fun q : E dy × E dy => ‖q.1 - q.2‖ ^ p) :=
            ae_of_all _ (fun q => by positivity)
          refine ⟨⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr
            (lt_of_lt_of_le hlt le_top)⟩, ?_⟩
          rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable]
          exact ENNReal.toReal_le_of_le_ofReal hθ' hlt.le
        have hprob : ∀ (π : Measure (E dy × E dy)), (π.map Prod.fst) Set.univ = 1 →
            IsProbabilityMeasure π := by
          intro π h1
          constructor
          rw [Measure.map_apply measurable_fst MeasurableSet.univ] at h1
          simpa using h1
        have hStep : ∀ (R ε C1 D : ℝ), 0 ≤ C1 → 0 ≤ D →
            (∀ y ∈ Y, ∀ y' ∈ Y, c y' - c y ≤ ε + C1 * ‖y - y'‖ ^ p + D * T R y) →
            ∀ (π : Measure (E dy × E dy)) (θ' : ℝ), 0 ≤ θ' → (π.map Prod.fst) Set.univ = 1 →
            (π.map Prod.fst) Yᶜ = 0 → (π.map Prod.snd) Yᶜ = 0 →
            ∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π < ENNReal.ofReal θ' →
            Integrable c (π.map Prod.fst) → Integrable c (π.map Prod.snd) →
            Integrable (T R) (π.map Prod.snd) →
            ∫ y, c y ∂(π.map Prod.fst) ≤ ∫ y, c y ∂(π.map Prod.snd) + ε + C1 * θ' +
              D * ∫ y, T R y ∂(π.map Prod.snd) := by
          intro R ε C1 D hC1 hD hUx π θ' hθ' h1 hY1 hY2 hlt hc1 hc2 hTi
          have := hprob π h1
          obtain ⟨hci, hcle⟩ := hcost π θ' hθ' hlt
          have hTi' : Integrable (fun q : E dy × E dy => T R q.2) π := hTi.comp_measurable measurable_snd
          have hhi : Integrable (fun q : E dy × E dy => ε + C1 * ‖q.1 - q.2‖ ^ p + D * T R q.2) π :=
            ((integrable_const ε).add (hci.const_mul C1)).add (hTi'.const_mul D)
          have hae1 : ∀ᵐ q ∂π, q.1 ∈ Y :=
            (ae_map_iff measurable_fst.aemeasurable hYm).mp
              (show ∀ᵐ y ∂(π.map Prod.fst), y ∈ Y from ae_iff.mpr hY1)
          have hae2 : ∀ᵐ q ∂π, q.2 ∈ Y :=
            (ae_map_iff measurable_snd.aemeasurable hYm).mp
              (show ∀ᵐ y ∂(π.map Prod.snd), y ∈ Y from ae_iff.mpr hY2)
          have := hI π c c _ hc1 hc2 hhi (by
            filter_upwards [hae1, hae2] with q hq1 hq2
            have := hUx q.2 hq2 q.1 hq1
            rw [norm_sub_rev] at this
            linarith)
          have e1 : ∫ q, (ε + C1 * ‖q.1 - q.2‖ ^ p + D * T R q.2) ∂π =
              ∫ q, (ε + C1 * ‖q.1 - q.2‖ ^ p) ∂π + ∫ q, D * T R q.2 ∂π :=
            integral_add (f := fun q : E dy × E dy => ε + C1 * ‖q.1 - q.2‖ ^ p)
              (g := fun q : E dy × E dy => D * T R q.2)
              ((integrable_const ε).add (hci.const_mul C1)) (hTi'.const_mul D)
          have e2 : ∫ q, (ε + C1 * ‖q.1 - q.2‖ ^ p) ∂π = ∫ q, ε ∂π + ∫ q, C1 * ‖q.1 - q.2‖ ^ p ∂π :=
            integral_add (f := fun _ : E dy × E dy => ε)
              (g := fun q : E dy × E dy => C1 * ‖q.1 - q.2‖ ^ p) (integrable_const ε) (hci.const_mul C1)
          rw [e1, e2, integral_const, integral_const_mul,
            integral_const_mul, ← integral_map measurable_snd.aemeasurable hTi.aestronglyMeasurable] at this
          simp only [smul_eq_mul, probReal_univ, one_mul] at this
          have : C1 * ∫ q, ‖q.1 - q.2‖ ^ p ∂π ≤ C1 * θ' := mul_le_mul_of_nonneg_left hcle hC1
          linarith
        set D := B * (1 + 2 ^ (p - 1)) with hD
        have hDnn : 0 ≤ D := by positivity
        have h2pnn : (0 : ℝ) ≤ 2 ^ (p - 1) := by positivity
        set K0 := D * 2 ^ (p - 1) + D with hK0
        have hK0nn : 0 ≤ K0 := by positivity
        obtain ⟨R, hR, htR⟩ := htail (η / (8 * (K0 + 1))) (by positivity)
        obtain ⟨C1, hC1, hUc⟩ := hUl (2 * R) (by positivity) (η / 8) (by positivity)
        obtain ⟨C2, hC2, hTc⟩ := hTl R hR
        set θ := η / (8 * (4 * C1 + 2 * D * C2 + 1)) with hθ
        have hθpos : 0 < θ := by positivity
        have hθe : (4 * C1 + 2 * D * C2 + 1) * θ = η / 8 := by
          rw [hθ]; field_simp
        have hTlaw : ∀ R', Integrable (T R') law := fun R' =>
          hmlaw.mono' (hTm _).aestronglyMeasurable (ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hT0 _ _)]; exact hTle _ _)
        have hT2R : ∫ y, T (2 * R) y ∂law ≤ ∫ y, T R y ∂law := by
          refine integral_mono (hTlaw _) (hTlaw _) (fun y => ?_)
          simp only [hT]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2; linarith
          · positivity
          · exact le_rfl
        have htl0 : 0 ≤ ∫ y, T R y ∂law := integral_nonneg (fun y => hT0 _ _)
        have hKt : K0 * ∫ y, T R y ∂law ≤ η / 8 := by
          have h1 : (K0 + 1) * ∫ y, T R y ∂law ≤ η / 8 := by
            rw [le_div_iff₀ (by positivity)] at htR
            linarith
          nlinarith
        have e5 : 2 * C1 * θ + D * (C2 * θ) ≤ η / 8 := by
          have : 0 ≤ 2 * C1 * θ + D * C2 * θ + θ := by positivity
          nlinarith
        refine ⟨θ, hθpos, fun Pn Q π1 π2 hPY hπ21 hπ22 hπ2c hQ1 hQ2 hcQ hπ11 hπ12 hπ1c => ?_⟩
        have hc2 := hcost π2 θ hθpos.le hπ2c
        have hπ2P := hprob π2 (by rw [hπ21]; exact measure_univ)
        have hPn1 : Pn Set.univ = 1 := by
          rw [← hπ22, Measure.map_apply measurable_snd MeasurableSet.univ]; simp
        have hmm : Measurable (fun y : E dy => 1 + ‖y‖ ^ p) :=
          measurable_const.add (measurable_norm.pow_const p)
        have hmPn : Integrable (fun y : E dy => 1 + ‖y‖ ^ p) Pn := by
          rw [← hπ22]
          refine (integrable_map_measure hmm.aestronglyMeasurable measurable_snd.aemeasurable).mpr ?_
          have hm1 : Integrable (fun q : E dy × E dy => 1 + ‖q.1‖ ^ p) π2 := by
            rw [← hπ21] at hmlaw; exact hmlaw.comp_measurable measurable_fst
          refine Integrable.mono' ((hm1.const_mul (2 ^ (p - 1))).add (hc2.1.const_mul (2 ^ (p - 1))))
            (hmm.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun q => ?_)
          simp only [Function.comp_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have := hnorm q.1 q.2
          simp only [Pi.add_apply]
          linarith [h2p]
        have hTPn : Integrable (T (2 * R)) Pn :=
          hmPn.mono' (hTm _).aestronglyMeasurable (ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hT0 _ _)]; exact hTle _ _)
        have hPae : ∀ᵐ y ∂Pn, y ∈ Y := ae_iff.mpr hPY
        have hcPn : Integrable c Pn := by
          refine (hmPn.const_mul B).mono' ?_ ?_
          · have := hcont.aestronglyMeasurable (μ := Pn) hYm
            rwa [Measure.restrict_eq_self_of_ae_mem hPae] at this
          · filter_upwards [hPae] with y hy
            rw [Real.norm_eq_abs]; exact hcb y hy
        obtain ⟨π2s, hπ2s⟩ : ∃ m : Measure (E dy × E dy), m = π2.map Prod.swap := ⟨_, rfl⟩
        have hs1 : π2s.map Prod.fst = Pn := by
          rw [hπ2s, Measure.map_map measurable_fst measurable_swap]; exact hπ22
        have hs2 : π2s.map Prod.snd = law := by
          rw [hπ2s, Measure.map_map measurable_snd measurable_swap]; exact hπ21
        have hs3 : ∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π2s < ENNReal.ofReal θ := by
          have hmc : Measurable (fun q : E dy × E dy => ENNReal.ofReal (‖q.1 - q.2‖ ^ p)) :=
            ENNReal.measurable_ofReal.comp (((measurable_fst.sub measurable_snd).norm).pow_const _)
          rw [hπ2s, lintegral_map hmc measurable_swap]
          simp only [Prod.fst_swap, Prod.snd_swap]
          simp_rw [norm_sub_rev]
          exact hπ2c
        have hA := hStep (2 * R) (η / 8) C1 D hC1 hDnn hUc π2s θ hθpos.le (by rw [hs1]; exact hPn1)
          (by rw [hs1]; exact hPY) (by rw [hs2]; exact hl2) hs3 (by rw [hs1]; exact hcPn)
          (by rw [hs2]; exact hcl) (by rw [hs2]; exact hTlaw _)
        rw [hs1, hs2] at hA
        have hC := hI π2s (T (2 * R)) (fun y => 2 ^ (p - 1) * T R y)
          (fun q => C2 * ‖q.1 - q.2‖ ^ p) (by rw [hs1]; exact hTPn)
          (by rw [hs2]; exact (hTlaw R).const_mul _) ((hcost π2s θ hθpos.le hs3).1.const_mul C2)
          (ae_of_all _ fun q => by
            have := hTc q.2 q.1
            rw [norm_sub_rev] at this
            exact this)
        rw [hs1, hs2, integral_const_mul, integral_const_mul] at hC
        have hc2s := (hcost π2s θ hθpos.le hs3).2
        have hB1 := hStep (2 * R) (η / 8) C1 D hC1 hDnn hUc π1 θ hθpos.le (by rw [hπ11]; exact hQ1)
          (by rw [hπ11]; exact hQ2) (by rw [hπ12]; exact hPY) hπ1c (by rw [hπ11]; exact hcQ)
          (by rw [hπ12]; exact hcPn) (by rw [hπ12]; exact hTPn)
        rw [hπ11, hπ12] at hB1
        have e1 : C2 * ∫ q, ‖q.1 - q.2‖ ^ p ∂π2s ≤ C2 * θ := mul_le_mul_of_nonneg_left hc2s hC2
        have e2 : D * ∫ y, T (2 * R) y ∂Pn ≤ D * (2 ^ (p - 1) * ∫ y, T R y ∂law + C2 * θ) :=
          mul_le_mul_of_nonneg_left (by linarith) hDnn
        have e3 : D * ∫ y, T (2 * R) y ∂law ≤ D * ∫ y, T R y ∂law :=
          mul_le_mul_of_nonneg_left hT2R hDnn
        have e4 : K0 * ∫ y, T R y ∂law = D * (2 ^ (p - 1) * ∫ y, T R y ∂law) +
            D * ∫ y, T R y ∂law := by rw [hK0]; ring
        have e6 : D * (2 ^ (p - 1) * ∫ y, T R y ∂law + C2 * θ) =
            D * (2 ^ (p - 1) * ∫ y, T R y ∂law) + D * (C2 * θ) := by ring
        linarith
      obtain ⟨hst, hiid, hconc, hA2, hA6, hreg⟩ := h
      have hglue : ∀ {d m : ℕ} (y s : Fin m → EuclideanSpace ℝ (Fin d))
          (L : Measure (EuclideanSpace ℝ (Fin d))),
          WassersteinDRO.Duality.wassersteinDistance p L (WassersteinDRO.Duality.empiricalDistribution s)
            ≤ WassersteinDRO.Duality.wassersteinDistance p (WassersteinDRO.Duality.empiricalDistribution y) L
              + ((m : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (‖y i - s i‖ ^ p)) ^ (1 / p) := by
        intro d n y s L
        have hp : 1 ≤ p := hconc.2.1
        have hp0 : 0 < p := by linarith
        set K := ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (‖y i - s i‖ ^ p)) ^ (1 / p) with hK
        set μy := WassersteinDRO.Duality.empiricalDistribution y with hμy
        set μs := WassersteinDRO.Duality.empiricalDistribution s with hμs
        have hμyapp : ∀ T, MeasurableSet T → μy T = (n : ℝ≥0∞)⁻¹ * ∑ j, T.indicator 1 (y j) := by
          intro T hT
          simp only [hμy, WassersteinDRO.Duality.empiricalDistribution, Measure.smul_apply,
            Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul, Measure.dirac_apply' _ hT]
        have hμsapp : ∀ T, MeasurableSet T → μs T = (n : ℝ≥0∞)⁻¹ * ∑ j, T.indicator 1 (s j) := by
          intro T hT
          simp only [hμs, WassersteinDRO.Duality.empiricalDistribution, Measure.smul_apply,
            Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul, Measure.dirac_apply' _ hT]
        set W := WassersteinDRO.Duality.wassersteinDistance p L μs with hW
        have key : ∀ π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
            π.map Prod.fst = μy ∧ π.map Prod.snd = L →
            W ≤ (∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) + K := by
          rintro π ⟨hπ1, hπ2⟩
          set S : Fin n → Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
            fun i => Prod.fst ⁻¹' {y i} with hSdef
          have hSm : ∀ i, MeasurableSet (S i) := fun i => measurable_fst (measurableSet_singleton _)
          set w : Fin n → ℝ≥0∞ := fun i => ∑ j, ({y i} : Set _).indicator 1 (y j) with hwdef
          have hw0 : ∀ i, w i ≠ 0 := by
            intro i hi
            have := (Finset.sum_eq_zero_iff.mp hi) i (Finset.mem_univ _)
            simp at this
          have hwt : ∀ i, w i ≠ ⊤ := by
            intro i
            exact ENNReal.sum_ne_top.mpr (fun j _ => by
              by_cases h : y j = y i <;> simp [Set.indicator, h])
          have hπS : ∀ i, π (S i) = (n : ℝ≥0∞)⁻¹ * w i := by
            intro i
            rw [← Measure.map_apply measurable_fst (measurableSet_singleton _), hπ1,
              hμyapp _ (measurableSet_singleton _)]
          have hae : ∀ᵐ q ∂π, q.1 ∈ Set.range y := by
            have hm : MeasurableSet (Set.range y)ᶜ := (Set.finite_range y).measurableSet.compl
            rw [ae_iff]
            change π (Prod.fst ⁻¹' (Set.range y)ᶜ) = 0
            rw [← Measure.map_apply measurable_fst hm, hπ1, hμyapp _ hm]
            simp
          have hdec : ∀ φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞, Measurable φ →
              ∫⁻ q, φ q ∂π = ∑ i, (w i)⁻¹ * ∫⁻ q in S i, φ q ∂π := by
            intro φ hφ
            have hpt : ∀ᵐ q ∂π, φ q = ∑ i, (w i)⁻¹ * (S i).indicator φ q := by
              filter_upwards [hae] with q hq
              obtain ⟨j, hj⟩ := hq
              have e : ∀ i, (w i)⁻¹ * (S i).indicator φ q =
                  ({y j} : Set _).indicator 1 (y i) * ((w j)⁻¹ * φ q) := by
                intro i
                by_cases h : y i = y j
                · have hwij : w i = w j := by simp only [hwdef, h]
                  have : q ∈ S i := by simp [hSdef, ← hj, h]
                  rw [Set.indicator_of_mem this, hwij]; simp [h]
                · have : q ∉ S i := by
                    simp only [hSdef, Set.mem_preimage, Set.mem_singleton_iff, ← hj]
                    exact fun h' => h h'.symm
                  rw [Set.indicator_of_notMem this]; simp [h]
              rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.sum_mul, ← mul_assoc]
              change φ q = w j * (w j)⁻¹ * φ q
              rw [ENNReal.mul_inv_cancel (hw0 j) (hwt j), one_mul]
            rw [lintegral_congr_ae hpt, lintegral_finset_sum _ (fun i _ =>
              (hφ.indicator (hSm i)).const_mul _)]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [lintegral_const_mul _ (hφ.indicator (hSm i)), lintegral_indicator (hSm i)]
          set π' : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
            ∑ i, (w i)⁻¹ • (π.restrict (S i)).map (fun q => (q.2, s i)) with hπ'
          have hmk : ∀ i, Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
              (q.2, s i)) := fun i => measurable_snd.prodMk measurable_const
          have hc1 : π'.map Prod.fst = L := by
            ext T hT
            rw [Measure.map_apply measurable_fst hT, ← hπ2, Measure.map_apply measurable_snd hT]
            have := hdec ((Prod.snd ⁻¹' T).indicator 1) (measurable_const.indicator (measurable_snd hT))
            rw [lintegral_indicator_one (measurable_snd hT)] at this
            rw [this, hπ']
            simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Measure.map_apply (hmk i) (measurable_fst hT), lintegral_indicator_one (measurable_snd hT)]
            rfl
          have hc2 : π'.map Prod.snd = μs := by
            ext T hT
            rw [Measure.map_apply measurable_snd hT, hμsapp T hT, hπ']
            simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Measure.map_apply (hmk i) (measurable_snd hT)]
            by_cases hsi : s i ∈ T
            · have : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => (q.2, s i)) ⁻¹'
                  (Prod.snd ⁻¹' T) = Set.univ := by ext q; simp [hsi]
              rw [this, Measure.restrict_apply_univ, hπS, Set.indicator_of_mem hsi]
              simp only [Pi.one_apply, mul_one]
              rw [mul_comm ((n : ℝ≥0∞)⁻¹), ← mul_assoc, ENNReal.inv_mul_cancel (hw0 i) (hwt i), one_mul]
            · have : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => (q.2, s i)) ⁻¹'
                  (Prod.snd ⁻¹' T) = ∅ := by ext q; simp [hsi]
              rw [this, Set.indicator_of_notMem hsi]; simp
          have hWle : W ≤ (∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π') ^ (1 / p) := by
            unfold W WassersteinDRO.Duality.wassersteinDistance
            exact ENNReal.rpow_le_rpow (iInf₂_le π' ⟨hc1, hc2⟩) (by positivity)
          refine hWle.trans ?_
          set γ : Measure (Fin n × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
            ∑ i, (w i)⁻¹ • (π.restrict (S i)).map (Prod.mk i) with hγdef
          have hγ : ∀ F : Fin n × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞,
              Measurable F → ∫⁻ z, F z ∂γ = ∑ i, (w i)⁻¹ * ∫⁻ q in S i, F (i, q) ∂π := by
            intro F hF
            rw [hγdef, lintegral_finset_sum_measure]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [lintegral_smul_measure, lintegral_map hF measurable_prodMk_left]; rfl
          have hsm : Measurable (fun z : Fin n × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
              s z.1) := (measurable_of_finite s).comp measurable_fst
          set Fa := fun z : Fin n × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
            ENNReal.ofReal ‖z.2.1 - z.2.2‖ with hFa
          set Gb := fun z : Fin n × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
            ENNReal.ofReal ‖z.2.1 - s z.1‖ with hGb
          have hFam : Measurable Fa :=
            ENNReal.measurable_ofReal.comp ((measurable_snd.fst.sub measurable_snd.snd).norm)
          have hGbm : Measurable Gb :=
            ENNReal.measurable_ofReal.comp ((measurable_snd.fst.sub hsm).norm)
          have hHm : Measurable (fun z : Fin n × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
              ENNReal.ofReal ‖z.2.2 - s z.1‖ ^ p) :=
            (ENNReal.measurable_ofReal.comp ((measurable_snd.snd.sub hsm).norm)).pow_const _
          have e1 : ∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π' =
              ∫⁻ z, ENNReal.ofReal ‖z.2.2 - s z.1‖ ^ p ∂γ := by
            rw [hγ _ hHm, hπ', lintegral_finset_sum_measure]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [lintegral_smul_measure, lintegral_map _ (hmk i)]
            · simp only [smul_eq_mul]
              congr 1
              refine lintegral_congr (fun q => ?_)
              rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
            · exact ENNReal.measurable_ofReal.comp
                (((measurable_fst.sub measurable_snd).norm).pow_const _)
          have e2 : ∫⁻ z, Fa z ^ p ∂γ = ∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π := by
            rw [hγ _ (hFam.pow_const _), hdec (fun q => ENNReal.ofReal (‖q.1 - q.2‖ ^ p)) (ENNReal.measurable_ofReal.comp
                (((measurable_fst.sub measurable_snd).norm).pow_const _))]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            congr 1
            refine lintegral_congr (fun q => ?_)
            simp only [hFa]
            rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
          have e3 : ∫⁻ z, Gb z ^ p ∂γ = (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (‖y i - s i‖ ^ p) := by
            rw [hγ _ (hGbm.pow_const _), Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have : ∫⁻ q in S i, Gb (i, q) ^ p ∂π = ∫⁻ q in S i, ENNReal.ofReal (‖y i - s i‖ ^ p) ∂π := by
              refine setLIntegral_congr_fun (hSm i) (fun q hq => ?_)
              simp only [hSdef, Set.mem_preimage, Set.mem_singleton_iff] at hq
              simp only [hGb, hq]
              rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
            rw [this, setLIntegral_const, hπS]
            rw [mul_comm _ ((n : ℝ≥0∞)⁻¹ * w i), ← mul_assoc, mul_comm (w i)⁻¹, mul_assoc (n : ℝ≥0∞)⁻¹,
              mul_assoc (n : ℝ≥0∞)⁻¹, ENNReal.mul_inv_cancel (hw0 i) (hwt i), one_mul]
          have hle : ∫⁻ z, ENNReal.ofReal ‖z.2.2 - s z.1‖ ^ p ∂γ ≤ ∫⁻ z, (Fa + Gb) z ^ p ∂γ := by
            refine lintegral_mono (fun z => ENNReal.rpow_le_rpow ?_ hp0.le)
            simp only [Pi.add_apply, hFa, hGb]
            rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc ‖z.2.2 - s z.1‖ = ‖(z.2.2 - z.2.1) + (z.2.1 - s z.1)‖ := by congr 1; abel
              _ ≤ ‖z.2.2 - z.2.1‖ + ‖z.2.1 - s z.1‖ := norm_add_le _ _
              _ = _ := by rw [norm_sub_rev]
          rw [e1, ← e2, hK, ← e3]
          exact (ENNReal.rpow_le_rpow hle (by positivity)).trans
            (ENNReal.lintegral_Lp_add_le hFam.aemeasurable hGbm.aemeasurable hp)
        by_cases hWK : W ≤ K
        · exact le_add_left hWK
        have h1 : (W - K) ^ p ≤ ⨅ (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
            (_ : π.map Prod.fst = μy ∧ π.map Prod.snd = L),
            ∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π := by
          refine le_iInf₂ (fun π hπ => ?_)
          have := tsub_le_iff_right.mpr (key π hπ)
          rw [one_div, ENNReal.le_rpow_inv_iff hp0] at this
          exact this
        have h2 : W - K ≤ WassersteinDRO.Duality.wassersteinDistance p μy L := by
          unfold WassersteinDRO.Duality.wassersteinDistance
          rw [one_div, ENNReal.le_rpow_inv_iff hp0]; exact h1
        exact tsub_le_iff_right.mp h2 |>.trans (by rw [add_comm])
      have hprojG : ∀ (K : Set (E dy)) (pr : E dy → E dy),
          Convex ℝ K → ResidualsDRO.Wass.IsNearestPointProj K pr → ∀ v y, y ∈ K → ‖pr v - y‖ ≤ ‖v - y‖ := by
        intro K pr hK hpr v y hy
        obtain ⟨hPv, hmin⟩ := hpr v
        have hinf : ‖v - pr v‖ = ⨅ w : K, ‖v - w‖ := by
          have : Nonempty K := ⟨⟨_, hPv⟩⟩
          apply le_antisymm
          · exact le_ciInf (fun w => hmin w w.2)
          · exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨pr v, hPv⟩ : K)
        have hin := (norm_eq_iInf_iff_real_inner_le_zero hK hPv).mp hinf y hy
        have e : v - y = (v - pr v) - (y - pr v) := by abel
        have h2 : ‖pr v - y‖ ^ 2 ≤ ‖v - y‖ ^ 2 := by
          rw [e, norm_sub_sq_real (v - pr v) (y - pr v), ← norm_neg (pr v - y), neg_sub]
          nlinarith [sq_nonneg ‖v - pr v‖]
        nlinarith [norm_nonneg (pr v - y), norm_nonneg (v - y)]
      obtain ⟨hxX, hP, hPε, hPX, hPXc, hZne, hZc, hYne, hYcl, hYcv, hproj, hprojm, hfm, hint,
        hmean, hae, haeω, hcint, hglsc⟩ := hst
      obtain ⟨zs, hzsZ, hzsmin⟩ := hglsc.exists_isMinOn hZne hZc
      have hvstar : vstar M x = g M x zs := by
        unfold vstar
        exact IsLeast.csInf_eq ⟨⟨zs, hzsZ, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hzsmin hu⟩
      have hzsS : zs ∈ solutions M x := ⟨hzsZ, fun u hu => hzsmin hu⟩
      obtain ⟨F, hF⟩ : ∃ F : ℕ → Ω → E dz → ℝ, ∀ n ω z,
          F n ω z = (wobj M x p (radii κ p a c₁ c₂ dy α n) n ω z).toReal := ⟨_, fun _ _ _ => rfl⟩
      have hW : ∀ n, 1 ≤ n → ∀ ω,
          wvalue M x p (radii κ p a c₁ c₂ dy α n) n ω = F n ω (zhat n ω) ∧
          ∀ z ∈ M.Z, F n ω (zhat n ω) ≤ F n ω z := by
        intro n hn ω
        obtain ⟨hreal, hlsc⟩ := hreg n hn ω
        obtain ⟨hzZ, hzeq⟩ := hz n hn ω
        obtain ⟨z0, hz0Z, hz0min⟩ := hlsc.exists_isMinOn hZne hZc
        obtain ⟨t0, ht0⟩ := hreal z0 hz0Z
        have hI : erDROValue M.Z M.c (radii κ p a c₁ c₂ dy α n) p M.D.𝒴 (PER M x n ω) = (t0 : EReal) := by
          apply le_antisymm
          · rw [← ht0]; exact iInf₂_le z0 hz0Z
          · apply le_iInf₂
            intro z hzZ'
            obtain ⟨t, ht⟩ := hreal z hzZ'
            have := hz0min hzZ'
            simp only [Set.mem_ofPred_eq] at this
            change t0 ≤ wobj M x p (radii κ p a c₁ c₂ dy α n) n ω z
            rw [ht0, ht] at this
            rw [ht]; simpa using this
        have hWv : wvalue M x p (radii κ p a c₁ c₂ dy α n) n ω = t0 := by
          unfold wvalue; rw [hI]; rfl
        have hFz : F n ω (zhat n ω) = t0 := by
          rw [hF, hzeq, hWv]; rfl
        refine ⟨by rw [hWv, hFz], fun z hzZ' => ?_⟩
        rw [hFz]
        have := hz0min hzZ'
        simp only [Set.mem_ofPred_eq] at this
        rw [ht0] at this
        rw [hF]; simpa using this
      have hφ : Measurable (fun e : E dy => M.D.fstar x + e) := measurable_const_add _
      have hlawae : ∀ᵐ y ∂(law M x), y ∈ M.D.𝒴 :=
        (ae_map_iff hφ.aemeasurable hYcl.measurableSet).mpr hae
      have hcsm : ∀ z ∈ M.Z, AEStronglyMeasurable (M.c z) (law M x) := by
        intro z hzZ
        have := (h3.2.1 z hzZ).aestronglyMeasurable (μ := law M x) hYcl.measurableSet
        rwa [Measure.restrict_eq_self_of_ae_mem hlawae] at this
      have hgle : ∀ n, 1 ≤ n → ∀ ω, law M x ∈ WassersteinDRO.Duality.ambiguitySet
          (radii κ p a c₁ c₂ dy α n) p M.D.𝒴 (PER M x n ω) → ∀ z ∈ M.Z, g M x z ≤ F n ω z := by
        intro n hn ω hmem z hzZ
        obtain ⟨t, ht⟩ := (hreg n hn ω).1 z hzZ
        have hintl : Integrable (M.c z) (law M x) :=
          (integrable_map_measure (hcsm z hzZ) hφ.aemeasurable).mpr (hcint z hzZ)
        have hgeq : g M x z = WassersteinDRO.Duality.nominalRisk (law M x) (M.c z) := by
          unfold WassersteinDRO.Duality.nominalRisk g trueObjective
          unfold law condLaw
          rw [integral_map hφ.aemeasurable (hcsm z hzZ)]
        have hle : ((g M x z : ℝ) : EReal) ≤ wobj M x p (radii κ p a c₁ c₂ dy α n) n ω z := by
          unfold wobj WassersteinDRO.Duality.worstCaseRisk
          rw [hgeq]
          exact le_iSup₂_of_le (law M x) hmem (le_iSup_of_le hintl le_rfl)
        rw [hF, ht]; rw [ht] at hle; exact EReal.coe_le_coe_iff.mp hle
      have hball : ∀ n, 1 ≤ n → P {ω | law M x ∉ WassersteinDRO.Duality.ambiguitySet
          (radii κ p a c₁ c₂ dy α n) p M.D.𝒴 (PER M x n ω)} ≤ ENNReal.ofReal (α n) := by
        intro n hn
        obtain ⟨hαpos, hαlt⟩ := hA6.1 n hn
        obtain ⟨hκpos, hPA, hPB⟩ := hA2 n hn (α n / 4) (by linarith) (by linarith)
        set A := {ω | κ n (α n / 4) ^ p < ‖M.D.fstar x - M.D.fhat n ω x‖ ^ p} with hAdef
        set B := {ω | κ n (α n / 4) ^ p < (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ p} with hBdef
        set C := {ω | ENNReal.ofReal (ResidualsDRO.Wass.kappa2 c₁ c₂ a p dy n (α n)) ≤
          WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (law M x) ∧
          0 < WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (law M x)} with hCdef
        set N := {ω | ¬ ∀ i : Fin n, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴} with hNdef
        have hPN : P N = 0 := by
          have : ∀ᵐ ω ∂P, ∀ i : Fin n, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴 := by
            rw [ae_all_iff]; intro i; filter_upwards [haeω i] with ω hω using hω.2
          exact this
        have hPC : P C ≤ ENNReal.ofReal (α n / 2) := by
          obtain ⟨hdy, hp1, hpne, hA1, hc1, hc2, hLB⟩ := hconc
          have hLBn := hLB n hn
          have hnpos : (0:ℝ) < n := by exact_mod_cast hn
          have hpa : p < a := hA1.1
          have hppos : 0 < p := by linarith
          have hapos : 0 < a := by linarith
          have hdypos : (0:ℝ) < dy := by exact_mod_cast hdy
          have hL0 : Real.log (2 * c₁ * (α n)⁻¹) ≤ 0 → c₁ ≤ α n / 2 := by
            intro hl
            have h1 : 2 * c₁ * (α n)⁻¹ ≤ 1 := by
              by_contra hc; push_neg at hc
              have := Real.log_pos hc; linarith
            have : 2 * c₁ ≤ α n := by
              rwa [mul_inv_le_iff₀ hαpos, one_mul] at h1
            linarith
          have hgen : ∀ κ' : ℝ, 0 < κ' → c₁ ≤ α n / 2 →
              P {ω | ENNReal.ofReal κ' ≤ WassersteinDRO.Duality.wassersteinDistance p
                (Pstar M x n ω) (law M x)} ≤ ENNReal.ofReal (α n / 2) := by
            intro κ' hκ' hc
            refine (hLBn κ' hκ').trans (ENNReal.ofReal_le_ofReal ?_)
            have hE : ∀ r : ℝ, c₁ * Real.exp (-c₂ * n * κ' ^ r) ≤ α n / 2 := by
              intro r
              have : Real.exp (-c₂ * n * κ' ^ r) ≤ 1 := by
                rw [Real.exp_le_one_iff]
                have := Real.rpow_pos_of_pos hκ' r
                have : 0 ≤ c₂ * n * κ' ^ r := by positivity
                linarith
              calc c₁ * Real.exp (-c₂ * n * κ' ^ r) ≤ c₁ * 1 := by gcongr
                _ ≤ _ := by linarith
            split_ifs
            · exact hE _
            · exact hE _
          have hC' : C ⊆ {ω | ENNReal.ofReal (ResidualsDRO.Wass.kappa2 c₁ c₂ a p dy n (α n)) ≤
              WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (law M x)} :=
            fun ω hω => hω.1
          by_cases hk : 0 < ResidualsDRO.Wass.kappa2 c₁ c₂ a p dy n (α n)
          · by_cases hl : Real.log (2 * c₁ * (α n)⁻¹) ≤ 0
            · exact (measure_mono hC').trans (hgen _ hk (hL0 hl))
            · push_neg at hl
              refine (measure_mono hC').trans ((hLBn _ hk).trans (ENNReal.ofReal_le_ofReal ?_))
              have hb : 0 < Real.log (2 * c₁ * (α n)⁻¹) / (c₂ * n) := by positivity
              have hcL : c₁ * Real.exp (-c₂ * n * (Real.log (2 * c₁ * (α n)⁻¹) / (c₂ * n)))
                  ≤ α n / 2 := by
                have e1 : -c₂ * n * (Real.log (2 * c₁ * (α n)⁻¹) / (c₂ * n)) =
                    -Real.log (2 * c₁ * (α n)⁻¹) := by field_simp
                rw [e1, Real.exp_neg, Real.exp_log (by positivity)]
                apply le_of_eq
                field_simp
              have hem : min (p / dy) (1 / 2) * max ((dy : ℝ) / p) 2 = 1 := by
                rcases le_total (p / dy) (1 / 2) with h | h
                · have : 2 ≤ (dy : ℝ) / p := by
                    rw [div_le_iff₀ hdypos] at h; rw [le_div_iff₀ hppos]; linarith
                  rw [min_eq_left h, max_eq_left this]; field_simp
                · have : (dy : ℝ) / p ≤ 2 := by
                    rw [le_div_iff₀ hdypos] at h; rw [div_le_iff₀ hppos]; linarith
                  rw [min_eq_right h, max_eq_right this]; norm_num
              have hepos : 0 < min (p / dy) (1 / 2) := lt_min (by positivity) (by norm_num)
              unfold ResidualsDRO.Wass.kappa2
              split_ifs with h1 h2 h2
              · rw [← Real.rpow_mul hb.le, hem, Real.rpow_one]; exact hcL
              · exfalso; apply h2
                apply Real.rpow_le_one hb.le _ hepos.le
                rw [div_le_one (by positivity)]
                rw [div_le_iff₀ hc2] at h1; linarith
              · exfalso
                have hb1 : 1 < Real.log (2 * c₁ * (α n)⁻¹) / (c₂ * n) := by
                  rw [one_lt_div (by positivity)]
                  push_neg at h1; rw [lt_div_iff₀ hc2] at h1; linarith
                have := Real.one_lt_rpow hb1 (by positivity : 0 < p / a)
                linarith
              · rw [← Real.rpow_mul hb.le, div_mul_div_comm, mul_comm p a, div_self (by positivity),
                  Real.rpow_one]; exact hcL
          · have hl : Real.log (2 * c₁ * (α n)⁻¹) ≤ 0 := by
              by_contra hl; push_neg at hl
              apply hk
              have hb : 0 < Real.log (2 * c₁ * (α n)⁻¹) / (c₂ * n) := by positivity
              unfold ResidualsDRO.Wass.kappa2
              split_ifs
              · exact Real.rpow_pos_of_pos hb _
              · exact Real.rpow_pos_of_pos hb _
            have hc := hL0 hl
            have hmono : Monotone (fun m : ℕ => {ω | ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤
                WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (law M x)}) := by
              intro m m' hmm' ω hω
              simp only [Set.mem_ofPred_eq] at hω ⊢
              refine le_trans (ENNReal.ofReal_le_ofReal ?_) hω
              have : (m : ℝ) ≤ m' := by exact_mod_cast hmm'
              gcongr
            have hsub : C ⊆ ⋃ m : ℕ, {ω | ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤
                WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (law M x)} := by
              intro ω hω
              obtain ⟨_, hpos⟩ := hω
              rw [Set.mem_iUnion]
              by_cases htop : WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (law M x) = ⊤
              · exact ⟨0, by simp only [Set.mem_ofPred_eq]; rw [htop]; exact le_top⟩
              · have hr : 0 < (WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω)
                    (law M x)).toReal := ENNReal.toReal_pos hpos.ne' htop
                obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
                refine ⟨m, ?_⟩
                simp only [Set.mem_ofPred_eq]
                rw [← ENNReal.ofReal_toReal htop]
                exact ENNReal.ofReal_le_ofReal hm.le
            refine (measure_mono hsub).trans ?_
            rw [hmono.measure_iUnion]
            exact iSup_le (fun m => hgen _ (by positivity) hc)
        have hincl : {ω | law M x ∉ WassersteinDRO.Duality.ambiguitySet
            (radii κ p a c₁ c₂ dy α n) p M.D.𝒴 (PER M x n ω)} ⊆ ((A ∪ B) ∪ C) ∪ N := by
          have hp1 : 1 ≤ p := hconc.2.1
          have hp0 : 0 < p := by linarith
          have hc2 : 0 < c₂ := hconc.2.2.2.2.2.1
          intro ω hω
          by_contra hc
          simp only [Set.mem_union, not_or] at hc
          obtain ⟨⟨⟨hnA, hnB⟩, hnC⟩, hnN⟩ := hc
          apply hω
          set κ0 := κ n (α n / 4) with hκ0
          have hnA' : ‖M.D.fstar x - M.D.fhat n ω x‖ ≤ κ0 := by
            have : ¬ (κ0 ^ p < ‖M.D.fstar x - M.D.fhat n ω x‖ ^ p) := hnA
            push_neg at this
            exact (Real.rpow_le_rpow_iff (norm_nonneg _) hκpos.le hp0).mp this
          have hnB' : (n : ℝ)⁻¹ * ∑ i : Fin n,
              ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ p ≤ κ0 ^ p := by
            have : ¬ (κ0 ^ p < (n : ℝ)⁻¹ * ∑ i : Fin n,
              ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ p) := hnB
            push_neg at this; exact this
          have hnN' : ∀ i : Fin n, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴 := by
            by_contra h'; exact hnN h'
          have hnC' : WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (law M x) ≤
              ENNReal.ofReal (ResidualsDRO.Wass.kappa2 c₁ c₂ a p dy n (α n)) := by
            by_cases h0 : WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (law M x) = 0
            · rw [h0]; exact bot_le
            · by_contra hlt; push_neg at hlt; exact hnC ⟨hlt.le, pos_iff_ne_zero.mpr h0⟩
          have hprojle := hprojG _ _ hYcv hproj
          have hdist : ∀ i : Fin n, ‖(M.D.fstar x + M.D.eps i ω) - M.D.proj (M.D.fhat n ω x +
              ResidualsDRO.Wass.residual M.D.fstar (M.D.fhat n ω) (fun i : Fin n => M.D.xs i ω)
                (fun i : Fin n => M.D.eps i ω) i)‖ ≤
              ‖M.D.fstar x - M.D.fhat n ω x‖ + ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ := by
            intro i
            rw [norm_sub_rev]
            refine (hprojle _ _ (hnN' i)).trans ?_
            unfold ResidualsDRO.Wass.residual
            calc _ = ‖(M.D.fhat n ω x - M.D.fstar x) +
                  (M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω))‖ := by congr 1; abel
              _ ≤ _ := by
                refine (norm_add_le _ _).trans (le_of_eq ?_)
                rw [norm_sub_rev (M.D.fhat n ω x) (M.D.fstar x)]
          have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
          have hreal : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(M.D.fstar x + M.D.eps i ω) - M.D.proj (M.D.fhat n ω x +
              ResidualsDRO.Wass.residual M.D.fstar (M.D.fhat n ω) (fun i : Fin n => M.D.xs i ω)
                (fun i : Fin n => M.D.eps i ω) i)‖ ^ p ≤ (2 * κ0) ^ p := by
            set A0 := ‖M.D.fstar x - M.D.fhat n ω x‖ with hA0
            have hterm : ∀ i : Fin n, ‖(M.D.fstar x + M.D.eps i ω) - M.D.proj (M.D.fhat n ω x +
                ResidualsDRO.Wass.residual M.D.fstar (M.D.fhat n ω) (fun i : Fin n => M.D.xs i ω)
                  (fun i : Fin n => M.D.eps i ω) i)‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (A0 ^ p +
                  ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ p) := by
              intro i
              refine (Real.rpow_le_rpow (norm_nonneg _) (hdist i) hp0.le).trans ?_
              have := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨A0, norm_nonneg _⟩
                ⟨_, norm_nonneg (M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω))⟩ hp1
              have := NNReal.coe_le_coe.mpr this
              push_cast at this
              exact this
            calc _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (2 : ℝ) ^ (p - 1) * (A0 ^ p +
                  ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ p) := by
                  gcongr with i; exact hterm i
              _ = (2 : ℝ) ^ (p - 1) * (A0 ^ p + (n : ℝ)⁻¹ * ∑ i : Fin n,
                  ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ p) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul]
                  field_simp
              _ ≤ (2 : ℝ) ^ (p - 1) * (κ0 ^ p + κ0 ^ p) := by
                  gcongr
              _ = (2 * κ0) ^ p := by
                  rw [Real.mul_rpow (by norm_num) hκpos.le, Real.rpow_sub_one (by norm_num)]
                  ring
          have hKle : ((n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ENNReal.ofReal (‖(M.D.fstar x + M.D.eps i ω) -
              M.D.proj (M.D.fhat n ω x + ResidualsDRO.Wass.residual M.D.fstar (M.D.fhat n ω)
                (fun i : Fin n => M.D.xs i ω) (fun i : Fin n => M.D.eps i ω) i)‖ ^ p)) ^ (1 / p)
              ≤ ENNReal.ofReal (2 * κ0) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hnpos,
              ← ENNReal.ofReal_mul (by positivity)]
            refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hreal) (by positivity)).trans ?_
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div,
              Real.rpow_rpow_inv (by positivity) hp0.ne']
          have hκ2nn : 0 ≤ ResidualsDRO.Wass.kappa2 c₁ c₂ a p dy n (α n) := by
            unfold ResidualsDRO.Wass.kappa2
            split_ifs with hb
            · by_cases hb0 : 0 ≤ Real.log (2 * c₁ * (α n)⁻¹) / (c₂ * n)
              · exact Real.rpow_nonneg hb0 _
              · push_neg at hb0
                rw [Real.rpow_def_of_neg hb0]
                refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
                · have : 0 ≤ min (p / (dy : ℝ)) (1 / 2) := le_min (by positivity) (by norm_num)
                  nlinarith [Real.pi_pos]
                · have : min (p / (dy : ℝ)) (1 / 2) ≤ 1 / 2 := min_le_right _ _
                  nlinarith [Real.pi_pos]
            · push_neg at hb
              have hl : 0 < Real.log (2 * c₁ * (α n)⁻¹) := by
                by_contra hl; push_neg at hl
                have : Real.log (2 * c₁ * (α n)⁻¹) / c₂ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hl hc2.le
                linarith
              exact Real.rpow_nonneg (by positivity) _
          refine ⟨?_, ?_, ?_⟩
          · unfold law condLaw
            rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, measure_univ]
          · exact ae_iff.mp hlawae
          · calc WassersteinDRO.Duality.wassersteinDistance p (law M x) (PER M x n ω)
                ≤ WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (law M x) +
                  ((n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ENNReal.ofReal (‖(M.D.fstar x + M.D.eps i ω) -
                    M.D.proj (M.D.fhat n ω x + ResidualsDRO.Wass.residual M.D.fstar (M.D.fhat n ω)
                    (fun i : Fin n => M.D.xs i ω) (fun i : Fin n => M.D.eps i ω) i)‖ ^ p)) ^ (1 / p) :=
                  hglue _ _ _
              _ ≤ ENNReal.ofReal (ResidualsDRO.Wass.kappa2 c₁ c₂ a p dy n (α n)) +
                  ENNReal.ofReal (2 * κ0) := add_le_add hnC' hKle
              _ = ENNReal.ofReal (radii κ p a c₁ c₂ dy α n) := by
                  rw [← ENNReal.ofReal_add hκ2nn (by positivity)]
                  unfold radii ResidualsDRO.Wass.radius ResidualsDRO.Wass.kappa1
                  rw [add_comm]
        calc _ ≤ P (((A ∪ B) ∪ C) ∪ N) := measure_mono hincl
          _ ≤ P ((A ∪ B) ∪ C) + P N := measure_union_le _ _
          _ ≤ (P A + P B) + P C + 0 := by
              rw [hPN]; gcongr
              exact (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
          _ ≤ ENNReal.ofReal (α n / 4) + ENNReal.ofReal (α n / 4) + ENNReal.ofReal (α n / 2) + 0 := by
              gcongr
          _ = ENNReal.ofReal (α n) := by
              rw [add_zero, ← ENNReal.ofReal_add (by linarith) (by linarith),
                ← ENNReal.ofReal_add (by linarith) (by linarith)]
              congr 1; ring
      have hL : ∀ n, 1 ≤ n → P {ω | ∃ z ∈ M.Z, F n ω z < g M x z} ≤ ENNReal.ofReal (α n) := by
        intro n hn
        refine le_trans (measure_mono ?_) (hball n hn)
        intro ω hω hmem
        obtain ⟨z, hzZ, hlt⟩ := hω
        exact absurd (hgle n hn ω hmem z hzZ) (not_le.mpr hlt)
      have hα0 : Tendsto (fun n => ENNReal.ofReal (α n)) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal hA6.2.1.tendsto_atTop_zero
        simpa using this
      have hU : ∀ η : ℝ, 0 < η →
          Tendsto (fun n => P {ω | g M x zs + η < F n ω zs}) atTop (𝓝 0) := by
        intro η hη
        have hp : 1 ≤ p := hconc.2.1
        obtain ⟨B, hB, hcb'⟩ := h3.2.2
        have hlawP : IsProbabilityMeasure (law M x) := Measure.isProbabilityMeasure_map hφ.aemeasurable
        have hp0' : 0 < p := by linarith
        have hmlaw : Integrable (fun y : E dy => 1 + ‖y‖ ^ p) (law M x) := by
          obtain ⟨hpa, hexp⟩ := hconc.2.2.2.1
          have hmm : Measurable (fun y : E dy => 1 + ‖y‖ ^ p) :=
            measurable_const.add (measurable_norm.pow_const p)
          refine (integrable_map_measure hmm.aestronglyMeasurable hφ.aemeasurable).mpr ?_
          have hbd : Integrable (fun e : E dy => 1 + 2 ^ (p - 1) * (‖M.D.fstar x‖ ^ p +
              (1 + Real.exp (‖e‖ ^ a)))) M.Pε :=
            (integrable_const _).add (((integrable_const _).add ((integrable_const _).add hexp)).const_mul _)
          refine hbd.mono' (hmm.comp hφ).aestronglyMeasurable (ae_of_all _ (fun e => ?_))
          simp only [Function.comp_apply]
          have hpowR : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (u + v) ^ p ≤ 2 ^ (p - 1) * (u ^ p + v ^ p) := by
            intro u v hu hv
            have := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨u, hu⟩ ⟨v, hv⟩ hp
            have := NNReal.coe_le_coe.mpr this
            push_cast at this
            exact this
          have hpow2 := hpowR _ _ (norm_nonneg (M.D.fstar x)) (norm_nonneg e)
          have h1 : ‖M.D.fstar x + e‖ ^ p ≤ (‖M.D.fstar x‖ + ‖e‖) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0'.le
          have h2 : ‖e‖ ^ p ≤ 1 + Real.exp (‖e‖ ^ a) := by
            by_cases he : ‖e‖ ≤ 1
            · have := Real.rpow_le_one (norm_nonneg e) he hp0'.le
              linarith [Real.exp_pos (‖e‖ ^ a)]
            · push_neg at he
              have h3 : ‖e‖ ^ p ≤ ‖e‖ ^ a := Real.rpow_le_rpow_of_exponent_le he.le hpa.le
              have h4 := Real.add_one_le_exp (‖e‖ ^ a)
              linarith
          have h2p' : (0 : ℝ) ≤ 2 ^ (p - 1) := by positivity
          have h5 : 2 ^ (p - 1) * (‖M.D.fstar x‖ ^ p + ‖e‖ ^ p) ≤
              2 ^ (p - 1) * (‖M.D.fstar x‖ ^ p + (1 + Real.exp (‖e‖ ^ a))) := by gcongr
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          linarith [hpow2, h1, h5]
        have hcl : Integrable (M.c zs) (law M x) :=
          (integrable_map_measure (hcsm zs hzsZ) hφ.aemeasurable).mpr (hcint zs hzsZ)
        have hgeq : g M x zs = ∫ y, M.c zs y ∂(law M x) := by
          unfold g trueObjective law condLaw
          rw [integral_map hφ.aemeasurable (hcsm zs hzsZ)]
        have hl2 : law M x M.D.𝒴ᶜ = 0 := ae_iff.mp hlawae
        obtain ⟨θ, hθpos, hθ⟩ := hDetG M.D.𝒴 (M.c zs) B (law M x) hp hlawP hYcl hB (hcb' zs hzsZ)
          (h3.2.1 zs hzsZ) hmlaw hl2 hcl η hη
        have hYm : MeasurableSet M.D.𝒴 := hYcl.measurableSet
        have hs : Tendsto (fun n => ENNReal.ofReal (radii κ p a c₁ c₂ dy α n) ^ p) atTop (𝓝 0) := by
          have h1 := ENNReal.tendsto_ofReal hA6.2.2
          rw [ENNReal.ofReal_zero] at h1
          have h2 := h1.ennrpow_const p
          rwa [ENNReal.zero_rpow_of_pos hp0'] at h2
        have hev : ∀ᶠ n in atTop, ENNReal.ofReal (radii κ p a c₁ c₂ dy α n) ^ p < ENNReal.ofReal θ :=
          (tendsto_order.1 hs).2 _ (ENNReal.ofReal_pos.mpr hθpos)
        have hdet : ∀ n, 1 ≤ n → ENNReal.ofReal (radii κ p a c₁ c₂ dy α n) ^ p < ENNReal.ofReal θ →
            ∀ ω, law M x ∈ WassersteinDRO.Duality.ambiguitySet (radii κ p a c₁ c₂ dy α n) p M.D.𝒴
              (PER M x n ω) → F n ω zs ≤ g M x zs + η / 2 := by
          intro n hn hsn ω hmem
          set ζ := radii κ p a c₁ c₂ dy α n with hζ
          set Pn := PER M x n ω with hPn
          have hPY : Pn M.D.𝒴ᶜ = 0 := by
            rw [hPn]
            unfold PER ResidualsDRO.Wass.erEmpirical WassersteinDRO.Duality.empiricalDistribution
            rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
            simp [Measure.dirac_apply' _ hYm.compl, (hproj _).1]
          have hext : ∀ Q : Measure (E dy), WassersteinDRO.Duality.wassersteinDistance p Q Pn ≤
              ENNReal.ofReal ζ → ∃ π : Measure (E dy × E dy), π.map Prod.fst = Q ∧
                π.map Prod.snd = Pn ∧ ∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π < ENNReal.ofReal θ := by
            intro Q hQ
            have h1 : (⨅ (π : Measure (E dy × E dy)) (_ : π.map Prod.fst = Q ∧ π.map Prod.snd = Pn),
                ∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) < ENNReal.ofReal θ := by
              refine lt_of_le_of_lt ?_ hsn
              unfold WassersteinDRO.Duality.wassersteinDistance at hQ
              have := ENNReal.rpow_le_rpow hQ hp0'.le
              rwa [one_div, ENNReal.rpow_inv_rpow hp0'.ne'] at this
            obtain ⟨π, h2⟩ := iInf_lt_iff.mp h1
            obtain ⟨⟨hπ1, hπ2⟩, h3⟩ := iInf_lt_iff.mp h2
            exact ⟨π, hπ1, hπ2, h3⟩
          obtain ⟨hl1, hl2', hl3⟩ := hmem
          obtain ⟨π2, hπ21, hπ22, hπ2c⟩ := hext _ hl3
          have hQb : ∀ Q ∈ WassersteinDRO.Duality.ambiguitySet ζ p M.D.𝒴 Pn, Integrable (M.c zs) Q →
              ∫ y, M.c zs y ∂Q ≤ g M x zs + η / 2 := by
            intro Q hQ hcQ
            obtain ⟨hQ1, hQ2, hQ3⟩ := hQ
            obtain ⟨π1, hπ11, hπ12, hπ1c⟩ := hext Q hQ3
            rw [hgeq]
            exact hθ Pn Q π1 π2 hPY hπ21 hπ22 hπ2c hQ1 hQ2 hcQ hπ11 hπ12 hπ1c
          obtain ⟨t, ht⟩ := (hreg n hn ω).1 zs hzsZ
          have hle : wobj M x p ζ n ω zs ≤ ((g M x zs + η / 2 : ℝ) : EReal) := by
            unfold wobj WassersteinDRO.Duality.worstCaseRisk
            refine iSup₂_le (fun Q hQ => iSup_le (fun hcQ => ?_))
            exact EReal.coe_le_coe_iff.mpr (hQb Q hQ hcQ)
          rw [hF, ht, EReal.toReal_coe]
          rw [ht] at hle
          exact EReal.coe_le_coe_iff.mp hle
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hα0
        · exact Eventually.of_forall (fun n => bot_le)
        · filter_upwards [eventually_ge_atTop 1, hev] with n hn hsn
          refine le_trans (measure_mono ?_) (hball n hn)
          intro ω hω hmem
          have := hdet n hn hsn ω hmem
          simp only [Set.mem_setOf_eq] at hω
          linarith
      have hLt : Tendsto (fun n => P {ω | ∃ z ∈ M.Z, F n ω z < g M x z}) atTop (𝓝 0) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hα0
        · exact Eventually.of_forall (fun n => bot_le)
        · filter_upwards [eventually_ge_atTop 1] with n hn using hL n hn
      have hvan : ∀ V : ℕ → Ω → ℝ≥0∞, (∀ η : ℝ, 0 < η → ∀ n, 1 ≤ n →
          {ω | ENNReal.ofReal η < V n ω} ⊆
            {ω | ∃ z ∈ M.Z, F n ω z < g M x z} ∪ {ω | g M x zs + η < F n ω zs}) → Vanishes P V := by
        intro V hV η hη
        have h2 := hLt.add (hU η hη)
        rw [add_zero] at h2
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
        · exact Eventually.of_forall (fun n => bot_le)
        · filter_upwards [eventually_ge_atTop 1] with n hn
          exact (measure_mono (hV η hη n hn)).trans (measure_union_le _ _)
      have hkey : ∀ η : ℝ, 0 < η → ∀ n, 1 ≤ n → ∀ ω,
          ω ∉ {ω | ∃ z ∈ M.Z, F n ω z < g M x z} → ω ∉ {ω | g M x zs + η < F n ω zs} →
          |wvalue M x p (radii κ p a c₁ c₂ dy α n) n ω - vstar M x| ≤ η ∧
          |g M x (zhat n ω) - vstar M x| ≤ η := by
        intro η hη n hn ω h1 h2
        simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at h1 h2
        obtain ⟨hWe, hmin⟩ := hW n hn ω
        have hzZ := (hz n hn ω).1
        have a1 := h1 _ hzZ
        have a2 := hmin zs hzsZ
        have a3 : g M x zs ≤ g M x (zhat n ω) := hzsmin hzZ
        rw [hWe, hvstar]
        constructor <;> rw [abs_le] <;> constructor <;> linarith
      have part3 : Vanishes P (fun n ω => error (g M x (zhat n ω)) (vstar M x)) := by
        apply hvan
        intro η hη n hn ω hω
        by_contra hc
        rw [Set.mem_union, not_or] at hc
        have := (hkey η hη n hn ω hc.1 hc.2).2
        simp only [Set.mem_ofPred_eq, error] at hω
        rw [ENNReal.ofReal_lt_ofReal_iff'] at hω
        linarith [hω.1]
      refine ⟨?_, ?_, part3⟩
      · apply hvan
        intro η hη n hn ω hω
        by_contra hc
        rw [Set.mem_union, not_or] at hc
        have := (hkey η hη n hn ω hc.1 hc.2).1
        simp only [Set.mem_ofPred_eq, error] at hω
        rw [ENNReal.ofReal_lt_ofReal_iff'] at hω
        linarith [hω.1]
      · intro η hη
        -- compactness: find δ > 0
        obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ M.Z,
            ENNReal.ofReal η ≤ Metric.infEDist z (solutions M x) → g M x zs + δ < g M x z := by
          set K := {z | z ∈ M.Z ∧ ENNReal.ofReal η ≤ Metric.infEDist z (solutions M x)} with hK
          by_cases hKe : K.Nonempty
          · have hKc : IsCompact K := by
              apply hZc.of_isClosed_subset _ (fun z hz => hz.1)
              exact (hZc.isClosed).inter
                (isClosed_le continuous_const Metric.continuous_infEDist)
            obtain ⟨z1, hz1K, hz1min⟩ := (hglsc.mono (fun z hz => hz.1)).exists_isMinOn hKe hKc
            have hz1S : z1 ∉ solutions M x := by
              intro hmem
              have h0 := Metric.infEDist_zero_of_mem hmem
              have := hz1K.2
              rw [h0] at this
              have : (0:ℝ≥0∞) < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη
              exact absurd hz1K.2 (by rw [h0]; exact not_le.mpr this)
            have hlt : g M x zs < g M x z1 := by
              by_contra hle
              push_neg at hle
              exact hz1S ⟨hz1K.1, fun u hu => hle.trans (hzsmin hu)⟩
            refine ⟨(g M x z1 - g M x zs) / 2, by linarith, fun z hzZ hzd => ?_⟩
            have := hz1min ⟨hzZ, hzd⟩
            simp only [Set.mem_ofPred_eq] at this
            linarith
          · refine ⟨1, one_pos, fun z hzZ hzd => absurd ⟨z, hzZ, hzd⟩ hKe⟩
        have h3 := part3 δ hδ
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
        · exact Eventually.of_forall (fun n => bot_le)
        · filter_upwards [eventually_ge_atTop 1] with n hn
          apply measure_mono
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          have hzZ := (hz n hn ω).1
          have := hδK _ hzZ (le_of_lt hω)
          unfold error
          rw [ENNReal.ofReal_lt_ofReal_iff', hvstar, abs_of_pos (by linarith)]
          constructor <;> linarith)
