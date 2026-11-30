-- Prove2me | solution 1 for ResidualsDRO.Wass.Supplement.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:15:26.540676+00:00
-- url     : https://prove2.me/submissions/28d5e0ce-9926-4920-bb30-6e5c6887049e

import Mathlib
import Definitions.hex_da.hex_e4.Def_ResidualsDRO_Wass_Supplement_Infinity

open MeasureTheory Filter
open scoped ENNReal Topology

open ResidualsDRO
open ResidualsDRO.Wass
open ResidualsDRO.Wass.Supplement

/-- Full source conclusion, at a fixed covariate satisfying the almost-everywhere hypotheses; sample sizes start at one. -/
theorem solution
    {dx dy dz : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model dx dy dz Ω) (P : Measure Ω) (x : E dx)
    (p a c₁ c₂ : ℝ) (κ : ℕ → ℝ → ℝ) (α : ℕ → ℝ)
    (h : WAssumptions M P x p a c₁ c₂ κ α)
    (zhat : ℕ → Ω → E dz)
    (hz : WSelect M x p (radii κ p a c₁ c₂ dy α) zhat)
    (zstar : E dz) (hstar : zstar ∈ solutions M x)
    (L₁ L₂ : E dz → ℝ) (G : E dz → E dy → E dy) :
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop, vstar M x ≤ g M x (zhat n ω) ∧
      g M x (zhat n ω) ≤ wvalue M x p (radii κ p a c₁ c₂ dy α n) n ω) ∧
    (A4 M L₁ → ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      wvalue M x p (radii κ p a c₁ c₂ dy α n) n ω ≤ vstar M x + 2 * L₁ zstar * (radii κ p a c₁ c₂ dy α n)) ∧
    (A5 M x p L₂ G → ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      wvalue M x p (radii κ p a c₁ c₂ dy α n) n ω ≤ vstar M x + 2 * gradMoment M G x zstar * (radii κ p a c₁ c₂ dy α n) +
        4 * L₂ zstar * (radii κ p a c₁ c₂ dy α n) ^ 2) := by
          obtain ⟨hS, hI, hC, hA2, hA6, hReg⟩ := h
          set ζ := radii κ p a c₁ c₂ dy α with hζ
          have hp : 1 ≤ p := hC.2.1
          have hp0 : 0 < p := by linarith
          have hpick : ∀ (μ ν : Measure (E dy)) (t : ℝ≥0∞),
              WassersteinDRO.Duality.wassersteinDistance p μ ν < t → ∃ π : Measure _,
                (π.map Prod.fst = μ ∧ π.map Prod.snd = ν) ∧
                eLpNorm (fun q : E dy × E dy => q.1 - q.2)
                  (ENNReal.ofReal p) π < t := by
            intro μ ν t ht
            unfold WassersteinDRO.Duality.wassersteinDistance at ht
            rw [one_div, ENNReal.rpow_inv_lt_iff hp0] at ht
            obtain ⟨π, hπ⟩ := iInf_lt_iff.1 ht
            obtain ⟨hc, hπ⟩ := iInf_lt_iff.1 hπ
            refine ⟨π, hc, ?_⟩
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal hp0.le, one_div, ENNReal.rpow_inv_lt_iff hp0]
            refine lt_of_eq_of_lt ?_ hπ
            refine lintegral_congr fun x => ?_
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
          have hWle : ∀ (μ ν : Measure (E dy)) (π : Measure _),
              (π.map Prod.fst = μ ∧ π.map Prod.snd = ν) →
              WassersteinDRO.Duality.wassersteinDistance p μ ν ≤
                eLpNorm (fun q : E dy × E dy => q.1 - q.2)
                  (ENNReal.ofReal p) π := by
            intro μ ν π hc
            unfold WassersteinDRO.Duality.wassersteinDistance
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal hp0.le]
            gcongr
            refine (iInf₂_le π hc).trans (le_of_eq ?_)
            refine lintegral_congr fun x => ?_
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
          have hprojT : ∀ u v, ‖M.D.proj u - M.D.proj v‖ ≤ ‖u - v‖ := by
            have hconv : Convex ℝ M.D.𝒴 := hS.2.2.2.2.2.2.2.2.2.1
            have hpr : IsNearestPointProj M.D.𝒴 M.D.proj := hS.2.2.2.2.2.2.2.2.2.2.1
            have hvi : ∀ u, ∀ w ∈ M.D.𝒴, inner ℝ (u - M.D.proj u) (w - M.D.proj u) ≤ 0 := by
              intro u
              have hne : Nonempty M.D.𝒴 := ⟨⟨M.D.proj u, (hpr u).1⟩⟩
              refine (norm_eq_iInf_iff_real_inner_le_zero hconv (hpr u).1).1 ?_
              refine le_antisymm (le_ciInf fun w => (hpr u).2 w w.2) ?_
              have hb : BddBelow (Set.range fun w : M.D.𝒴 => ‖u - (w : E dy)‖) := by
                refine ⟨0, ?_⟩
                rintro _ ⟨w, rfl⟩
                exact norm_nonneg _
              have := ciInf_le hb ⟨M.D.proj u, (hpr u).1⟩
              exact this
            intro u v
            have h1 := hvi u (M.D.proj v) (hpr v).1
            have h2 := hvi v (M.D.proj u) (hpr u).1
            have h3 : ‖M.D.proj u - M.D.proj v‖ ^ 2 ≤ ‖u - v‖ * ‖M.D.proj u - M.D.proj v‖ := by
              have e : ‖M.D.proj u - M.D.proj v‖ ^ 2 = inner ℝ (u - v) (M.D.proj u - M.D.proj v) +
                  inner ℝ (u - M.D.proj u) (M.D.proj v - M.D.proj u) +
                  inner ℝ (v - M.D.proj v) (M.D.proj u - M.D.proj v) := by
                rw [← real_inner_self_eq_norm_sq]
                simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
              rw [e]
              have := real_inner_le_norm (u - v) (M.D.proj u - M.D.proj v)
              linarith
            rcases (norm_nonneg (M.D.proj u - M.D.proj v)).eq_or_lt with h | h
            · rw [← h]; exact norm_nonneg _
            · nlinarith
          have hSmooth : ∀ (n : ℕ) (hn : 1 ≤ n) (hp2 : 2 ≤ p) (Y : Set (E dy))
            (hY : MeasurableSet Y) (hconv : Convex ℝ Y) (c : E dy → ℝ)
            (G G' : E dy → E dy) (hG'c : Continuous G')
            (hG'eq : ∀ v ∈ Y, G' v = G v) (Lz : ℝ) (hL0 : 0 ≤ Lz)
            (hder : ∀ y ∈ Y, HasFDerivWithinAt c (innerSL ℝ (G y)) Y y)
            (hG'lip : ∀ u v, ‖G' u - G' v‖ ≤ Lz * ‖u - v‖)
            (wp : Fin n → E dy) (hwY : ∀ i, wp i ∈ Y)
            (law Q : Measure (E dy)) (ζ gm : ℝ) (hζ0 : 0 ≤ ζ)
            (hl1 : law Set.univ = 1) (hlY : law Yᶜ = 0) (hlc : Integrable c law)
            (hlW : WassersteinDRO.Duality.wassersteinDistance p law (WassersteinDRO.Duality.empiricalDistribution wp) ≤ ENNReal.ofReal ζ)
            (hQ1 : Q Set.univ = 1) (hQY : Q Yᶜ = 0) (hQc : Integrable c Q)
            (hQW : WassersteinDRO.Duality.wassersteinDistance p Q (WassersteinDRO.Duality.empiricalDistribution wp) ≤ ENNReal.ofReal ζ)
            (hgm : eLpNorm G' 2 law = ENNReal.ofReal gm) (hgm0 : 0 ≤ gm),
            ∫ y, c y ∂Q ≤ ∫ y, c y ∂law + 2 * gm * ζ + 4 * Lz * ζ ^ 2 := by
            intro n hn hp2 Y hY hconv c G G' hG'c hG'eq Lz hL0 hder hG'lip wp hwY law Q ζ gm hζ0 hl1 hlY hlc hlW hQ1 hQY hQc hQW hgm hgm0
            have hlim : ∀ (μ ν : Measure (E dy)) (X : ℝ) (φ : ℝ → ℝ), Continuous φ →
                ∀ r, 0 ≤ r → WassersteinDRO.Duality.wassersteinDistance p μ ν ≤ ENNReal.ofReal r →
                (∀ π : Measure (E dy × E dy),
                  (π.map Prod.fst = μ ∧ π.map Prod.snd = ν) → ∀ R, r < R →
                  eLpNorm (fun q : E dy × E dy => q.1 - q.2)
                    (ENNReal.ofReal p) π < ENNReal.ofReal R → X ≤ φ R) → X ≤ φ r := by
              intro μ ν X φ hφ r hr hW H
              refine ge_of_tendsto (x := 𝓝[>] r) ((hφ.tendsto r).mono_left nhdsWithin_le_nhds) ?_
              filter_upwards [self_mem_nhdsWithin] with R hR
              have hR : r < R := hR
              obtain ⟨π, hc, hπ⟩ := hpick μ ν (ENNReal.ofReal R)
                (lt_of_le_of_lt hW ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hR))
              exact H π hc R hR hπ
            set ν := WassersteinDRO.Duality.empiricalDistribution wp with hν
            have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
            have hν1 : ν Set.univ = 1 := by
              simp [hν, WassersteinDRO.Duality.empiricalDistribution]
              exact ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n)
            have hνY : ν Yᶜ = 0 := by
              simp only [hν, WassersteinDRO.Duality.empiricalDistribution,
                Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul]
              rw [Finset.sum_eq_zero, mul_zero]
              intro i _
              rw [Measure.dirac_apply' _ hY.compl, Set.indicator_of_notMem]
              simpa using hwY i
            have hνc : ∀ f : E dy → ℝ, Integrable f ν := by
              intro f
              refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (by simp; omega))
              exact integrable_finset_sum_measure.2 fun i _ => integrable_dirac enorm_lt_top
            have hTay : ∀ y ∈ Y, ∀ w ∈ Y, |c y - c w| ≤ ‖G' w‖ * ‖y - w‖ + Lz * ‖y - w‖ ^ 2 := by
              intro y hy w hw
              set r := ‖y - w‖ with hr
              have hs : Convex ℝ (Y ∩ Metric.closedBall w r) := hconv.inter (convex_closedBall w r)
              have hder' : ∀ v ∈ Y ∩ Metric.closedBall w r,
                  HasFDerivWithinAt (fun v => c v - innerSL ℝ (G w) v)
                    (innerSL ℝ (G v) - innerSL ℝ (G w)) (Y ∩ Metric.closedBall w r) v :=
                fun v hv => ((hder v hv.1).mono Set.inter_subset_left).sub (innerSL ℝ (G w)).hasFDerivWithinAt
              have hbd : ∀ v ∈ Y ∩ Metric.closedBall w r, ‖innerSL ℝ (G v) - innerSL ℝ (G w)‖ ≤ Lz * r := by
                intro v hv
                rw [← map_sub, innerSL_apply_norm, ← hG'eq v hv.1, ← hG'eq w hw]
                exact (hG'lip v w).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hv.2) hL0)
              have key := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hder' hbd
                ⟨hw, Metric.mem_closedBall_self (norm_nonneg _)⟩ ⟨hy, mem_closedBall_iff_norm.2 le_rfl⟩
              simp only [innerSL_apply_apply] at key
              rw [Real.norm_eq_abs] at key
              have hin : |inner ℝ (G w) (y - w)| ≤ ‖G' w‖ * r := by
                rw [hG'eq w hw]; exact abs_real_inner_le_norm _ _
              have e : c y - c w = (c y - inner ℝ (G w) y - (c w - inner ℝ (G w) w)) + inner ℝ (G w) (y - w) := by
                rw [inner_sub_right]; ring
              calc |c y - c w| ≤ |c y - inner ℝ (G w) y - (c w - inner ℝ (G w) w)| + |inner ℝ (G w) (y - w)| := by
                    rw [e]; exact abs_add_le _ _
                _ ≤ Lz * r * r + ‖G' w‖ * r := add_le_add key hin
                _ = _ := by ring
            set A := eLpNorm G' 2 ν with hA
            have hAtop : A ≠ ⊤ := by
              rw [hA, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
              refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
              simp only [hν, WassersteinDRO.Duality.empiricalDistribution, lintegral_smul_measure,
                lintegral_finset_sum_measure, lintegral_dirac, smul_eq_mul]
              exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hn0)
                (ENNReal.sum_ne_top.2 fun i _ => ENNReal.rpow_ne_top_of_nonneg (by norm_num) enorm_ne_top)
            have h2p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
              rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hp2
            have hm : ∀ π : Measure ((E dy) × (E dy)), AEStronglyMeasurable (fun q : (E dy) × (E dy) => q.1 - q.2) π :=
              fun π => (continuous_fst.sub continuous_snd).aestronglyMeasurable
            have hAπ : ∀ π : Measure ((E dy) × (E dy)), π.map Prod.snd = ν → eLpNorm (fun q : (E dy) × (E dy) => G' q.2) 2 π = A := by
              intro π h2
              rw [hA, ← h2, eLpNorm_map_measure hG'c.aestronglyMeasurable measurable_snd.aemeasurable]; rfl
            have hcoup : ∀ μ : Measure (E dy), μ Set.univ = 1 → μ Yᶜ = 0 → Integrable c μ →
                WassersteinDRO.Duality.wassersteinDistance p μ ν ≤ ENNReal.ofReal ζ →
                |∫ y, c y ∂μ - ∫ y, c y ∂ν| ≤ A.toReal * ζ + Lz * ζ ^ 2 := by
              intro μ hμ1 hμY hfμ hW
              refine hlim μ ν _ (fun R => A.toReal * R + Lz * R ^ 2)
                ((continuous_const.mul continuous_id).add (continuous_const.mul (continuous_pow 2))) ζ hζ0 hW ?_
              rintro π ⟨h1, h2⟩ R hR hπR
              have hR0 : 0 < R := by linarith
              have hπ : IsProbabilityMeasure π := ⟨by
                rw [← hμ1, ← h1, Measure.map_apply measurable_fst MeasurableSet.univ]; rfl⟩
              have hfν := hνc c
              have i1 : Integrable (fun x => c x.1) π := by
                rw [← h1] at hfμ
                exact (integrable_map_measure hfμ.1 measurable_fst.aemeasurable).1 hfμ
              have i2 : Integrable (fun x => c x.2) π := by
                rw [← h2] at hfν
                exact (integrable_map_measure hfν.1 measurable_snd.aemeasurable).1 hfν
              have e1 : ∫ y, c y ∂μ = ∫ x, c x.1 ∂π := by
                rw [← h1] at hfμ ⊢
                exact integral_map measurable_fst.aemeasurable hfμ.1
              have e2 : ∫ y, c y ∂ν = ∫ x, c x.2 ∂π := by
                rw [← h2] at hfν ⊢
                exact integral_map measurable_snd.aemeasurable hfν.1
              have a1 : ∀ᵐ x ∂π, x.1 ∈ Y := by
                rw [ae_iff]
                have := Measure.map_apply (μ := π) measurable_fst hY.compl
                rw [h1] at this; rw [hμY] at this
                exact this.symm
              have a2 : ∀ᵐ x ∂π, x.2 ∈ Y := by
                rw [ae_iff]
                have := Measure.map_apply (μ := π) measurable_snd hY.compl
                rw [h2] at this; rw [hνY] at this
                exact this.symm
              set B := eLpNorm (fun q : (E dy) × (E dy) => q.1 - q.2) 2 π with hBdef
              have hB : B ≤ ENNReal.ofReal R := (eLpNorm_le_eLpNorm_of_exponent_le h2p (hm π)).trans hπR.le
              have hB2 : B ^ 2 = ∫⁻ q, ‖q.1 - q.2‖ₑ ^ (2 : ℝ) ∂π := by
                rw [hBdef, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
                  ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
                norm_num
              have hmain : ENNReal.ofReal |∫ y, c y ∂μ - ∫ y, c y ∂ν| ≤ A * B + ENNReal.ofReal Lz * B ^ 2 := by
                rw [e1, e2, ← integral_sub i1 i2, ← Real.enorm_eq_ofReal_abs]
                refine (enorm_integral_le_lintegral_enorm _).trans ?_
                calc ∫⁻ q, ‖c q.1 - c q.2‖ₑ ∂π ≤ ∫⁻ q, (‖G' q.2‖ₑ * ‖q.1 - q.2‖ₑ +
                        ENNReal.ofReal Lz * ‖q.1 - q.2‖ₑ ^ (2 : ℝ)) ∂π := by
                      refine lintegral_mono_ae ?_
                      filter_upwards [a1, a2] with q hq1 hq2
                      have := hTay q.1 hq1 q.2 hq2
                      rw [Real.enorm_eq_ofReal_abs, ← ofReal_norm, ← ofReal_norm,
                        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
                        ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hL0,
                        ← ENNReal.ofReal_add (by positivity) (by positivity)]
                      refine ENNReal.ofReal_le_ofReal (this.trans (le_of_eq ?_))
                      rw [Real.rpow_two]
                  _ = ∫⁻ q, ‖G' q.2‖ₑ * ‖q.1 - q.2‖ₑ ∂π +
                        ENNReal.ofReal Lz * ∫⁻ q, ‖q.1 - q.2‖ₑ ^ (2 : ℝ) ∂π := by
                      rw [lintegral_add_left (f := fun q : (E dy) × (E dy) => ‖G' q.2‖ₑ * ‖q.1 - q.2‖ₑ)
                        (((hG'c.comp continuous_snd).measurable.enorm).mul
                        ((continuous_fst.sub continuous_snd).measurable.enorm)),
                        lintegral_const_mul (ENNReal.ofReal Lz) (f := fun q : (E dy) × (E dy) => ‖q.1 - q.2‖ₑ ^ (2 : ℝ))
                          (((continuous_fst.sub continuous_snd).measurable.enorm).pow_const _)]
                  _ ≤ A * B + ENNReal.ofReal Lz * B ^ 2 := by
                      rw [hB2]
                      gcongr
                      have := ENNReal.lintegral_mul_le_Lp_mul_Lq π Real.HolderConjugate.two_two
                        (f := fun q : (E dy) × (E dy) => ‖G' q.2‖ₑ) (g := fun q : (E dy) × (E dy) => ‖q.1 - q.2‖ₑ)
                        (hG'c.comp continuous_snd).enorm.measurable.aemeasurable
                        (continuous_fst.sub continuous_snd).enorm.measurable.aemeasurable
                      refine this.trans (le_of_eq ?_)
                      rw [← hAπ π h2, hBdef, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
                        eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
              have hfin : ENNReal.ofReal |∫ y, c y ∂μ - ∫ y, c y ∂ν| ≤
                  ENNReal.ofReal (A.toReal * R + Lz * R ^ 2) := by
                calc _ ≤ A * B + ENNReal.ofReal Lz * B ^ 2 := hmain
                  _ ≤ A * ENNReal.ofReal R + ENNReal.ofReal Lz * ENNReal.ofReal R ^ 2 := by gcongr
                  _ = _ := by
                    rw [ENNReal.ofReal_add (by positivity) (by positivity),
                      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hAtop,
                      ENNReal.ofReal_mul hL0, ENNReal.ofReal_pow hR0.le]
              exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin
            have hAle : A.toReal ≤ gm + Lz * ζ := by
              refine hlim law ν A.toReal (fun R => gm + Lz * R)
                (continuous_const.add (continuous_const.mul continuous_id)) ζ hζ0 hlW ?_
              rintro π ⟨h1, h2⟩ R hR hπR
              have hR0 : 0 < R := by linarith
              have hπ : IsProbabilityMeasure π := ⟨by
                rw [← hl1, ← h1, Measure.map_apply measurable_fst MeasurableSet.univ]; rfl⟩
              have hB : eLpNorm (fun q : (E dy) × (E dy) => q.1 - q.2) 2 π ≤ ENNReal.ofReal R :=
                (eLpNorm_le_eLpNorm_of_exponent_le h2p (hm π)).trans hπR.le
              refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
              calc A = eLpNorm (fun q : (E dy) × (E dy) => G' q.2) 2 π := (hAπ π h2).symm
                _ = eLpNorm ((fun q : (E dy) × (E dy) => G' q.1) + (fun q : (E dy) × (E dy) => G' q.2 - G' q.1)) 2 π := by
                    congr 1; funext q; simp
                _ ≤ eLpNorm (fun q : (E dy) × (E dy) => G' q.1) 2 π + eLpNorm (fun q : (E dy) × (E dy) => G' q.2 - G' q.1) 2 π :=
                    eLpNorm_add_le (hG'c.comp continuous_fst).aestronglyMeasurable
                      ((hG'c.comp continuous_snd).sub (hG'c.comp continuous_fst)).aestronglyMeasurable
                      (by norm_num)
                _ ≤ ENNReal.ofReal gm + ENNReal.ofReal Lz * eLpNorm (fun q : (E dy) × (E dy) => q.1 - q.2) 2 π := by
                    gcongr
                    · refine le_of_eq ?_
                      rw [← hgm, ← h1, eLpNorm_map_measure hG'c.aestronglyMeasurable measurable_fst.aemeasurable]; rfl
                    · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun q => ?_) _
                      rw [norm_sub_rev q.1]; exact hG'lip _ _
                _ ≤ ENNReal.ofReal gm + ENNReal.ofReal Lz * ENNReal.ofReal R := by gcongr
                _ = ENNReal.ofReal (gm + Lz * R) := by
                    rw [ENNReal.ofReal_add hgm0 (by positivity), ENNReal.ofReal_mul hL0]
            have h1 := abs_le.1 (hcoup Q hQ1 hQY hQc hQW)
            have h2 := abs_le.1 (hcoup law hl1 hlY hlc hlW)
            have h3 : A.toReal * ζ ≤ (gm + Lz * ζ) * ζ := mul_le_mul_of_nonneg_right hAle hζ0
            nlinarith
          have hTr : ∀ (n : ℕ), 1 ≤ n → ∀ (y w : Fin n → E dy)
              (μ : Measure (E dy)) (e0 : ℝ) (dd : Fin n → ℝ), (∀ i, 0 ≤ dd i) → 0 ≤ e0 →
              (∀ i, ‖y i - w i‖ ≤ e0 + dd i) →
              WassersteinDRO.Duality.wassersteinDistance p μ (WassersteinDRO.Duality.empiricalDistribution w) ≤
                WassersteinDRO.Duality.wassersteinDistance p (WassersteinDRO.Duality.empiricalDistribution y) μ +
                  ENNReal.ofReal e0 + ENNReal.ofReal (((n : ℝ)⁻¹ * ∑ i, dd i ^ p) ^ (1 / p)) := by
            intro n hn y w μ e0 dd hdd he0 hyw
            classical
            set Py := WassersteinDRO.Duality.empiricalDistribution y with hPy
            set Wst := WassersteinDRO.Duality.wassersteinDistance p Py μ
            set K := ENNReal.ofReal e0 + ENNReal.ofReal (((n : ℝ)⁻¹ * ∑ i, dd i ^ p) ^ (1 / p))
            have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
            set cnt : (E dy) → ℕ := fun v => (Finset.univ.filter (fun j => y j = v)).card with hcnt
            have hcnt1 : ∀ i, 1 ≤ cnt (y i) := fun i =>
              Finset.card_pos.2 ⟨i, by simp⟩
            have hPysing : ∀ i, Py {y i} = (n : ℝ≥0∞)⁻¹ * cnt (y i) := by
              intro i
              simp only [hPy, WassersteinDRO.Duality.empiricalDistribution, Measure.smul_apply,
                Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul]
              congr 1
              rw [hcnt]; simp only
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Measure.dirac_apply' _ (MeasurableSet.singleton _)]
              by_cases h : y j = y i <;> simp [h, Set.indicator]
            have hglue : ∀ π : Measure ((E dy) × (E dy)), π.map Prod.fst = Py → π.map Prod.snd = μ →
                WassersteinDRO.Duality.wassersteinDistance p μ (WassersteinDRO.Duality.empiricalDistribution w) ≤
                  eLpNorm (fun q : (E dy) × (E dy) => q.1 - q.2) (ENNReal.ofReal p) π + K := by
              intro π h1 h2
              have hmk : ∀ i : Fin n, Measurable (fun q : (E dy) × (E dy) => (q, i)) :=
                fun i => measurable_id.prodMk measurable_const
              have hPy1 : Py Set.univ = 1 := by
                simp [hPy, WassersteinDRO.Duality.empiricalDistribution]
                exact ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n)
              have hπsing : ∀ v, π (Prod.fst ⁻¹' {v}) = Py {v} := by
                intro v; rw [← h1, Measure.map_apply measurable_fst (MeasurableSet.singleton _)]
              set γ : Measure (((E dy) × (E dy)) × Fin n) :=
                ∑ i, ((cnt (y i) : ℝ≥0∞)⁻¹) • (π.restrict (Prod.fst ⁻¹' {y i})).map (fun q => (q, i)) with hγ
              have F1 : γ.map Prod.fst = π := by
                ext C hC
                rw [Measure.map_apply measurable_fst hC]
                simp only [hγ, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul]
                have e1 : ∀ i, (π.restrict (Prod.fst ⁻¹' {y i})).map (fun q => (q, i)) (Prod.fst ⁻¹' C) =
                    π (C ∩ Prod.fst ⁻¹' {y i}) := by
                  intro i
                  rw [Measure.map_apply (hmk i) (measurable_fst hC)]
                  exact Measure.restrict_apply hC
                simp_rw [e1]
                rw [Finset.sum_comp (fun v => (cnt v : ℝ≥0∞)⁻¹ * π (C ∩ Prod.fst ⁻¹' {v})) y]
                have e2 : ∀ v ∈ Finset.univ.image y, (Finset.univ.filter (fun a => y a = v)).card •
                    ((cnt v : ℝ≥0∞)⁻¹ * π (C ∩ Prod.fst ⁻¹' {v})) = π (C ∩ Prod.fst ⁻¹' {v}) := by
                  intro v hv
                  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv
                  rw [nsmul_eq_mul, ← mul_assoc]
                  change ((cnt (y i) : ℕ) : ℝ≥0∞) * _ * _ = _
                  rw [ENNReal.mul_inv_cancel (by have := hcnt1 i; exact_mod_cast (show cnt (y i) ≠ 0 by omega)) (ENNReal.natCast_ne_top _), one_mul]
                rw [Finset.sum_congr rfl e2, ← measure_biUnion_finset]
                · have e3 : (⋃ v ∈ Finset.univ.image y, C ∩ Prod.fst ⁻¹' {v}) =
                      C ∩ Prod.fst ⁻¹' (↑(Finset.univ.image y) : Set (E dy)) := by
                    ext q; simp [eq_comm]
                  rw [e3]
                  refine measure_inter_conull ?_
                  rw [← Set.preimage_compl, ← Measure.map_apply measurable_fst
                    (Finset.measurableSet _).compl, h1]
                  simp only [hPy, WassersteinDRO.Duality.empiricalDistribution, Measure.smul_apply,
                    Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul]
                  rw [Finset.sum_eq_zero, mul_zero]
                  intro i _
                  rw [Measure.dirac_apply' _ (Finset.measurableSet _).compl, Set.indicator_of_notMem]
                  simp
                · intro v _ v' _ hvv'
                  refine Set.disjoint_left.2 fun q hq hq' => hvv' ?_
                  exact hq.2.symm.trans hq'.2
                · intro v _
                  exact hC.inter (measurable_fst (MeasurableSet.singleton _))
              have F2 : γ.map Prod.snd = (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac i := by
                ext B hB
                rw [Measure.map_apply measurable_snd hB]
                simp only [hγ, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Measure.map_apply (hmk i) (measurable_snd hB), Measure.dirac_apply' _ hB]
                by_cases hi : i ∈ B
                · have : (fun q : (E dy) × (E dy) => (q, i)) ⁻¹' (Prod.snd ⁻¹' B) = Set.univ := by
                    ext q; simp [hi]
                  rw [this, Measure.restrict_apply_univ, hπsing, hPysing, Set.indicator_of_mem hi]
                  rw [← mul_assoc, mul_comm _ (n : ℝ≥0∞)⁻¹, mul_assoc,
                    ENNReal.inv_mul_cancel (by have := hcnt1 i; exact_mod_cast (show cnt (y i) ≠ 0 by omega)) (ENNReal.natCast_ne_top _)]
                  simp
                · have : (fun q : (E dy) × (E dy) => (q, i)) ⁻¹' (Prod.snd ⁻¹' B) = ∅ := by
                    ext q; simp [hi]
                  rw [this, Set.indicator_of_notMem hi]
                  simp
              have F3 : ∀ᵐ r ∂γ, r.1.1 = y r.2 := by
                have hmeasS : MeasurableSet {r : ((E dy) × (E dy)) × Fin n | r.1.1 = y r.2} :=
                  measurableSet_eq_fun (measurable_fst.comp measurable_fst) (Measurable.of_discrete.comp measurable_snd)
                rw [ae_iff]
                simp only [hγ, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul]
                refine Finset.sum_eq_zero fun i _ => ?_
                have hc : {a : ((E dy) × (E dy)) × Fin n | ¬a.1.1 = y a.2} =
                    {r : ((E dy) × (E dy)) × Fin n | r.1.1 = y r.2}ᶜ := rfl
                rw [hc, Measure.map_apply (hmk i) hmeasS.compl, Measure.restrict_apply' (measurable_fst (MeasurableSet.singleton _))]
                have : (fun q : (E dy) × (E dy) => (q, i)) ⁻¹'
                    {r : ((E dy) × (E dy)) × Fin n | r.1.1 = y r.2}ᶜ ∩ Prod.fst ⁻¹' {y i} = ∅ := by
                  ext q; simp
                rw [this]; simp
              have hmeas : Measurable (fun r : ((E dy) × (E dy)) × Fin n => (r.1.2, w r.2)) :=
                (measurable_snd.comp measurable_fst).prodMk (Measurable.of_discrete.comp measurable_snd)
              set π' := γ.map (fun r : ((E dy) × (E dy)) × Fin n => (r.1.2, w r.2)) with hπ'
              have hm1 : π'.map Prod.fst = μ := by
                rw [hπ', Measure.map_map measurable_fst hmeas]
                rw [show (Prod.fst ∘ fun r : ((E dy) × (E dy)) × Fin n => (r.1.2, w r.2)) =
                  Prod.snd ∘ Prod.fst from rfl, ← Measure.map_map measurable_snd measurable_fst, F1, h2]
              have hm2 : π'.map Prod.snd = WassersteinDRO.Duality.empiricalDistribution w := by
                rw [hπ', Measure.map_map measurable_snd hmeas]
                rw [show (Prod.snd ∘ fun r : ((E dy) × (E dy)) × Fin n => (r.1.2, w r.2)) =
                  w ∘ Prod.snd from rfl, ← Measure.map_map Measurable.of_discrete measurable_snd, F2]
                ext B hB
                rw [Measure.map_apply Measurable.of_discrete hB]
                simp only [WassersteinDRO.Duality.empiricalDistribution, Measure.smul_apply,
                    Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul]
                congr 1
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Measure.dirac_apply' _ hB, Measure.dirac_apply' _ (hB.preimage Measurable.of_discrete)]
                by_cases hi : w i ∈ B
                · rw [Set.indicator_of_mem hi, Set.indicator_of_mem (show i ∈ w ⁻¹' B from hi)]; rfl
                · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem (show i ∉ w ⁻¹' B from hi)]
              have hγ1 : γ Set.univ = 1 := by
                have e := Measure.map_apply (μ := γ) measurable_fst MeasurableSet.univ
                rw [F1, Set.preimage_univ] at e
                rw [← e, ← hPy1, ← h1, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
              have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using hp
              have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
              have hs1 : eLpNorm (fun r : ((E dy) × (E dy)) × Fin n => ‖r.1.1 - r.1.2‖)
                  (ENNReal.ofReal p) γ = eLpNorm (fun q : (E dy) × (E dy) => q.1 - q.2)
                    (ENNReal.ofReal p) π := by
                rw [eLpNorm_norm (fun r : ((E dy) × (E dy)) × Fin n => r.1.1 - r.1.2)]
                conv_rhs => rw [← F1]
                rw [eLpNorm_map_measure (g := fun q : (E dy) × (E dy) => q.1 - q.2)
                  (continuous_fst.sub continuous_snd).aestronglyMeasurable measurable_fst.aemeasurable]
                rfl
              have hs2 : eLpNorm (fun _ : ((E dy) × (E dy)) × Fin n => e0)
                  (ENNReal.ofReal p) γ = ENNReal.ofReal e0 := by
                have hγ0 : γ ≠ 0 := fun h => by rw [h] at hγ1; simp at hγ1
                rw [eLpNorm_const _ hpne hγ0, hγ1, ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal he0]
              have hs3 : eLpNorm (fun r : ((E dy) × (E dy)) × Fin n => dd r.2)
                  (ENNReal.ofReal p) γ = ENNReal.ofReal (((n : ℝ)⁻¹ * ∑ i, dd i ^ p) ^ (1 / p)) := by
                have : eLpNorm (fun r : ((E dy) × (E dy)) × Fin n => dd r.2)
                    (ENNReal.ofReal p) γ = eLpNorm dd (ENNReal.ofReal p) (γ.map Prod.snd) := by
                  rw [eLpNorm_map_measure Measurable.of_discrete.aestronglyMeasurable measurable_snd.aemeasurable]; rfl
                rw [this, F2, eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top,
                  ENNReal.toReal_ofReal hp0.le, lintegral_smul_measure, lintegral_finset_sum_measure]
                simp only [lintegral_dirac]
                have e4 : ∀ i, ‖dd i‖ₑ ^ p = ENNReal.ofReal (dd i ^ p) := fun i => by
                  rw [Real.enorm_eq_ofReal (hdd i), ENNReal.ofReal_rpow_of_nonneg (hdd i) hp0.le]
                simp_rw [e4]
                rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (hdd i) _)]
                have e5 : (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n : ℝ)⁻¹) := by
                  rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
                rw [smul_eq_mul, e5, ← ENNReal.ofReal_mul (by positivity),
                  ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity)
                    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hdd i) _)) (by positivity)]
              calc WassersteinDRO.Duality.wassersteinDistance p μ (WassersteinDRO.Duality.empiricalDistribution w)
                  ≤ eLpNorm (fun q : (E dy) × (E dy) => q.1 - q.2) (ENNReal.ofReal p) π' :=
                    hWle _ _ π' ⟨hm1, hm2⟩
                _ = eLpNorm (fun r : ((E dy) × (E dy)) × Fin n => r.1.2 - w r.2)
                    (ENNReal.ofReal p) γ := by
                    rw [hπ', eLpNorm_map_measure (g := fun q : (E dy) × (E dy) => q.1 - q.2)
                      (continuous_fst.sub continuous_snd).aestronglyMeasurable hmeas.aemeasurable]; rfl
                _ ≤ eLpNorm ((fun r : ((E dy) × (E dy)) × Fin n => ‖r.1.1 - r.1.2‖ + e0) +
                      (fun r => dd r.2)) (ENNReal.ofReal p) γ := by
                    refine eLpNorm_mono_ae ?_
                    filter_upwards [F3] with r hr
                    have h0 : 0 ≤ ‖r.1.1 - r.1.2‖ + e0 + dd r.2 := by
                      have := hdd r.2; positivity
                    simp only [Pi.add_apply]
                    rw [Real.norm_of_nonneg h0]
                    have := hyw r.2
                    rw [← hr] at this
                    calc ‖r.1.2 - w r.2‖ = ‖(r.1.1 - w r.2) - (r.1.1 - r.1.2)‖ := by congr 1; abel
                      _ ≤ ‖r.1.1 - w r.2‖ + ‖r.1.1 - r.1.2‖ := norm_sub_le _ _
                      _ ≤ _ := by linarith
                _ ≤ eLpNorm (fun r : ((E dy) × (E dy)) × Fin n => ‖r.1.1 - r.1.2‖ + e0)
                      (ENNReal.ofReal p) γ +
                    eLpNorm (fun r : ((E dy) × (E dy)) × Fin n => dd r.2)
                      (ENNReal.ofReal p) γ :=
                    eLpNorm_add_le (((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)).norm.add
                      continuous_const).aestronglyMeasurable
                      (Measurable.of_discrete.comp measurable_snd).aestronglyMeasurable hp1
                _ ≤ eLpNorm (fun r : ((E dy) × (E dy)) × Fin n => ‖r.1.1 - r.1.2‖)
                      (ENNReal.ofReal p) γ +
                    eLpNorm (fun _ : ((E dy) × (E dy)) × Fin n => e0)
                      (ENNReal.ofReal p) γ +
                    eLpNorm (fun r : ((E dy) × (E dy)) × Fin n => dd r.2)
                      (ENNReal.ofReal p) γ := by
                    gcongr
                    exact eLpNorm_add_le (((continuous_fst.comp continuous_fst).sub
                      (continuous_snd.comp continuous_fst)).norm).aestronglyMeasurable
                      aestronglyMeasurable_const hp1
                _ = _ := by rw [hs1, hs2, hs3, add_assoc]
            by_cases htop : Wst = ⊤
            · rw [htop]; simp
            rw [add_assoc]
            refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
            obtain ⟨π, ⟨h1, h2⟩, hπ⟩ := hpick Py μ (Wst + ε) (ENNReal.lt_add_right htop (by simpa using hε.ne'))
            calc _ ≤ eLpNorm (fun q : (E dy) × (E dy) => q.1 - q.2) (ENNReal.ofReal p) π + K := hglue π h1 h2
              _ ≤ Wst + ε + K := by gcongr
              _ = Wst + K + ε := by ring
          have hbdd : BddBelow (g M x '' M.Z) := ⟨g M x zstar, by
            rintro _ ⟨u, hu, rfl⟩; exact hstar.2 u hu⟩
          have hv : ∀ z ∈ M.Z, vstar M x ≤ g M x z := fun z hz => csInf_le hbdd ⟨z, hz, rfl⟩
          -- key: law in ball eventually
          have hball : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, law M x ∈
              WassersteinDRO.Duality.ambiguitySet (ζ n) p M.D.𝒴 (PER M x n ω) := by
            have hPε : IsProbabilityMeasure M.Pε := hS.2.2.1
            have hmeasf : Measurable (fun e : E dy => M.D.fstar x + e) := measurable_const_add _
            have hlaw1 : law M x Set.univ = 1 := by
              unfold law condLaw; rw [Measure.map_apply hmeasf MeasurableSet.univ]; simp
            have hlaw2 : law M x M.D.𝒴ᶜ = 0 := by
              unfold law condLaw
              rw [Measure.map_apply hmeasf (hS.2.2.2.2.2.2.2.2.1.measurableSet.compl)]
              have := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              rw [ae_iff] at this
              exact this
            set A1 : ℕ → Set Ω := fun n => {ω | κ n (α n / 4) ^ p < ‖M.D.fstar x - M.D.fhat n ω x‖ ^ p}
            set A2 : ℕ → Set Ω := fun n => {ω | κ n (α n / 4) ^ p < (n : ℝ)⁻¹ * ∑ i : Fin n,
                ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ p}
            set A3 : ℕ → Set Ω := fun n => {ω | ENNReal.ofReal (kappa2 c₁ c₂ a p dy n (α n)) ≤
                WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (law M x)}
            have hP1 : ∀ n, 1 ≤ n → P (A1 n) ≤ ENNReal.ofReal (α n / 4) := by
              intro n hn
              have hα := hA6.1 n hn
              exact ((hA2 n hn) (α n / 4) (by linarith) (by linarith)).2.1
            have hP2 : ∀ n, 1 ≤ n → P (A2 n) ≤ ENNReal.ofReal (α n / 4) := by
              intro n hn
              have hα := hA6.1 n hn
              exact ((hA2 n hn) (α n / 4) (by linarith) (by linarith)).2.2
            have hP3 : ∀ᶠ n in atTop, P (A3 n) ≤ ENNReal.ofReal (α n / 2) := by
              obtain ⟨hdy, hp1, _, hA1, hc1, hc2, hLB⟩ := hC
              have hαt : Tendsto α atTop (𝓝 0) := hA6.2.1.tendsto_atTop_zero
              have hev : ∀ᶠ n in atTop, α n < 2 * c₁ := hαt.eventually (gt_mem_nhds (by linarith))
              filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
              have hα := hA6.1 n hn1
              set L := Real.log (2 * c₁ * (α n)⁻¹) with hL
              have hLpos : 0 < L := by
                apply Real.log_pos
                rw [← div_eq_mul_inv, one_lt_div hα.1]; exact hn
              have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
              set B := L / (c₂ * n) with hB
              have hBpos : 0 < B := div_pos hLpos (mul_pos hc2 hnpos)
              have hcB : -c₂ * n * B = -L := by rw [hB]; field_simp
              have hexpL : c₁ * Real.exp (-L) = α n / 2 := by
                rw [hL, Real.exp_neg, Real.exp_log (mul_pos (mul_pos two_pos hc1) (inv_pos.2 hα.1))]
                field_simp
              have hpd : 0 < p / (dy : ℝ) := div_pos (by linarith) (by exact_mod_cast hdy)
              have hmm : min (p / (dy : ℝ)) (1 / 2) * max ((dy : ℝ) / p) 2 = 1 := by
                have hdp : (dy : ℝ) / p = (p / dy)⁻¹ := by rw [inv_div]
                rw [hdp]
                rcases le_total (p / (dy : ℝ)) (1 / 2) with h1 | h1
                · rw [min_eq_left h1, max_eq_left]
                  · exact mul_inv_cancel₀ hpd.ne'
                  · rw [le_inv_comm₀ (by norm_num) hpd]; linarith
                · rw [min_eq_right h1, max_eq_right]
                  · norm_num
                  · rw [inv_le_comm₀ hpd (by norm_num)]; linarith
              have hk2pos : 0 < kappa2 c₁ c₂ a p dy n (α n) := by
                unfold kappa2; split_ifs <;> exact Real.rpow_pos_of_pos hBpos _
              refine (hLB n hn1 _ hk2pos).trans (le_of_eq ?_)
              congr 1
              unfold kappa2
              by_cases hbr : L / c₂ ≤ (n : ℝ)
              · have hB1 : B ≤ 1 := by
                  rw [hB, div_le_one (mul_pos hc2 hnpos)]
                  rw [div_le_iff₀ hc2] at hbr; linarith
                rw [if_pos hbr]
                have hle : B ^ min (p / (dy : ℝ)) (1 / 2) ≤ 1 :=
                  Real.rpow_le_one hBpos.le hB1 (le_min hpd.le (by norm_num))
                rw [if_pos hle, ← Real.rpow_mul hBpos.le, hmm, Real.rpow_one, hcB, hexpL]
              · have hB1 : 1 < B := by
                  rw [hB, one_lt_div (mul_pos hc2 hnpos)]
                  push Not at hbr
                  rw [lt_div_iff₀ hc2] at hbr; linarith
                rw [if_neg hbr]
                have hpa : 0 < p / a := div_pos (by linarith) (by linarith [hA1.1])
                have hgt : ¬ B ^ (p / a) ≤ 1 := not_le.2 (Real.one_lt_rpow hB1 hpa)
                have hap : p / a * (a / p) = 1 := by
                  rw [div_mul_div_comm, mul_comm, div_self]; exact mul_ne_zero (by linarith [hA1.1]) (by linarith)
                rw [if_neg hgt, ← Real.rpow_mul hBpos.le, hap, Real.rpow_one, hcB, hexpL]
            have hD : ∀ n, 1 ≤ n → ∀ ω, (∀ i, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴) →
                ω ∉ A1 n → ω ∉ A2 n → ω ∉ A3 n →
                WassersteinDRO.Duality.wassersteinDistance p (law M x) (PER M x n ω) ≤
                  ENNReal.ofReal (ζ n) := by
              intro n hn1 ω h0 h1 h2 h3
              have hp0 : 0 < p := by linarith [hC.2.1]
              set κ' := κ n (α n / 4) with hκ'
              have hα := hA6.1 n hn1
              have hκpos : 0 < κ' := ((hA2 n hn1) (α n / 4) (by linarith) (by linarith)).1
              set e0 := ‖M.D.fstar x - M.D.fhat n ω x‖ with he0
              set S := (n : ℝ)⁻¹ * ∑ i : Fin n,
                ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ p with hSdef
              have hS0 : 0 ≤ S := by
                apply mul_nonneg (by positivity)
                exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _
              have he0le : e0 ≤ κ' := by
                have : e0 ^ p ≤ κ' ^ p := not_lt.1 h1
                exact (Real.rpow_le_rpow_iff (norm_nonneg _) hκpos.le hp0).1 this
              have hSle : S ^ (1 / p) ≤ κ' := by
                have : S ≤ κ' ^ p := not_lt.1 h2
                calc S ^ (1 / p) ≤ (κ' ^ p) ^ (1 / p) :=
                      Real.rpow_le_rpow hS0 this (by positivity)
                  _ = κ' := by rw [one_div, Real.rpow_rpow_inv hκpos.le hp0.ne']
              have hW3 : WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (law M x) <
                  ENNReal.ofReal (kappa2 c₁ c₂ a p dy n (α n)) := not_le.1 h3
              have hk2 : 0 < kappa2 c₁ c₂ a p dy n (α n) := by
                by_contra hneg
                rw [ENNReal.ofReal_of_nonpos (not_lt.1 hneg)] at hW3
                exact ENNReal.not_lt_zero hW3
              -- transfer: a coupling of the true empirical law with `law` moves to `PER`
              have hproj : ∀ u v, ‖M.D.proj u - M.D.proj v‖ ≤ ‖u - v‖ := by
                have hconv : Convex ℝ M.D.𝒴 := hS.2.2.2.2.2.2.2.2.2.1
                have hpr : IsNearestPointProj M.D.𝒴 M.D.proj := hS.2.2.2.2.2.2.2.2.2.2.1
                have hvi : ∀ u, ∀ w ∈ M.D.𝒴, inner ℝ (u - M.D.proj u) (w - M.D.proj u) ≤ 0 := by
                  intro u
                  have hne : Nonempty M.D.𝒴 := ⟨⟨M.D.proj u, (hpr u).1⟩⟩
                  refine (norm_eq_iInf_iff_real_inner_le_zero hconv (hpr u).1).1 ?_
                  refine le_antisymm (le_ciInf fun w => (hpr u).2 w w.2) ?_
                  have hb : BddBelow (Set.range fun w : M.D.𝒴 => ‖u - (w : E dy)‖) := by
                    refine ⟨0, ?_⟩
                    rintro _ ⟨w, rfl⟩
                    exact norm_nonneg _
                  have := ciInf_le hb ⟨M.D.proj u, (hpr u).1⟩
                  exact this
                intro u v
                have h1 := hvi u (M.D.proj v) (hpr v).1
                have h2 := hvi v (M.D.proj u) (hpr u).1
                have h3 : ‖M.D.proj u - M.D.proj v‖ ^ 2 ≤ ‖u - v‖ * ‖M.D.proj u - M.D.proj v‖ := by
                  have e : ‖M.D.proj u - M.D.proj v‖ ^ 2 = inner ℝ (u - v) (M.D.proj u - M.D.proj v) +
                      inner ℝ (u - M.D.proj u) (M.D.proj v - M.D.proj u) +
                      inner ℝ (v - M.D.proj v) (M.D.proj u - M.D.proj v) := by
                    rw [← real_inner_self_eq_norm_sq]
                    simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
                  rw [e]
                  have := real_inner_le_norm (u - v) (M.D.proj u - M.D.proj v)
                  linarith
                rcases (norm_nonneg (M.D.proj u - M.D.proj v)).eq_or_lt with h | h
                · rw [← h]; exact norm_nonneg _
                · nlinarith
              have htrans : WassersteinDRO.Duality.wassersteinDistance p (law M x) (PER M x n ω) ≤
                  WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (law M x) +
                    ENNReal.ofReal e0 + ENNReal.ofReal (S ^ (1 / p)) := by
                have hpr : IsNearestPointProj M.D.𝒴 M.D.proj := hS.2.2.2.2.2.2.2.2.2.2.1
                have hyw : ∀ i : Fin n, ‖(M.D.fstar x + M.D.eps i ω) - M.D.proj (M.D.fhat n ω x +
                    ResidualsDRO.Wass.residual M.D.fstar (M.D.fhat n ω) (fun i : Fin n => M.D.xs i ω)
                      (fun i : Fin n => M.D.eps i ω) i)‖ ≤
                    e0 + ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ := by
                  intro i
                  have hpy : M.D.proj (M.D.fstar x + M.D.eps i ω) = M.D.fstar x + M.D.eps i ω := by
                    have := (hpr (M.D.fstar x + M.D.eps i ω)).2 _ (h0 i)
                    rw [sub_self, norm_zero] at this
                    exact (sub_eq_zero.1 (norm_le_zero_iff.1 this)).symm
                  calc _ = ‖M.D.proj (M.D.fstar x + M.D.eps i ω) - M.D.proj (M.D.fhat n ω x +
                        ResidualsDRO.Wass.residual M.D.fstar (M.D.fhat n ω) (fun i : Fin n => M.D.xs i ω)
                          (fun i : Fin n => M.D.eps i ω) i)‖ := by rw [hpy]
                    _ ≤ ‖(M.D.fstar x + M.D.eps i ω) - (M.D.fhat n ω x +
                        ResidualsDRO.Wass.residual M.D.fstar (M.D.fhat n ω) (fun i : Fin n => M.D.xs i ω)
                          (fun i : Fin n => M.D.eps i ω) i)‖ := hproj _ _
                    _ = ‖(M.D.fstar x - M.D.fhat n ω x) -
                        (M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω))‖ := by
                        congr 1; unfold ResidualsDRO.Wass.residual; abel
                    _ ≤ _ := norm_sub_le _ _
                exact hTr n hn1 _ _ (law M x) e0 _ (fun i => norm_nonneg _) (norm_nonneg _) hyw
              refine htrans.trans ?_
              calc WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (law M x) +
                    ENNReal.ofReal e0 + ENNReal.ofReal (S ^ (1 / p))
                  ≤ ENNReal.ofReal (kappa2 c₁ c₂ a p dy n (α n)) + ENNReal.ofReal κ' + ENNReal.ofReal κ' := by
                    gcongr
                _ = ENNReal.ofReal (ζ n) := by
                    rw [← ENNReal.ofReal_add hk2.le hκpos.le, ← ENNReal.ofReal_add (by linarith) hκpos.le]
                    congr 1
                    rw [hζ]; unfold radii radius kappa1; ring
            obtain ⟨N0, hN0⟩ := eventually_atTop.1 hP3
            set s : ℕ → Set Ω := fun n => if max N0 1 ≤ n then A1 n ∪ A2 n ∪ A3 n else ∅
            have hs : ∀ n, P (s n) ≤ ENNReal.ofReal (α n) := by
              intro n
              by_cases hn : max N0 1 ≤ n
              · simp only [s, if_pos hn]
                have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
                have hα := hA6.1 n hn1
                calc P (A1 n ∪ A2 n ∪ A3 n) ≤ P (A1 n) + P (A2 n) + P (A3 n) :=
                      (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
                  _ ≤ ENNReal.ofReal (α n / 4) + ENNReal.ofReal (α n / 4) + ENNReal.ofReal (α n / 2) :=
                      add_le_add (add_le_add (hP1 n hn1) (hP2 n hn1))
                        (hN0 n (le_trans (le_max_left _ _) hn))
                  _ = ENNReal.ofReal (α n) := by
                      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
                        ← ENNReal.ofReal_add (by linarith) (by linarith)]
                      congr 1; ring
              · simp only [s, if_neg hn, measure_empty]; exact zero_le
            have hsum : (∑' n, P (s n)) ≠ ∞ := by
              refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs)
              have : (fun n => ENNReal.ofReal (α n)) = fun n => ((α n).toNNReal : ℝ≥0∞) := rfl
              rw [this, ENNReal.tsum_coe_ne_top_iff_summable]
              exact hA6.2.1.toNNReal
            have hA0 : ∀ᵐ ω ∂P, ∀ i, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴 := by
              rw [ae_all_iff]; intro i
              filter_upwards [hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i] with ω hω using hω.2
            filter_upwards [ae_eventually_notMem hsum, hA0] with ω hω h0
            filter_upwards [hω, eventually_ge_atTop (max N0 1)] with n hn hnN
            have hn' : ω ∉ A1 n ∪ A2 n ∪ A3 n := by simp only [s, if_pos hnN] at hn; exact hn
            simp only [Set.mem_union, not_or] at hn'
            exact ⟨hlaw1, hlaw2, hD n (le_trans (le_max_right _ _) hnN) ω h0 hn'.1.1 hn'.1.2 hn'.2⟩
          have hLipW : ∀ (f : E dy → ℝ) (Lc r : ℝ), 0 < Lc →
              (∀ y ∈ M.D.𝒴, ∀ y' ∈ M.D.𝒴, |f y - f y'| ≤ Lc * ‖y - y'‖) →
              ∀ μ ν : Measure (E dy), μ Set.univ = 1 → μ M.D.𝒴ᶜ = 0 → ν M.D.𝒴ᶜ = 0 →
              Integrable f μ → Integrable f ν →
              WassersteinDRO.Duality.wassersteinDistance p μ ν ≤ ENNReal.ofReal r → 0 ≤ r →
              |∫ y, f y ∂μ - ∫ y, f y ∂ν| ≤ Lc * r := by
            have hp : 1 ≤ p := hC.2.1
            have hY : MeasurableSet M.D.𝒴 := hS.2.2.2.2.2.2.2.2.1.measurableSet
            set Y := M.D.𝒴 with hYdef
            intro f Lc r hLc hf μ ν hμ1 hμY hνY hfμ hfν hW hr0
            have hp0 : 0 < p := by linarith
            set X := ENNReal.ofReal (|∫ y, f y ∂μ - ∫ y, f y ∂ν| / Lc) with hX
            have hcoup : ∀ π : Measure (E dy × E dy),
                π.map Prod.fst = μ ∧ π.map Prod.snd = ν →
                X ^ p ≤ ∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π := by
              rintro π ⟨h1, h2⟩
              have hπ : IsProbabilityMeasure π := ⟨by
                rw [← hμ1, ← h1, Measure.map_apply measurable_fst MeasurableSet.univ]; rfl⟩
              have i1 : Integrable (fun x => f x.1) π := by
                rw [← h1] at hfμ
                exact (integrable_map_measure hfμ.1 measurable_fst.aemeasurable).1 hfμ
              have i2 : Integrable (fun x => f x.2) π := by
                rw [← h2] at hfν
                exact (integrable_map_measure hfν.1 measurable_snd.aemeasurable).1 hfν
              have e1 : ∫ y, f y ∂μ = ∫ x, f x.1 ∂π := by
                rw [← h1] at hfμ ⊢
                exact integral_map measurable_fst.aemeasurable hfμ.1
              have e2 : ∫ y, f y ∂ν = ∫ x, f x.2 ∂π := by
                rw [← h2] at hfν ⊢
                exact integral_map measurable_snd.aemeasurable hfν.1
              have a1 : ∀ᵐ x ∂π, x.1 ∈ Y := by
                rw [ae_iff]
                have := Measure.map_apply (μ := π) measurable_fst hY.compl
                rw [h1] at this; rw [hμY] at this
                exact this.symm
              have a2 : ∀ᵐ x ∂π, x.2 ∈ Y := by
                rw [ae_iff]
                have := Measure.map_apply (μ := π) measurable_snd hY.compl
                rw [h2] at this; rw [hνY] at this
                exact this.symm
              have key : ENNReal.ofReal Lc * X ≤ ENNReal.ofReal Lc *
                  (∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π) ^ (1 / p) := by
                have hl : ENNReal.ofReal Lc * X = ‖∫ x, (f x.1 - f x.2) ∂π‖ₑ := by
                  rw [integral_sub i1 i2, ← e1, ← e2, hX, ← ENNReal.ofReal_mul hLc.le,
                    mul_div_cancel₀ _ hLc.ne', Real.enorm_eq_ofReal_abs]
                rw [hl]
                refine (enorm_integral_le_lintegral_enorm _).trans ?_
                have hm : AEStronglyMeasurable (fun x : E dy × E dy => x.1 - x.2) π :=
                  (continuous_fst.sub continuous_snd).aestronglyMeasurable
                calc ∫⁻ x, ‖f x.1 - f x.2‖ₑ ∂π ≤ ∫⁻ x, ENNReal.ofReal Lc * ‖x.1 - x.2‖ₑ ∂π := by
                      refine lintegral_mono_ae ?_
                      filter_upwards [a1, a2] with x hx1 hx2
                      rw [Real.enorm_eq_ofReal_abs, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul hLc.le]
                      exact ENNReal.ofReal_le_ofReal (hf _ hx1 _ hx2)
                  _ = ENNReal.ofReal Lc * eLpNorm (fun x => x.1 - x.2) 1 π := by
                      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eLpNorm_one_eq_lintegral_enorm]
                  _ ≤ ENNReal.ofReal Lc * eLpNorm (fun x => x.1 - x.2) (ENNReal.ofReal p) π := by
                      gcongr
                      exact eLpNorm_le_eLpNorm_of_exponent_le (by simpa using hp) hm
                  _ = _ := by
                      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
                        ENNReal.toReal_ofReal hp0.le]
                      congr 2
                      refine lintegral_congr fun x => ?_
                      rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
              have := (ENNReal.mul_le_mul_iff_right (by simpa using hLc) ENNReal.ofReal_ne_top).1 key
              rw [one_div, ENNReal.le_rpow_inv_iff hp0] at this
              exact this
            have hXr : X ≤ ENNReal.ofReal r := by
              refine le_trans ?_ hW
              unfold WassersteinDRO.Duality.wassersteinDistance
              rw [one_div, ENNReal.le_rpow_inv_iff hp0]
              exact le_iInf₂ hcoup
            rw [hX, ENNReal.ofReal_le_ofReal_iff hr0] at hXr
            rw [div_le_iff₀ hLc] at hXr; linarith
          have hemb : MeasurableEmbedding (fun e : E dy => M.D.fstar x + e) :=
            measurableEmbedding_addLeft _
          have hPER1 : ∀ n, 1 ≤ n → ∀ ω, PER M x n ω Set.univ = 1 := by
            intro n hn ω
            have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
            simp [PER, erEmpirical, WassersteinDRO.Duality.empiricalDistribution]
            exact ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n)
          have hPERY : ∀ n ω, PER M x n ω M.D.𝒴ᶜ = 0 := by
            intro n ω
            have hY : MeasurableSet M.D.𝒴ᶜ := hS.2.2.2.2.2.2.2.2.1.measurableSet.compl
            simp only [PER, erEmpirical, WassersteinDRO.Duality.empiricalDistribution,
              Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul]
            rw [Finset.sum_eq_zero, mul_zero]
            intro i _
            rw [Measure.dirac_apply' _ hY, Set.indicator_of_notMem]
            simpa using (hS.2.2.2.2.2.2.2.2.2.2.1 _).1
          have hPERint : ∀ n, 1 ≤ n → ∀ ω (f : E dy → ℝ), Integrable f (PER M x n ω) := by
            intro n hn ω f
            refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (by simp; omega))
            exact integrable_finset_sum_measure.2 fun i _ => integrable_dirac enorm_lt_top
          have hζev : ∀ᶠ n in atTop, 0 ≤ ζ n := by
            obtain ⟨hdy, hp1, _, hA1, hc1, hc2, hLB⟩ := hC
            have hαt : Tendsto α atTop (𝓝 0) := hA6.2.1.tendsto_atTop_zero
            have hev : ∀ᶠ n in atTop, α n < 2 * c₁ := hαt.eventually (gt_mem_nhds (by linarith))
            filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
            have hα := hA6.1 n hn1
            have hLpos : 0 < Real.log (2 * c₁ * (α n)⁻¹) := by
              apply Real.log_pos; rw [← div_eq_mul_inv, one_lt_div hα.1]; exact hn
            have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
            have hBpos : 0 < Real.log (2 * c₁ * (α n)⁻¹) / (c₂ * n) := div_pos hLpos (mul_pos hc2 hnpos)
            have hk1 := ((hA2 n hn1) (α n / 4) (by linarith) (by linarith)).1
            have hk2 : 0 < kappa2 c₁ c₂ a p dy n (α n) := by
              unfold kappa2; split_ifs <;> exact Real.rpow_pos_of_pos hBpos _
            rw [hζ]; unfold radii radius kappa1; linarith
          have hintl : ∀ z ∈ M.Z, Integrable (M.c z) (law M x) := by
            intro z hzZ
            unfold law condLaw
            exact (hemb.integrable_map_iff).2 (hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z hzZ)
          have hgl : ∀ z, ∫ y, M.c z y ∂(law M x) = g M x z := by
            intro z
            unfold law condLaw g trueObjective; rw [hemb.integral_map]
          have hgle : ∀ n ω, law M x ∈ WassersteinDRO.Duality.ambiguitySet (ζ n) p M.D.𝒴 (PER M x n ω) →
              ∀ z ∈ M.Z, (g M x z : EReal) ≤ wobj M x p (ζ n) n ω z := by
            intro n ω hin z hzZ
            unfold wobj WassersteinDRO.Duality.worstCaseRisk
            have hemb : MeasurableEmbedding (fun e : E dy => M.D.fstar x + e) :=
              measurableEmbedding_addLeft _
            have hint := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z hzZ
            refine le_iSup_of_le (law M x) (le_iSup_of_le hin (le_iSup_of_le ?_ ?_))
            · unfold law condLaw
              exact (hemb.integrable_map_iff).2 hint
            · unfold law condLaw WassersteinDRO.Duality.nominalRisk g trueObjective
              rw [hemb.integral_map]
          have hsand : ∀ n ω, law M x ∈ WassersteinDRO.Duality.ambiguitySet (ζ n) p M.D.𝒴 (PER M x n ω) →
              ∀ B : ℝ, wobj M x p (ζ n) n ω zstar ≤ (B : EReal) → wvalue M x p (ζ n) n ω ≤ B := by
            intro n ω hin B hB
            have hlo : ((vstar M x : ℝ) : EReal) ≤ erDROValue M.Z M.c (ζ n) p M.D.𝒴 (PER M x n ω) := by
              refine le_iInf₂ fun z hzZ => ?_
              exact (EReal.coe_le_coe_iff.2 (hv z hzZ)).trans (hgle n ω hin z hzZ)
            have hhi : erDROValue M.Z M.c (ζ n) p M.D.𝒴 (PER M x n ω) ≤ (B : EReal) :=
              (iInf₂_le zstar hstar.1).trans hB
            unfold wvalue
            have h1 : erDROValue M.Z M.c (ζ n) p M.D.𝒴 (PER M x n ω) ≠ ⊥ :=
              ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo
            have h2 : erDROValue M.Z M.c (ζ n) p M.D.𝒴 (PER M x n ω) ≠ ⊤ :=
              ne_top_of_le_ne_top (EReal.coe_ne_top _) hhi
            rw [← EReal.coe_le_coe_iff, EReal.coe_toReal h2 h1]; exact hhi
          refine ⟨?_, ?_, ?_⟩
          · filter_upwards [hball] with ω hω
            filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
            obtain ⟨hzZ, hzeq⟩ := hz n hn1 ω
            refine ⟨hv _ hzZ, ?_⟩
            have := hgle n ω hn _ hzZ
            rw [hzeq] at this
            exact_mod_cast this
          · intro hA4
            have hlip : ∀ n ω, 1 ≤ n → 0 ≤ ζ n → law M x ∈ WassersteinDRO.Duality.ambiguitySet (ζ n) p M.D.𝒴 (PER M x n ω) →
                ∀ Q ∈ WassersteinDRO.Duality.ambiguitySet (ζ n) p M.D.𝒴 (PER M x n ω),
                Integrable (M.c zstar) Q →
                ∫ y, M.c zstar y ∂Q ≤ g M x zstar + 2 * L₁ zstar * ζ n := by
              intro n ω hn1 hζ0 hlaw Q hQ hint
              obtain ⟨hL0, hLip⟩ := hA4 zstar hstar.1
              have key : ∀ ε > 0, ∫ y, M.c zstar y ∂Q ≤ g M x zstar + 2 * (L₁ zstar + ε) * ζ n := by
                intro ε hε
                have hl' : ∀ y ∈ M.D.𝒴, ∀ y' ∈ M.D.𝒴, |M.c zstar y - M.c zstar y'| ≤ (L₁ zstar + ε) * ‖y - y'‖ :=
                  fun y hy y' hy' => (hLip y hy y' hy').trans
                    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
                have h1 := hLipW (M.c zstar) (L₁ zstar + ε) (ζ n) (by linarith) hl' Q (PER M x n ω)
                  hQ.1 hQ.2.1 (hPERY n ω) hint (hPERint n hn1 ω _) hQ.2.2 hζ0
                have h2 := hLipW (M.c zstar) (L₁ zstar + ε) (ζ n) (by linarith) hl' (law M x) (PER M x n ω)
                  hlaw.1 hlaw.2.1 (hPERY n ω) (hintl zstar hstar.1) (hPERint n hn1 ω _) hlaw.2.2 hζ0
                rw [hgl] at h2
                have := abs_le.1 h1; have := abs_le.1 h2
                linarith
              refine le_of_forall_pos_le_add fun δ hδ => ?_
              have hpos : 0 < 2 * ζ n + 1 := by linarith
              have hε : δ / (2 * ζ n + 1) * (2 * ζ n + 1) = δ := div_mul_cancel₀ _ hpos.ne'
              have hε0 : 0 < δ / (2 * ζ n + 1) := div_pos hδ hpos
              have := key _ hε0
              nlinarith
            filter_upwards [hball] with ω hω
            filter_upwards [hω, eventually_ge_atTop 1, hζev] with n hn hn1 hζ0
            refine hsand n ω hn _ ?_
            have hvs : vstar M x = g M x zstar := le_antisymm (hv zstar hstar.1)
              (le_csInf ⟨_, zstar, hstar.1, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hstar.2 u hu))
            rw [hvs]
            unfold wobj WassersteinDRO.Duality.worstCaseRisk
            refine iSup_le fun Q => iSup_le fun hQ => iSup_le fun hint => ?_
            exact EReal.coe_le_coe_iff.2 (hlip n ω hn1 hζ0 hn Q hQ hint)
          · intro hA5
            have hsm : ∀ n ω, 1 ≤ n → 0 ≤ ζ n → law M x ∈ WassersteinDRO.Duality.ambiguitySet (ζ n) p M.D.𝒴 (PER M x n ω) →
                ∀ Q ∈ WassersteinDRO.Duality.ambiguitySet (ζ n) p M.D.𝒴 (PER M x n ω),
                Integrable (M.c zstar) Q →
                ∫ y, M.c zstar y ∂Q ≤ g M x zstar + 2 * gradMoment M G x zstar * ζ n +
                  4 * L₂ zstar * ζ n ^ 2 := by
              intro n ω hn1 hζ0 hlaw Q hQ hint
              obtain ⟨hp2, hA⟩ := hA5
              obtain ⟨hL0, hder, hGint, hGlip⟩ := hA zstar hstar.1
              have hpr : IsNearestPointProj M.D.𝒴 M.D.proj := hS.2.2.2.2.2.2.2.2.2.2.1
              have hG'eq : ∀ v ∈ M.D.𝒴, G zstar (M.D.proj v) = G zstar v := by
                intro v hv
                have := (hpr v).2 _ hv
                rw [sub_self, norm_zero] at this
                rw [(sub_eq_zero.1 (norm_le_zero_iff.1 this)).symm]
              have hG'lip : ∀ u v, ‖G zstar (M.D.proj u) - G zstar (M.D.proj v)‖ ≤ L₂ zstar * ‖u - v‖ :=
                fun u v => (hGlip _ (hpr u).1 _ (hpr v).1).trans
                  (mul_le_mul_of_nonneg_left (hprojT u v) hL0)
              have hG'c : Continuous (fun v => G zstar (M.D.proj v)) := by
                refine (LipschitzWith.of_dist_le_mul (K := (L₂ zstar).toNNReal) fun u v => ?_).continuous
                rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL0]; exact hG'lip u v
              have hgm : eLpNorm (fun v => G zstar (M.D.proj v)) 2 (law M x) =
                  ENNReal.ofReal (gradMoment M G x zstar) := by
                have hae : ∀ᵐ e ∂M.Pε, G zstar (M.D.proj (M.D.fstar x + e)) = G zstar (M.D.fstar x + e) := by
                  filter_upwards [hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] with e he; exact hG'eq _ he
                rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
                unfold law condLaw
                rw [hemb.lintegral_map]
                have e1 : ∫⁻ e, ‖G zstar (M.D.proj (M.D.fstar x + e))‖ₑ ^ (2 : ℝ) ∂M.Pε =
                    ENNReal.ofReal (∫ e, ‖G zstar (M.D.fstar x + e)‖ ^ 2 ∂M.Pε) := by
                  rw [ofReal_integral_eq_lintegral_ofReal hGint (ae_of_all _ fun e => by positivity)]
                  refine lintegral_congr_ae ?_
                  filter_upwards [hae] with e he
                  rw [he, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
                    Real.rpow_two]
                rw [e1, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun e => by positivity) (by norm_num)]
                unfold gradMoment
                rw [Real.sqrt_eq_rpow]
              have := hSmooth n hn1 hp2 M.D.𝒴 hS.2.2.2.2.2.2.2.2.1.measurableSet hS.2.2.2.2.2.2.2.2.2.1
                (M.c zstar) (G zstar) (fun v => G zstar (M.D.proj v)) hG'c hG'eq (L₂ zstar) hL0 hder hG'lip
                _ (fun i => (hpr _).1) (law M x) Q (ζ n) (gradMoment M G x zstar) hζ0
                hlaw.1 hlaw.2.1 (hintl zstar hstar.1) hlaw.2.2 hQ.1 hQ.2.1 hint hQ.2.2 hgm (Real.sqrt_nonneg _)
              rw [hgl] at this
              exact this
            filter_upwards [hball] with ω hω
            filter_upwards [hω, eventually_ge_atTop 1, hζev] with n hn hn1 hζ0
            refine hsand n ω hn _ ?_
            have hvs : vstar M x = g M x zstar := le_antisymm (hv zstar hstar.1)
              (le_csInf ⟨_, zstar, hstar.1, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hstar.2 u hu))
            rw [hvs]
            unfold wobj WassersteinDRO.Duality.worstCaseRisk
            refine iSup_le fun Q => iSup_le fun hQ => iSup_le fun hint => ?_
            exact EReal.coe_le_coe_iff.2 (hsm n ω hn1 hζ0 hn Q hQ hint)
