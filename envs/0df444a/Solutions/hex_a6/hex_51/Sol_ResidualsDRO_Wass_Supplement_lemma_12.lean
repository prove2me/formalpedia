-- Prove2me | solution 1 for ResidualsDRO.Wass.Supplement.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:44:55.067002+00:00
-- url     : https://prove2.me/submissions/abb59ba2-34c9-41ef-93d5-d2d9b2c28d93

import Mathlib
import Definitions.hex_da.hex_e4.Def_ResidualsDRO_Wass_Supplement_Infinity

open MeasureTheory Filter
open scoped ENNReal Topology

open ResidualsDRO
open ResidualsDRO.Wass
open ResidualsDRO.Wass.Supplement
set_option maxHeartbeats 0

/-- Corrected choice of admissible κ: Appendix A.5, p. 44. For arbitrary admissible κ the printed assertion fails. -/
theorem solution
    {dx dy dz : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model dx dy dz Ω) (P : Measure Ω) (x : E dx)
    (p a c₁ c₂ : ℝ) (h : Standing M P x) (hiid : IID M P)
    (hc : Concentration M P x p a c₁ c₂) (h3 : A3 M p)
    (κ₀ : ℕ → ℝ → ℝ) (h2 : A2 M P p x κ₀) (h8 : A8 M P x p)
    (L₁ L₂ : E dz → ℝ) (G : E dz → E dy → E dy)
    (h45 : A4 M L₁ ∨ A5 M x p L₂ G)
    (t : ℝ) (ht : 0 < t) :
    ∃ Γ γ : ℝ, 0 < Γ ∧ 0 < γ ∧ ∃ κ : ℕ → ℝ → ℝ, A2 M P p x κ ∧
      ∀ n : ℕ, 1 ≤ n → Γ * Real.exp (-(n : ℝ) * γ) < 1 →
      WRegular M x p (radius (κ n) c₁ c₂ a p dy n
        (Γ * Real.exp (-(n : ℝ) * γ))) n →
      ∀ z : Ω → E dz,
      (∀ ω, z ω ∈ M.Z ∧ wobj M x p (radius (κ n) c₁ c₂ a p dy n
        (Γ * Real.exp (-(n : ℝ) * γ))) n ω (z ω) =
        (wvalue M x p (radius (κ n) c₁ c₂ a p dy n
          (Γ * Real.exp (-(n : ℝ) * γ))) n ω : EReal)) →
      P {ω | g M x (z ω) > vstar M x + t} ≤ ENNReal.ofReal (2 * Γ * Real.exp (-(n : ℝ) * γ)) := by
        have _i1 : ContinuousSMul ℝ (E dy) := inferInstance
        have _i2 : BorelSpace (E dy) := inferInstance
        have _i3 : MeasurableSingletonClass (E dy) := inferInstance
        have _i4 : SecondCountableTopology (E dy) := inferInstance
        have _i5 : BorelSpace (E dy × E dy) := inferInstance
        have _i6 : MeasurableSub₂ (E dy) := inferInstance
        have _i7 : MeasurableSingletonClass (E dy × E dy) := inferInstance
        have _i8 : MeasurableAdd₂ (E dy) := inferInstance
        have _i9 : OpensMeasurableSpace (E dy × E dy × E dy) := inferInstance
        have _i10 : BorelSpace (E dy × E dy × E dy) := inferInstance
        have gS : ∀ (Y : Set (E dy)) (proj : E dy → E dy) (hYcv : Convex ℝ Y) (hproj : IsNearestPointProj Y proj),
            ∀ v, ∀ y ∈ Y, ‖proj v - y‖ ≤ ‖v - y‖ := by
          intro Y proj hYcv hproj
          intro v y hy
          obtain ⟨hq, hmin⟩ := hproj v
          have hne : Nonempty Y := ⟨⟨y, hy⟩⟩
          have hinf : ‖v - proj v‖ = ⨅ w : Y, ‖v - (w : E dy)‖ := by
            apply le_antisymm
            · exact le_ciInf fun w => hmin w w.2
            · have hb : BddBelow (Set.range fun w : Y => ‖v - (w : E dy)‖) :=
                ⟨0, Set.forall_mem_range.2 fun w => norm_nonneg _⟩
              exact ciInf_le hb ⟨proj v, hq⟩
          have hin := (norm_eq_iInf_iff_real_inner_le_zero hYcv hq).1 hinf y hy
          have h3 : ‖(v - proj v) + (proj v - y)‖ ^ 2 = ‖v - proj v‖ ^ 2 + 2 * inner ℝ (v - proj v) (proj v - y) + ‖proj v - y‖ ^ 2 :=
            norm_add_sq_real _ _
          have h2 : (v - proj v) + (proj v - y) = v - y := by abel
          rw [h2] at h3
          have h4 : inner ℝ (v - proj v) (proj v - y) = - inner ℝ (v - proj v) (y - proj v) := by
            rw [← inner_neg_right, neg_sub]
          have h5 : ‖proj v - y‖ ^ 2 ≤ ‖v - y‖ ^ 2 := by
            rw [h3, h4]; nlinarith [sq_nonneg ‖v - proj v‖]
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h5
        have gW1 : ∀ (p : ℝ) (hp : 0 < p) (n : ℕ) (u w : Fin n → E dy),
            WassersteinDRO.Duality.wassersteinDistance p
            (WassersteinDRO.Duality.empiricalDistribution u)
            (WassersteinDRO.Duality.empiricalDistribution w) ≤
            ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (‖u i - w i‖ ^ p)) ^ (1 / p) := by
          intro p hp n u w
          unfold WassersteinDRO.Duality.wassersteinDistance WassersteinDRO.Duality.empiricalDistribution
          apply ENNReal.rpow_le_rpow _ (by positivity)
          refine iInf₂_le_of_le ((n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (u i, w i)) ⟨?_, ?_⟩ ?_
          · rw [Measure.map_smul, Measure.map_finset_sum' measurable_fst.aemeasurable]
            simp [Measure.map_dirac' measurable_fst]
          · rw [Measure.map_smul, Measure.map_finset_sum' measurable_snd.aemeasurable]
            simp [Measure.map_dirac' measurable_snd]
          · rw [lintegral_smul_measure, lintegral_finsetSum_measure]
            simp
        have gKB : ∀ (Y : Set (E dy)) (hYm : MeasurableSet Y) (p : ℝ) (hp : 1 ≤ p) (f : E dy → ℝ) (L : ℝ) (hL : 0 ≤ L) (hf : ∀ y ∈ Y, ∀ y' ∈ Y, |f y - f y'| ≤ L * ‖y - y'‖),
            ∀ (Q1 Q2 : Measure (E dy)) (r : ℝ), Q1 Set.univ = 1 → Q1 Yᶜ = 0 → Q2 Yᶜ = 0 →
            Integrable f Q1 → Integrable f Q2 → 0 ≤ r →
            WassersteinDRO.Duality.wassersteinDistance p Q1 Q2 ≤ ENNReal.ofReal r →
            ∫ y, f y ∂Q1 - ∫ y, f y ∂Q2 ≤ L * r := by
          intro Y hYm p hp f L hL hf
          intro Q1 Q2 r hQ1 hY1 hY2 hi1 hi2 hr hW
          have hp0 : 0 < p := by linarith
          have key : ∀ ε : ℝ, 0 < ε → ∫ y, f y ∂Q1 - ∫ y, f y ∂Q2 ≤ L * (r + ε) := by
            intro ε hε
            have hlt : WassersteinDRO.Duality.wassersteinDistance p Q1 Q2 < ENNReal.ofReal (r + ε) :=
              lt_of_le_of_lt hW ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
            unfold WassersteinDRO.Duality.wassersteinDistance at hlt
            set X := ⨅ (π : Measure (E dy × E dy)) (_ : π.map Prod.fst = Q1 ∧ π.map Prod.snd = Q2),
              ∫⁻ x : E dy × E dy, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π with hX
            have hX2 : X < ENNReal.ofReal (r + ε) ^ p := by
              have := ENNReal.rpow_lt_rpow hlt hp0
              rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one] at this
            obtain ⟨π, hπ⟩ := iInf_lt_iff.1 hX2
            obtain ⟨hm, hπc⟩ := iInf_lt_iff.1 hπ
            obtain ⟨hm1, hm2⟩ := hm
            have hπu : π Set.univ = 1 := by
              rw [← hQ1, ← hm1, Measure.map_apply measurable_fst MeasurableSet.univ]; rfl
            have : IsProbabilityMeasure π := ⟨hπu⟩
            rw [← hm1] at hi1 hY1
            rw [← hm2] at hi2 hY2
            rw [← hm1, ← hm2]
            rw [integral_map measurable_fst.aemeasurable hi1.aestronglyMeasurable,
              integral_map measurable_snd.aemeasurable hi2.aestronglyMeasurable]
            have hi1' := (integrable_map_measure hi1.aestronglyMeasurable measurable_fst.aemeasurable).1 hi1
            have hi2' := (integrable_map_measure hi2.aestronglyMeasurable measurable_snd.aemeasurable).1 hi2
            rw [show (∫ q, f q.1 ∂π) - ∫ q, f q.2 ∂π = ∫ q, ((f ∘ Prod.fst) q - (f ∘ Prod.snd) q) ∂π from (integral_sub hi1' hi2').symm]
            have hae : ∀ᵐ q ∂π, q.1 ∈ Y ∧ q.2 ∈ Y := by
              rw [Measure.map_apply measurable_fst hYm.compl] at hY1
              rw [Measure.map_apply measurable_snd hYm.compl] at hY2
              have h1 : ∀ᵐ q ∂π, q.1 ∈ Y := by
                rw [ae_iff]; simpa [Set.preimage, Set.compl_def] using hY1
              have h2 : ∀ᵐ q ∂π, q.2 ∈ Y := by
                rw [ae_iff]; simpa [Set.preimage, Set.compl_def] using hY2
              filter_upwards [h1, h2] with q hq1 hq2 using ⟨hq1, hq2⟩
            set D := ∫ q, ((f ∘ Prod.fst) q - (f ∘ Prod.snd) q) ∂π with hD
            rcases le_or_gt D 0 with hD0 | hD0
            · have : 0 ≤ L * (r + ε) := mul_nonneg hL (by linarith)
              linarith
            have hJ : ∫⁻ q, ENNReal.ofReal ‖q.1 - q.2‖ ∂π ≤
                (∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) := by
              have hsm : AEStronglyMeasurable (fun q : E dy × E dy => ‖q.1 - q.2‖) π :=
                (continuous_norm.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
              have := eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := ENNReal.ofReal p)
                (by simpa using hp) hsm
              rw [eLpNorm_one_eq_lintegral_enorm,
                eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; linarith) (by simp)] at this
              simp only [ENNReal.toReal_ofReal hp0.le] at this
              convert this using 2
              · simp [Real.enorm_eq_ofReal_abs]
              · apply lintegral_congr; intro q
                rw [Real.enorm_eq_ofReal_abs, abs_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
            have hcost : (∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) ≤ ENNReal.ofReal (r + ε) := by
              have := ENNReal.rpow_le_rpow hπc.le (one_div_nonneg.2 hp0.le)
              rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at this
            have hmain : ENNReal.ofReal D ≤ ENNReal.ofReal (L * (r + ε)) := by
              have hint := hi1'.sub hi2'
              calc ENNReal.ofReal D ≤ ENNReal.ofReal (∫ q, max ((f ∘ Prod.fst) q - (f ∘ Prod.snd) q) 0 ∂π) :=
                    ENNReal.ofReal_le_ofReal (integral_mono hint hint.pos_part (fun q => le_max_left _ _))
                _ = ∫⁻ q, ENNReal.ofReal (max ((f ∘ Prod.fst) q - (f ∘ Prod.snd) q) 0) ∂π :=
                    ofReal_integral_eq_lintegral_ofReal hint.pos_part
                      (Filter.Eventually.of_forall fun q => le_max_right _ _)
                _ ≤ ∫⁻ q, ENNReal.ofReal L * ENNReal.ofReal ‖q.1 - q.2‖ ∂π := by
                    apply lintegral_mono_ae
                    filter_upwards [hae] with q hq
                    rw [← ENNReal.ofReal_mul hL]
                    apply ENNReal.ofReal_le_ofReal
                    exact max_le (le_trans (le_abs_self _) (hf _ hq.1 _ hq.2))
                      (mul_nonneg hL (norm_nonneg _))
                _ = ENNReal.ofReal L * ∫⁻ q, ENNReal.ofReal ‖q.1 - q.2‖ ∂π := by
                    rw [lintegral_const_mul]
                    exact ENNReal.measurable_ofReal.comp (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable
                _ ≤ ENNReal.ofReal L * ENNReal.ofReal (r + ε) := by gcongr; exact hJ.trans hcost
                _ = ENNReal.ofReal (L * (r + ε)) := (ENNReal.ofReal_mul hL).symm
            exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL (by linarith))).1 hmain
          by_contra hcon
          push Not at hcon
          have hpos : 0 < L + 1 := by linarith
          have := key ((∫ y, f y ∂Q1 - ∫ y, f y ∂Q2 - L * r) / (2 * (L + 1))) (by
            apply div_pos (by linarith) (by linarith))
          have h2 : L * ((∫ y, f y ∂Q1 - ∫ y, f y ∂Q2 - L * r) / (2 * (L + 1))) ≤
              (∫ y, f y ∂Q1 - ∫ y, f y ∂Q2 - L * r) / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          nlinarith
        have gglue : ∀ (p : ℝ) (hp1 : 1 ≤ p),
            ∀ (Q1 Q3 : Measure (E dy)) (n : ℕ) (u : Fin n → E dy) (s t : ℝ), 1 ≤ n →
              0 ≤ s → 0 ≤ t → WassersteinDRO.Duality.wassersteinDistance p Q1 (WassersteinDRO.Duality.empiricalDistribution u) ≤ ENNReal.ofReal s →
              WassersteinDRO.Duality.wassersteinDistance p (WassersteinDRO.Duality.empiricalDistribution u) Q3 ≤ ENNReal.ofReal t → WassersteinDRO.Duality.wassersteinDistance p Q1 Q3 ≤ ENNReal.ofReal (s + t) := by
          intro p hp1
          intro Q1 Q3 n u s t hn hs ht h12 h23
          have hp0 : 0 < p := by linarith
          set e := WassersteinDRO.Duality.empiricalDistribution u with he
          have hcpl : ∀ (Qa Qb : Measure (E dy)) (r : ℝ), WassersteinDRO.Duality.wassersteinDistance p Qa Qb ≤ ENNReal.ofReal r →
              ∀ ε : ℝ, 0 < ε → 0 ≤ r → ∃ π : Measure (E dy × E dy), π.map Prod.fst = Qa ∧ π.map Prod.snd = Qb ∧
                (∫⁻ x : E dy × E dy, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π) ^ (1 / p) ≤ ENNReal.ofReal (r + ε) := by
            intro Qa Qb r hW ε hε hr
            have hlt : WassersteinDRO.Duality.wassersteinDistance p Qa Qb < ENNReal.ofReal (r + ε) :=
              lt_of_le_of_lt hW ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
            unfold WassersteinDRO.Duality.wassersteinDistance at hlt
            have hX2 := ENNReal.rpow_lt_rpow hlt hp0
            rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one] at hX2
            obtain ⟨π, hπ⟩ := iInf_lt_iff.1 hX2
            obtain ⟨hm, hπc⟩ := iInf_lt_iff.1 hπ
            refine ⟨π, hm.1, hm.2, ?_⟩
            have := ENNReal.rpow_le_rpow hπc.le (one_div_nonneg.2 hp0.le)
            rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at this
          have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          have heu : e Set.univ = 1 := by
            simp [he, WassersteinDRO.Duality.empiricalDistribution]
            exact ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n)
          set S : Finset (E dy) := Finset.univ.image u with hS
          have heS : e (↑S : Set (E dy))ᶜ = 0 := by
            simp [he, WassersteinDRO.Duality.empiricalDistribution, hS]
          have hev : ∀ v ∈ S, e {v} ≠ 0 := by
            intro v hv
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
            simp only [he, WassersteinDRO.Duality.empiricalDistribution, Measure.smul_apply,
              Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
            refine mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)) ?_
            refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_univ i)))
            simp
          have hevt : ∀ v, e {v} ≠ ⊤ := fun v => ne_top_of_le_ne_top (by rw [heu]; exact ENNReal.one_ne_top)
            (measure_mono (Set.subset_univ _))
          have key : ∀ ε : ℝ, 0 < ε → WassersteinDRO.Duality.wassersteinDistance p Q1 Q3 ≤ ENNReal.ofReal (s + t + 2 * ε) := by
            intro ε hε
            obtain ⟨π1, h1f, h1s, h1c⟩ := hcpl _ _ _ h12 ε hε hs
            obtain ⟨π2, h2f, h2s, h2c⟩ := hcpl _ _ _ h23 ε hε ht
            have hπ1u : π1 Set.univ = 1 := by
              rw [← heu, ← h1s, Measure.map_apply measurable_snd MeasurableSet.univ]; rfl
            have hπ2u : π2 Set.univ = 1 := by
              rw [← heu, ← h2f, Measure.map_apply measurable_fst MeasurableSet.univ]; rfl
            have : IsProbabilityMeasure π1 := ⟨hπ1u⟩
            have : IsProbabilityMeasure π2 := ⟨hπ2u⟩
            let K : E dy → Measure (E dy) := fun v => (π1.restrict (Prod.snd ⁻¹' {v})).map Prod.fst
            let H : E dy → Measure (E dy) := fun v => (π2.restrict (Prod.fst ⁻¹' {v})).map Prod.snd
            have hK : ∀ v, K v Set.univ = e {v} := by
              intro v
              simp only [K]
              rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
                Measure.restrict_apply_univ, ← h1s, Measure.map_apply measurable_snd (measurableSet_singleton v)]
            have hH : ∀ v, H v Set.univ = e {v} := by
              intro v
              simp only [H]
              rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
                Measure.restrict_apply_univ, ← h2f, Measure.map_apply measurable_fst (measurableSet_singleton v)]
            let τ : Measure (E dy × E dy × E dy) := ∑ v ∈ S, (e {v})⁻¹ •
              ((K v).prod (H v)).map (fun q => (q.1, v, q.2))
            let ρ : Measure (E dy × E dy) := τ.map (fun r => (r.1, r.2.2))
            have hτ1 : τ.map Prod.fst = ∑ v ∈ S, K v := by
              simp only [τ]
              rw [Measure.map_finset_sum (by fun_prop)]
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [Measure.map_smul, Measure.map_map measurable_fst (by fun_prop),
                show (Prod.fst ∘ fun q : E dy × E dy => (q.1, v, q.2)) = Prod.fst from rfl,
                Measure.map_fst_prod, hH, smul_smul, ENNReal.inv_mul_cancel (hev v hv) (hevt v), one_smul]
            have hτ3 : τ.map (fun r => r.2.2) = ∑ v ∈ S, H v := by
              simp only [τ]
              rw [Measure.map_finset_sum (by fun_prop)]
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [Measure.map_smul, Measure.map_map (by fun_prop) (by fun_prop),
                show ((fun r : E dy × E dy × E dy => r.2.2) ∘ fun q : E dy × E dy => (q.1, v, q.2)) = Prod.snd from rfl,
                Measure.map_snd_prod, hK, smul_smul, ENNReal.inv_mul_cancel (hev v hv) (hevt v), one_smul]
            have hSd : (↑S : Set (E dy)).PairwiseDisjoint (fun v : E dy => ({v} : Set (E dy))) := by
              intro a _ b _ hab
              exact Set.disjoint_singleton.2 hab
            have hKsum : ∑ v ∈ S, K v = Q1 := by
              ext A hA
              rw [Measure.coe_finsetSum, Finset.sum_apply]
              simp only [K]
              rw [Finset.sum_congr rfl fun v _ => by
                rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]]
              rw [← measure_biUnion_finset (s := S) (f := fun v => Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' {v})
                (fun a ha b hb hab => by
                  simp only [Function.onFun]
                  exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right
                    ((hSd ha hb hab).preimage _))
                (fun v _ => (measurable_fst hA).inter (measurable_snd (measurableSet_singleton v)))]
              rw [← Set.inter_iUnion₂, measure_inter_conull, ← h1f, Measure.map_apply measurable_fst hA]
              rw [← Set.preimage_iUnion₂, ← Set.preimage_compl, ← Measure.map_apply measurable_snd, h1s]
              · convert heS using 2; ext y; simp
              · exact (Finset.measurableSet_biUnion S fun v _ => measurableSet_singleton v).compl
            have hHsum : ∑ v ∈ S, H v = Q3 := by
              ext A hA
              rw [Measure.coe_finsetSum, Finset.sum_apply]
              simp only [H]
              rw [Finset.sum_congr rfl fun v _ => by
                rw [Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA)]]
              rw [← measure_biUnion_finset (s := S) (f := fun v => Prod.snd ⁻¹' A ∩ Prod.fst ⁻¹' {v})
                (fun a ha b hb hab => by
                  simp only [Function.onFun]
                  exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right
                    ((hSd ha hb hab).preimage _))
                (fun v _ => (measurable_snd hA).inter (measurable_fst (measurableSet_singleton v)))]
              rw [← Set.inter_iUnion₂, measure_inter_conull, ← h2s, Measure.map_apply measurable_snd hA]
              rw [← Set.preimage_iUnion₂, ← Set.preimage_compl, ← Measure.map_apply measurable_fst, h2f]
              · convert heS using 2; ext y; simp
              · exact (Finset.measurableSet_biUnion S fun v _ => measurableSet_singleton v).compl
            have hρ1 : ρ.map Prod.fst = Q1 := by
              simp only [ρ]
              rw [Measure.map_map measurable_fst (by fun_prop)]
              exact hτ1.trans hKsum
            have hρ2 : ρ.map Prod.snd = Q3 := by
              simp only [ρ]
              rw [Measure.map_map measurable_snd (by fun_prop)]
              exact hτ3.trans hHsum
            have hF : ∫⁻ r, ENNReal.ofReal ‖r.1 - r.2.1‖ ^ p ∂τ ≤ ∫⁻ x : E dy × E dy, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π1 := by
              simp only [τ]
              rw [lintegral_finsetSum_measure]
              calc ∑ v ∈ S, ∫⁻ r, ENNReal.ofReal ‖r.1 - r.2.1‖ ^ p ∂((e {v})⁻¹ •
                    ((K v).prod (H v)).map (fun q => (q.1, v, q.2)))
                  = ∑ v ∈ S, ∫⁻ x in Prod.snd ⁻¹' {v}, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π1 := by
                    refine Finset.sum_congr rfl fun v hv => ?_
                    rw [lintegral_smul_measure, lintegral_map (by fun_prop) (by fun_prop)]
                    rw [← lintegral_map (f := fun y : E dy => ENNReal.ofReal ‖y - v‖ ^ p) (by fun_prop)
                      measurable_fst, Measure.map_fst_prod, lintegral_smul_measure, hH, smul_smul,
                      ENNReal.inv_mul_cancel (hev v hv) (hevt v), one_smul]
                    simp only [K]
                    rw [lintegral_map (by fun_prop) measurable_fst]
                    apply setLIntegral_congr_fun (measurable_snd (measurableSet_singleton v))
                    intro q hq
                    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hq
                    simp only [hq, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
                _ = ∫⁻ x in ⋃ v ∈ S, Prod.snd ⁻¹' {v}, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π1 :=
                    (lintegral_biUnion_finset (fun a ha b hb hab => by
                      simp only [Function.onFun]; exact (hSd ha hb hab).preimage _)
                      (fun v _ => measurable_snd (measurableSet_singleton v)) _).symm
                _ ≤ _ := setLIntegral_le_lintegral _ _
            have hG : ∫⁻ r, ENNReal.ofReal ‖r.2.1 - r.2.2‖ ^ p ∂τ ≤ ∫⁻ x : E dy × E dy, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π2 := by
              simp only [τ]
              rw [lintegral_finsetSum_measure]
              calc ∑ v ∈ S, ∫⁻ r, ENNReal.ofReal ‖r.2.1 - r.2.2‖ ^ p ∂((e {v})⁻¹ •
                    ((K v).prod (H v)).map (fun q => (q.1, v, q.2)))
                  = ∑ v ∈ S, ∫⁻ x in Prod.fst ⁻¹' {v}, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π2 := by
                    refine Finset.sum_congr rfl fun v hv => ?_
                    rw [lintegral_smul_measure, lintegral_map (by fun_prop) (by fun_prop)]
                    rw [← lintegral_map (f := fun y : E dy => ENNReal.ofReal ‖v - y‖ ^ p) (by fun_prop)
                      measurable_snd, Measure.map_snd_prod, lintegral_smul_measure, hK, smul_smul,
                      ENNReal.inv_mul_cancel (hev v hv) (hevt v), one_smul]
                    simp only [H]
                    rw [lintegral_map (by fun_prop) measurable_snd]
                    apply setLIntegral_congr_fun (measurable_fst (measurableSet_singleton v))
                    intro q hq
                    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hq
                    simp only [hq, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
                _ = ∫⁻ x in ⋃ v ∈ S, Prod.fst ⁻¹' {v}, ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂π2 :=
                    (lintegral_biUnion_finset (fun a ha b hb hab => by
                      simp only [Function.onFun]; exact (hSd ha hb hab).preimage _)
                      (fun v _ => measurable_fst (measurableSet_singleton v)) _).symm
                _ ≤ _ := setLIntegral_le_lintegral _ _
            unfold WassersteinDRO.Duality.wassersteinDistance
            refine le_trans (ENNReal.rpow_le_rpow (iInf₂_le ρ ⟨hρ1, hρ2⟩) (by positivity)) ?_
            rw [lintegral_map (f := fun x : E dy × E dy => ENNReal.ofReal (‖x.1 - x.2‖ ^ p)) (by fun_prop) (by fun_prop)]
            calc (∫⁻ r, ENNReal.ofReal (‖r.1 - r.2.2‖ ^ p) ∂τ) ^ (1 / p)
                ≤ (∫⁻ r, ((fun r : E dy × E dy × E dy => ENNReal.ofReal ‖r.1 - r.2.1‖) +
                    (fun r : E dy × E dy × E dy => ENNReal.ofReal ‖r.2.1 - r.2.2‖)) r ^ p ∂τ) ^ (1 / p) := by
                  gcongr with r
                  rw [Pi.add_apply, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
                    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
                  apply ENNReal.ofReal_le_ofReal
                  apply Real.rpow_le_rpow (norm_nonneg _) _ hp0.le
                  exact norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ (∫⁻ r, ENNReal.ofReal ‖r.1 - r.2.1‖ ^ p ∂τ) ^ (1 / p) +
                    (∫⁻ r, ENNReal.ofReal ‖r.2.1 - r.2.2‖ ^ p ∂τ) ^ (1 / p) :=
                  ENNReal.lintegral_Lp_add_le (by fun_prop) (by fun_prop) hp1
              _ ≤ ENNReal.ofReal (s + ε) + ENNReal.ofReal (t + ε) := by
                  gcongr
                  · exact le_trans (ENNReal.rpow_le_rpow hF (by positivity)) h1c
                  · exact le_trans (ENNReal.rpow_le_rpow hG (by positivity)) h2c
              _ = ENNReal.ofReal (s + t + 2 * ε) := by
                  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
          refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
          have := key (δ / 2) (by positivity)
          rw [show s + t + 2 * ((δ : ℝ) / 2) = (s + t) + δ by ring,
            ENNReal.ofReal_add (by linarith) δ.coe_nonneg, ENNReal.ofReal_coe_nnreal] at this
          exact this
        have gdesc : ∀ (Y : Set (E dy)) (hYcv : Convex ℝ Y) (f : E dy → ℝ) (Gz : E dy → E dy) (L : ℝ) (hd : ∀ y ∈ Y, HasFDerivWithinAt f (innerSL ℝ (Gz y)) Y y) (hGL : ∀ y ∈ Y, ∀ y' ∈ Y, ‖Gz y - Gz y'‖ ≤ L * ‖y - y'‖),
            ∀ y ∈ Y, ∀ y' ∈ Y, f y - f y' ≤ inner ℝ (Gz y') (y - y') + L / 2 * ‖y - y'‖ ^ 2 := by
          intro Y hYcv f Gz L hd hGL
          intro y hy y' hy'
          set d := y - y' with hd'
          let γ : ℝ → E dy := fun t => y' + t • d
          have hγ : Set.MapsTo γ (Set.Icc 0 1) Y := by
            intro t ht
            have := hYcv.add_smul_sub_mem hy' hy ht
            simpa [γ, hd'] using this
          let ψ : ℝ → ℝ := fun t => f (γ t) - t * inner ℝ (Gz y') d - L / 2 * t ^ 2 * ‖d‖ ^ 2
          have hγd : ∀ t, HasDerivAt γ d t := by
            intro t
            have := ((hasDerivAt_id t).smul_const d).const_add y'
            simpa [γ] using this
          have hψd : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivWithinAt ψ
              (inner ℝ (Gz (γ t)) d - inner ℝ (Gz y') d - L / 2 * (2 * t) * ‖d‖ ^ 2) (Set.Icc 0 1) t := by
            intro t ht
            have h1 : HasDerivWithinAt (f ∘ γ) (innerSL ℝ (Gz (γ t)) d) (Set.Icc 0 1) t :=
              (hd _ (hγ ht)).comp_hasDerivWithinAt t (hγd t).hasDerivWithinAt hγ
            have h2 : HasDerivWithinAt (fun t : ℝ => t * inner ℝ (Gz y') d) (1 * inner ℝ (Gz y') d) (Set.Icc 0 1) t :=
              (hasDerivAt_id t).hasDerivWithinAt.mul_const _
            have h3 : HasDerivWithinAt (fun t : ℝ => L / 2 * t ^ 2 * ‖d‖ ^ 2)
                (L / 2 * (2 * t) * ‖d‖ ^ 2) (Set.Icc 0 1) t := by
              have := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖d‖ ^ 2)
              simpa using this.hasDerivWithinAt
            refine ((h1.sub h2).sub h3).congr_deriv ?_
            simp [innerSL_apply_apply]
          have hanti : AntitoneOn ψ (Set.Icc 0 1) := by
            apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
            · exact fun t ht => (hψd t ht).continuousWithinAt
            · rw [interior_Icc]
              exact fun t ht => ((hψd t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
                (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
            · rw [interior_Icc]
              intro t ht
              rw [((hψd t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
              have hγt := hγ (Set.Ioo_subset_Icc_self ht)
              have e1 : inner ℝ (Gz (γ t)) d - inner ℝ (Gz y') d = inner ℝ (Gz (γ t) - Gz y') d :=
                (inner_sub_left _ _ _).symm
              have e2 : inner ℝ (Gz (γ t) - Gz y') d ≤ ‖Gz (γ t) - Gz y'‖ * ‖d‖ := real_inner_le_norm _ _
              have e3 : ‖Gz (γ t) - Gz y'‖ ≤ L * (t * ‖d‖) := by
                have := hGL _ hγt _ hy'
                simpa [γ, norm_smul, abs_of_pos ht.1] using this
              have e4 : ‖Gz (γ t) - Gz y'‖ * ‖d‖ ≤ L * (t * ‖d‖) * ‖d‖ :=
                mul_le_mul_of_nonneg_right e3 (norm_nonneg _)
              nlinarith
          have := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
          simp only [ψ, γ, one_smul, zero_smul, add_zero, one_mul, zero_mul, one_pow, mul_one,
            zero_pow two_ne_zero, mul_zero, sub_zero] at this
          rw [hd', add_sub_cancel] at this
          rw [hd'] at *
          linarith
        have gD5 : ∀ (Y : Set (E dy)) (hYm : MeasurableSet Y) (p : ℝ) (hp2 : 2 ≤ p) (f : E dy → ℝ) (Gz : E dy → E dy) (L m : ℝ) (hL : 0 ≤ L) (hm : 0 ≤ m) (hdesc : ∀ y ∈ Y, ∀ y' ∈ Y, f y - f y' ≤ inner ℝ (Gz y') (y - y') + L / 2 * ‖y - y'‖ ^ 2) (Q2 : Measure (E dy)) (hY2 : Q2 Yᶜ = 0) (hi2 : Integrable f Q2) (hGm : AEMeasurable (fun v => ENNReal.ofReal ‖Gz v‖) Q2) (hG2 : ∫⁻ v, ENNReal.ofReal ‖Gz v‖ ^ (2:ℝ) ∂Q2 ≤ ENNReal.ofReal (m ^ 2)),
            ∀ (Q1 : Measure (E dy)) (r : ℝ), Q1 Set.univ = 1 → Q1 Yᶜ = 0 → Integrable f Q1 → 0 < r →
            WassersteinDRO.Duality.wassersteinDistance p Q1 Q2 ≤ ENNReal.ofReal r →
            ∫ y, f y ∂Q1 - ∫ y, f y ∂Q2 ≤ 2 * m * r + 2 * L * r ^ 2 := by
          intro Y hYm p hp2 f Gz L m hL hm hdesc Q2 hY2 hi2 hGm hG2
          intro Q1 r hQ1 hY1 hi1 hr hW
          have hp0 : 0 < p := by linarith
          have hlt : WassersteinDRO.Duality.wassersteinDistance p Q1 Q2 < ENNReal.ofReal (r + r) :=
            lt_of_le_of_lt hW ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
          unfold WassersteinDRO.Duality.wassersteinDistance at hlt
          have hX2 := ENNReal.rpow_lt_rpow hlt hp0
          rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one] at hX2
          obtain ⟨π, hπ⟩ := iInf_lt_iff.1 hX2
          obtain ⟨hmg, hπc⟩ := iInf_lt_iff.1 hπ
          obtain ⟨hm1, hm2⟩ := hmg
          have hπu : π Set.univ = 1 := by
            rw [← hQ1, ← hm1, Measure.map_apply measurable_fst MeasurableSet.univ]; rfl
          have : IsProbabilityMeasure π := ⟨hπu⟩
          rw [← hm1] at hi1 hY1
          rw [← hm2] at hi2 hY2 hGm hG2
          rw [← hm1, ← hm2]
          rw [integral_map measurable_fst.aemeasurable hi1.aestronglyMeasurable,
            integral_map measurable_snd.aemeasurable hi2.aestronglyMeasurable]
          have hi1' := (integrable_map_measure hi1.aestronglyMeasurable measurable_fst.aemeasurable).1 hi1
          have hi2' := (integrable_map_measure hi2.aestronglyMeasurable measurable_snd.aemeasurable).1 hi2
          rw [show (∫ q, f q.1 ∂π) - ∫ q, f q.2 ∂π = ∫ q, ((f ∘ Prod.fst) q - (f ∘ Prod.snd) q) ∂π from
            (integral_sub hi1' hi2').symm]
          have hae : ∀ᵐ q ∂π, q.1 ∈ Y ∧ q.2 ∈ Y := by
            rw [Measure.map_apply measurable_fst hYm.compl] at hY1
            rw [Measure.map_apply measurable_snd hYm.compl] at hY2
            have h1 : ∀ᵐ q ∂π, q.1 ∈ Y := by
              rw [ae_iff]; simpa [Set.preimage, Set.compl_def] using hY1
            have h2 : ∀ᵐ q ∂π, q.2 ∈ Y := by
              rw [ae_iff]; simpa [Set.preimage, Set.compl_def] using hY2
            filter_upwards [h1, h2] with q hq1 hq2 using ⟨hq1, hq2⟩
          set D := ∫ q, ((f ∘ Prod.fst) q - (f ∘ Prod.snd) q) ∂π with hD
          have hRHS : 0 ≤ 2 * m * r + 2 * L * r ^ 2 := by positivity
          rcases le_or_gt D 0 with hD0 | hD0
          · linarith
          have hmeasN : Measurable (fun q : E dy × E dy => ENNReal.ofReal ‖q.1 - q.2‖) := by fun_prop
          have hcost : (∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) ≤ ENNReal.ofReal (r + r) := by
            have := ENNReal.rpow_le_rpow hπc.le (one_div_nonneg.2 hp0.le)
            rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at this
          have hJ : (∫⁻ q, ENNReal.ofReal ‖q.1 - q.2‖ ^ (2:ℝ) ∂π) ^ (1 / (2:ℝ)) ≤
              (∫⁻ q, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) := by
            have hsm : AEStronglyMeasurable (fun q : E dy × E dy => ‖q.1 - q.2‖) π :=
              (continuous_norm.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
            have := eLpNorm_le_eLpNorm_of_exponent_le (p := ENNReal.ofReal 2) (q := ENNReal.ofReal p)
              (ENNReal.ofReal_le_ofReal hp2) hsm
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp),
              eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; linarith) (by simp)] at this
            simp only [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2)] at this
            convert this using 2
            · apply lintegral_congr; intro q
              rw [Real.enorm_eq_ofReal_abs, abs_norm]
            · apply lintegral_congr; intro q
              rw [Real.enorm_eq_ofReal_abs, abs_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
          have hN2 : (∫⁻ q, ENNReal.ofReal ‖q.1 - q.2‖ ^ (2:ℝ) ∂π) ≤ ENNReal.ofReal (r + r) ^ (2:ℝ) := by
            have := ENNReal.rpow_le_rpow (hJ.trans hcost) (by norm_num : (0:ℝ) ≤ 2)
            rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at this
          have hGπ : (∫⁻ q, ENNReal.ofReal ‖Gz q.2‖ ^ (2:ℝ) ∂π) ^ (1 / (2:ℝ)) ≤ ENNReal.ofReal m := by
            rw [lintegral_map' (hGm.pow_const _) measurable_snd.aemeasurable] at hG2
            calc (∫⁻ q, ENNReal.ofReal ‖Gz q.2‖ ^ (2:ℝ) ∂π) ^ (1 / (2:ℝ)) ≤ ENNReal.ofReal (m ^ 2) ^ (1 / (2:ℝ)) :=
                  ENNReal.rpow_le_rpow hG2 (by norm_num)
              _ = ENNReal.ofReal m := by
                  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
                  congr 1
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
                  norm_num
          have hGm' : AEMeasurable (fun q : E dy × E dy => ENNReal.ofReal ‖Gz q.2‖) π :=
            hGm.comp_aemeasurable measurable_snd.aemeasurable
          have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq π Real.HolderConjugate.two_two hGm' hmeasN.aemeasurable
          have hmain : ENNReal.ofReal D ≤ ENNReal.ofReal (m * (r + r) + L / 2 * (r + r) ^ 2) := by
            have hint := hi1'.sub hi2'
            calc ENNReal.ofReal D ≤ ENNReal.ofReal (∫ q, max ((f ∘ Prod.fst) q - (f ∘ Prod.snd) q) 0 ∂π) :=
                  ENNReal.ofReal_le_ofReal (integral_mono hint hint.pos_part (fun q => le_max_left _ _))
              _ = ∫⁻ q, ENNReal.ofReal (max ((f ∘ Prod.fst) q - (f ∘ Prod.snd) q) 0) ∂π :=
                  ofReal_integral_eq_lintegral_ofReal hint.pos_part
                    (Filter.Eventually.of_forall fun q => le_max_right _ _)
              _ ≤ ∫⁻ q, ((fun q : E dy × E dy => ENNReal.ofReal ‖Gz q.2‖) *
                    (fun q : E dy × E dy => ENNReal.ofReal ‖q.1 - q.2‖)) q +
                    ENNReal.ofReal (L / 2) * ENNReal.ofReal ‖q.1 - q.2‖ ^ (2:ℝ) ∂π := by
                  apply lintegral_mono_ae
                  filter_upwards [hae] with q hq
                  simp only [Pi.mul_apply]
                  rw [← ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
                    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
                  apply ENNReal.ofReal_le_ofReal
                  refine max_le ?_ (by positivity)
                  have h1 := hdesc _ hq.1 _ hq.2
                  have h2 := real_inner_le_norm (Gz q.2) (q.1 - q.2)
                  simp only [Function.comp]
                  rw [show ‖q.1 - q.2‖ ^ (2:ℝ) = ‖q.1 - q.2‖ ^ 2 from Real.rpow_two _]
                  linarith
              _ = (∫⁻ q, ((fun q : E dy × E dy => ENNReal.ofReal ‖Gz q.2‖) *
                    (fun q : E dy × E dy => ENNReal.ofReal ‖q.1 - q.2‖)) q ∂π) +
                    ENNReal.ofReal (L / 2) * ∫⁻ q, ENNReal.ofReal ‖q.1 - q.2‖ ^ (2:ℝ) ∂π := by
                  rw [lintegral_add_right _ ((hmeasN.pow_const _).const_mul _), lintegral_const_mul _ (hmeasN.pow_const _)]
              _ ≤ ENNReal.ofReal m * ENNReal.ofReal (r + r) + ENNReal.ofReal (L / 2) * ENNReal.ofReal (r + r) ^ (2:ℝ) := by
                  gcongr
                  exact hH.trans (mul_le_mul' hGπ (hJ.trans hcost))
              _ = ENNReal.ofReal (m * (r + r) + L / 2 * (r + r) ^ 2) := by
                  rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) (by norm_num), ← ENNReal.ofReal_mul hm,
                    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
                    Real.rpow_two]
          have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmain
          nlinarith
        have gsym : ∀ (p : ℝ), 0 < p → ∀ Q1 Q2 : Measure (E dy),
            WassersteinDRO.Duality.wassersteinDistance p Q1 Q2 = WassersteinDRO.Duality.wassersteinDistance p Q2 Q1 := by
          intro p hp0
          have hsw : ∀ Q1 Q2 : Measure (E dy), WassersteinDRO.Duality.wassersteinDistance p Q1 Q2 ≤
              WassersteinDRO.Duality.wassersteinDistance p Q2 Q1 := by
            intro Q1 Q2
            unfold WassersteinDRO.Duality.wassersteinDistance
            apply ENNReal.rpow_le_rpow _ (by positivity)
            refine le_iInf₂ fun π hπ => ?_
            refine iInf₂_le_of_le (π.map Prod.swap) ⟨?_, ?_⟩ ?_
            · rw [Measure.map_map measurable_fst measurable_swap]; exact hπ.2
            · rw [Measure.map_map measurable_snd measurable_swap]; exact hπ.1
            · rw [lintegral_map (f := fun x : E dy × E dy => ENNReal.ofReal (‖x.1 - x.2‖ ^ p))
                (by fun_prop) measurable_swap]
              apply le_of_eq; apply lintegral_congr; intro q
              simp [norm_sub_rev]
          intro Q1 Q2; exact le_antisymm (hsw Q1 Q2) (hsw Q2 Q1)
        have gU : ∀ (S B1 B2 B3 N : Set Ω) (u1 u2 u3 : ℝ≥0∞), S ⊆ B1 ∪ B2 ∪ B3 ∪ N → P B1 ≤ u1 →
            P B2 ≤ u2 → P B3 ≤ u3 → P N = 0 → P S ≤ u1 + u2 + u3 := by
          intro S B1 B2 B3 N u1 u2 u3 hS h1 h2 h3 h4
          calc P S ≤ P (B1 ∪ B2 ∪ B3 ∪ N) := measure_mono hS
            _ ≤ P (B1 ∪ B2 ∪ B3) + P N := measure_union_le _ _
            _ ≤ P (B1 ∪ B2) + P B3 + P N := by gcongr; exact measure_union_le _ _
            _ ≤ P B1 + P B2 + P B3 + P N := by gcongr; exact measure_union_le _ _
            _ ≤ u1 + u2 + u3 := by rw [h4, add_zero]; gcongr
        have hp1 : 1 ≤ p := hc.2.1
        have hp0 : 0 < p := by linarith
        have hdy : 0 < dy := hc.1
        have hc1 : 0 < c₁ := hc.2.2.2.2.1
        have hc2 : 0 < c₂ := hc.2.2.2.2.2.1
        haveI hP : IsProbabilityMeasure P := h.2.1
        have core : ∃ δ > 0, ∀ n : ℕ, 1 ≤ n → ∀ ζ : ℝ, δ / 2 ≤ ζ → ζ ≤ δ → WRegular M x p ζ n →
            ∀ ω : Ω, ∀ zω : E dz, zω ∈ M.Z → wobj M x p ζ n ω zω = (wvalue M x p ζ n ω : EReal) →
            (∀ i : Fin n, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴) →
            ‖M.D.fstar x - M.D.fhat n ω x‖ ^ p ≤ (δ / 16) ^ p →
            (n : ℝ)⁻¹ * ∑ i : Fin n, ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ p
              ≤ (δ / 16) ^ p →
            WassersteinDRO.Duality.wassersteinDistance p
              (trueEmpirical M.D.fstar (fun i : Fin n => M.D.eps i ω) x) (condLaw M.Pε M.D.fstar x)
              < ENNReal.ofReal (min 1 (δ / 4)) →
            g M x zω ≤ vstar M x + t := by
          clear h2 h8 hiid hc
          obtain ⟨hxX, hPprob, hPε, hPX, hPXc, hZne, hZc, hYne, hYcl, hYcv, hproj, hprojm, hfm,
            hint, hmean, hYae, hYae', hcint, hglsc⟩ := h
          obtain ⟨zs, hzsZ, hzsmin⟩ := hglsc.exists_isMinOn hZne hZc
          have hvs : vstar M x = g M x zs := by
            unfold vstar
            apply le_antisymm
            · exact csInf_le ⟨g M x zs, by rintro _ ⟨u, hu, rfl⟩; exact hzsmin hu⟩ ⟨zs, hzsZ, rfl⟩
            · exact le_csInf ⟨_, ⟨zs, hzsZ, rfl⟩⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hzsmin hu)
          have hshm : Measurable (fun e : E dy => M.D.fstar x + e) := measurable_const_add _
          have hlawc : law M x M.D.𝒴ᶜ = 0 := by
            unfold law condLaw
            rw [Measure.map_apply hshm hYcl.measurableSet.compl]
            exact ae_iff.1 hYae
          have hlawu : law M x Set.univ = 1 := by
            unfold law condLaw
            rw [Measure.map_apply hshm MeasurableSet.univ]; simp
          have hcm : ∀ z ∈ M.Z, AEStronglyMeasurable (M.c z) (law M x) := by
            intro z hz
            have h1 := (h3.2.1 z hz).aestronglyMeasurable (μ := law M x) hYcl.measurableSet
            rwa [Measure.restrict_eq_self_of_ae_mem] at h1
            rw [ae_iff]
            simpa [Set.compl_def] using hlawc
          have hcl : ∀ z ∈ M.Z, Integrable (M.c z) (law M x) := by
            intro z hz
            exact (integrable_map_measure (hcm z hz) hshm.aemeasurable).2 (hcint z hz)
          have hgl : ∀ z ∈ M.Z, ∫ y, M.c z y ∂(law M x) = g M x z := by
            intro z hz
            exact integral_map hshm.aemeasurable (hcm z hz)
          have hYm : MeasurableSet M.D.𝒴 := hYcl.measurableSet
          have hS : ∀ v, ∀ y ∈ M.D.𝒴, ‖M.D.proj v - y‖ ≤ ‖v - y‖ := by
            exact gS M.D.𝒴 M.D.proj hYcv hproj
          have hW1 : ∀ (n : ℕ) (u w : Fin n → E dy), WassersteinDRO.Duality.wassersteinDistance p (WassersteinDRO.Duality.empiricalDistribution u) (WassersteinDRO.Duality.empiricalDistribution w) ≤
              ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (‖u i - w i‖ ^ p)) ^ (1 / p) := by
            exact fun n u w => gW1 p hp0 n u w
          have hKB : ∀ (f : E dy → ℝ) (L : ℝ), 0 ≤ L →
              (∀ y ∈ M.D.𝒴, ∀ y' ∈ M.D.𝒴, |f y - f y'| ≤ L * ‖y - y'‖) →
              ∀ (Q1 Q2 : Measure (E dy)) (r : ℝ), Q1 Set.univ = 1 → Q1 M.D.𝒴ᶜ = 0 → Q2 M.D.𝒴ᶜ = 0 →
              Integrable f Q1 → Integrable f Q2 → 0 ≤ r →
              WassersteinDRO.Duality.wassersteinDistance p Q1 Q2 ≤ ENNReal.ofReal r → ∫ y, f y ∂Q1 - ∫ y, f y ∂Q2 ≤ L * r := by
            exact fun f L hL hf => gKB M.D.𝒴 hYm p hp1 f L hL hf
          have hempi : ∀ (n : ℕ) (u : Fin n → E dy), 1 ≤ n → (∀ i, u i ∈ M.D.𝒴) →
              (WassersteinDRO.Duality.empiricalDistribution u) Set.univ = 1 ∧ (WassersteinDRO.Duality.empiricalDistribution u) M.D.𝒴ᶜ = 0 ∧ Integrable (M.c zs) (WassersteinDRO.Duality.empiricalDistribution u) := by
            intro n u hn hu
            have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            refine ⟨?_, ?_, ?_⟩
            · simp [WassersteinDRO.Duality.empiricalDistribution]
              exact ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n)
            · simp [WassersteinDRO.Duality.empiricalDistribution, hYm.compl, hu]
            · unfold WassersteinDRO.Duality.empiricalDistribution
              apply Integrable.smul_measure _ (ENNReal.inv_ne_top.2 hn0)
              refine integrable_finsetSum_measure.2 fun i _ => integrable_dirac (by simp)
          have hsym : ∀ Q1 Q2 : Measure (E dy), WassersteinDRO.Duality.wassersteinDistance p Q1 Q2 = WassersteinDRO.Duality.wassersteinDistance p Q2 Q1 := by
            exact gsym p hp0
          have hglue : ∀ (Q1 Q3 : Measure (E dy)) (n : ℕ) (u : Fin n → E dy) (s t : ℝ), 1 ≤ n →
              0 ≤ s → 0 ≤ t → WassersteinDRO.Duality.wassersteinDistance p Q1 (WassersteinDRO.Duality.empiricalDistribution u) ≤ ENNReal.ofReal s →
              WassersteinDRO.Duality.wassersteinDistance p (WassersteinDRO.Duality.empiricalDistribution u) Q3 ≤ ENNReal.ofReal t → WassersteinDRO.Duality.wassersteinDistance p Q1 Q3 ≤ ENNReal.ofReal (s + t) := by
            exact gglue p hp1
          have hcons : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ω : Ω), 1 ≤ n →
              (∀ i : Fin n, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴) →
              ∀ ζ k1 k2 : ℝ, 0 ≤ k1 → 0 < k2 → k1 + k2 ≤ ζ → ζ ≤ 1 →
              WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (law M x) ≤ ENNReal.ofReal k2 →
              WassersteinDRO.Duality.wassersteinDistance p (PER M x n ω) (Pstar M x n ω) ≤ ENNReal.ofReal k1 →
              ∀ Q ∈ WassersteinDRO.Duality.ambiguitySet ζ p M.D.𝒴 (PER M x n ω),
              Integrable (M.c zs) Q → ∫ y, M.c zs y ∂Q ≤ g M x zs + C * ζ := by
            rcases h45 with hA4 | hA5
            · clear hS hW1 hcint hglsc hYae' hint hmean hprojm gS gW1 gglue gdesc gD5 hglue hsym
              obtain ⟨hL0, hlip⟩ := hA4 zs hzsZ
              refine ⟨2 * L₁ zs + 1, by linarith, ?_⟩
              intro n ω hn hy ζ k1 k2 hk1 hk2' hζn hζ1 hWs hWe Q hQ hQi
              have hk2 := hk2'.le
              obtain ⟨hQu, hQY, hQW⟩ := hQ
              have hζ0 : 0 ≤ ζ := by linarith
              obtain ⟨hPs1, hPs2, hPs3⟩ := hempi n (fun i => M.D.fstar x + M.D.eps i ω) hn hy
              obtain ⟨hPe1, hPe2, hPe3⟩ := hempi n (fun i : Fin n => M.D.proj (M.D.fhat n ω x +
                ResidualsDRO.Wass.residual M.D.fstar (M.D.fhat n ω) (fun i => M.D.xs i ω)
                  (fun i => M.D.eps i ω) i)) hn (fun i => (hproj _).1)
              have e1 := hKB (M.c zs) (L₁ zs) hL0 hlip Q (PER M x n ω) ζ hQu hQY hPe2 hQi hPe3 hζ0 hQW
              have e2 := hKB (M.c zs) (L₁ zs) hL0 hlip (PER M x n ω) (Pstar M x n ω) k1 hPe1 hPe2 hPs2
                hPe3 hPs3 hk1 hWe
              have e3 := hKB (M.c zs) (L₁ zs) hL0 hlip (Pstar M x n ω) (law M x) k2 hPs1 hPs2 hlawc
                hPs3 (hcl zs hzsZ) hk2 hWs
              rw [hgl zs hzsZ] at e3
              have h1 : L₁ zs * k1 + L₁ zs * k2 ≤ L₁ zs * ζ := by
                rw [← mul_add]; exact mul_le_mul_of_nonneg_left hζn hL0
              have h2 : (2 * L₁ zs + 1) * ζ = 2 * (L₁ zs * ζ) + ζ := by ring
              linarith
            · clear hKB hW1 hS hempi hcint hglsc hYae' hint hmean hprojm gKB gW1 gS
              have hp2 : 2 ≤ p := hA5.1
              obtain ⟨hL0, hGd, hGint, hGL⟩ := hA5.2 zs hzsZ
              have hdescG : ∀ (f : E dy → ℝ) (Gz : E dy → E dy) (L : ℝ),
                  (∀ y ∈ M.D.𝒴, HasFDerivWithinAt f (innerSL ℝ (Gz y)) M.D.𝒴 y) →
                  (∀ y ∈ M.D.𝒴, ∀ y' ∈ M.D.𝒴, ‖Gz y - Gz y'‖ ≤ L * ‖y - y'‖) →
                  ∀ y ∈ M.D.𝒴, ∀ y' ∈ M.D.𝒴, f y - f y' ≤ inner ℝ (Gz y') (y - y') + L / 2 * ‖y - y'‖ ^ 2 := by
                exact fun f Gz L hd hGL => gdesc M.D.𝒴 hYcv f Gz L hd hGL
              have hD5G : ∀ (f : E dy → ℝ) (Gz : E dy → E dy) (L m : ℝ), 0 ≤ L → 0 ≤ m →
                  (∀ y ∈ M.D.𝒴, ∀ y' ∈ M.D.𝒴, f y - f y' ≤ inner ℝ (Gz y') (y - y') + L / 2 * ‖y - y'‖ ^ 2) →
                  ∀ (Q2 : Measure (E dy)), Q2 M.D.𝒴ᶜ = 0 → Integrable f Q2 →
                  AEMeasurable (fun v => ENNReal.ofReal ‖Gz v‖) Q2 →
                  ∫⁻ v, ENNReal.ofReal ‖Gz v‖ ^ (2:ℝ) ∂Q2 ≤ ENNReal.ofReal (m ^ 2) →
                  ∀ (Q1 : Measure (E dy)) (r : ℝ), Q1 Set.univ = 1 → Q1 M.D.𝒴ᶜ = 0 → Integrable f Q1 → 0 < r →
                  WassersteinDRO.Duality.wassersteinDistance p Q1 Q2 ≤ ENNReal.ofReal r →
                  ∫ y, f y ∂Q1 - ∫ y, f y ∂Q2 ≤ 2 * m * r + 2 * L * r ^ 2 := by
                exact fun f Gz L m hL hm hdesc Q2 hY2 hi2 hGm hG2 => gD5 M.D.𝒴 hYm p hp2 f Gz L m hL hm hdesc Q2 hY2 hi2 hGm hG2
              have hm0 : 0 ≤ gradMoment M G x zs := Real.sqrt_nonneg _
              have hGc : ContinuousOn (G zs) M.D.𝒴 :=
                (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (L₂ zs)) fun a ha b hb => by
                  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL0]; exact hGL a ha b hb).continuousOn
              have hGm : AEMeasurable (fun v => ENNReal.ofReal ‖G zs v‖) (law M x) := by
                have h1 := hGc.aestronglyMeasurable (μ := law M x) hYm
                rw [Measure.restrict_eq_self_of_ae_mem] at h1
                · exact ENNReal.measurable_ofReal.comp_aemeasurable h1.norm.aemeasurable
                · rw [ae_iff]; simpa [Set.compl_def] using hlawc
              have hG2 : ∫⁻ v, ENNReal.ofReal ‖G zs v‖ ^ (2:ℝ) ∂(law M x) ≤
                  ENNReal.ofReal (gradMoment M G x zs ^ 2) := by
                apply le_of_eq
                unfold law condLaw
                rw [lintegral_map' (hGm.pow_const _) hshm.aemeasurable]
                unfold gradMoment
                rw [Real.sq_sqrt (integral_nonneg fun e => by positivity),
                  ofReal_integral_eq_lintegral_ofReal hGint (Filter.Eventually.of_forall fun e => by positivity)]
                apply lintegral_congr; intro e
                rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
              have hD5 := hD5G (M.c zs) (G zs) (L₂ zs) (gradMoment M G x zs) hL0 hm0
                (hdescG (M.c zs) (G zs) (L₂ zs) (hGd) hGL) (law M x) hlawc (hcl zs hzsZ) hGm hG2
              refine ⟨4 * gradMoment M G x zs + 8 * L₂ zs + 1, add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (by norm_num) hm0) (mul_nonneg (by norm_num) hL0)) one_pos, ?_⟩
              intro n ω hn hy ζ k1 k2 hk1 hk2 hζn hζ1 hWs hWe Q hQ hQi
              obtain ⟨hQu, hQY, hQW⟩ := hQ
              have hζpos : 0 < ζ := by linarith
              have hWlP : WassersteinDRO.Duality.wassersteinDistance p (law M x) (PER M x n ω) ≤
                  ENNReal.ofReal ζ := by
                have := hglue (law M x) (PER M x n ω) n (fun i => M.D.fstar x + M.D.eps i ω) _ _ hn hk2.le hk1
                  (by rw [hsym]; exact hWs) (by rw [hsym]; exact hWe)
                exact this.trans (ENNReal.ofReal_le_ofReal (by linarith))
              have hWQ : WassersteinDRO.Duality.wassersteinDistance p Q (law M x) ≤
                  ENNReal.ofReal (ζ + ζ) :=
                hglue Q (law M x) n (fun i : Fin n => M.D.proj (M.D.fhat n ω x +
                  ResidualsDRO.Wass.residual M.D.fstar (M.D.fhat n ω) (fun i => M.D.xs i ω)
                    (fun i => M.D.eps i ω) i)) ζ ζ hn hζpos.le hζpos.le hQW
                  (by rw [hsym]; exact hWlP)
              have h5 := hD5 Q (ζ + ζ) hQu hQY hQi (by linarith) hWQ
              rw [hgl zs hzsZ] at h5
              have hsq : ζ ^ 2 ≤ ζ := by nlinarith
              nlinarith
          obtain ⟨C, hC, hcons⟩ := hcons
          refine ⟨min 1 (t / C), lt_min one_pos (div_pos ht hC), ?_⟩
          intro n hn ζ hζ1 hζ2 _ ω zω hzω hzeq hy hA hB hWs
          obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (t / C) := ⟨_, rfl⟩
          rw [← hδ] at hζ1 hζ2 hA hB hWs
          have hδ0 : 0 < δ := by rw [hδ]; exact lt_min one_pos (div_pos ht hC)
          have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
          have hδC : C * δ ≤ t := by
            have := min_le_right 1 (t / C); rw [← hδ, le_div_iff₀ hC] at this; linarith
          have hdet : WassersteinDRO.Duality.wassersteinDistance p (PER M x n ω) (Pstar M x n ω) ≤
              ENNReal.ofReal (2 * (δ / 16)) := by
            clear hcons hglue hsym hKB hempi
            set k := δ / 16 with hkdef
            have hk0' : 0 < k := by positivity
            set A := ‖M.D.fstar x - M.D.fhat n ω x‖ with hA'
            set b : Fin n → ℝ := fun i => ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ with hb
            have hAk : A ≤ k := (Real.rpow_le_rpow_iff (norm_nonneg _) hk0'.le hp0).1 hA
            have hmean : (n : ℝ)⁻¹ * ∑ i, b i ^ p ≤ k ^ p := hB
            have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            have hpi : 0 ≤ 1 / p := by positivity
            have hpt : ∀ i : Fin n, ENNReal.ofReal (‖M.D.proj (M.D.fhat n ω x +
                ResidualsDRO.Wass.residual M.D.fstar (M.D.fhat n ω) (fun i => M.D.xs i ω)
                  (fun i => M.D.eps i ω) i) - (M.D.fstar x + M.D.eps i ω)‖ ^ p) ≤
                (ENNReal.ofReal A + ENNReal.ofReal (b i)) ^ p := by
              intro i
              rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
                ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
              apply ENNReal.ofReal_le_ofReal
              apply Real.rpow_le_rpow (norm_nonneg _) _ hp0.le
              refine le_trans (hS _ _ (hy i)) ?_
              have : M.D.fhat n ω x + ResidualsDRO.Wass.residual M.D.fstar (M.D.fhat n ω)
                  (fun i => M.D.xs i ω) (fun i => M.D.eps i ω) i - (M.D.fstar x + M.D.eps i ω) =
                  -(M.D.fstar x - M.D.fhat n ω x) + (M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)) := by
                unfold ResidualsDRO.Wass.residual; abel
              rw [this]
              exact le_trans (norm_add_le _ _) (by rw [norm_neg])
            have hW := hW1 n (fun i : Fin n => M.D.proj (M.D.fhat n ω x +
              ResidualsDRO.Wass.residual M.D.fstar (M.D.fhat n ω) (fun i => M.D.xs i ω)
                (fun i => M.D.eps i ω) i)) (fun i => M.D.fstar x + M.D.eps i ω)
            refine le_trans hW ?_
            calc ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (‖_ - _‖ ^ p)) ^ (1 / p)
                ≤ ((n : ℝ≥0∞)⁻¹ * ∑ i, (ENNReal.ofReal A + ENNReal.ofReal (b i)) ^ p) ^ (1 / p) := by
                  gcongr with i; exact hpt i
              _ = ((n : ℝ≥0∞)⁻¹) ^ (1 / p) * (∑ i, (ENNReal.ofReal A + ENNReal.ofReal (b i)) ^ p) ^ (1 / p) :=
                  ENNReal.mul_rpow_of_nonneg _ _ hpi
              _ ≤ ((n : ℝ≥0∞)⁻¹) ^ (1 / p) * ((∑ i : Fin n, (ENNReal.ofReal A) ^ p) ^ (1 / p) +
                    (∑ i, (ENNReal.ofReal (b i)) ^ p) ^ (1 / p)) := by
                  gcongr
                  exact ENNReal.Lp_add_le _ _ _ hp1
              _ = ((n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, (ENNReal.ofReal A) ^ p) ^ (1 / p) +
                    ((n : ℝ≥0∞)⁻¹ * ∑ i, (ENNReal.ofReal (b i)) ^ p) ^ (1 / p) := by
                  rw [mul_add, ENNReal.mul_rpow_of_nonneg _ _ hpi, ENNReal.mul_rpow_of_nonneg _ _ hpi]
              _ ≤ ENNReal.ofReal k + ENNReal.ofReal k := by
                  gcongr
                  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
                      ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n), one_mul,
                      ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
                    exact ENNReal.ofReal_le_ofReal hAk
                  · have : (n : ℝ≥0∞)⁻¹ * ∑ i, (ENNReal.ofReal (b i)) ^ p =
                        ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, b i ^ p) := by
                      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
                        (fun i _ => by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
                        ENNReal.ofReal_natCast]
                      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
                      rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
                    rw [this]
                    calc (ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, b i ^ p)) ^ (1 / p)
                        ≤ (ENNReal.ofReal (k ^ p)) ^ (1 / p) := by gcongr
                      _ = ENNReal.ofReal k := by
                        rw [← ENNReal.ofReal_rpow_of_nonneg hk0'.le hp0.le, ← ENNReal.rpow_mul,
                          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
              _ = ENNReal.ofReal (2 * k) := by
                  rw [← ENNReal.ofReal_add hk0'.le hk0'.le]; congr 1; ring
          have hWs' : WassersteinDRO.Duality.wassersteinDistance p (Pstar M x n ω) (law M x) ≤
              ENNReal.ofReal (δ / 4) :=
            hWs.le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
          have hWlP : WassersteinDRO.Duality.wassersteinDistance p (law M x) (PER M x n ω) ≤
              ENNReal.ofReal ζ := by
            have := hglue (law M x) (PER M x n ω) n (fun i => M.D.fstar x + M.D.eps i ω) (δ / 4)
              (2 * (δ / 16)) hn (by positivity) (by positivity) (by rw [hsym]; exact hWs')
              (by rw [hsym]; exact hdet)
            exact this.trans (ENNReal.ofReal_le_ofReal (by linarith))
          have hlow : ∀ z ∈ M.Z, ((g M x z : ℝ) : EReal) ≤ wobj M x p ζ n ω z := by
            intro z hz
            unfold wobj WassersteinDRO.Duality.worstCaseRisk
            refine le_trans ?_ (le_iSup₂_of_le (law M x) ⟨hlawu, hlawc, hWlP⟩
              (le_iSup_of_le (hcl z hz) le_rfl))
            unfold WassersteinDRO.Duality.nominalRisk
            rw [hgl z hz]
          have hup : wobj M x p ζ n ω zs ≤ ((g M x zs + C * ζ : ℝ) : EReal) := by
            unfold wobj WassersteinDRO.Duality.worstCaseRisk
            refine iSup₂_le fun Q hQ => iSup_le fun hQi => ?_
            unfold WassersteinDRO.Duality.nominalRisk
            exact EReal.coe_le_coe_iff.2 (hcons n ω hn hy ζ (2 * (δ / 16)) (δ / 4) (by positivity)
              (by positivity) (by linarith) (by linarith) hWs' hdet Q hQ hQi)
          set I : EReal := ⨅ z ∈ M.Z, wobj M x p ζ n ω z with hI
          have hIdef : wvalue M x p ζ n ω = I.toReal := rfl
          have hI1 : ((g M x zs : ℝ) : EReal) ≤ I :=
            le_iInf₂ fun z hz => le_trans (EReal.coe_le_coe_iff.2 (hzsmin hz)) (hlow z hz)
          have hI2 : I ≤ ((g M x zs + C * ζ : ℝ) : EReal) :=
            le_trans (iInf₂_le zs hzsZ) hup
          have hItop : I ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hI2
          have hIbot : I ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hI1
          have hIeq : I = ((I.toReal : ℝ) : EReal) := (EReal.coe_toReal hItop hIbot).symm
          have hr2 : I.toReal ≤ g M x zs + C * ζ := by
            rw [hIeq] at hI2; exact EReal.coe_le_coe_iff.1 hI2
          have hgz2 : g M x zω ≤ I.toReal := by
            have := hlow _ hzω
            rw [hzeq] at this
            exact EReal.coe_le_coe_iff.1 this
          have hCζ : C * ζ ≤ C * δ := mul_le_mul_of_nonneg_left hζ2 hC.le
          rw [hvs]
          linarith
        obtain ⟨δ, hδ, hcore⟩ := core
        set s : ℝ := δ / 16 with hs_def
        have hs : 0 < s := by positivity
        set ρ : ℝ := min 1 (δ / 4) with hρ_def
        have hρ : 0 < ρ := lt_min one_pos (by positivity)
        have hρ1 : ρ ≤ 1 := min_le_left _ _
        set m : ℝ := max ((dy : ℝ) / p) 2 with hm_def
        set e : ℝ := min (p / (dy : ℝ)) (1 / 2) with he_def
        have he : 0 < e := lt_min (by positivity) (by norm_num)
        set ε₀ : ℝ := (δ / 2) ^ e⁻¹ with hε₀_def
        have hε₀ : 0 < ε₀ := Real.rpow_pos_of_pos (by positivity) _
        obtain ⟨K, K', b, b', hK, hK', hb, hb', hbd⟩ := h8 s hs
        set γ : ℝ := min (min b b') (min (c₂ * ρ ^ m) (min c₂ (c₂ * ε₀ / 2))) with hγ_def
        have hρm : 0 < ρ ^ m := Real.rpow_pos_of_pos hρ _
        have hγ : 0 < γ := lt_min (lt_min hb hb') (lt_min (by positivity) (lt_min hc2 (by positivity)))
        have hγb : γ ≤ min b b' := min_le_left _ _
        have hγρ : γ ≤ c₂ * ρ ^ m := (min_le_right _ _).trans (min_le_left _ _)
        have hγc : γ ≤ c₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        have hγε : γ ≤ c₂ * ε₀ / 2 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        set Γ : ℝ := 4 * max K K' + 2 * c₁ + Real.exp |Real.log (4 * c₁)| with hΓ_def
        have hKK : 0 < max K K' := lt_max_of_lt_left hK
        have hΓ : 0 < Γ := by positivity
        classical
        let good : ℕ → ℝ → Prop := fun n β => max K K' * Real.exp (-(n : ℝ) * min b b') ≤ β
        let κ : ℕ → ℝ → ℝ := fun n β => if good n β then
            δ / 4 + max 0 (-(kappa2 c₁ c₂ a p dy n (4 * β))) / 2 else max (κ₀ n β) s
        have hκs : ∀ n β, s ≤ κ n β := by
          intro n β
          simp only [κ]
          split_ifs
          · have : 0 ≤ max 0 (-(kappa2 c₁ c₂ a p dy n (4 * β))) / 2 := by positivity
            rw [hs_def]; linarith
          · exact le_max_right _ _
        have hA2 : A2 M P p x κ := by
          intro n hn α hα0 hα1
          obtain ⟨k0pos, k0a, k0b⟩ := h2 n hn α hα0 hα1
          have mono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → u ^ p ≤ v ^ p := fun u v hu huv =>
            Real.rpow_le_rpow hu huv hp0.le
          by_cases hg : good n α
          · have e1 : K * Real.exp (-(n : ℝ) * b) ≤ α := by
              refine le_trans ?_ hg
              have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
              apply mul_le_mul (le_max_left _ _) _ (Real.exp_pos _).le hKK.le
              apply Real.exp_le_exp.mpr
              nlinarith [min_le_left b b']
            have e2 : K' * Real.exp (-(n : ℝ) * b') ≤ α := by
              refine le_trans ?_ hg
              have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
              apply mul_le_mul (le_max_right _ _) _ (Real.exp_pos _).le hKK.le
              apply Real.exp_le_exp.mpr
              nlinarith [min_le_right b b']
            refine ⟨hs.trans_le (hκs n α), le_trans (measure_mono ?_)
              ((hbd n hn).1.trans (ENNReal.ofReal_le_ofReal e1)),
              le_trans (measure_mono ?_) ((hbd n hn).2.trans (ENNReal.ofReal_le_ofReal e2))⟩
            · intro ω hω
              exact lt_of_le_of_lt (mono _ _ hs.le (hκs n α)) hω
            · intro ω hω
              exact lt_of_le_of_lt (mono _ _ hs.le (hκs n α)) hω
          · have hk : κ n α = max (κ₀ n α) s := by simp only [κ, hg, if_false]
            rw [hk]
            refine ⟨lt_max_of_lt_left k0pos, le_trans (measure_mono ?_) k0a,
              le_trans (measure_mono ?_) k0b⟩
            · intro ω hω
              exact lt_of_le_of_lt (mono _ _ k0pos.le (le_max_left _ _)) hω
            · intro ω hω
              exact lt_of_le_of_lt (mono _ _ k0pos.le (le_max_left _ _)) hω
        refine ⟨Γ, γ, hΓ, hγ, κ, hA2, ?_⟩
        intro n hn hα1 hreg z hz
        set E0 : ℝ := Real.exp (-(n : ℝ) * γ) with hE0_def
        have hE0 : 0 < E0 := Real.exp_pos _
        set α : ℝ := Γ * E0 with hα_def
        have hαpos : 0 < α := by positivity
        have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
        have hn0 : (0:ℝ) < n := by linarith
        by_cases htriv : 1 ≤ 2 * α
        · calc P _ ≤ 1 := prob_le_one
            _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [mul_assoc]; exact htriv)
        push_neg at htriv
        have hKΓ : max K K' ≤ Γ / 4 := by
          have : 0 < Real.exp |Real.log (4 * c₁)| := Real.exp_pos _
          rw [hΓ_def]; linarith
        have hcΓ : c₁ ≤ Γ / 2 := by
          have : 0 < Real.exp |Real.log (4 * c₁)| := Real.exp_pos _
          rw [hΓ_def]; linarith
        have hgood : good n (α / 4) := by
          show max K K' * Real.exp (-(n : ℝ) * min b b') ≤ α / 4
          rw [hα_def]
          have : Real.exp (-(n : ℝ) * min b b') ≤ E0 := by
            rw [hE0_def]; apply Real.exp_le_exp.mpr; nlinarith
          calc max K K' * Real.exp (-(n : ℝ) * min b b') ≤ (Γ / 4) * E0 :=
                mul_le_mul hKΓ this (Real.exp_pos _).le (by positivity)
            _ = Γ * E0 / 4 := by ring
        set k2 := kappa2 c₁ c₂ a p dy n α with hk2_def
        have hζeq : radius (κ n) c₁ c₂ a p dy n α = δ / 2 + max k2 0 := by
          simp only [radius, kappa1, κ, hgood, if_true]
          rw [show 4 * (α / 4) = α by ring, ← hk2_def]
          rcases le_total k2 0 with hk | hk
          · rw [max_eq_right hk, max_eq_right (by linarith : (0:ℝ) ≤ -k2)]; ring
          · rw [max_eq_left hk, max_eq_left (by linarith : -k2 ≤ 0)]; ring
        have hk2 : k2 ≤ δ / 2 := by
          set ℓ : ℝ := Real.log (2 * c₁ * α⁻¹) with hℓ_def
          have hΓc : 2 * c₁ ≤ Γ := by linarith
          have hℓeq : ℓ = Real.log (2 * c₁ / Γ) + n * γ := by
            rw [hℓ_def, hα_def, hE0_def, mul_inv, ← Real.exp_neg, show 2 * c₁ * (Γ⁻¹ * Real.exp (-(-(n:ℝ) * γ)))
              = (2 * c₁ / Γ) * Real.exp (n * γ) by ring_nf]
            rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
          have hlog0 : Real.log (2 * c₁ / Γ) ≤ 0 :=
            Real.log_nonpos (by positivity) ((div_le_one hΓ).mpr hΓc)
          have hup : ℓ ≤ n * γ := by rw [hℓeq]; linarith
          have hlow1 : Real.log (4 * c₁) < ℓ := by
            rw [hℓ_def]
            apply Real.log_lt_log (by positivity)
            rw [← div_eq_mul_inv, lt_div_iff₀ hαpos]
            nlinarith
          have h2Γ : Real.log (2 * Γ) < n * γ := by
            rw [Real.log_lt_iff_lt_exp (by positivity)]
            have h1 : 2 * Γ * E0 < 1 := by linarith
            have h2 : E0 * Real.exp (n * γ) = 1 := by
              rw [hE0_def, ← Real.exp_add]; simp
            have h3 : 0 < Real.exp ((n:ℝ) * γ) := Real.exp_pos _
            calc 2 * Γ = (2 * Γ * E0) * Real.exp (n * γ) := by rw [mul_assoc, h2, mul_one]
              _ < 1 * Real.exp (n * γ) := mul_lt_mul_of_pos_right h1 h3
              _ = Real.exp (n * γ) := one_mul _
          have habs : |Real.log (4 * c₁)| ≤ Real.log (2 * Γ) := by
            rw [Real.le_log_iff_exp_le (by positivity)]
            have : 0 < 4 * max K K' + 2 * c₁ := by positivity
            have h5 : Real.exp |Real.log (4 * c₁)| ≤ Γ := le_add_of_nonneg_left this.le
            linarith
          have hℓabs : |ℓ| ≤ n * γ := by
            rw [abs_le]; constructor
            · linarith [neg_abs_le (Real.log (4 * c₁))]
            · exact hup
          have hcond : ℓ / c₂ ≤ (n : ℝ) := by
            rw [div_le_iff₀ hc2]
            have := mul_le_mul_of_nonneg_left hγc hn0.le
            linarith
          have hk2eq : k2 = (ℓ / (c₂ * n)) ^ e := by
            rw [hk2_def, kappa2, if_pos hcond]
          have hbase : |ℓ / (c₂ * n)| ≤ ε₀ := by
            rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < c₂ * n), div_le_iff₀ (by positivity)]
            have h7 := mul_le_mul_of_nonneg_left hγε hn0.le
            have h8 : ε₀ * (c₂ * n) = 2 * (n * (c₂ * ε₀ / 2)) := by ring
            have h9 : 0 ≤ n * (c₂ * ε₀ / 2) := by positivity
            linarith
          have hpow : |ℓ / (c₂ * n)| ^ e ≤ δ / 2 := by
            calc |ℓ / (c₂ * n)| ^ e ≤ ε₀ ^ e := Real.rpow_le_rpow (abs_nonneg _) hbase he.le
              _ = δ / 2 := by rw [hε₀_def]; exact Real.rpow_inv_rpow (by positivity) he.ne'
          calc k2 = (ℓ / (c₂ * n)) ^ e := hk2eq
            _ ≤ |(ℓ / (c₂ * n)) ^ e| := le_abs_self _
            _ ≤ |ℓ / (c₂ * n)| ^ e := Real.abs_rpow_le_abs_rpow _ _
            _ ≤ δ / 2 := hpow
        have hζ1 : δ / 2 ≤ radius (κ n) c₁ c₂ a p dy n α := by
          rw [hζeq]; linarith [le_max_right k2 0]
        have hζ2 : radius (κ n) c₁ c₂ a p dy n α ≤ δ := by
          rw [hζeq]; have := max_le hk2 (by linarith : (0:ℝ) ≤ δ / 2); linarith
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h17, -⟩ := h
        have hNae : ∀ᵐ ω ∂P, ∀ i : Fin n, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴 :=
          ae_all_iff.mpr (fun i => (h17 i).mono (fun ω hω => hω.2))
        have hN : P {ω | ¬ ∀ i : Fin n, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴} = 0 := ae_iff.mp hNae
        have hL := hc.2.2.2.2.2.2 n hn ρ hρ
        rw [if_pos hρ1] at hL
        have hB1 := (hbd n hn).1
        have hB2 := (hbd n hn).2
        set B1 : Set Ω := {ω | s ^ p < ‖M.D.fstar x - M.D.fhat n ω x‖ ^ p} with hB1d
        set B2 : Set Ω := {ω | s ^ p < (n : ℝ)⁻¹ * ∑ i : Fin n,
                ‖M.D.fstar (M.D.xs i ω) - M.D.fhat n ω (M.D.xs i ω)‖ ^ p} with hB2d
        set B3 : Set Ω := {ω | ENNReal.ofReal ρ ≤ WassersteinDRO.Duality.wassersteinDistance p
                (trueEmpirical M.D.fstar (fun i : Fin n => M.D.eps i ω) x)
                (condLaw M.Pε M.D.fstar x)} with hB3d
        set N : Set Ω := {ω | ¬ ∀ i : Fin n, M.D.fstar x + M.D.eps i ω ∈ M.D.𝒴} with hNd
        have hsub : {ω | g M x (z ω) > vstar M x + t} ⊆ B1 ∪ B2 ∪ B3 ∪ N := by
          intro ω hω
          by_contra hcon
          simp only [Set.mem_union, not_or] at hcon
          obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hcon
          have := hcore n hn _ hζ1 hζ2 hreg ω (z ω) (hz ω).1 (hz ω).2 (of_not_not c4)
            (not_lt.mp c1) (not_lt.mp c2) (not_le.mp c3)
          have hω' : g M x (z ω) > vstar M x + t := hω
          linarith
        have hb1 : K * Real.exp (-(n : ℝ) * b) ≤ Γ / 4 * E0 := by
          apply mul_le_mul ((le_max_left _ _).trans hKΓ) _ (Real.exp_pos _).le (by positivity)
          rw [hE0_def]; apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonpos_left (hγb.trans (min_le_left b b')) (neg_nonpos.mpr hn0.le)
        have hb2 : K' * Real.exp (-(n : ℝ) * b') ≤ Γ / 4 * E0 := by
          apply mul_le_mul ((le_max_right _ _).trans hKΓ) _ (Real.exp_pos _).le (by positivity)
          rw [hE0_def]; apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonpos_left (hγb.trans (min_le_right b b')) (neg_nonpos.mpr hn0.le)
        have hb3 : c₁ * Real.exp (-c₂ * n * ρ ^ m) ≤ Γ / 2 * E0 := by
          apply mul_le_mul hcΓ _ (Real.exp_pos _).le (by positivity)
          rw [hE0_def]; apply Real.exp_le_exp.mpr
          rw [show -c₂ * (n:ℝ) * ρ ^ m = -(n:ℝ) * (c₂ * ρ ^ m) by ring]
          exact mul_le_mul_of_nonpos_left hγρ (neg_nonpos.mpr hn0.le)
        have e1 : P B1 ≤ ENNReal.ofReal (Γ / 4 * E0) := hB1.trans (ENNReal.ofReal_le_ofReal hb1)
        have e2 : P B2 ≤ ENNReal.ofReal (Γ / 4 * E0) := hB2.trans (ENNReal.ofReal_le_ofReal hb2)
        have e3 : P B3 ≤ ENNReal.ofReal (Γ / 2 * E0) := hL.trans (ENNReal.ofReal_le_ofReal hb3)
        have hsum : ENNReal.ofReal (Γ / 4 * E0) + ENNReal.ofReal (Γ / 4 * E0) +
            ENNReal.ofReal (Γ / 2 * E0) = ENNReal.ofReal (Γ * E0) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
        have hfin : ENNReal.ofReal (Γ * E0) ≤ ENNReal.ofReal (2 * Γ * E0) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
        refine (gU _ _ _ _ _ _ _ _ hsub e1 e2 e3 hN).trans ?_
        rw [hsum]; exact hfin
