-- Prove2me | solution 1 for RobustSAA.Discrete.Supplement.theorem_14
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:37:43.035979+00:00
-- url     : https://prove2.me/submissions/269b85db-ad33-46af-b44a-08416bcfdbaf

import Mathlib
import Definitions.hex_c6.hex_dd.Def_RobustSAA_Convergence_Setting
import Definitions.hex_78.hex_fc.Def_RobustSAA_Discrete_Supplement_LCX
import Definitions.hex_20.hex_3a.Def_RobustSAA_Discrete_Supplement_LCXDual

open RobustSAA
open RobustSAA.Discrete
open RobustSAA.Discrete.Supplement

open MeasureTheory Filter Topology RobustSAA.Convergence
set_option maxHeartbeats 0

theorem solution {d dx K N : ℕ} (hK : 0 < K) (hN : 0 < N) (Ξ : Set (Pt d))
    (hΞ : IsClosed Ξ) (X : Set (Pt dx)) (hX : IsClosed X) (c : Pt dx → Pt d → ℝ)
    (ck : Fin K → Pt dx → Pt d → ℝ)
    (hmax : ∀ x, ∀ ξ ∈ Ξ, (∀ k, ck k x ξ ≤ c x ξ) ∧ ∃ k, c x ξ = ck k x ξ)
    (hconc : ∀ k x, ConcaveOn ℝ Ξ (ck k x)) (husc : ∀ k x, UpperSemicontinuousOn (ck k x) Ξ)
    (hmeas : ∀ x, Measurable (fun ξ : ↥Ξ => c x (ξ : Pt d)))
    (hequi : Assumption1 X (fun x (ξ : ↥Ξ) => c x (ξ : Pt d)))
    (hcomp : IsCompact X ∨ ∀ ξ ∈ Ξ, Tendsto (fun x => c x ξ) (Bornology.cobounded (Pt dx)) atTop)
    (s : Fin N → ↥Ξ) (QC QR : ℝ)
    (hx₀ : ∃ x₀ ∈ X, worstCase (lcxRegion QC QR s) (fun ξ : ↥Ξ => c x₀ (ξ : Pt d)) < ⊤)
    (x : Pt dx) (hx : x ∈ X) :
    worstCase (lcxRegion QC QR s) (fun ξ : ↥Ξ => c x (ξ : Pt d)) ≤ lcxCprime Ξ ck x s QC 1 ∧
    (0 < QC → 0 < QR → ∀ ξ₀ ∈ Ξ, ξ₀ ≠ 0 →
      lcxCprime Ξ ck x s
          (QC - (‖ξ₀‖ + 1) / ‖ξ₀‖ ^ 2 * max (empSecondMoment s - QR) 0)
          (1 - max (empSecondMoment s - QR) 0 / ‖ξ₀‖ ^ 2) +
        ((max (empSecondMoment s - QR) 0 * c x ξ₀ / ‖ξ₀‖ ^ 2 : ℝ) : EReal) ≤
      worstCase (lcxRegion QC QR s) (fun ξ : ↥Ξ => c x (ξ : Pt d))) ∧
    (0 < QC → 0 < QR → (∃ ξs : ℕ → Pt d, (∀ i, ξs i ∈ Ξ) ∧ Tendsto (fun i => ‖ξs i‖) atTop atTop ∧
        ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, -ε ≤ c x (ξs i) / ‖ξs i‖ ^ 2) →
      worstCase (lcxRegion QC QR s) (fun ξ : ↥Ξ => c x (ξ : Pt d)) =
        lcxCprime Ξ ck x s QC 1) := by
          classical
          have hdiff : ∀ a b : Pt dx, ∃ B : ℝ, ∀ ξ : ↥Ξ,
              dist (c a ξ) (c b ξ) ≤ B := by
            let R : Pt dx → Pt dx → Prop := fun a b =>
              ∃ B : ℝ, ∀ ξ : ↥Ξ, dist (c a ξ) (c b ξ) ≤ B
            have hrefl : ∀ a, R a a := fun a => ⟨0, by simp⟩
            have hsym : ∀ a b, R a b → R b a := by
              rintro a b ⟨B, hB⟩
              exact ⟨B, fun ξ => by simpa [dist_comm] using hB ξ⟩
            have htrans : ∀ a b e, R a b → R b e → R a e := by
              rintro a b e ⟨B, hB⟩ ⟨C, hC⟩
              exact ⟨B + C, fun ξ => (dist_triangle _ _ _).trans (add_le_add (hB ξ) (hC ξ))⟩
            have hlocal : ∀ a, ∀ᶠ b in 𝓝 a, R a b := by
              intro a
              have he : Equicontinuous (fun ξ : ↥Ξ => fun a : Pt dx => c a ξ) :=
                (equicontinuousOn_univ _).mp hequi
              filter_upwards [Metric.equicontinuousAt_iff_right.mp (he a) 1 zero_lt_one] with b hb
              exact ⟨1, fun ξ => (hb ξ).le⟩
            intro a b
            have hopen : IsOpen {b | R a b} := by
              rw [isOpen_iff_mem_nhds]
              intro b hb
              filter_upwards [hlocal b] with e he
              exact htrans a b e hb he
            have hclosed : IsClosed {b | R a b} := by
              rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
              intro b hb
              filter_upwards [hlocal b] with e he
              intro hae
              exact hb (htrans a e b hae (hsym b e he))
            have hall := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨a, hrefl a⟩)
            change b ∈ {b | R a b}
            rw [hall]
            exact Set.mem_univ b
          have hint : ∀ (G : ProbabilityMeasure ↥Ξ), G ∈ lcxRegion QC QR s →
              ∀ a : Pt dx, Integrable (fun ξ : ↥Ξ => c a ξ) (G : Measure ↥Ξ) := by
            intro G hG a
            obtain ⟨a₀, ha₀, hfin⟩ := hx₀
            have hw : expect G (fun ξ : ↥Ξ => c a₀ ξ) ≤
                worstCase (lcxRegion QC QR s) (fun ξ : ↥Ξ => c a₀ ξ) := by
              unfold worstCase
              exact le_iSup₂_of_le G hG le_rfl
            have hefin : expect G (fun ξ : ↥Ξ => c a₀ ξ) < ⊤ := hw.trans_lt hfin
            have hi₀ : Integrable (fun ξ : ↥Ξ => c a₀ ξ) (G : Measure ↥Ξ) := by
              by_contra hh
              simp [expect, hh] at hefin
            obtain ⟨B, hB⟩ := hdiff a a₀
            have hib : Integrable (fun ξ : ↥Ξ => c a ξ - c a₀ ξ) (G : Measure ↥Ξ) := by
              apply Integrable.mono' (integrable_const B)
              · exact ((hmeas a).sub (hmeas a₀)).aestronglyMeasurable
              · exact Filter.Eventually.of_forall fun ξ => by
                  simpa [Real.dist_eq, Real.norm_eq_abs] using hB ξ
            have heq : (fun ξ : ↥Ξ => c a ξ - c a₀ ξ) + (fun ξ : ↥Ξ => c a₀ ξ) =
                (fun ξ : ↥Ξ => c a ξ) := by ext ξ; simp
            rw [← heq]
            exact hib.add hi₀
          have hhinge0 : ∀ (G : ProbabilityMeasure ↥Ξ), G ∈ lcxRegion QC QR s →
              ∀ (a : Pt d) (b : ℝ), l1norm a + |b| ≤ 1 →
              Integrable (fun ξ : ↥Ξ => hinge a b ξ) (G : Measure ↥Ξ) ∧
              (∫ ξ : ↥Ξ, hinge a b ξ ∂(G : Measure ↥Ξ)) ≤
                QC + (1 / (N : ℝ)) * ∑ i, hinge a b (s i) := by
            intro G hG a b hab
            have hn : ∀ ξ : ↥Ξ, 0 ≤ hinge a b ξ := fun ξ => le_max_right _ _
            have hm : Measurable (fun ξ : ↥Ξ => hinge a b ξ) :=
              ((continuous_const.inner continuous_subtype_val).sub continuous_const).max continuous_const
                |>.measurable
            have hs : (hingeMean G a b : EReal) -
                (((1 / (N : ℝ)) * ∑ i, hinge a b (s i) : ℝ) : EReal) ≤ (QC : EReal) := by
              apply le_trans _ hG.1
              unfold lcxStat
              exact le_iSup_of_le a (le_iSup₂_of_le b hab le_rfl)
            have hbnd : (hingeMean G a b : EReal) ≤
                ((QC + (1 / (N : ℝ)) * ∑ i, hinge a b (s i) : ℝ) : EReal) := by
              rw [EReal.coe_add]
              exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
                (Or.inl (EReal.coe_ne_top _))).mp hs
            have hfin : hingeMean G a b ≠ ⊤ := by
              intro hh
              rw [hh, EReal.coe_ennreal_top] at hbnd
              exact (not_le_of_gt (EReal.coe_lt_top _)) hbnd
            have hi : Integrable (fun ξ : ↥Ξ => hinge a b ξ) (G : Measure ↥Ξ) :=
              (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
                (Filter.Eventually.of_forall hn)).mp hfin
            refine ⟨hi, ?_⟩
            have heq := ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)
            change ENNReal.ofReal _ = hingeMean G a b at heq
            rw [← heq, EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg hn)] at hbnd
            exact EReal.coe_le_coe_iff.mp hbnd
          have hhom : ∀ (t : ℝ), 0 ≤ t → ∀ (a : Pt d) (b : ℝ) (ξ : Pt d),
              hinge (t • a) (t * b) ξ = t * hinge a b ξ := by
            intro t ht a b ξ
            simp only [hinge, real_inner_smul_left, ← mul_sub]
            simpa only [mul_zero] using (mul_max_of_nonneg (inner ℝ a ξ - b) 0 ht).symm
          have hhinge : ∀ (G : ProbabilityMeasure ↥Ξ), G ∈ lcxRegion QC QR s →
              ∀ (a : Pt d) (b : ℝ),
              Integrable (fun ξ : ↥Ξ => hinge a b ξ) (G : Measure ↥Ξ) ∧
              (∫ ξ : ↥Ξ, hinge a b ξ ∂(G : Measure ↥Ξ)) ≤
                (1 / (N : ℝ)) * ∑ i, hinge a b (s i) + QC * (l1norm a + |b|) := by
            intro G hG a b
            let t : ℝ := l1norm a + |b|
            have ht : 0 ≤ t := add_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg (a j)) (abs_nonneg b)
            by_cases hz : t = 0
            · have ha : a = 0 := by
                ext j
                have hj : |a j| ≤ l1norm a := Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ j)
                have : |a j| = 0 := by dsimp [t] at hz; linarith [abs_nonneg b, abs_nonneg (a j)]
                exact abs_eq_zero.mp this
              have hb : b = 0 := by
                have hn : 0 ≤ l1norm a := Finset.sum_nonneg fun j _ => abs_nonneg (a j)
                dsimp [t] at hz
                have : |b| = 0 := by linarith [abs_nonneg b]
                exact abs_eq_zero.mp this
              subst a b
              simp [hinge, l1norm]
            · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
              have hab : l1norm (t⁻¹ • a) + |t⁻¹ * b| ≤ 1 := by
                have hh : l1norm (t⁻¹ • a) = t⁻¹ * l1norm a := by
                  simp [l1norm, PiLp.smul_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr ht), Finset.mul_sum]
                rw [hh, abs_mul, abs_of_nonneg (inv_nonneg.mpr ht), ← mul_add]
                change t⁻¹ * t ≤ 1
                simp [hz]
              obtain ⟨hi, hbnd⟩ := hhinge0 G hG (t⁻¹ • a) (t⁻¹ * b) hab
              have heq : ∀ ξ : Pt d, hinge a b ξ = t * hinge (t⁻¹ • a) (t⁻¹ * b) ξ := by
                intro ξ
                rw [← hhom t ht]
                simp [smul_smul, hz]
              have hi' : Integrable (fun ξ : ↥Ξ => hinge a b ξ) (G : Measure ↥Ξ) := by
                simpa only [← heq] using hi.const_mul t
              refine ⟨hi', ?_⟩
              have heint : (∫ ξ : ↥Ξ, hinge a b ξ ∂(G : Measure ↥Ξ)) =
                  t * (∫ ξ : ↥Ξ, hinge (t⁻¹ • a) (t⁻¹ * b) ξ ∂(G : Measure ↥Ξ)) := by
                simp_rw [heq]
                rw [integral_const_mul]
              rw [heint]
              calc
                _ ≤ t * (QC + (1 / (N : ℝ)) * ∑ i, hinge (t⁻¹ • a) (t⁻¹ * b) (s i)) :=
                  mul_le_mul_of_nonneg_left hbnd ht
                _ = _ := by simp_rw [heq]; rw [← Finset.mul_sum]; dsimp [t]; ring
          have hupper : worstCase (lcxRegion QC QR s) (fun ξ : ↥Ξ => c x ξ) ≤
              lcxCprime Ξ ck x s QC 1 := by
            unfold lcxCprime
            apply le_sInf
            rintro _ ⟨v, hv, rfl⟩
            obtain ⟨r, z, y, y', w, w', f, g, h, hz, hy, hy', hf, hgr, hzs, hwy, hnwy,
              hw'y, hnw'y, hsumy, hh, hg, hv⟩ := hv
            unfold worstCase
            refine iSup_le fun G => iSup_le fun hG => ?_
            have hQC : 0 ≤ QC := by
              have hzero := (hhinge0 G hG 0 0 (by simp [l1norm])).2
              simpa [hinge] using hzero
            have hpt : ∀ ξ : ↥Ξ, c x ξ ≤ r + ∑ γ, hinge (w γ) (w' γ) ξ := by
              intro ξ
              obtain ⟨k, hk⟩ := (hmax x ξ ξ.property).2
              have hgξ : g k ≤ inner ℝ (h k) (ξ : Pt d) - ck k x ξ := by
                apply EReal.coe_le_coe_iff.mp
                exact (hg k).trans (iInf₂_le_of_le (ξ : Pt d) ξ.property le_rfl)
              have heq : inner ℝ (h k) (ξ : Pt d) - ∑ γ, γ.val k * w' γ =
                  ∑ γ, γ.val k * (inner ℝ (w γ) (ξ : Pt d) - w' γ) := by
                rw [hh k, sum_inner, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro γ _
                rw [real_inner_smul_left]
                ring
              have hterm : ∀ γ : Branch K, γ.val k * (inner ℝ (w γ) (ξ : Pt d) - w' γ) ≤
                  hinge (w γ) (w' γ) ξ := by
                intro γ
                unfold Branch.val hinge
                split <;> simp only [one_mul, zero_mul]
                · exact le_max_left _ _
                · exact le_max_right _ _
              have hsum := Finset.sum_le_sum fun γ (_ : γ ∈ Finset.univ) => hterm γ
              rw [← heq] at hsum
              have := hgr k
              rw [hk]
              linarith
            have hnorm : (∑ γ, (l1norm (w γ) + |w' γ|)) ≤ f := by
              apply le_trans _ hsumy
              apply Finset.sum_le_sum
              intro γ _
              apply add_le_add
              · apply Finset.sum_le_sum
                intro j _
                exact abs_le.mpr ⟨by linarith [hnwy γ j], hwy γ j⟩
              · exact abs_le.mpr ⟨by linarith [hnw'y γ], hw'y γ⟩
            have hsample : ∀ γ : Branch K, (1 / (N : ℝ)) * ∑ i, hinge (w γ) (w' γ) (s i) ≤
                ∑ i, z γ i := by
              intro γ
              rw [Finset.mul_sum]
              apply Finset.sum_le_sum
              intro i _
              rw [hinge, mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)), mul_zero]
              exact max_le (hzs γ i) (hz γ i)
            have hsumint : Integrable (fun ξ : ↥Ξ => ∑ γ, hinge (w γ) (w' γ) ξ) (G : Measure ↥Ξ) :=
              integrable_finset_sum _ (fun γ _ => (hhinge G hG (w γ) (w' γ)).1)
            have hi : (∫ ξ : ↥Ξ, c x ξ ∂(G : Measure ↥Ξ)) ≤
                QC * f + r + ∑ γ, ∑ i, z γ i := by
              calc
                _ ≤ ∫ ξ : ↥Ξ, (r + ∑ γ, hinge (w γ) (w' γ) ξ) ∂(G : Measure ↥Ξ) :=
                  integral_mono (hint G hG x) ((integrable_const r).add hsumint) hpt
                _ = r + ∑ γ, ∫ ξ : ↥Ξ, hinge (w γ) (w' γ) ξ ∂(G : Measure ↥Ξ) := by
                  rw [integral_add (integrable_const r) hsumint, integral_const, integral_finset_sum]
                  · simp
                  · intro γ _; exact (hhinge G hG (w γ) (w' γ)).1
                _ ≤ r + ∑ γ, ((1 / (N : ℝ)) * ∑ i, hinge (w γ) (w' γ) (s i) +
                    QC * (l1norm (w γ) + |w' γ|)) := by
                  exact add_le_add le_rfl (Finset.sum_le_sum fun γ _ => (hhinge G hG (w γ) (w' γ)).2)
                _ = r + (∑ γ, (1 / (N : ℝ)) * ∑ i, hinge (w γ) (w' γ) (s i)) +
                    QC * (∑ γ, (l1norm (w γ) + |w' γ|)) := by
                  simp_rw [Finset.mul_sum, Finset.sum_add_distrib]; ring
                _ ≤ r + (∑ γ, ∑ i, z γ i) + QC * f := by
                  exact add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun γ _ => hsample γ))
                    (mul_le_mul_of_nonneg_left hnorm hQC)
                _ = _ := by ring
            rw [expect, if_pos (hint G hG x), hv]
            norm_num only [one_mul]
            exact EReal.coe_le_coe hi
          let U := (Branch K → Pt d) × (Branch K → ℝ)
          have hsep : ∀ (C : Set (U × ℝ)) (V : Set U) (W : ℝ), Convex ℝ C →
              Convex ℝ V → IsOpen V → Disjoint (V ×ˢ Set.Ioi W) C →
              (∃ u ∈ V, ∃ v : ℝ, (u, v) ∈ C) →
              ∃ (L : U →L[ℝ] ℝ) (r : ℝ),
                (∀ u v, (u, v) ∈ C → v ≤ r + L u) ∧ (∀ u ∈ V, r + L u ≤ W) := by
            intro C V W hC hV hVo hdis hsl
            obtain ⟨F, A, hFo, hFc⟩ := geometric_hahn_banach_open
              (hV.prod (convex_Ioi W)) (hVo.prod isOpen_Ioi) hC hdis
            let L₀ : U →L[ℝ] ℝ := F.comp (ContinuousLinearMap.inl ℝ U ℝ)
            let t : ℝ := F (0, 1)
            have hF : ∀ u v, F (u, v) = L₀ u + t * v := by
              intro u v
              have heq : (u, v) = (u, 0) + v • ((0, 1) : U × ℝ) := by simp
              rw [heq, map_add, map_smul]
              simp [L₀, t, mul_comm]
            obtain ⟨u₀, hu₀, v₀, hv₀⟩ := hsl
            let v₁ : ℝ := max W v₀ + 1
            have hv₁ : W < v₁ := by dsimp [v₁]; linarith [le_max_left W v₀]
            have hv₁' : v₀ < v₁ := by dsimp [v₁]; linarith [le_max_right W v₀]
            have hneg : t < 0 := by
              have h₁ := hFo (u₀, v₁) ⟨hu₀, hv₁⟩
              have h₀ := hFc (u₀, v₀) hv₀
              rw [hF] at h₁ h₀
              by_contra! hn
              nlinarith [mul_nonneg hn (sub_nonneg.mpr hv₁'.le)]
            have ht : 0 < -t := neg_pos.mpr hneg
            refine ⟨(-t)⁻¹ • L₀, -A / (-t), ?_, ?_⟩
            · intro u v hv
              have hh := hFc (u, v) hv
              rw [hF] at hh
              simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
              rw [← div_eq_inv_mul, ← add_div]
              apply (le_div_iff₀ ht).mpr
              nlinarith
            · intro u hu
              have hh : L₀ u + t * W ≤ A := by
                apply le_of_forall_pos_le_add
                intro ε hε
                have hv : W < W + ε / (-t) := by
                  linarith [div_pos hε ht]
                have hf := hFo (u, W + ε / (-t)) ⟨hu, hv⟩
                rw [hF] at hf
                have he : t * (ε / (-t)) = -ε := by field_simp [hneg.ne] <;> ring
                linarith
              simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
              rw [← div_eq_inv_mul, ← add_div]
              apply (div_le_iff₀ ht).mpr
              nlinarith
          have hmerge : ∀ (k : Fin K) (A B : ℝ) (ξ ζ : Pt d), 0 ≤ A → 0 ≤ B →
              ξ ∈ Ξ → ζ ∈ Ξ → ∃ ω ∈ Ξ,
                (A + B) • ω = A • ξ + B • ζ ∧
                A * ck k x ξ + B * ck k x ζ ≤ (A + B) * ck k x ω := by
            intro k A B ξ ζ hA hB hξ hζ
            by_cases hzero : A + B = 0
            · have hA0 : A = 0 := by linarith
              have hB0 : B = 0 := by linarith
              exact ⟨ξ, hξ, by simp [hA0, hB0], by simp [hA0, hB0]⟩
            · have hpos : 0 < A + B := lt_of_le_of_ne (add_nonneg hA hB) (Ne.symm hzero)
              have ha : 0 ≤ A / (A + B) := div_nonneg hA hpos.le
              have hb : 0 ≤ B / (A + B) := div_nonneg hB hpos.le
              have hab : A / (A + B) + B / (A + B) = 1 := by field_simp <;> ring
              let ω := (A / (A + B)) • ξ + (B / (A + B)) • ζ
              refine ⟨ω, (hconc k x).1 hξ hζ ha hb hab, ?_, ?_⟩
              · dsimp [ω]
                rw [smul_add, smul_smul, smul_smul]
                congr 1 <;> congr 1 <;> field_simp
              · have hi := (hconc k x).2 hξ hζ ha hb hab
                change A / (A + B) * ck k x ξ + B / (A + B) * ck k x ζ ≤ ck k x ω at hi
                calc
                  _ = (A + B) * (A / (A + B) * ck k x ξ + B / (A + B) * ck k x ζ) := by field_simp <;> ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left hi hpos.le
          let atom : Fin K → Pt d → U := fun k ξ =>
            (fun γ => γ.val k • ξ, fun γ => -γ.val k)
          let agg : (Fin K → ℝ) → (Fin K → Pt d) → U := fun p ξ => ∑ k, p k • atom k (ξ k)
          let C : ℝ → Set (U × ℝ) := fun η => {z | ∃ (p : Fin K → ℝ) (ξ : Fin K → Pt d),
            (∀ k, 0 ≤ p k) ∧ (∑ k, p k) = η ∧ (∀ k, ξ k ∈ Ξ) ∧
            z.1 = agg p ξ ∧ z.2 ≤ ∑ k, p k * ck k x (ξ k)}
          have hCconv : ∀ η, Convex ℝ (C η) := by
            intro η z₁ hz₁ z₂ hz₂ a b ha hb hab
            obtain ⟨p₁, ξ₁, hp₁, hs₁, hξ₁, hu₁, hv₁⟩ := hz₁
            obtain ⟨p₂, ξ₂, hp₂, hs₂, hξ₂, hu₂, hv₂⟩ := hz₂
            have hm : ∀ k : Fin K, ∃ ω ∈ Ξ,
                (a * p₁ k + b * p₂ k) • ω = (a * p₁ k) • ξ₁ k + (b * p₂ k) • ξ₂ k ∧
                a * p₁ k * ck k x (ξ₁ k) + b * p₂ k * ck k x (ξ₂ k) ≤
                  (a * p₁ k + b * p₂ k) * ck k x ω := by
              intro k
              exact hmerge k (a * p₁ k) (b * p₂ k) (ξ₁ k) (ξ₂ k)
                (mul_nonneg ha (hp₁ k)) (mul_nonneg hb (hp₂ k)) (hξ₁ k) (hξ₂ k)
            choose ω hω hωeq hωcost using hm
            refine ⟨(fun k => a * p₁ k + b * p₂ k), ω,
              (fun k => add_nonneg (mul_nonneg ha (hp₁ k)) (mul_nonneg hb (hp₂ k))), ?_, hω, ?_, ?_⟩
            · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs₁, hs₂]
              rw [← add_mul, hab, one_mul]
            · change a • z₁.1 + b • z₂.1 = _
              rw [hu₁, hu₂]
              have hkatom : ∀ k : Fin K,
                  (a * p₁ k + b * p₂ k) • atom k (ω k) =
                  a • (p₁ k • atom k (ξ₁ k)) + b • (p₂ k • atom k (ξ₂ k)) := by
                intro k
                apply Prod.ext
                · ext γ j
                  have he := congrArg (fun v : Pt d => v j) (hωeq k)
                  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply] at he
                  change (a * p₁ k + b * p₂ k) * (γ.val k * ω k j) =
                    a * (p₁ k * (γ.val k * ξ₁ k j)) + b * (p₂ k * (γ.val k * ξ₂ k j))
                  linear_combination γ.val k * he
                · ext γ
                  change (a * p₁ k + b * p₂ k) * (-γ.val k) =
                    a * (p₁ k * (-γ.val k)) + b * (p₂ k * (-γ.val k))
                  ring
              dsimp [agg]
              simp_rw [hkatom, Finset.sum_add_distrib, ← Finset.smul_sum]
            · change a * z₁.2 + b * z₂.2 ≤ _
              calc
                _ ≤ a * (∑ k, p₁ k * ck k x (ξ₁ k)) + b * (∑ k, p₂ k * ck k x (ξ₂ k)) :=
                  add_le_add (mul_le_mul_of_nonneg_left hv₁ ha) (mul_le_mul_of_nonneg_left hv₂ hb)
                _ = ∑ k, (a * p₁ k * ck k x (ξ₁ k) + b * p₂ k * ck k x (ξ₂ k)) := by
                  simp_rw [Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
                _ ≤ _ := Finset.sum_le_sum fun k _ => hωcost k
          let data : (Branch K → Fin N → ℝ) → U := fun lam =>
            (fun γ => ∑ i, lam γ i • (s i : Pt d), fun γ => -∑ i, lam γ i)
          let Z : Set U := {u | ∃ lam : Branch K → Fin N → ℝ,
            (∀ γ i, 0 ≤ lam γ i) ∧ (∀ γ i, lam γ i ≤ 1 / (N : ℝ)) ∧ u = data lam}
          let box : ℝ → Set U := fun ν => {u | (∀ γ j, -ν < u.1 γ j ∧ u.1 γ j < ν) ∧
            (∀ γ, -ν < u.2 γ ∧ u.2 γ < ν)}
          let V : ℝ → Set U := fun ν => Set.image2 (fun a b => a + b) Z (box ν)
          have hZconv : Convex ℝ Z := by
            intro u hu v hv a b ha hb hab
            obtain ⟨lam, hlam, hlam', rfl⟩ := hu
            obtain ⟨μ, hμ, hμ', rfl⟩ := hv
            refine ⟨(fun γ i => a * lam γ i + b * μ γ i), ?_, ?_, ?_⟩
            · intro γ i
              exact add_nonneg (mul_nonneg ha (hlam γ i)) (mul_nonneg hb (hμ γ i))
            · intro γ i
              calc
                _ ≤ a * (1 / (N : ℝ)) + b * (1 / (N : ℝ)) :=
                  add_le_add (mul_le_mul_of_nonneg_left (hlam' γ i) ha) (mul_le_mul_of_nonneg_left (hμ' γ i) hb)
                _ = _ := by rw [← add_mul, hab, one_mul]
            · apply Prod.ext
              · ext γ j
                change a * (∑ i, lam γ i • (s i : Pt d)) j + b * (∑ i, μ γ i • (s i : Pt d)) j = _
                simp [data, Finset.sum_add_distrib, Finset.mul_sum, add_mul, mul_assoc]
              · ext γ
                change a * (-∑ i, lam γ i) + b * (-∑ i, μ γ i) = -∑ i, (a * lam γ i + b * μ γ i)
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                ring
          have hboxconv : ∀ ν, Convex ℝ (box ν) := by
            intro ν u hu v hv a b ha hb hab
            constructor
            · intro γ j
              change -ν < a * (u.1 γ j) + b * (v.1 γ j) ∧ a * (u.1 γ j) + b * (v.1 γ j) < ν
              exact (convex_Ioo (-ν) ν) (hu.1 γ j) (hv.1 γ j) ha hb hab
            · intro γ
              change -ν < a * u.2 γ + b * v.2 γ ∧ a * u.2 γ + b * v.2 γ < ν
              exact (convex_Ioo (-ν) ν) (hu.2 γ) (hv.2 γ) ha hb hab
          have hboxopen : ∀ ν, IsOpen (box ν) := by
            intro ν
            have hq : ∀ γ j, Continuous (fun u : U => u.1 γ j) := by
              intro γ j
              exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp ((continuous_apply γ).comp continuous_fst)
            have hp : ∀ γ, Continuous (fun u : U => u.2 γ) := by
              intro γ
              exact (continuous_apply γ).comp continuous_snd
            change IsOpen {u : U | (∀ γ j, u.1 γ j ∈ Set.Ioo (-ν) ν) ∧ ∀ γ, u.2 γ ∈ Set.Ioo (-ν) ν}
            simp only [Set.setOf_and, Set.setOf_forall]
            exact (isOpen_iInter_of_finite fun γ => isOpen_iInter_of_finite fun j =>
              isOpen_Ioo.preimage (hq γ j)).inter
              (isOpen_iInter_of_finite fun γ => isOpen_Ioo.preimage (hp γ))
          have hVconv : ∀ ν, Convex ℝ (V ν) := fun ν => hZconv.add (hboxconv ν)
          have hVopen : ∀ ν, IsOpen (V ν) := fun ν => (hboxopen ν).add_left
          have hrepr : ∀ L : U →L[ℝ] ℝ, ∃ (w : Branch K → Pt d) (w' : Branch K → ℝ),
              ∀ u : U, L u = ∑ γ, (inner ℝ (w γ) (u.1 γ) + w' γ * u.2 γ) := by
            intro L
            let l : Branch K → Pt d →L[ℝ] ℝ := fun γ =>
              L.comp ((ContinuousLinearMap.inl ℝ (Branch K → Pt d) (Branch K → ℝ)).comp
                (ContinuousLinearMap.single ℝ (fun _ : Branch K => Pt d) γ))
            let w : Branch K → Pt d := fun γ => (InnerProductSpace.toDual ℝ (Pt d)).symm (l γ)
            let w' : Branch K → ℝ := fun γ => L (0, Pi.single γ 1)
            have hw : ∀ γ ξ, inner ℝ (w γ) ξ = L (Pi.single γ ξ, 0) := by
              intro γ ξ
              have hh := congrArg (fun T : (Pt d →L[ℝ] ℝ) => T ξ)
                ((InnerProductSpace.toDual ℝ (Pt d)).apply_symm_apply (l γ))
              simpa [w, l] using hh
            refine ⟨w, w', ?_⟩
            intro u
            have heq : u = (∑ γ, ((Pi.single γ (u.1 γ), 0) : U)) +
                ∑ γ, ((0, Pi.single γ (u.2 γ)) : U) := by
              dsimp [U]
              apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single]
            conv_lhs => rw [heq, map_add, map_sum, map_sum]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro γ _
            rw [hw]
            congr 1
            have hp : ((0, Pi.single γ (u.2 γ)) : U) = u.2 γ • ((0, Pi.single γ 1) : U) := by
              dsimp [U]
              apply Prod.ext <;> simp [← Pi.single_smul]
            rw [hp, map_smul]
            simp [w', mul_comm]
          let κ : Fin K := ⟨0, hK⟩
          let ξbar : Pt d := ∑ i, (1 / (N : ℝ)) • (s i : Pt d)
          have hξbar : ξbar ∈ Ξ := by
            apply (hconc κ x).1.sum_mem
            · intro i _; positivity
            · simp [ne_of_gt hN]
            · intro i _; exact (s i).property
          have hslater : ∀ ν η : ℝ, 0 < ν → 0 < η → η ≤ 1 →
              ∃ u ∈ V ν, ∃ v : ℝ, (u, v) ∈ C η := by
            intro ν η hν hη hη1
            let u : U := η • atom κ ξbar
            have huC : (u, η * ck κ x ξbar) ∈ C η := by
              refine ⟨(fun k => if k = κ then η else 0), (fun _ => ξbar), ?_, ?_, (fun _ => hξbar), ?_, ?_⟩
              · intro k; dsimp; split <;> positivity
              · simp
              · simp [agg, u]
              · simp
            have hval : ∀ γ : Branch K, 0 ≤ γ.val κ ∧ γ.val κ ≤ 1 := by
              intro γ
              simp only [Branch.val]
              split <;> norm_num
            have huZ : u ∈ Z := by
              refine ⟨(fun γ _ => η * γ.val κ / (N : ℝ)), ?_, ?_, ?_⟩
              · intro γ i; exact div_nonneg (mul_nonneg hη.le (hval γ).1) (Nat.cast_nonneg N)
              · intro γ i
                apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
                nlinarith [(hval γ).2, (hval γ).1]
              · apply Prod.ext
                · ext γ j
                  change η * (γ.val κ * ξbar j) = (∑ i, (η * γ.val κ / (N : ℝ)) • (s i : Pt d)) j
                  simp [ξbar, Finset.sum_apply, PiLp.smul_apply, Finset.mul_sum, div_eq_mul_inv, mul_assoc]
                · ext γ
                  change η * (-γ.val κ) = -∑ i : Fin N, η * γ.val κ / (N : ℝ)
                  simp [div_eq_mul_inv, ne_of_gt hN]
                  field_simp
            have hz : (0 : U) ∈ box ν := by
              constructor <;> intros <;> constructor <;> simpa using hν
            refine ⟨u, ?_, η * ck κ x ξbar, huC⟩
            exact ⟨u, huZ, 0, hz, add_zero u⟩
          have hdualcore : ∀ ν η W : ℝ, 0 < ν → 0 < η → η ≤ 1 →
              (∀ u v, (u, v) ∈ C η → u ∈ V ν → v ≤ W) →
              ∃ v ∈ lcxDualValues Ξ ck x s ν η, v ≤ W := by
            intro ν η W hν hη hη1 hbound
            have hdis : Disjoint (V ν ×ˢ Set.Ioi W) (C η) := by
              apply Set.disjoint_left.mpr
              rintro ⟨u, v⟩ ⟨hu, hv⟩ hc
              exact (not_lt_of_ge (hbound u v hc hu)) hv
            obtain ⟨L, r, hcost, hbudget⟩ := hsep (C η) (V ν) W (hCconv η)
              (hVconv ν) (hVopen ν) hdis (hslater ν η hν hη hη1)
            obtain ⟨w, w', hL⟩ := hrepr L
            have hLa : ∀ k ξ, L (atom k ξ) = ∑ γ, γ.val k * (inner ℝ (w γ) ξ - w' γ) := by
              intro k ξ
              rw [hL]
              apply Finset.sum_congr rfl
              intro γ _
              change inner ℝ (w γ) (γ.val k • ξ) + w' γ * (-γ.val k) = _
              rw [inner_smul_right]
              ring
            have hck : ∀ k ξ, ξ ∈ Ξ → ck k x ξ ≤ r / η + ∑ γ, γ.val k * (inner ℝ (w γ) ξ - w' γ) := by
              intro k ξ hξ
              have hc : (η • atom k ξ, η * ck k x ξ) ∈ C η := by
                refine ⟨(fun l => if l = k then η else 0), (fun _ => ξ), ?_, ?_, (fun _ => hξ), ?_, ?_⟩
                · intro l; dsimp; split <;> positivity
                · simp
                · simp [agg]
                · simp
              have hh := hcost _ _ hc
              rw [map_smul, hLa] at hh
              simp only [smul_eq_mul] at hh
              apply (mul_le_mul_iff_right₀ hη).mp
              have he : (r / η) * η = r := div_mul_cancel₀ r hη.ne'
              nlinarith
            have hLd : ∀ lam : Branch K → Fin N → ℝ,
                L (data lam) = ∑ γ, ∑ i, lam γ i * (inner ℝ (w γ) (s i : Pt d) - w' γ) := by
              intro lam
              rw [hL]
              apply Finset.sum_congr rfl
              intro γ _
              change inner ℝ (w γ) (∑ i, lam γ i • (s i : Pt d)) + w' γ * (-∑ i, lam γ i) = _
              simp_rw [inner_sum, inner_smul_right, mul_sub, Finset.sum_sub_distrib]
              rw [← Finset.sum_mul]
              simp only [mul_neg]
              ring
            let f : ℝ := ∑ γ, (l1norm (w γ) + |w' γ|)
            let z : Branch K → Fin N → ℝ := fun γ i => (1 / (N : ℝ)) * hinge (w γ) (w' γ) (s i)
            have hf : 0 ≤ f := Finset.sum_nonneg fun γ _ =>
              add_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg (w γ j)) (abs_nonneg (w' γ))
            have hmaxZ : ∃ u ∈ Z, L u = ∑ γ, ∑ i, z γ i := by
              let lam : Branch K → Fin N → ℝ := fun γ i =>
                if 0 ≤ inner ℝ (w γ) (s i : Pt d) - w' γ then 1 / (N : ℝ) else 0
              refine ⟨data lam, ⟨lam, ?_, ?_, rfl⟩, ?_⟩
              · intro γ i; dsimp [lam]; split <;> positivity
              · intro γ i; dsimp [lam]; split
                · exact le_rfl
                · positivity
              · rw [hLd]
                apply Finset.sum_congr rfl
                intro γ _
                apply Finset.sum_congr rfl
                intro i _
                dsimp [lam, z, hinge]
                split_ifs with hi
                · rw [max_eq_left hi]
                · rw [max_eq_right (le_of_not_ge hi), zero_mul, mul_zero]
            have hmaxbox : ∀ ρ : ℝ, 0 ≤ ρ → ρ < ν → ∃ u ∈ box ν, L u = ρ * f := by
              intro ρ hρ hρν
              let uq : Branch K → Pt d := fun γ => WithLp.toLp 2
                (fun j => if 0 ≤ w γ j then ρ else -ρ)
              let up : Branch K → ℝ := fun γ => if 0 ≤ w' γ then ρ else -ρ
              refine ⟨(uq, up), ?_, ?_⟩
              · constructor
                · intro γ j
                  change -ν < (if 0 ≤ w γ j then ρ else -ρ) ∧ (if 0 ≤ w γ j then ρ else -ρ) < ν
                  split <;> constructor <;> linarith
                · intro γ
                  change -ν < (if 0 ≤ w' γ then ρ else -ρ) ∧ (if 0 ≤ w' γ then ρ else -ρ) < ν
                  split <;> constructor <;> linarith
              · rw [hL]
                dsimp [f]
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro γ _
                change inner ℝ (w γ) (uq γ) + w' γ * up γ = _
                have hq : inner ℝ (w γ) (uq γ) = ρ * l1norm (w γ) := by
                  rw [PiLp.inner_apply]
                  simp only [RCLike.inner_apply, conj_trivial]
                  change (∑ j, (if 0 ≤ w γ j then ρ else -ρ) * w γ j) = _
                  rw [l1norm, Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro j _
                  split_ifs with hj
                  · rw [abs_of_nonneg hj] <;> ring
                  · rw [abs_of_neg (lt_of_not_ge hj)] <;> ring
                have hp : w' γ * up γ = ρ * |w' γ| := by
                  dsimp [up]
                  split_ifs with hγ
                  · rw [abs_of_nonneg hγ]; ring
                  · rw [abs_of_neg (lt_of_not_ge hγ)]; ring
                rw [hq, hp]
                ring
            have hb : r + ν * f + ∑ γ, ∑ i, z γ i ≤ W := by
              have hρ : ∀ ρ : ℝ, 0 ≤ ρ → ρ < ν → r + ρ * f + ∑ γ, ∑ i, z γ i ≤ W := by
                intro ρ hρ hρν
                obtain ⟨uZ, huZ, hLuZ⟩ := hmaxZ
                obtain ⟨ub, hub, hLub⟩ := hmaxbox ρ hρ hρν
                have hh := hbudget (uZ + ub) ⟨uZ, huZ, ub, hub, rfl⟩
                rw [map_add, hLuZ, hLub] at hh
                linarith
              have hlim : Tendsto (fun ρ : ℝ => r + ρ * f + ∑ γ, ∑ i, z γ i)
                  (𝓝[<] ν) (𝓝 (r + ν * f + ∑ γ, ∑ i, z γ i)) :=
                ((continuous_const.add (continuous_id.mul continuous_const)).add continuous_const).continuousAt.tendsto.mono_left inf_le_left
              apply le_of_tendsto hlim
              filter_upwards [self_mem_nhdsWithin, (show ∀ᶠ ρ : ℝ in 𝓝[<] ν, 0 < ρ from
                Filter.Eventually.filter_mono inf_le_left (Ioi_mem_nhds hν))] with ρ hρν hpos
              exact hρ ρ hpos.le hρν
            let g : Fin K → ℝ := fun k => ∑ γ, γ.val k * w' γ - r / η
            let h : Fin K → Pt d := fun k => ∑ γ, γ.val k • w γ
            refine ⟨ν * f + η * (r / η) + ∑ γ, ∑ i, z γ i, ?_, ?_⟩
            · refine ⟨r / η, z, (fun γ j => |w γ j|), (fun γ => |w' γ|), w, w', f, g, h,
                ?_, ?_, ?_, hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun _ => rfl), ?_, rfl⟩
              · intro γ i; dsimp [z]; exact mul_nonneg (by positivity) (le_max_right _ _)
              · intro γ j; exact abs_nonneg _
              · intro γ; exact abs_nonneg _
              · intro k; dsimp [g]; linarith
              · intro γ i; dsimp [z]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
              · intro γ j; exact le_abs_self _
              · intro γ j; exact neg_le_abs _
              · intro γ; exact le_abs_self _
              · intro γ; exact neg_le_abs _
              · rfl
              · intro k
                apply le_iInf₂
                intro ξ hξ
                apply EReal.coe_le_coe
                have hh := hck k ξ hξ
                dsimp [g, h]
                simp_rw [sum_inner, real_inner_smul_left]
                simp_rw [mul_sub, Finset.sum_sub_distrib] at hh
                linarith
            · have he : η * (r / η) = r := by field_simp
              rw [he]
              linarith
          have hflaw : ∀ (J : Type) [Fintype J] (q : J → ℝ) (ξ : J → ↥Ξ),
              (∀ j, 0 ≤ q j) → (∑ j, q j) = 1 →
              ∃ G : ProbabilityMeasure ↥Ξ, ∀ F : ↥Ξ → ℝ,
                Integrable F (G : Measure ↥Ξ) ∧
                (∫ t, F t ∂(G : Measure ↥Ξ)) = ∑ j, q j * F (ξ j) := by
            intro J _ q ξ hq hs
            let μ : Measure ↥Ξ := ∑ j, ENNReal.ofReal (q j) • Measure.dirac (ξ j)
            have hμ : IsProbabilityMeasure μ := by
              constructor
              calc
                μ Set.univ = ∑ j, ENNReal.ofReal (q j) := by
                  simp [μ, Measure.finset_sum_apply]
                _ = ENNReal.ofReal (∑ j, q j) :=
                  (ENNReal.ofReal_sum_of_nonneg fun j _ => hq j).symm
                _ = 1 := by rw [hs]; simp
            refine ⟨⟨μ, hμ⟩, ?_⟩
            intro F
            have hi : ∀ j : J, Integrable F (ENNReal.ofReal (q j) • Measure.dirac (ξ j)) := by
              intro j
              exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
            have hiμ : Integrable F μ := by
              change Integrable F (∑ j, ENNReal.ofReal (q j) • Measure.dirac (ξ j))
              exact (integrable_finsetSum_measure (μ := fun j : J => ENNReal.ofReal (q j) • Measure.dirac (ξ j)) (s := Finset.univ) (f := F)).mpr (fun j _ => hi j)
            refine ⟨hiμ, ?_⟩
            change (∫ t, F t ∂μ) = _
            rw [show μ = ∑ j, ENNReal.ofReal (q j) • Measure.dirac (ξ j) from rfl,
              integral_finsetSum_measure (fun j _ => hi j)]
            apply Finset.sum_congr rfl
            intro j _
            simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hq j)]
          have hsub : ∀ (ν : ℝ) (p : Fin K → ℝ) (ξ : Fin K → Pt d), 0 ≤ ν →
              (∀ k, 0 ≤ p k) → agg p ξ ∈ V ν → ∀ a b,
              (∑ k, p k * hinge a b (ξ k)) ≤
                (1 / (N : ℝ)) * ∑ i, hinge a b (s i) + ν * (l1norm a + |b|) := by
            intro ν p ξ hν hp hu a b
            obtain ⟨uZ, ⟨lam, hlam, hlam', huZ⟩, e, he, heq⟩ := hu
            have hq : ∀ γ, (agg p ξ).1 γ = ∑ k, (p k * γ.val k) • ξ k := by
              intro γ
              dsimp [agg, atom, U]
              simp [Prod.fst_sum, Finset.sum_apply, smul_smul]
            have ht : ∀ γ, (agg p ξ).2 γ = -∑ k, p k * γ.val k := by
              intro γ
              dsimp [agg, atom, U]
              simp [Prod.snd_sum, Finset.sum_apply, Finset.sum_neg_distrib]
            let sel : Fin K → Bool := fun k => decide (0 < inner ℝ a (ξ k) - b)
            by_cases hz : sel = fun _ => false
            · have hh : ∀ k, hinge a b (ξ k) = 0 := by
                intro k
                have hk := congrFun hz k
                have hn : ¬ 0 < inner ℝ a (ξ k) - b := by simpa [sel] using hk
                exact max_eq_right (le_of_not_gt hn)
              simp_rw [hh, mul_zero, Finset.sum_const_zero]
              exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => le_max_right _ _))
                (mul_nonneg hν (add_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg (a j)) (abs_nonneg b)))
            · let γ : Branch K := ⟨sel, hz⟩
              have hg : ∀ k, γ.val k = if 0 < inner ℝ a (ξ k) - b then 1 else 0 := by
                intro k
                simp [γ, sel, Branch.val]
              have hselected : (∑ k, p k * hinge a b (ξ k)) =
                  inner ℝ a ((agg p ξ).1 γ) + b * (agg p ξ).2 γ := by
                rw [hq, ht]
                simp_rw [inner_sum, inner_smul_right, mul_neg, Finset.mul_sum]
                rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro k _
                rw [hg]
                dsimp [hinge]
                split_ifs with hk
                · rw [max_eq_left hk.le]; ring
                · rw [max_eq_right (le_of_not_gt hk)]; ring
              have hdata : inner ℝ a ((data lam).1 γ) + b * (data lam).2 γ =
                  ∑ i, lam γ i * (inner ℝ a (s i : Pt d) - b) := by
                change inner ℝ a (∑ i, lam γ i • (s i : Pt d)) + b * (-∑ i, lam γ i) = _
                simp_rw [inner_sum, inner_smul_right, mul_sub, Finset.sum_sub_distrib]
                rw [← Finset.sum_mul]
                simp only [mul_neg]
                ring
              have hbdata : (∑ i, lam γ i * (inner ℝ a (s i : Pt d) - b)) ≤
                  (1 / (N : ℝ)) * ∑ i, hinge a b (s i) := by
                rw [Finset.mul_sum]
                apply Finset.sum_le_sum
                intro i _
                exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (hlam γ i)).trans
                  (mul_le_mul_of_nonneg_right (hlam' γ i) (le_max_right _ _))
              have habse : ∀ j, |e.1 γ j| ≤ ν := by
                intro j
                exact abs_le.mpr ⟨(he.1 γ j).1.le, (he.1 γ j).2.le⟩
              have hbse : |e.2 γ| ≤ ν := abs_le.mpr ⟨(he.2 γ).1.le, (he.2 γ).2.le⟩
              have hqe : inner ℝ a (e.1 γ) ≤ ν * l1norm a := by
                rw [PiLp.inner_apply]
                simp only [RCLike.inner_apply, conj_trivial]
                rw [l1norm, Finset.mul_sum]
                apply Finset.sum_le_sum
                intro j _
                calc
                  _ ≤ |e.1 γ j * a j| := le_abs_self _
                  _ = |e.1 γ j| * |a j| := abs_mul _ _
                  _ ≤ _ := mul_le_mul_of_nonneg_right (habse j) (abs_nonneg _)
              have hpe : b * e.2 γ ≤ ν * |b| := by
                calc
                  _ ≤ |b * e.2 γ| := le_abs_self _
                  _ = |e.2 γ| * |b| := by rw [abs_mul]; ring
                  _ ≤ _ := mul_le_mul_of_nonneg_right hbse (abs_nonneg _)
              rw [hselected, ← heq, huZ]
              change inner ℝ a ((data lam).1 γ + e.1 γ) + b * ((data lam).2 γ + e.2 γ) ≤ _
              rw [inner_add_right]
              nlinarith [hdata, hbdata, hqe, hpe]
          have hpoint : ∀ (a : Pt d) (b : ℝ) (ξ : Pt d), l1norm a + |b| ≤ 1 →
              hinge a b ξ ≤ ‖ξ‖ + 1 := by
            intro a b ξ hab
            have hn : 0 ≤ l1norm a := Finset.sum_nonneg fun j _ => abs_nonneg (a j)
            have ha : l1norm a ≤ 1 := by linarith [abs_nonneg b]
            have hb : |b| ≤ 1 := by linarith
            have hi : inner ℝ a ξ ≤ ‖ξ‖ * l1norm a := by
              rw [PiLp.inner_apply]
              simp only [RCLike.inner_apply, conj_trivial]
              rw [l1norm, Finset.mul_sum]
              apply Finset.sum_le_sum
              intro j _
              calc
                _ ≤ |ξ j * a j| := le_abs_self _
                _ = |ξ j| * |a j| := abs_mul _ _
                _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa using PiLp.norm_apply_le ξ j) (abs_nonneg _)
            apply max_le
            · have hia := mul_le_mul_of_nonneg_left ha (norm_nonneg ξ)
              nlinarith [neg_le_abs b]
            · positivity
          have hmixlaw : ∀ (p : Fin K → ℝ) (ξ : Fin K → ↥Ξ) (m θ : ℝ) (ξ₀ : ↥Ξ),
              (∀ k, 0 ≤ p k) → 0 ≤ m → (∑ k, p k) + m = 1 → 0 ≤ θ → θ ≤ 1 →
              ∃ G : ProbabilityMeasure ↥Ξ, ∀ F : ↥Ξ → ℝ,
              Integrable F (G : Measure ↥Ξ) ∧
              (∫ t, F t ∂(G : Measure ↥Ξ)) =
                (1 - θ) * (m * F ξ₀ + ∑ k, p k * F (ξ k)) + θ * ((1 / (N : ℝ)) * ∑ i, F (s i)) := by
            intro p ξ m θ ξ₀ hp hm hmass hθ hθ1
            let J := Option (Fin K ⊕ Fin N)
            let q : J → ℝ := fun j => match j with
              | none => (1 - θ) * m
              | some (.inl k) => (1 - θ) * p k
              | some (.inr i) => θ / (N : ℝ)
            let pts : J → ↥Ξ := fun j => match j with
              | none => ξ₀
              | some (.inl k) => ξ k
              | some (.inr i) => s i
            have hq : ∀ j, 0 ≤ q j := by
              intro j
              rcases j with _ | (k | i)
              · exact mul_nonneg (by linarith) hm
              · exact mul_nonneg (by linarith) (hp k)
              · exact div_nonneg hθ (Nat.cast_nonneg N)
            have hsum : ∑ j, q j = 1 := by
              simp only [J, Fintype.sum_option, Fintype.sum_sum_type, q]
              rw [← Finset.mul_sum]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have he : (N : ℝ) * (θ / (N : ℝ)) = θ := by field_simp
              rw [he]
              nlinarith
            obtain ⟨G, hG⟩ := hflaw J q pts hq hsum
            refine ⟨G, fun F => ⟨(hG F).1, ?_⟩⟩
            rw [(hG F).2]
            simp only [J, Fintype.sum_option, Fintype.sum_sum_type, q, pts]
            simp_rw [mul_assoc, ← Finset.mul_sum]
            ring
          let B : ℝ := (1 / (N : ℝ)) * ∑ i, c x (s i)
          let M : ℝ := max (empSecondMoment s - QR) 0
          have hprimal : ∀ (ν η m θ : ℝ) (ξ₀ : Pt d), ξ₀ ∈ Ξ → 0 ≤ ν → 0 ≤ m →
              η + m = 1 → 0 ≤ θ → θ ≤ 1 →
              (1 - θ) * (ν + m * (‖ξ₀‖ + 1)) ≤ QC →
              empSecondMoment s - QR ≤ (1 - θ) * m * ‖ξ₀‖ ^ 2 + θ * empSecondMoment s →
              ∀ u v, (u, v) ∈ C η → u ∈ V ν →
              (((1 - θ) * (v + m * c x ξ₀) + θ * B : ℝ) : EReal) ≤
                worstCase (lcxRegion QC QR s) (fun ξ : ↥Ξ => c x ξ) := by
            intro ν η m θ ξ₀ hξ₀ hν hm hmass hθ hθ1 hbud hmoment u v hc hu
            obtain ⟨p, ξ, hp, hsum, hξ, heq, hv⟩ := hc
            let pts : Fin K → ↥Ξ := fun k => ⟨ξ k, hξ k⟩
            obtain ⟨G, hG⟩ := hmixlaw p pts m θ ⟨ξ₀, hξ₀⟩ hp hm (by rw [hsum]; exact hmass) hθ hθ1
            have hθ' : 0 ≤ 1 - θ := by linarith
            have hsumH : ∀ (a : Pt d) (b : ℝ), l1norm a + |b| ≤ 1 →
                (∫ t : ↥Ξ, hinge a b t ∂(G : Measure ↥Ξ)) ≤
                  (1 / (N : ℝ)) * ∑ i, hinge a b (s i) + QC := by
              intro a b hab
              have hh := hsub ν p ξ hν hp (heq ▸ hu) a b
              have hn : 0 ≤ l1norm a + |b| :=
                add_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _) (abs_nonneg _)
              have hh' : (∑ k, p k * hinge a b (ξ k)) ≤ (1 / (N : ℝ)) * ∑ i, hinge a b (s i) + ν :=
                hh.trans (add_le_add le_rfl (by simpa using mul_le_mul_of_nonneg_left hab hν))
              rw [(hG (fun t : ↥Ξ => hinge a b t)).2]
              change (1 - θ) * (m * hinge a b ξ₀ + ∑ k, p k * hinge a b (ξ k)) +
                θ * ((1 / (N : ℝ)) * ∑ i, hinge a b (s i)) ≤ _
              calc
                _ ≤ (1 - θ) * (m * (‖ξ₀‖ + 1) +
                    ((1 / (N : ℝ)) * ∑ i, hinge a b (s i) + ν)) +
                    θ * ((1 / (N : ℝ)) * ∑ i, hinge a b (s i)) := by
                  exact add_le_add (mul_le_mul_of_nonneg_left
                    (add_le_add (mul_le_mul_of_nonneg_left (hpoint a b ξ₀ hab) hm) hh') hθ') le_rfl
                _ = (1 / (N : ℝ)) * ∑ i, hinge a b (s i) + (1 - θ) * (ν + m * (‖ξ₀‖ + 1)) := by ring
                _ ≤ _ := add_le_add le_rfl hbud
            have hhingeG : ∀ (a : Pt d) (b : ℝ), (hingeMean G a b : EReal) =
                ((∫ t : ↥Ξ, hinge a b t ∂(G : Measure ↥Ξ) : ℝ) : EReal) := by
              intro a b
              have hn : ∀ t : ↥Ξ, 0 ≤ hinge a b t := fun _ => le_max_right _ _
              have he := ofReal_integral_eq_lintegral_ofReal (hG (fun t : ↥Ξ => hinge a b t)).1
                (Filter.Eventually.of_forall hn)
              change ENNReal.ofReal _ = hingeMean G a b at he
              rw [← he, EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg hn)]
            have hstat : lcxStat G s ≤ (QC : EReal) := by
              unfold lcxStat
              refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
              rw [hhingeG, ← EReal.coe_sub]
              apply EReal.coe_le_coe
              linarith [hsumH a b hab]
            have hsecond : ((empSecondMoment s - QR : ℝ) : EReal) ≤ (secondMoment G : EReal) := by
              have hn : ∀ t : ↥Ξ, 0 ≤ ‖(t : Pt d)‖ ^ 2 := fun _ => sq_nonneg _
              have he := ofReal_integral_eq_lintegral_ofReal (hG (fun t : ↥Ξ => ‖(t : Pt d)‖ ^ 2)).1
                (Filter.Eventually.of_forall hn)
              change ENNReal.ofReal _ = secondMoment G at he
              rw [← he, EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg hn)]
              apply EReal.coe_le_coe
              rw [(hG (fun t : ↥Ξ => ‖(t : Pt d)‖ ^ 2)).2]
              change empSecondMoment s - QR ≤ (1 - θ) *
                (m * ‖ξ₀‖ ^ 2 + ∑ k, p k * ‖ξ k‖ ^ 2) + θ * empSecondMoment s
              have hs : 0 ≤ ∑ k, p k * ‖ξ k‖ ^ 2 := Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (sq_nonneg _)
              nlinarith [mul_nonneg hθ' hs]
            have hmem : G ∈ lcxRegion QC QR s := ⟨hstat, hsecond⟩
            have hcG : (((1 - θ) * (v + m * c x ξ₀) + θ * B : ℝ) : EReal) ≤
                expect G (fun t : ↥Ξ => c x t) := by
              rw [expect, if_pos (hG (fun t : ↥Ξ => c x t)).1]
              apply EReal.coe_le_coe
              rw [(hG (fun t : ↥Ξ => c x t)).2]
              have hs : ∑ k, p k * ck k x (ξ k) ≤ ∑ k, p k * c x (ξ k) :=
                Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ((hmax x (ξ k) (hξ k)).1 k) (hp k)
              change (1 - θ) * (v + m * c x ξ₀) + θ * B ≤
                (1 - θ) * (m * c x ξ₀ + ∑ k, p k * c x (ξ k)) + θ * B
              exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hθ') le_rfl
            exact hcG.trans (by unfold worstCase; exact le_iSup₂_of_le G hmem le_rfl)
          have hbase : ∀ ν η v : ℝ, v ∈ lcxDualValues Ξ ck x s ν η →
              ∃ f r Z : ℝ, 0 ≤ f ∧ 0 ≤ Z ∧ B ≤ r + Z ∧ v = ν * f + η * r + Z ∧
                ∀ ν' η' : ℝ, ν' * f + η' * r + Z ∈ lcxDualValues Ξ ck x s ν' η' := by
            intro ν η v hv
            obtain ⟨r, z, y, y', w, w', f, g, h, hz, hy, hy', hf, hgr, hzs, hwy, hnwy,
              hw'y, hnw'y, hsumy, hh, hg, hv⟩ := hv
            have hpt : ∀ ξ : ↥Ξ, c x ξ ≤ r + ∑ γ, hinge (w γ) (w' γ) ξ := by
              intro ξ
              obtain ⟨k, hk⟩ := (hmax x ξ ξ.property).2
              have hgξ : g k ≤ inner ℝ (h k) (ξ : Pt d) - ck k x ξ := by
                apply EReal.coe_le_coe_iff.mp
                exact (hg k).trans (iInf₂_le_of_le (ξ : Pt d) ξ.property le_rfl)
              have heq : inner ℝ (h k) (ξ : Pt d) - ∑ γ, γ.val k * w' γ =
                  ∑ γ, γ.val k * (inner ℝ (w γ) (ξ : Pt d) - w' γ) := by
                rw [hh k, sum_inner, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro γ _
                rw [real_inner_smul_left]
                ring
              have hterm : ∀ γ : Branch K, γ.val k * (inner ℝ (w γ) (ξ : Pt d) - w' γ) ≤
                  hinge (w γ) (w' γ) ξ := by
                intro γ
                unfold Branch.val hinge
                split <;> simp only [one_mul, zero_mul]
                · exact le_max_left _ _
                · exact le_max_right _ _
              have hsum := Finset.sum_le_sum fun γ (_ : γ ∈ Finset.univ) => hterm γ
              rw [← heq] at hsum
              have := hgr k
              rw [hk]
              linarith
            have hsample : ∀ γ : Branch K, (1 / (N : ℝ)) * ∑ i, hinge (w γ) (w' γ) (s i) ≤
                ∑ i, z γ i := by
              intro γ
              rw [Finset.mul_sum]
              apply Finset.sum_le_sum
              intro i _
              rw [hinge, mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ)), mul_zero]
              exact max_le (hzs γ i) (hz γ i)
            have hB : B ≤ r + ∑ γ, ∑ i, z γ i := by
              calc
                B ≤ (1 / (N : ℝ)) * ∑ i, (r + ∑ γ, hinge (w γ) (w' γ) (s i)) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt (s i)) (by positivity)
                _ = r + ∑ γ, (1 / (N : ℝ)) * ∑ i, hinge (w γ) (w' γ) (s i) := by
                  rw [Finset.sum_add_distrib]
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  rw [← Finset.mul_sum]
                  rw [Finset.sum_comm]
                  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
                  field_simp <;> ring
                _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun γ _ => hsample γ)
            exact ⟨f, r, ∑ γ, ∑ i, z γ i, hf,
              Finset.sum_nonneg (fun γ _ => Finset.sum_nonneg fun i _ => hz γ i), hB, hv,
              fun ν' η' => ⟨r, z, y, y', w, w', f, g, h, hz, hy, hy', hf, hgr, hzs,
                hwy, hnwy, hw'y, hnw'y, hsumy, hh, hg, rfl⟩⟩
          have hE : 0 ≤ empSecondMoment s :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
          have hsetup : 0 < QC → 0 < QR →
              worstCase (lcxRegion QC QR s) (fun ξ : ↥Ξ => c x ξ) = ⊤ ∨
              ∃ W : ℝ, (W : EReal) = worstCase (lcxRegion QC QR s) (fun ξ : ↥Ξ => c x ξ) ∧
                ∀ ν η : ℝ, (lcxDualValues Ξ ck x s ν η).Nonempty := by
            intro hQC hQR
            by_cases ht : worstCase (lcxRegion QC QR s) (fun ξ : ↥Ξ => c x ξ) = ⊤
            · exact Or.inl ht
            · right
              obtain ⟨u, hu, v, hv⟩ := hslater (QC / 2) 1 (by linarith) zero_lt_one le_rfl
              have hb : (B : EReal) ≤ worstCase (lcxRegion QC QR s) (fun ξ : ↥Ξ => c x ξ) := by
                have hh := hprimal (QC / 2) 1 0 1 (s ⟨0, hN⟩) (s ⟨0, hN⟩).property
                  (by linarith) le_rfl (by norm_num) zero_le_one le_rfl (by simpa using hQC.le)
                  (by simpa using hQR.le) u v hv hu
                simpa using hh
              have hbot : worstCase (lcxRegion QC QR s) (fun ξ : ↥Ξ => c x ξ) ≠ ⊥ := by
                exact ne_of_gt ((EReal.bot_lt_coe B).trans_le hb)
              let W := (worstCase (lcxRegion QC QR s) (fun ξ : ↥Ξ => c x ξ)).toReal
              have hW : (W : EReal) = worstCase (lcxRegion QC QR s) (fun ξ : ↥Ξ => c x ξ) := EReal.coe_toReal ht hbot
              let θ : ℝ := empSecondMoment s / (empSecondMoment s + QR)
              have hd : 0 < empSecondMoment s + QR := by linarith
              have hθ : 0 ≤ θ := div_nonneg hE hd.le
              have hθ1 : θ < 1 := (div_lt_one hd).mpr (by linarith)
              have hθ' : 0 < 1 - θ := by linarith
              have hmom : empSecondMoment s - QR ≤ θ * empSecondMoment s := by
                dsimp [θ]
                rw [div_mul_eq_mul_div]
                apply (le_div_iff₀ hd).mpr
                nlinarith [sq_nonneg QR]
              have hc : ∀ u v, (u, v) ∈ C 1 → u ∈ V (QC / 2) →
                  v ≤ (W - θ * B) / (1 - θ) := by
                intro u v hv hu
                have hh := hprimal (QC / 2) 1 0 θ (s ⟨0, hN⟩) (s ⟨0, hN⟩).property
                  (by linarith) le_rfl (by norm_num) hθ hθ1.le
                  (by nlinarith [mul_nonneg hθ hQC.le]) (by simpa using hmom) u v hv hu
                rw [← hW] at hh
                have hh' := EReal.coe_le_coe_iff.mp hh
                apply (le_div_iff₀ hθ').mpr
                nlinarith
              obtain ⟨v₀, hv₀, _⟩ := hdualcore (QC / 2) 1 ((W - θ * B) / (1 - θ))
                (by linarith) zero_lt_one le_rfl hc
              refine ⟨W, hW, ?_⟩
              intro ν η
              obtain ⟨r, z, y, y', w, w', f, g, h, hz, hy, hy', hf, hgr, hzs, hwy, hnwy,
                hw'y, hnw'y, hsumy, hh, hg, hv⟩ := hv₀
              exact ⟨ν * f + η * r + ∑ γ, ∑ i, z γ i, r, z, y, y', w, w', f, g, h,
                hz, hy, hy', hf, hgr, hzs, hwy, hnwy, hw'y, hnw'y, hsumy, hh, hg, rfl⟩
          have hbotCoeff : ∀ ν η : ℝ, (lcxDualValues Ξ ck x s ν η).Nonempty →
              (ν < 0 ∨ η < 0) → lcxCprime Ξ ck x s ν η = ⊥ := by
            intro ν η ⟨v, hv⟩ hneg
            obtain ⟨r, z, y, y', w, w', f, g, h, hz, hy, hy', hf, hgr, hzs, hwy, hnwy,
              hw'y, hnw'y, hsumy, hh, hg, hv⟩ := hv
            apply (EReal.eq_bot_iff_forall_lt _).mpr
            intro A
            rcases hneg with hν | hη
            · let T : ℝ := (max (v - A) 0 + 1) / (-ν)
              have hT : 0 ≤ T := div_nonneg (by positivity) (by linarith)
              let v' : ℝ := ν * (f + T) + η * r + ∑ γ, ∑ i, z γ i
              have hv' : v' ∈ lcxDualValues Ξ ck x s ν η := by
                refine ⟨r, z, y, y', w, w', f + T, g, h, hz, hy, hy', add_nonneg hf hT,
                  hgr, hzs, hwy, hnwy, hw'y, hnw'y, ?_, hh, hg, rfl⟩
                linarith
              have he : ν * T = -(max (v - A) 0 + 1) := by
                dsimp [T]
                field_simp [hν.ne] <;> ring
              have hv'A : v' < A := by dsimp [v']; nlinarith [le_max_left (v - A) 0]
              exact (show lcxCprime Ξ ck x s ν η ≤ (v' : EReal) from
                sInf_le ⟨v', hv', rfl⟩).trans_lt (EReal.coe_lt_coe_iff.mpr hv'A)
            · let T : ℝ := (max (v - A) 0 + 1) / (-η)
              have hT : 0 ≤ T := div_nonneg (by positivity) (by linarith)
              let v' : ℝ := ν * f + η * (r + T) + ∑ γ, ∑ i, z γ i
              have hv' : v' ∈ lcxDualValues Ξ ck x s ν η := by
                refine ⟨r + T, z, y, y', w, w', f, g, h, hz, hy, hy', hf,
                  ?_, hzs, hwy, hnwy, hw'y, hnw'y, hsumy, hh, hg, rfl⟩
                intro k
                linarith [hgr k]
              have he : η * T = -(max (v - A) 0 + 1) := by
                dsimp [T]
                field_simp [hη.ne] <;> ring
              have hv'A : v' < A := by dsimp [v']; nlinarith [le_max_left (v - A) 0]
              exact (show lcxCprime Ξ ck x s ν η ≤ (v' : EReal) from
                sInf_le ⟨v', hv', rfl⟩).trans_lt (EReal.coe_lt_coe_iff.mpr hv'A)
          have hmeanLower : ∀ ν η : ℝ, 0 ≤ ν → 0 ≤ η → η ≤ 1 →
              ((η * B : ℝ) : EReal) ≤ lcxCprime Ξ ck x s ν η := by
            intro ν η hν hη hη1
            apply le_sInf
            rintro _ ⟨v, hv, rfl⟩
            obtain ⟨f, r, Z, hf, hZ, hB, hv, hparam⟩ := hbase ν η v hv
            apply EReal.coe_le_coe
            nlinarith [mul_nonneg hν hf, mul_nonneg hη (sub_nonneg.mpr hB),
              mul_nonneg (sub_nonneg.mpr hη1) hZ]
          have hvalConc : ∀ (ν₀ η₀ ν₁ η₁ t d₀ d₁ : ℝ), 0 ≤ t → t ≤ 1 →
              (d₀ : EReal) ≤ lcxCprime Ξ ck x s ν₀ η₀ →
              (d₁ : EReal) ≤ lcxCprime Ξ ck x s ν₁ η₁ →
              (((1 - t) * d₀ + t * d₁ : ℝ) : EReal) ≤
                lcxCprime Ξ ck x s ((1 - t) * ν₀ + t * ν₁) ((1 - t) * η₀ + t * η₁) := by
            intro ν₀ η₀ ν₁ η₁ t d₀ d₁ ht ht1 hd₀ hd₁
            apply le_sInf
            rintro _ ⟨v, hv, rfl⟩
            obtain ⟨f, r, Z, hf, hZ, hB, hv, hparam⟩ :=
              hbase ((1 - t) * ν₀ + t * ν₁) ((1 - t) * η₀ + t * η₁) v hv
            have h₀ : d₀ ≤ ν₀ * f + η₀ * r + Z := EReal.coe_le_coe_iff.mp
              (hd₀.trans (sInf_le ⟨_, hparam ν₀ η₀, rfl⟩))
            have h₁ : d₁ ≤ ν₁ * f + η₁ * r + Z := EReal.coe_le_coe_iff.mp
              (hd₁.trans (sInf_le ⟨_, hparam ν₁ η₁, rfl⟩))
            apply EReal.coe_le_coe
            nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr h₀),
              mul_nonneg ht (sub_nonneg.mpr h₁)]
          have hlower : 0 < QC → 0 < QR → ∀ ξ₀ ∈ Ξ, ξ₀ ≠ 0 →
              lcxCprime Ξ ck x s (QC - (‖ξ₀‖ + 1) / ‖ξ₀‖ ^ 2 * M) (1 - M / ‖ξ₀‖ ^ 2) +
                ((M * c x ξ₀ / ‖ξ₀‖ ^ 2 : ℝ) : EReal) ≤
              worstCase (lcxRegion QC QR s) (fun ξ : ↥Ξ => c x ξ) := by
            intro hQC hQR ξ₀ hξ₀ hξ₀0
            rcases hsetup hQC hQR with ht | ⟨W, hW, hne⟩
            · rw [ht]; exact le_top
            let R : ℝ := ‖ξ₀‖
            let m : ℝ := M / R ^ 2
            let ν : ℝ := QC - m * (R + 1)
            let η : ℝ := 1 - m
            have hR : 0 < R ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hξ₀0)
            have hM : 0 ≤ M := le_max_right _ _
            have hm : 0 ≤ m := div_nonneg hM hR.le
            have hmR : m * R ^ 2 = M := div_mul_cancel₀ M hR.ne'
            have hνeq : QC - (‖ξ₀‖ + 1) / ‖ξ₀‖ ^ 2 * M = ν := by dsimp [ν, m, R]; ring
            have hceq : M * c x ξ₀ / ‖ξ₀‖ ^ 2 = m * c x ξ₀ := by dsimp [m, R]; ring
            rw [hνeq, hceq]
            change lcxCprime Ξ ck x s ν η + ((m * c x ξ₀ : ℝ) : EReal) ≤ _
            by_cases hneg : ν < 0 ∨ η < 0
            · rw [hbotCoeff ν η (hne ν η) hneg]
              simp
            have hν : 0 ≤ ν := le_of_not_gt (fun h => hneg (Or.inl h))
            have hη : 0 ≤ η := le_of_not_gt (fun h => hneg (Or.inr h))
            have hη1 : η ≤ 1 := by dsimp [η]; linarith
            by_cases hDbot : lcxCprime Ξ ck x s ν η = ⊥
            · rw [hDbot]; simp
            obtain ⟨v₀, hv₀⟩ := hne ν η
            have hDtop : lcxCprime Ξ ck x s ν η ≠ ⊤ := ne_of_lt
              ((show lcxCprime Ξ ck x s ν η ≤ (v₀ : EReal) from sInf_le ⟨v₀, hv₀, rfl⟩).trans_lt (EReal.coe_lt_top _))
            let d₀ : ℝ := (lcxCprime Ξ ck x s ν η).toReal
            have hd₀ : (d₀ : EReal) = lcxCprime Ξ ck x s ν η := EReal.coe_toReal hDtop hDbot
            have hB : (B : EReal) ≤ lcxCprime Ξ ck x s (QC / 2) 1 := by
              simpa using hmeanLower (QC / 2) 1 (by linarith) zero_le_one le_rfl
            have htineq : ∀ t : ℝ, 0 < t → t < 1 →
                (1 - t) * (d₀ + m * c x ξ₀) + t * B - (t * M / QR) * (W - B) ≤ W := by
              intro t ht ht1
              let νt := (1 - t) * ν + t * (QC / 2)
              let ηt := (1 - t) * η + t
              let mt := (1 - t) * m
              let θ := t * M / (QR + t * M)
              have hden : 0 < QR + t * M := by nlinarith
              have hθ : 0 ≤ θ := div_nonneg (mul_nonneg ht.le hM) hden.le
              have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
              have hmt : 0 ≤ mt := mul_nonneg (by linarith) hm
              have hνt : 0 < νt := by dsimp [νt]; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t) hν]
              have hηt : 0 < ηt := by dsimp [ηt]; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t) hη]
              have hηt1 : ηt ≤ 1 := by dsimp [ηt]; nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t) (sub_nonneg.mpr hη1)]
              have hmass : ηt + mt = 1 := by dsimp [ηt, mt, η]; ring
              have hbud₀ : νt + mt * (‖ξ₀‖ + 1) ≤ QC := by
                dsimp [νt, mt, ν, R]
                nlinarith [mul_pos ht hQC]
              have hbud : (1 - θ) * (νt + mt * (‖ξ₀‖ + 1)) ≤ QC := by
                have hz : 0 ≤ νt + mt * (‖ξ₀‖ + 1) := by positivity
                nlinarith [mul_nonneg hθ hz]
              have hmom : empSecondMoment s - QR ≤ (1 - θ) * mt * ‖ξ₀‖ ^ 2 + θ * empSecondMoment s := by
                rcases max_choice (empSecondMoment s - QR) 0 with he | he
                · have hME : empSecondMoment s - QR = M := he.symm
                  have heq : (1 - θ) * mt * R ^ 2 + θ * empSecondMoment s = M := by
                    dsimp [θ, mt]
                    field_simp [hden.ne']
                    linear_combination QR * (1 - t) * hmR + t * M * hME
                  simpa [R, hME] using heq.ge
                · have hME : M = 0 := he
                  have hz : empSecondMoment s - QR ≤ 0 := by
                    have hz : empSecondMoment s - QR ≤ M := le_max_left _ _
                    rw [hME] at hz
                    exact hz
                  exact hz.trans (add_nonneg (mul_nonneg (mul_nonneg (by linarith) hmt) (sq_nonneg _)) (mul_nonneg hθ hE))
              let Wt : ℝ := W - mt * c x ξ₀ + (t * M / QR) * (W - B)
              have hc : ∀ u v, (u, v) ∈ C ηt → u ∈ V νt → v ≤ Wt := by
                intro u v hv hu
                have hh := hprimal νt ηt mt θ ξ₀ hξ₀ hνt.le hmt hmass hθ hθ1.le hbud hmom u v hv hu
                rw [← hW] at hh
                have hh' := EReal.coe_le_coe_iff.mp hh
                have heq : (1 - θ) * (Wt + mt * c x ξ₀) + θ * B = W := by
                  dsimp [Wt, θ]
                  field_simp [hden.ne', hQR.ne'] <;> ring
                have hpos : 0 < 1 - θ := by linarith
                nlinarith
              obtain ⟨vt, hvt, hvtW⟩ := hdualcore νt ηt Wt hνt hηt hηt1 hc
              have hh := hvalConc ν η (QC / 2) 1 t d₀ B ht.le ht1.le hd₀.le hB
              simp only [mul_one] at hh
              have hh' : (1 - t) * d₀ + t * B ≤ vt := EReal.coe_le_coe_iff.mp
                (hh.trans (show lcxCprime Ξ ck x s νt ηt ≤ (vt : EReal) from sInf_le ⟨vt, hvt, rfl⟩))
              dsimp [Wt, mt] at hvtW
              nlinarith
            rw [← hd₀, ← hW, ← EReal.coe_add]
            apply EReal.coe_le_coe
            have hlim : Tendsto (fun t : ℝ => (1 - t) * (d₀ + m * c x ξ₀) + t * B - (t * M / QR) * (W - B))
                (𝓝[>] 0) (𝓝 (d₀ + m * c x ξ₀)) := by
              have hc : Continuous (fun t : ℝ => (1 - t) * (d₀ + m * c x ξ₀) + t * B - (t * M / QR) * (W - B)) := by fun_prop
              simpa using hc.continuousAt.tendsto.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from inf_le_left)
            apply le_of_tendsto hlim
            filter_upwards [self_mem_nhdsWithin, Filter.Eventually.filter_mono inf_le_left
              (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht1
            exact htineq t ht ht1
          have hcoeff : ∀ (lam η d₀ : ℝ), 0 ≤ lam → lam ≤ η → η ≤ 1 →
              (d₀ : EReal) ≤ lcxCprime Ξ ck x s QC 1 →
              ((lam * d₀ + (η - lam) * B : ℝ) : EReal) ≤ lcxCprime Ξ ck x s (lam * QC) η := by
            intro lam η d₀ hlam hlamη hη1 hd₀
            apply le_sInf
            rintro _ ⟨v, hv, rfl⟩
            obtain ⟨f, r, Z, hf, hZ, hB, hv, hparam⟩ := hbase (lam * QC) η v hv
            have hh : d₀ ≤ QC * f + r + Z := by
              have hh := hd₀.trans (show lcxCprime Ξ ck x s QC 1 ≤
                ((QC * f + 1 * r + Z : ℝ) : EReal) from sInf_le ⟨_, hparam QC 1, rfl⟩)
              simpa using EReal.coe_le_coe_iff.mp hh
            apply EReal.coe_le_coe
            nlinarith [mul_nonneg hlam (sub_nonneg.mpr hh),
              mul_nonneg (sub_nonneg.mpr hlamη) (sub_nonneg.mpr hB),
              mul_nonneg (sub_nonneg.mpr hη1) hZ]
          refine ⟨hupper, hlower, ?_⟩
          intro hQC hQR hseq
          rcases hsetup hQC hQR with ht | ⟨W, hW, hne⟩
          · exact le_antisymm hupper (by rw [ht]; exact le_top)
          apply le_antisymm hupper
          by_cases hDbot : lcxCprime Ξ ck x s QC 1 = ⊥
          · rw [hDbot]; exact bot_le
          obtain ⟨v₀, hv₀⟩ := hne QC 1
          have hDtop : lcxCprime Ξ ck x s QC 1 ≠ ⊤ := ne_of_lt
            ((show lcxCprime Ξ ck x s QC 1 ≤ (v₀ : EReal) from sInf_le ⟨v₀, hv₀, rfl⟩).trans_lt (EReal.coe_lt_top _))
          let D : ℝ := (lcxCprime Ξ ck x s QC 1).toReal
          have hD : (D : EReal) = lcxCprime Ξ ck x s QC 1 := EReal.coe_toReal hDtop hDbot
          rw [← hD, ← hW]
          apply EReal.coe_le_coe
          obtain ⟨ξs, hξs, hnorm, hfreq⟩ := hseq
          let R : ℕ → ℝ := fun i => ‖ξs i‖
          let μ : ℕ → ℝ := fun i => M / (R i) ^ 2
          let Λ : ℕ → ℝ := fun i => 1 - μ i * (R i + 1) / QC
          let H : ℕ → ℝ := fun i => 1 - μ i
          have hM : 0 ≤ M := le_max_right _ _
          have hInv : Tendsto (fun i => (R i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hnorm
          have hμ : Tendsto μ atTop (𝓝 0) := by
            have hh := (hInv.pow 2).const_mul M
            simpa [μ, div_eq_mul_inv, inv_pow] using hh
          have hΛ : Tendsto Λ atTop (𝓝 1) := by
            have hh := (hInv.add (hInv.pow 2)).const_mul (M / QC)
            have he : Λ = fun i => 1 - (M / QC) * ((R i)⁻¹ + ((R i)⁻¹) ^ 2) := by
              funext i
              dsimp [Λ, μ]
              by_cases hz : R i = 0
              · simp [hz]
              · field_simp [hz, hQC.ne'] <;> ring
            rw [he]
            simpa using tendsto_const_nhds.sub hh
          have hH : Tendsto H atTop (𝓝 1) := by simpa [H] using tendsto_const_nhds.sub hμ
          have hbaseLim : Tendsto (fun i => Λ i * D + (H i - Λ i) * B) atTop (𝓝 D) := by
            simpa using (hΛ.mul_const D).add ((hH.sub hΛ).mul_const B)
          apply le_of_forall_pos_le_add
          intro ε hε
          let δ : ℝ := ε / (2 * (M + 1))
          have hδ : 0 < δ := div_pos hε (by nlinarith)
          have hδeq : δ * (M + 1) = ε / 2 := by
            dsimp [δ]
            field_simp [ne_of_gt (by linarith : 0 < M + 1)] <;> ring
          have hδM : M * δ ≤ ε / 2 := by nlinarith
          have hevent : ∀ᶠ i in atTop, D - ε / 2 < Λ i * D + (H i - Λ i) * B ∧
              0 < Λ i ∧ max QC 1 < R i := by
            filter_upwards [(tendsto_order.mp hbaseLim).1 (D - ε / 2) (by linarith),
              (tendsto_order.mp hΛ).1 0 zero_lt_one, (tendsto_atTop.mp hnorm) (max QC 1 + 1)] with i h₁ h₂ h₃
            exact ⟨h₁, h₂, by dsimp [R]; linarith⟩
          obtain ⟨i, hci, hb, hΛi, hRi⟩ := ((hfreq δ hδ).and_eventually hevent).exists
          have hRpos : 0 < R i := by linarith [le_max_right QC 1]
          have hR0 : ξs i ≠ 0 := by intro hz; simpa [R, hz] using hRpos
          have hμi : 0 ≤ μ i := div_nonneg hM (sq_nonneg _)
          have hHi : H i ≤ 1 := by dsimp [H]; linarith
          have hΛHi : Λ i ≤ H i := by
            have hRQC : QC ≤ R i + 1 := by linarith [le_max_left QC 1]
            have hh := mul_le_mul_of_nonneg_left hRQC hμi
            have he : (μ i * (R i + 1) / QC) * QC = μ i * (R i + 1) := div_mul_cancel₀ _ hQC.ne'
            dsimp [Λ, H]
            nlinarith
          have hparam : Λ i * QC = QC - (‖ξs i‖ + 1) / ‖ξs i‖ ^ 2 * M := by
            dsimp [Λ, μ, R]
            field_simp [hQC.ne', hRpos.ne'] <;> ring
          have hh := hcoeff (Λ i) (H i) D hΛi.le hΛHi hHi hD.le
          rw [hparam] at hh
          have hl := hlower hQC hQR (ξs i) (hξs i) hR0
          have hfinal : (((Λ i * D + (H i - Λ i) * B) + M * c x (ξs i) / ‖ξs i‖ ^ 2 : ℝ) : EReal) ≤
              worstCase (lcxRegion QC QR s) (fun ξ : ↥Ξ => c x ξ) := by
            rw [EReal.coe_add]
            exact (add_le_add hh le_rfl).trans hl
          rw [← hW] at hfinal
          have hf := EReal.coe_le_coe_iff.mp hfinal
          have hcost : -ε / 2 ≤ M * c x (ξs i) / ‖ξs i‖ ^ 2 := by
            have hh := mul_le_mul_of_nonneg_left hci hM
            change M * (-δ) ≤ M * (c x (ξs i) / ‖ξs i‖ ^ 2) at hh
            have he : M * (c x (ξs i) / ‖ξs i‖ ^ 2) = M * c x (ξs i) / ‖ξs i‖ ^ 2 := by ring
            rw [he] at hh
            nlinarith
          nlinarith
