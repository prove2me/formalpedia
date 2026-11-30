-- Prove2me | solution 1 for RobustSAA.Discrete.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:18:58.855741+00:00
-- url     : https://prove2.me/submissions/bdc07dbe-6b17-4325-ac59-e9d1245df0b4

import Mathlib
import Definitions.hex_c6.hex_dd.Def_RobustSAA_Convergence_Setting

open RobustSAA

open MeasureTheory Filter Topology RobustSAA.Convergence

theorem solution {d dx : ℕ} (Ξ : Set (Pt d)) (hΞ : IsClosed Ξ) (X : Set (Pt dx))
    (hX : IsClosed X) (c : Pt dx → ↥Ξ → ℝ) (hmeas : ∀ x, Measurable (c x))
    (𝓕 : Set (ProbabilityMeasure ↥Ξ)) (h𝓕 : 𝓕.Nonempty)
    (hx₀ : ∃ x₀ ∈ X, worstCase 𝓕 (c x₀) < ⊤) (hequi : Assumption1 X c) :
    (IsCompact X →
      ∃ xbar ∈ X, worstCase 𝓕 (c xbar) = ⨅ x ∈ X, worstCase 𝓕 (c x) ∧
        (⨅ x ∈ X, worstCase 𝓕 (c x)) ≠ ⊤ ∧ (⨅ x ∈ X, worstCase 𝓕 (c x)) ≠ ⊥) ∧
    ((∀ ξ : ↥Ξ, Tendsto (fun x => c x ξ) (Bornology.cobounded (Pt dx)) atTop) →
      (∃ F₀ ∈ 𝓕, ∃ g : ↥Ξ → ℝ, Integrable g (F₀ : Measure ↥Ξ) ∧ ∀ x ∈ X, ∀ ξ, g ξ ≤ c x ξ) →
      ∃ xbar ∈ X, worstCase 𝓕 (c xbar) = ⨅ x ∈ X, worstCase 𝓕 (c x) ∧
        (⨅ x ∈ X, worstCase 𝓕 (c x)) ≠ ⊤ ∧ (⨅ x ∈ X, worstCase 𝓕 (c x)) ≠ ⊥) := by
          classical
          set W : Pt dx → EReal := fun x => worstCase 𝓕 (c x) with hW
          have hequi' : ∀ x, ∀ ε > 0, ∀ᶠ x' in 𝓝 x, ∀ ξ, dist (c x ξ) (c x' ξ) < ε := by
            intro x
            have h1 : EquicontinuousAt (fun ξ : ↥Ξ => fun x : Pt dx => c x ξ) x :=
              (equicontinuousOn_univ _).mp hequi x
            exact Metric.equicontinuousAt_iff_right.mp h1
          have hle_W : ∀ x, ∀ G ∈ 𝓕, expect G (c x) ≤ W x := fun x G hG =>
            le_iSup₂ (f := fun G (_ : G ∈ 𝓕) => expect G (c x)) G hG
          have hnotbot : ∀ x, W x ≠ ⊥ := by
            intro x h
            obtain ⟨G, hG⟩ := h𝓕
            have h2 := hle_W x G hG
            rw [h] at h2
            have h3 : expect G (c x) = ⊥ := le_bot_iff.mp h2
            unfold expect at h3
            split_ifs at h3 <;> simp at h3
          have hK : ∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ x' in 𝓝 x, ∀ r : ℝ, (r : EReal) < W x →
              ((r - ε : ℝ) : EReal) < W x' := by
            intro x ε hε
            filter_upwards [hequi' x ε hε] with x' hx' r hr
            obtain ⟨G, hG, hrG⟩ : ∃ G ∈ 𝓕, (r : EReal) < expect G (c x) := by
              simpa [W, worstCase, lt_iSup_iff] using hr
            refine lt_of_lt_of_le ?_ (hle_W x' G hG)
            unfold expect
            split_ifs with hi
            · have hi2 : Integrable (c x) (G : Measure ↥Ξ) := by
                refine Integrable.mono' (hi.norm.add (integrable_const ε)) (hmeas x).aestronglyMeasurable ?_
                refine Filter.Eventually.of_forall (fun ξ => ?_)
                have h4 := hx' ξ
                rw [Real.dist_eq] at h4
                simp only [Pi.add_apply, Real.norm_eq_abs]
                have h5 := abs_sub_abs_le_abs_sub (c x ξ) (c x' ξ)
                linarith
              have hint : (r : EReal) < ((∫ ξ, c x ξ ∂(G : Measure ↥Ξ) : ℝ) : EReal) := by
                unfold expect at hrG; rw [if_pos hi2] at hrG; exact hrG
              have hint' : r < ∫ ξ, c x ξ ∂(G : Measure ↥Ξ) := EReal.coe_lt_coe_iff.mp hint
              have hmono : ∫ ξ, (c x ξ - ε) ∂(G : Measure ↥Ξ) ≤ ∫ ξ, c x' ξ ∂(G : Measure ↥Ξ) := by
                apply integral_mono (hi2.sub (integrable_const ε)) hi
                intro ξ
                have h4 := hx' ξ
                rw [Real.dist_eq, abs_lt] at h4
                simp only [Pi.sub_apply]
                linarith [h4.1, h4.2]
              rw [integral_sub hi2 (integrable_const ε), integral_const] at hmono
              simp at hmono
              exact EReal.coe_lt_coe_iff.mpr (by linarith)
            · exact EReal.coe_lt_top _
          have hlsc : LowerSemicontinuous W := by
            intro x y hy
            obtain ⟨r₁, hy1, hr1⟩ := EReal.exists_between_coe_real hy
            obtain ⟨r₂, hr12, hr2⟩ := EReal.exists_between_coe_real hr1
            have hlt : r₁ < r₂ := EReal.coe_lt_coe_iff.mp hr12
            filter_upwards [hK x (r₂ - r₁) (by linarith)] with x' hx'
            have h6 := hx' r₂ hr2
            rw [show r₂ - (r₂ - r₁) = r₁ by ring] at h6
            exact lt_trans hy1 h6
          have hmin : ∀ K : Set (Pt dx), IsCompact K → K.Nonempty →
              ∃ xbar ∈ K, ∀ x ∈ K, W xbar ≤ W x := by
            intro K hKc hne
            obtain ⟨a, ha, hm⟩ := LowerSemicontinuousOn.exists_isMinOn hne hKc (hlsc.lowerSemicontinuousOn K)
            exact ⟨a, ha, fun x hx => isMinOn_iff.mp hm x hx⟩
          obtain ⟨x₀, hx₀X, hx₀top⟩ := hx₀
          have hfinish : ∀ xbar ∈ X, (∀ x ∈ X, W xbar ≤ W x) →
              (W xbar = ⨅ x ∈ X, W x ∧ (⨅ x ∈ X, W x) ≠ ⊤ ∧ (⨅ x ∈ X, W x) ≠ ⊥) := by
            intro xbar hxbar hle
            have heq : W xbar = ⨅ x ∈ X, W x := le_antisymm (le_iInf₂ hle) (iInf₂_le xbar hxbar)
            refine ⟨heq, ?_, ?_⟩
            · rw [← heq]; exact ne_top_of_le_ne_top hx₀top.ne (hle x₀ hx₀X)
            · rw [← heq]; exact hnotbot xbar
          refine ⟨fun hXc => ?_, ?_⟩
          · obtain ⟨xbar, hxbar, hle⟩ := hmin X hXc ⟨x₀, hx₀X⟩
            exact ⟨xbar, hxbar, hfinish xbar hxbar hle⟩
          rintro hcoer ⟨F₀, hF₀, g, hg, hgle⟩
          have hbdd : ∃ R : ℝ, ∀ x ∈ X, W x ≤ W x₀ → ‖x‖ ≤ R := by
            by_contra hcon
            push Not at hcon
            choose xs hxsX hxsW hxsR using fun n : ℕ => hcon n
            have htend : Tendsto xs atTop (Bornology.cobounded (Pt dx)) := by
              rw [← tendsto_norm_atTop_iff_cobounded]
              exact tendsto_atTop_mono (fun n => (hxsR n).le) tendsto_natCast_atTop_atTop
            set M := (W x₀).toReal with hM
            have hWM : W x₀ = (M : EReal) := (EReal.coe_toReal hx₀top.ne (hnotbot x₀)).symm
            have hint : ∀ n, Integrable (c (xs n)) (F₀ : Measure ↥Ξ) ∧
                ∫ ξ, c (xs n) ξ ∂(F₀ : Measure ↥Ξ) ≤ M := by
              intro n
              have h1 : expect F₀ (c (xs n)) ≤ (M : EReal) := by
                rw [← hWM]; exact le_trans (hle_W _ F₀ hF₀) (hxsW n)
              unfold expect at h1
              split_ifs at h1 with hi
              · exact ⟨hi, EReal.coe_le_coe_iff.mp h1⟩
              · exact absurd h1 (by simp)
            set f : ℕ → ↥Ξ → ENNReal := fun n ξ => ENNReal.ofReal (c (xs n) ξ - g ξ) with hf
            have hfmeas : ∀ n, AEMeasurable (f n) (F₀ : Measure ↥Ξ) := fun n =>
              (((hint n).1.sub hg).aemeasurable).ennreal_ofReal
            have hfat := lintegral_liminf_le' (u := atTop) hfmeas
            have hlim : ∀ ξ, liminf (fun n => f n ξ) atTop = ⊤ := by
              intro ξ
              apply Tendsto.liminf_eq
              apply ENNReal.tendsto_ofReal_atTop.comp
              exact tendsto_atTop_add_const_right _ (-g ξ) ((hcoer ξ).comp htend)
            have hlhs : ∫⁻ ξ, liminf (fun n => f n ξ) atTop ∂(F₀ : Measure ↥Ξ) = ⊤ := by
              simp_rw [hlim]; simp
            have hrhs : ∀ n, ∫⁻ ξ, f n ξ ∂(F₀ : Measure ↥Ξ) ≤
                ENNReal.ofReal (M - ∫ ξ, g ξ ∂(F₀ : Measure ↥Ξ)) := by
              intro n
              rw [hf]
              dsimp only
              rw [← ofReal_integral_eq_lintegral_ofReal (f := fun ξ => c (xs n) ξ - g ξ) ((hint n).1.sub hg) ?_]
              · apply ENNReal.ofReal_le_ofReal
                rw [integral_sub (hint n).1 hg]
                linarith [(hint n).2]
              · exact Filter.Eventually.of_forall (fun ξ => by
                  simp only [Pi.zero_apply, Pi.sub_apply, sub_nonneg]; exact hgle _ (hxsX n) ξ)
            have hli : liminf (fun n => ∫⁻ ξ, f n ξ ∂(F₀ : Measure ↥Ξ)) atTop ≤
                ENNReal.ofReal (M - ∫ ξ, g ξ ∂(F₀ : Measure ↥Ξ)) :=
              liminf_le_of_frequently_le' (Frequently.of_forall hrhs)
            rw [hlhs] at hfat
            exact ENNReal.ofReal_ne_top (top_le_iff.mp (hfat.trans hli))
          obtain ⟨R, hR⟩ := hbdd
          set K := X ∩ Metric.closedBall (0 : Pt dx) R with hKdef
          have hKc : IsCompact K := (isCompact_closedBall 0 R).inter_left hX
          have hx₀K : x₀ ∈ K := ⟨hx₀X, mem_closedBall_zero_iff.mpr (hR x₀ hx₀X le_rfl)⟩
          obtain ⟨xbar, hxbarK, hle⟩ := hmin K hKc ⟨x₀, hx₀K⟩
          refine ⟨xbar, hxbarK.1, hfinish xbar hxbarK.1 (fun x hx => ?_)⟩
          by_cases hxW : W x ≤ W x₀
          · exact hle x ⟨hx, mem_closedBall_zero_iff.mpr (hR x hx hxW)⟩
          · exact (hle x₀ hx₀K).trans (le_of_not_ge hxW)
