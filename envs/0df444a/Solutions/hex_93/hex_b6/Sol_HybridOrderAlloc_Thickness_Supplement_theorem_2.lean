-- Prove2me | solution 1 for HybridOrderAlloc.Thickness.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:13:44.286044+00:00
-- url     : https://prove2.me/submissions/4ad15f1d-935d-4658-b3d7-23294a02ad90

import Mathlib
import Definitions.hex_e7.hex_8e.Def_HybridOrderAlloc_Thickness_Model
import Definitions.hex_53.hex_35.Def_HybridOrderAlloc_Thickness_Supplement_StaticPolicy

open HybridOrderAlloc
open HybridOrderAlloc.Thickness
open HybridOrderAlloc.Thickness.Supplement

/-- **Theorem 2**, p. 21 (He & Goh, SSRN 3537700). For every period `t ∈ {1, …, T}`, every state
`(M, D)` with `M > 0`, `D > 0`, and every optimal decision `y` of (5) in period `t` at `(M, D)`
(a maximizer over `0 ≤ y ≤ D` of the objective of (5) with continuation `V_{t+1}`):
(a) in `R₁`, `y ≤ y^static(M, D)`; (b) in `R₂`, `y ≥ y^static(M, D)`.
Standing assumptions of §3, with the base mission's disclosed additions `r ≥ 0`, `T ≥ 1` and
`ρ + δRβ > 0`, `θ ≥ 0`, `ϵ ≥ 0` almost surely. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (S : Sys Ω) (hS : S.Standing) :
    ∀ t : ℕ, 1 ≤ t → t ≤ S.T → ∀ M D : ℝ, 0 < M → 0 < D →
      ∀ y : ℝ, y ∈ Set.Icc 0 D → IsMaxOn (S.stage (S.V (t + 1)) M D) (Set.Icc 0 D) y →
        (S.InR1 → y ≤ yStatic S M D) ∧ (S.InR2 → yStatic S M D ≤ y) := by
          set_option maxHeartbeats 10000000 in
          · intro t ht1 htT M D hM hD y hy hmax
            have hprob := hS.isProb
            have hp := hS.p_pos
            have hR : 0 < S.R := lt_of_lt_of_le one_pos hS.one_le_R
            have hgam := hS.gam_nonneg
            have hβ : MeasureTheory.Integrable S.beta S.P := hS.beta_memLp.integrable one_le_two
            have hβ2 : MeasureTheory.Integrable (fun ω => S.beta ω ^ 2) S.P := hS.beta_memLp.integrable_sq
            have hθ : MeasureTheory.Integrable S.theta S.P := hS.theta_memLp.integrable one_le_two
            have hε : MeasureTheory.Integrable S.eps S.P := hS.eps_memLp.integrable one_le_two
            have hdR : 0 ≤ S.delta * S.R := mul_nonneg hS.delta_nonneg hR.le
            have hlinint : ∀ a b c0 : ℝ, ∫ ω, (a + b * S.theta ω + c0 * S.eps ω) ∂S.P
                = a + b * S.muTheta + c0 * ∫ ω, S.eps ω ∂S.P := by
              intro a b c0
              have i1 : MeasureTheory.Integrable (fun ω => a + b * S.theta ω) S.P :=
                (MeasureTheory.integrable_const _).add (hθ.const_mul _)
              rw [MeasureTheory.integral_add i1 (hε.const_mul _), MeasureTheory.integral_add
                (MeasureTheory.integrable_const _) (hθ.const_mul _), MeasureTheory.integral_const_mul,
                MeasureTheory.integral_const_mul, MeasureTheory.integral_const]
              simp [Sys.muTheta]
            have hmu0 : 0 ≤ S.mu := MeasureTheory.integral_nonneg_of_ae hS.beta_nonneg
            have hmuθ : 0 ≤ S.muTheta := hS.muTheta_nonneg
            set m2 := ∫ ω, S.beta ω ^ 2 ∂S.P with hm2def
            have hm2nn : 0 ≤ m2 := MeasureTheory.integral_nonneg (fun ω => sq_nonneg _)
            have hm2 : m2 = S.sigma2 + S.mu ^ 2 := by
              have := ProbabilityTheory.variance_eq_sub hS.beta_memLp
              unfold Sys.sigma2 Sys.mu; rw [this]
              simp only [Pi.pow_apply, hm2def]; ring
            set Ifn : ℝ → ℝ → ℝ := fun M' y => (S.p * y - S.p * S.R * y^2 / M') + (S.p * M' - 2 * S.p * S.R * y) * S.mu
                + (- (S.p * S.R * M')) * m2 with hIfn
            have hIgen : ∀ M' : ℝ, 0 < M' → ∀ y, ∫ ω, S.p * (y + S.beta ω * M') * (1 - S.R * (y + S.beta ω * M') / M') ∂S.P
                = Ifn M' y := by
              intro M' hM' y
              have hQ' : ∀ ω, S.p * (y + S.beta ω * M') * (1 - S.R * (y + S.beta ω * M') / M')
                  = ((S.p * y - S.p * S.R * y^2 / M') + (S.p * M' - 2 * S.p * S.R * y) * S.beta ω)
                    + (- (S.p * S.R * M')) * S.beta ω ^ 2 := by
                intro ω; field_simp; ring
              simp only [hQ']
              have h1 : MeasureTheory.Integrable (fun ω => (S.p * y - S.p * S.R * y^2 / M')
                  + (S.p * M' - 2 * S.p * S.R * y) * S.beta ω) S.P :=
                (MeasureTheory.integrable_const _).add (hβ.const_mul _)
              have h2 : MeasureTheory.Integrable (fun ω => (- (S.p * S.R * M')) * S.beta ω ^ 2) S.P := hβ2.const_mul _
              have h3 : MeasureTheory.Integrable (fun ω => (S.p * M' - 2 * S.p * S.R * y) * S.beta ω) S.P :=
                hβ.const_mul _
              rw [MeasureTheory.integral_add h1 h2, MeasureTheory.integral_add (MeasureTheory.integrable_const _) h3,
                MeasureTheory.integral_const, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
              simp [Sys.mu, hIfn, hm2def]
            have hstEq : ∀ (W : ℝ → ℝ → ℝ) M' D' y', 0 < M' → S.stage W M' D' y' = S.r * (D' - y') + Ifn M' y'
                + S.gam * ∫ ω, W ((S.rho + S.delta * S.R * S.beta ω) * M' + S.delta * S.R * y')
                  (S.eta * D' + S.theta ω * M' + S.eps ω) ∂S.P := by
              intro W M' D' y' hM'
              unfold Sys.stage; rw [hIgen M' hM' y']
            have hstatgen : ∀ M' D' y', 0 < M' → 0 ≤ y' → S.r * (D' - y') + Ifn M' y' ≤
                S.r * D' + M' * (S.p * (S.mu - S.R * m2) + S.p * S.R * max (S.mu0 - S.mu) 0 ^ 2) := by
              intro M' D' y' hM' hy0
              have hr : S.r = S.p - 2 * S.p * S.R * S.mu0 := by unfold Sys.mu0; field_simp; ring
              have hsq : 2 * max (S.mu0 - S.mu) 0 * y' - max (S.mu0 - S.mu) 0 ^ 2 * M' ≤ y' ^ 2 / M' := by
                rw [le_div_iff₀ hM']; have := sq_nonneg (y' - max (S.mu0 - S.mu) 0 * M'); linear_combination this
              have hcc : (S.mu0 - S.mu) * y' ≤ max (S.mu0 - S.mu) 0 * y' := mul_le_mul_of_nonneg_right (le_max_left _ _) hy0
              have hpR : 0 < S.p * S.R := mul_pos hp hR
              have h1 := mul_le_mul_of_nonneg_left hsq hpR.le
              have h2 := mul_le_mul_of_nonneg_left hcc (by linarith : (0:ℝ) ≤ 2 * (S.p * S.R))
              have eq : S.r * (D' - y') + Ifn M' y' = S.r * D' + 2 * (S.p * S.R) * ((S.mu0 - S.mu) * y')
                  - S.p * S.R * (y' ^ 2 / M') + M' * (S.p * (S.mu - S.R * m2)) := by
                simp only [hIfn]; rw [hr]; ring
              rw [eq]; linarith
            have key : ∀ y z, (S.r * (D - z) + Ifn M z) - (S.r * (D - y) + Ifn M y)
                = S.p * S.R / M * (z - y) * (2 * ((S.mu0 - S.mu) * M) - z - y) := by
              intro y z; simp only [hIfn]; unfold Sys.mu0; field_simp; ring
            have hIhom : ∀ l M' y', 0 < l → 0 < M' → Ifn (l * M') (l * y') = l * Ifn M' y' := by
              intro l M' y' hl hM'; simp only [hIfn]; field_simp
            have hpΔ : S.p * S.DeltaFin = S.gam * S.r * S.muTheta * ∑' j : ℕ, (S.gam * S.eta) ^ j := by
              unfold Sys.DeltaFin; field_simp
            have hdom : ∀ M' D' y', 0 < M' → 0 ≤ D' → 0 ≤ y' → ∀ᵐ ω ∂S.P,
                0 < (S.rho + S.delta * S.R * S.beta ω) * M' + S.delta * S.R * y' ∧
                0 ≤ S.eta * D' + S.theta ω * M' + S.eps ω := by
              intro M' D' y' hM' hD' hy'
              filter_upwards [hS.growth_pos, hS.theta_nonneg, hS.eps_nonneg] with ω h1 h2 h3
              exact ⟨add_pos_of_pos_of_nonneg (mul_pos h1 hM') (mul_nonneg hdR hy'),
                add_nonneg (add_nonneg (mul_nonneg hS.eta_nonneg hD') (mul_nonneg h2 hM'.le)) h3⟩
            have hXmeas : ∀ M' y', AEMeasurable (fun ω => (S.rho + S.delta * S.R * S.beta ω) * M' + S.delta * S.R * y') S.P := by
              intro M' y'
              have := hS.beta_memLp.aestronglyMeasurable.aemeasurable
              exact ((aemeasurable_const.add (this.const_mul _)).mul_const _).add_const _
            have hYmeas : ∀ M' D', AEMeasurable (fun ω => S.eta * D' + S.theta ω * M' + S.eps ω) S.P := by
              intro M' D'
              have h1 := hS.theta_memLp.aestronglyMeasurable.aemeasurable
              have h2 := hS.eps_memLp.aestronglyMeasurable.aemeasurable
              exact (aemeasurable_const.add (h1.mul_const _)).add h2
            have hXYint : ∀ (a c : ℝ) M' D' y', MeasureTheory.Integrable (fun ω => a * (((S.rho + S.delta * S.R * S.beta ω) * M'
                + S.delta * S.R * y') + (S.eta * D' + S.theta ω * M' + S.eps ω)) + c) S.P := by
              intro a c M' D' y'
              refine (MeasureTheory.Integrable.const_mul ?_ a).add (MeasureTheory.integrable_const c)
              refine (((MeasureTheory.integrable_const _).add (hβ.const_mul _)).mul_const _).add (MeasureTheory.integrable_const _)
                |>.add ?_
              exact ((MeasureTheory.integrable_const _).add (hθ.mul_const _)).add hε
            -- measurability and linear growth of every value function (the remaining infrastructure)
            have hgood : ∀ k : ℕ, (∀ X Y : Ω → ℝ, AEMeasurable X S.P → AEMeasurable Y S.P →
                (∀ᵐ ω ∂S.P, 0 < X ω ∧ 0 ≤ Y ω) → MeasureTheory.AEStronglyMeasurable (fun ω => S.Vto k (X ω) (Y ω)) S.P) ∧
                ∃ a c : ℝ, 0 ≤ a ∧ ∀ M' D', 0 < M' → 0 ≤ D' → |S.Vto k M' D'| ≤ a * (M' + D') + c := by
              have hmeasC : ∀ W : ℝ → ℝ → ℝ, ContinuousOn (fun p : ℝ × ℝ => W p.1 p.2) {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} →
                  ∀ X Y : Ω → ℝ, AEMeasurable X S.P → AEMeasurable Y S.P →
                  (∀ᵐ ω ∂S.P, 0 < X ω ∧ 0 ≤ Y ω) → MeasureTheory.AEStronglyMeasurable (fun ω => W (X ω) (Y ω)) S.P := by
                intro W hW X Y hX hY hU
                classical
                have hUm : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} :=
                  (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le measurable_const measurable_snd)
                have hg := hW.measurable_piecewise (continuousOn_const (c := (0:ℝ))) hUm
                refine (hg.comp_aemeasurable (hX.prodMk hY)).aestronglyMeasurable.congr ?_
                filter_upwards [hU] with ω h
                simp only [Function.comp_apply]
                rw [Set.piecewise_eq_of_mem _ _ _ (show (X ω, Y ω) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} from h)]
              have hlin4 : ∀ c0 c1 c2 c3 : ℝ, ∫ ω, (c0 + c1 * S.beta ω + c2 * S.theta ω + c3 * S.eps ω) ∂S.P
                  = c0 + c1 * S.mu + c2 * S.muTheta + c3 * ∫ ω, S.eps ω ∂S.P := by
                intro c0 c1 c2 c3
                have i1 : MeasureTheory.Integrable (fun ω => c0 + c1 * S.beta ω) S.P :=
                  (MeasureTheory.integrable_const _).add (hβ.const_mul _)
                have i2 : MeasureTheory.Integrable (fun ω => c0 + c1 * S.beta ω + c2 * S.theta ω) S.P :=
                  i1.add (hθ.const_mul _)
                rw [MeasureTheory.integral_add i2 (hε.const_mul _), MeasureTheory.integral_add i1 (hθ.const_mul _),
                  MeasureTheory.integral_add (MeasureTheory.integrable_const _) (hβ.const_mul _),
                  MeasureTheory.integral_const, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
                  MeasureTheory.integral_const_mul]
                simp [Sys.mu, Sys.muTheta]
              have hXYval : ∀ a c M' D' y', ∫ ω, (a * (((S.rho + S.delta * S.R * S.beta ω) * M'
                  + S.delta * S.R * y') + (S.eta * D' + S.theta ω * M' + S.eps ω)) + c) ∂S.P
                  = (a * (S.rho * M' + S.delta * S.R * y' + S.eta * D') + c) + (a * (S.delta * S.R) * M') * S.mu
                    + (a * M') * S.muTheta + a * ∫ ω, S.eps ω ∂S.P := by
                intro a c M' D' y'
                rw [← hlin4]
                congr 1; funext ω; ring
              have hlinb : ∀ α β γ0 M' D' : ℝ, 0 ≤ M' → 0 ≤ D' → α * M' + β * D' + γ0 ≤ (|α| + |β|) * (M' + D') + |γ0| := by
                intro α β γ0 M' D' hM' hD'
                have i1 := mul_le_mul_of_nonneg_right (le_abs_self α) hM'
                have i2 := mul_le_mul_of_nonneg_right (le_abs_self β) hD'
                have i3 := mul_nonneg (abs_nonneg α) hD'
                have i4 := mul_nonneg (abs_nonneg β) hM'
                have i5 := le_abs_self γ0
                linarith only [i1, i2, i3, i4, i5]
              have hstrong : ∀ k : ℕ, ContinuousOn (fun p : ℝ × ℝ => S.Vto k p.1 p.2) {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} ∧
                  ∃ a c : ℝ, 0 ≤ a ∧ ∀ M' D', 0 < M' → 0 ≤ D' → |S.Vto k M' D'| ≤ a * (M' + D') + c := by
                intro k
                induction k with
                | zero =>
                  refine ⟨continuousOn_const (c := (0:ℝ)), 0, 0, le_refl _, fun M' D' _ _ => ?_⟩
                  simp [Sys.Vto]
                | succ k ih =>
                  obtain ⟨hC, a, c, ha, hb⟩ := ih
                  have hmk := hmeasC _ hC
                  have hintk : ∀ M' D' y', 0 < M' → 0 ≤ D' → 0 ≤ y' → MeasureTheory.Integrable (fun ω =>
                      S.Vto k ((S.rho + S.delta * S.R * S.beta ω) * M' + S.delta * S.R * y')
                        (S.eta * D' + S.theta ω * M' + S.eps ω)) S.P := by
                    intro M' D' y' hM' hD' hy'
                    refine MeasureTheory.Integrable.mono' (hXYint a c M' D' y')
                      (hmk _ _ (hXmeas M' y') (hYmeas M' D') (hdom M' D' y' hM' hD' hy')) ?_
                    filter_upwards [hdom M' D' y' hM' hD' hy'] with ω h
                    rw [Real.norm_eq_abs]; exact hb _ _ h.1 h.2
                  have hup : ∀ M' D', 0 < M' → 0 ≤ D' → ∀ y' ∈ Set.Icc 0 D', S.stage (S.Vto k) M' D' y' ≤
                      S.r * D' + (S.p * D' + S.p * M' * S.mu) + S.gam * ∫ ω, (a * (((S.rho + S.delta * S.R * S.beta ω) * M'
                        + S.delta * S.R * D') + (S.eta * D' + S.theta ω * M' + S.eps ω)) + c) ∂S.P := by
                    intro M' D' hM' hD' y' hy'
                    rw [hstEq _ M' D' y' hM']
                    have h1 : S.r * (D' - y') ≤ S.r * D' := by
                      have := mul_nonneg hS.r_nonneg hy'.1; linear_combination this
                    have h2 : Ifn M' y' ≤ S.p * D' + S.p * M' * S.mu := by
                      simp only [hIfn]
                      have i1 : 0 ≤ S.p * S.R * y' ^ 2 / M' := div_nonneg (mul_nonneg (mul_nonneg hp.le hR.le) (sq_nonneg _)) hM'.le
                      have i2 : 0 ≤ S.p * S.R * M' * m2 := mul_nonneg (mul_nonneg (mul_nonneg hp.le hR.le) hM'.le) hm2nn
                      have i3 := mul_nonneg (mul_nonneg hp.le hR.le) (mul_nonneg hy'.1 hmu0)
                      have i4 := mul_le_mul_of_nonneg_left hy'.2 hp.le
                      linarith only [i1, i2, i3, i4]
                    have h3 : (∫ ω, S.Vto k ((S.rho + S.delta * S.R * S.beta ω) * M' + S.delta * S.R * y')
                        (S.eta * D' + S.theta ω * M' + S.eps ω) ∂S.P) ≤ ∫ ω, (a * (((S.rho + S.delta * S.R * S.beta ω) * M'
                      + S.delta * S.R * D') + (S.eta * D' + S.theta ω * M' + S.eps ω)) + c) ∂S.P := by
                      apply MeasureTheory.integral_mono_ae (hintk M' D' y' hM' hD' hy'.1) (hXYint a c M' D' D')
                      filter_upwards [hdom M' D' y' hM' hD' hy'.1] with ω h
                      have j1 := le_trans (le_abs_self _) (hb _ _ h.1 h.2)
                      have j2 : a * (S.delta * S.R * y') ≤ a * (S.delta * S.R * D') :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy'.2 hdR) ha
                      linarith only [j1, j2]
                    linarith only [h1, h2, mul_le_mul_of_nonneg_left h3 hgam]
                  have hbddk : ∀ M' D', 0 < M' → 0 ≤ D' → BddAbove (S.stage (S.Vto k) M' D' '' Set.Icc 0 D') := by
                    intro M' D' hM' hD'
                    refine ⟨S.r * D' + (S.p * D' + S.p * M' * S.mu) + S.gam * ∫ ω, (a * (((S.rho + S.delta * S.R * S.beta ω) * M'
                        + S.delta * S.R * D') + (S.eta * D' + S.theta ω * M' + S.eps ω)) + c) ∂S.P, ?_⟩
                    rintro _ ⟨y', hy', rfl⟩
                    exact hup M' D' hM' hD' y' hy'
                  have hcont : ContinuousOn (fun p : ℝ × ℝ => S.Vto (k+1) p.1 p.2) {p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} := by
                    have hUx : ∀ x : ↥{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2}, 0 < x.1.1 ∧ 0 ≤ x.1.2 := fun x => x.2
                    have hcl0 : ∀ u : ℝ, 0 ≤ max 0 (min 1 u) := fun u => le_max_left _ _
                    have hcl1 : ∀ u : ℝ, max 0 (min 1 u) ≤ 1 := fun u => max_le zero_le_one (min_le_left _ _)
                    have hclI : ∀ u ∈ Set.Icc (0:ℝ) 1, max 0 (min 1 u) = u := fun u hu => by
                      rw [min_eq_right hu.2, max_eq_right hu.1]
                    have hclc : Continuous (fun u : ℝ => max 0 (min 1 u)) :=
                      continuous_const.max (continuous_const.min continuous_id)
                    have hMc : Continuous (fun x : ↥{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} × ℝ => x.1.1.1) :=
                      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
                    have hDc : Continuous (fun x : ↥{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} × ℝ => x.1.1.2) :=
                      continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
                    have hyc : Continuous (fun x : ↥{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} × ℝ => max 0 (min 1 x.2) * x.1.1.2) :=
                      (hclc.comp continuous_snd).mul hDc
                    have hy0 : ∀ x : ↥{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} × ℝ, 0 ≤ max 0 (min 1 x.2) * x.1.1.2 :=
                      fun x => mul_nonneg (hcl0 _) (hUx x.1).2
                    have hyD : ∀ x : ↥{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} × ℝ, max 0 (min 1 x.2) * x.1.1.2 ≤ x.1.1.2 :=
                      fun x => mul_le_of_le_one_left (hUx x.1).2 (hcl1 _)
                    have hIc : Continuous (fun x : ↥{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} × ℝ =>
                        Ifn x.1.1.1 (max 0 (min 1 x.2) * x.1.1.2)) := by
                      simp only [hIfn]
                      have hdiv : Continuous (fun x : ↥{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} × ℝ =>
                          S.p * S.R * (max 0 (min 1 x.2) * x.1.1.2) ^ 2 / x.1.1.1) :=
                        (continuous_const.mul (hyc.pow 2)).div hMc (fun x => (hUx x.1).1.ne')
                      exact (((continuous_const.mul hyc).sub hdiv).add (((continuous_const.mul hMc).sub
                        (continuous_const.mul hyc)).mul continuous_const)).add ((continuous_const.mul hMc).neg.mul continuous_const)
                    have hFc : Continuous (fun x : ↥{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} × ℝ => ∫ ω, S.Vto k
                        ((S.rho + S.delta * S.R * S.beta ω) * x.1.1.1 + S.delta * S.R * (max 0 (min 1 x.2) * x.1.1.2))
                        (S.eta * x.1.1.2 + S.theta ω * x.1.1.1 + S.eps ω) ∂S.P) := by
                      rw [continuous_iff_continuousAt]; intro x₀
                      have e1 : ∀ᶠ x in nhds x₀, x.1.1.1 < x₀.1.1.1 + 1 :=
                        hMc.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
                      have e2 : ∀ᶠ x in nhds x₀, x.1.1.2 < x₀.1.1.2 + 1 :=
                        hDc.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
                      refine MeasureTheory.continuousAt_of_dominated ?_ ?_
                        (hXYint a c (x₀.1.1.1 + 1) (x₀.1.1.2 + 1) (x₀.1.1.2 + 1)) ?_
                      · exact Filter.Eventually.of_forall (fun x => hmk _ _ (hXmeas _ _) (hYmeas _ _)
                          (hdom _ _ _ (hUx x.1).1 (hUx x.1).2 (hy0 x)))
                      · filter_upwards [e1, e2] with x hx1 hx2
                        filter_upwards [hdom _ _ _ (hUx x.1).1 (hUx x.1).2 (hy0 x), hS.growth_pos, hS.theta_nonneg] with ω hd hg hθω
                        rw [Real.norm_eq_abs]
                        refine le_trans (hb _ _ hd.1 hd.2) ?_
                        have j1 := mul_le_mul_of_nonneg_left hx1.le hg.le
                        have j2 := mul_le_mul_of_nonneg_left (le_trans (hyD x) hx2.le) hdR
                        have j3 := mul_le_mul_of_nonneg_left hx2.le hS.eta_nonneg
                        have j4 := mul_le_mul_of_nonneg_left hx1.le hθω
                        exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [j1, j2, j3, j4]) ha) le_rfl
                      · filter_upwards [hS.growth_pos, hS.theta_nonneg, hS.eps_nonneg] with ω hg hθω hεω
                        have hpair : Continuous (fun x : ↥{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} × ℝ =>
                            ((S.rho + S.delta * S.R * S.beta ω) * x.1.1.1 + S.delta * S.R * (max 0 (min 1 x.2) * x.1.1.2),
                              S.eta * x.1.1.2 + S.theta ω * x.1.1.1 + S.eps ω)) :=
                          ((continuous_const.mul hMc).add (continuous_const.mul hyc)).prodMk
                            (((continuous_const.mul hDc).add (continuous_const.mul hMc)).add continuous_const)
                        exact (hC.comp_continuous hpair (fun x => ⟨add_pos_of_pos_of_nonneg (mul_pos hg (hUx x.1).1)
                          (mul_nonneg hdR (hy0 x)), add_nonneg (add_nonneg (mul_nonneg hS.eta_nonneg (hUx x.1).2)
                          (mul_nonneg hθω (hUx x.1).1.le)) hεω⟩)).continuousAt
                    rw [continuousOn_iff_continuous_restrict]
                    show Continuous (fun p : ↥{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} => S.Vto (k+1) p.1.1 p.1.2)
                    have heq : (fun p : ↥{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} => S.Vto (k+1) p.1.1 p.1.2)
                        = fun p => sSup ((fun u => S.stage (S.Vto k) p.1.1 p.1.2 (max 0 (min 1 u) * p.1.2)) '' Set.Icc 0 1) := by
                      funext p
                      show sSup (S.stage (S.Vto k) p.1.1 p.1.2 '' Set.Icc 0 p.1.2) = _
                      congr 1
                      ext z; constructor
                      · rintro ⟨y', hy', rfl⟩
                        by_cases hD0 : p.1.2 = 0
                        · refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩
                          have h0 : y' = 0 := le_antisymm (hD0 ▸ hy'.2) hy'.1
                          show S.stage (S.Vto k) p.1.1 p.1.2 (max 0 (min 1 0) * p.1.2) = _
                          rw [hD0, h0, mul_zero]
                        · have hDp : 0 < p.1.2 := lt_of_le_of_ne (hUx p).2 (Ne.symm hD0)
                          have hu : y' / p.1.2 ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hy'.1 hDp.le, (div_le_one hDp).mpr hy'.2⟩
                          refine ⟨y' / p.1.2, hu, ?_⟩
                          show S.stage (S.Vto k) p.1.1 p.1.2 (max 0 (min 1 (y' / p.1.2)) * p.1.2) = _
                          rw [hclI _ hu, div_mul_cancel₀ _ hD0]
                      · rintro ⟨u, hu, rfl⟩
                        exact ⟨_, ⟨mul_nonneg (hcl0 u) (hUx p).2, mul_le_of_le_one_left (hUx p).2 (hcl1 u)⟩, rfl⟩
                    rw [heq]
                    apply isCompact_Icc.continuous_sSup
                    have hst : Continuous (fun x : ↥{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} × ℝ =>
                        S.stage (S.Vto k) x.1.1.1 x.1.1.2 (max 0 (min 1 x.2) * x.1.1.2)) := by
                      have hfun : (fun x : ↥{p : ℝ × ℝ | 0 < p.1 ∧ 0 ≤ p.2} × ℝ =>
                          S.stage (S.Vto k) x.1.1.1 x.1.1.2 (max 0 (min 1 x.2) * x.1.1.2)) = fun x =>
                          S.r * (x.1.1.2 - max 0 (min 1 x.2) * x.1.1.2) + Ifn x.1.1.1 (max 0 (min 1 x.2) * x.1.1.2)
                          + S.gam * ∫ ω, S.Vto k ((S.rho + S.delta * S.R * S.beta ω) * x.1.1.1
                            + S.delta * S.R * (max 0 (min 1 x.2) * x.1.1.2))
                            (S.eta * x.1.1.2 + S.theta ω * x.1.1.1 + S.eps ω) ∂S.P := by
                        funext x; exact hstEq _ _ _ _ (hUx x.1).1
                      rw [hfun]
                      exact ((continuous_const.mul (hDc.sub hyc)).add hIc).add (continuous_const.mul hFc)
                    exact hst
                  refine ⟨hcont, (|S.p * S.mu + S.gam * (a * S.rho + a * (S.delta * S.R) * S.mu + a * S.muTheta)|
                    + |S.r + S.p + S.gam * (a * (S.delta * S.R) + a * S.eta)|)
                    + (|S.p * S.R * m2 - S.p * S.mu + S.gam * (a * S.rho + a * (S.delta * S.R) * S.mu + a * S.muTheta)|
                    + |-S.r + S.gam * (a * S.eta)|),
                    |S.gam * (c + a * ∫ ω, S.eps ω ∂S.P)| + |S.gam * (c + a * ∫ ω, S.eps ω ∂S.P)|, by positivity, ?_⟩
                  intro M' D' hM' hD'
                  have hU : S.Vto (k+1) M' D' ≤ (S.p * S.mu + S.gam * (a * S.rho + a * (S.delta * S.R) * S.mu + a * S.muTheta)) * M'
                      + (S.r + S.p + S.gam * (a * (S.delta * S.R) + a * S.eta)) * D' + S.gam * (c + a * ∫ ω, S.eps ω ∂S.P) := by
                    show sSup (S.stage (S.Vto k) M' D' '' Set.Icc 0 D') ≤ _
                    have hne : (S.stage (S.Vto k) M' D' '' Set.Icc 0 D').Nonempty := ⟨_, 0, ⟨le_refl _, hD'⟩, rfl⟩
                    apply csSup_le hne
                    rintro _ ⟨y', hy', rfl⟩
                    refine le_trans (hup M' D' hM' hD' y' hy') (le_of_eq ?_)
                    rw [hXYval]; ring
                  have hL : -S.Vto (k+1) M' D' ≤ (S.p * S.R * m2 - S.p * S.mu + S.gam * (a * S.rho + a * (S.delta * S.R) * S.mu
                      + a * S.muTheta)) * M' + (-S.r + S.gam * (a * S.eta)) * D' + S.gam * (c + a * ∫ ω, S.eps ω ∂S.P) := by
                    have h0 : S.stage (S.Vto k) M' D' 0 ≤ S.Vto (k+1) M' D' :=
                      le_csSup (hbddk M' D' hM' hD') ⟨0, ⟨le_refl _, hD'⟩, rfl⟩
                    rw [hstEq _ M' D' 0 hM'] at h0
                    have h3 : -(∫ ω, (a * (((S.rho + S.delta * S.R * S.beta ω) * M' + S.delta * S.R * 0)
                        + (S.eta * D' + S.theta ω * M' + S.eps ω)) + c) ∂S.P) ≤ ∫ ω, S.Vto k
                        ((S.rho + S.delta * S.R * S.beta ω) * M' + S.delta * S.R * 0) (S.eta * D' + S.theta ω * M' + S.eps ω) ∂S.P := by
                      rw [← MeasureTheory.integral_neg]
                      apply MeasureTheory.integral_mono_ae (hXYint a c M' D' 0).neg (hintk M' D' 0 hM' hD' le_rfl)
                      filter_upwards [hdom M' D' 0 hM' hD' le_rfl] with ω h
                      have j1 := hb _ _ h.1 h.2
                      have j2 := neg_abs_le (S.Vto k ((S.rho + S.delta * S.R * S.beta ω) * M' + S.delta * S.R * 0)
                        (S.eta * D' + S.theta ω * M' + S.eps ω))
                      show -(a * (((S.rho + S.delta * S.R * S.beta ω) * M' + S.delta * S.R * 0)
                        + (S.eta * D' + S.theta ω * M' + S.eps ω)) + c) ≤ _
                      linarith only [j1, j2]
                    rw [hXYval] at h3
                    have hI0 : Ifn M' 0 = S.p * M' * S.mu - S.p * S.R * M' * m2 := by simp only [hIfn]; ring
                    rw [hI0] at h0
                    have h4 := mul_le_mul_of_nonneg_left h3 hgam
                    linarith only [h0, h4]
                  rw [abs_le]
                  constructor
                  · have hL' := le_trans hL (hlinb _ _ _ M' D' hM'.le hD')
                    have i1 := mul_nonneg (add_nonneg (abs_nonneg (S.p * S.mu + S.gam * (a * S.rho + a * (S.delta * S.R) * S.mu
                      + a * S.muTheta))) (abs_nonneg (S.r + S.p + S.gam * (a * (S.delta * S.R) + a * S.eta)))) (add_nonneg hM'.le hD')
                    have i2 := abs_nonneg (S.gam * (c + a * ∫ ω, S.eps ω ∂S.P))
                    linarith only [hL', i1, i2]
                  · have hU2 := le_trans hU (hlinb _ _ _ M' D' hM'.le hD')
                    have i1 := mul_nonneg (add_nonneg (abs_nonneg (S.p * S.R * m2 - S.p * S.mu + S.gam * (a * S.rho
                      + a * (S.delta * S.R) * S.mu + a * S.muTheta))) (abs_nonneg (-S.r + S.gam * (a * S.eta)))) (add_nonneg hM'.le hD')
                    have i2 := abs_nonneg (S.gam * (c + a * ∫ ω, S.eps ω ∂S.P))
                    linarith only [hU2, i1, i2]
              exact fun k => ⟨hmeasC _ (hstrong k).1, (hstrong k).2⟩
            have hint : ∀ k M' D' y', 0 < M' → 0 ≤ D' → 0 ≤ y' → MeasureTheory.Integrable (fun ω =>
                S.Vto k ((S.rho + S.delta * S.R * S.beta ω) * M' + S.delta * S.R * y')
                  (S.eta * D' + S.theta ω * M' + S.eps ω)) S.P := by
              intro k M' D' y' hM' hD' hy'
              obtain ⟨hmeas, a, c, ha, hb⟩ := hgood k
              refine MeasureTheory.Integrable.mono' (hXYint a c M' D' y')
                (hmeas _ _ (hXmeas M' y') (hYmeas M' D') (hdom M' D' y' hM' hD' hy')) ?_
              filter_upwards [hdom M' D' y' hM' hD' hy'] with ω h
              rw [Real.norm_eq_abs]; exact hb _ _ h.1 h.2
            have hbdd : ∀ k M' D', 0 < M' → 0 ≤ D' → BddAbove (S.stage (S.Vto k) M' D' '' Set.Icc 0 D') := by
              intro k M' D' hM' hD'
              obtain ⟨hmeas, a, c, ha, hb⟩ := hgood k
              refine ⟨S.r * D' + (S.p * D' + S.p * M' * S.mu) + S.gam * ∫ ω, (a * (((S.rho + S.delta * S.R * S.beta ω) * M'
                + S.delta * S.R * D') + (S.eta * D' + S.theta ω * M' + S.eps ω)) + c) ∂S.P, ?_⟩
              rintro _ ⟨y', hy', rfl⟩
              rw [hstEq _ M' D' y' hM']
              have h1 : S.r * (D' - y') ≤ S.r * D' := by
                have := mul_nonneg hS.r_nonneg hy'.1; linear_combination this
              have h2 : Ifn M' y' ≤ S.p * D' + S.p * M' * S.mu := by
                simp only [hIfn]
                have i1 : 0 ≤ S.p * S.R * y' ^ 2 / M' := div_nonneg (mul_nonneg (mul_nonneg hp.le hR.le) (sq_nonneg _)) hM'.le
                have i2 : 0 ≤ S.p * S.R * M' * m2 := mul_nonneg (mul_nonneg (mul_nonneg hp.le hR.le) hM'.le) hm2nn
                have i3 := mul_nonneg (mul_nonneg hp.le hR.le) (mul_nonneg hy'.1 hmu0)
                have i4 := mul_le_mul_of_nonneg_left hy'.2 hp.le
                linarith only [i1, i2, i3, i4]
              have h3 : (∫ ω, S.Vto k ((S.rho + S.delta * S.R * S.beta ω) * M' + S.delta * S.R * y')
                  (S.eta * D' + S.theta ω * M' + S.eps ω) ∂S.P) ≤ ∫ ω, (a * (((S.rho + S.delta * S.R * S.beta ω) * M'
                + S.delta * S.R * D') + (S.eta * D' + S.theta ω * M' + S.eps ω)) + c) ∂S.P := by
                apply MeasureTheory.integral_mono_ae (hint k M' D' y' hM' hD' hy'.1) (hXYint a c M' D' D')
                filter_upwards [hdom M' D' y' hM' hD' hy'.1] with ω h
                have j1 := le_trans (le_abs_self _) (hb _ _ h.1 h.2)
                have j2 : a * (S.delta * S.R * y') ≤ a * (S.delta * S.R * D') :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy'.2 hdR) ha
                linarith only [j1, j2]
              linarith only [h1, h2, mul_le_mul_of_nonneg_left h3 hgam]
            have hle : ∀ k M' D' y', 0 < M' → 0 ≤ D' → y' ∈ Set.Icc 0 D' →
                S.stage (S.Vto k) M' D' y' ≤ S.Vto (k+1) M' D' :=
              fun k M' D' y' hM' hD' hy' => le_csSup (hbdd k M' D' hM' hD') ⟨y', hy', rfl⟩
            have hsup : ∀ k M' D' (B : ℝ), 0 ≤ D' → (∀ y' ∈ Set.Icc 0 D', S.stage (S.Vto k) M' D' y' ≤ B) →
                S.Vto (k+1) M' D' ≤ B := by
              intro k M' D' B hD' h
              show sSup (S.stage (S.Vto k) M' D' '' Set.Icc 0 D') ≤ B
              have hne : (S.stage (S.Vto k) M' D' '' Set.Icc 0 D').Nonempty := ⟨_, 0, ⟨le_refl _, hD'⟩, rfl⟩
              apply csSup_le hne
              rintro _ ⟨y', hy', rfl⟩; exact h y' hy'
            -- R₂: every value function is nondecreasing in both arguments
            have hmono2 : S.InR2 → ∀ k : ℕ, ∀ M₁ M₂ D₁ D₂, 0 < M₁ → M₁ ≤ M₂ → 0 ≤ D₁ → D₁ ≤ D₂ →
                S.Vto k M₁ D₁ ≤ S.Vto k M₂ D₂ := by
              intro h2 k
              induction k with
              | zero => intros; exact le_refl _
              | succ k ih =>
                intro M₁ M₂ D₁ D₂ hM₁ hM12 hD₁ hD12
                have hM₂ : 0 < M₂ := lt_of_lt_of_le hM₁ hM12
                apply hsup k M₁ D₁ _ hD₁
                intro y' hy'
                refine le_trans ?_ (hle k M₂ D₂ y' hM₂ (le_trans hD₁ hD12) ⟨hy'.1, le_trans hy'.2 hD12⟩)
                rw [hstEq _ M₁ D₁ y' hM₁, hstEq _ M₂ D₂ y' hM₂]
                have hcoef : S.R * m2 ≤ S.mu := by
                  have := mul_lt_mul_of_pos_left h2.2.2 hR
                  rw [mul_sub, mul_div_cancel₀ _ hR.ne'] at this
                  rw [hm2]; linarith only [this]
                have hI : Ifn M₁ y' ≤ Ifn M₂ y' := by
                  simp only [hIfn]
                  have hy2 : S.p * S.R * y' ^ 2 / M₂ ≤ S.p * S.R * y' ^ 2 / M₁ :=
                    div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hp.le hR.le) (sq_nonneg _)) hM₁ hM12
                  have : 0 ≤ S.p * (M₂ - M₁) * (S.mu - S.R * m2) :=
                    mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hM12)) (sub_nonneg.mpr hcoef)
                  linarith only [hy2, this]
                have hH : (∫ ω, S.Vto k ((S.rho + S.delta * S.R * S.beta ω) * M₁ + S.delta * S.R * y')
                    (S.eta * D₁ + S.theta ω * M₁ + S.eps ω) ∂S.P) ≤ ∫ ω, S.Vto k ((S.rho + S.delta * S.R * S.beta ω) * M₂
                    + S.delta * S.R * y') (S.eta * D₂ + S.theta ω * M₂ + S.eps ω) ∂S.P := by
                  apply MeasureTheory.integral_mono_ae (hint k M₁ D₁ y' hM₁ hD₁ hy'.1)
                    (hint k M₂ D₂ y' hM₂ (le_trans hD₁ hD12) hy'.1)
                  filter_upwards [hdom M₁ D₁ y' hM₁ hD₁ hy'.1, hS.growth_pos, hS.theta_nonneg] with ω h hg hθω
                  apply ih _ _ _ _ h.1 _ h.2
                  all_goals linarith only [mul_le_mul_of_nonneg_left hM12 hg.le, mul_le_mul_of_nonneg_left hD12 hS.eta_nonneg,
                    mul_le_mul_of_nonneg_left hM12 hθω]
                linarith only [hI, mul_le_mul_of_nonneg_left hH hgam, mul_le_mul_of_nonneg_left hD12 hS.r_nonneg]
            -- R₁: a restricted concavity towards `M = 0` and an affine upper bound in `D`
            obtain ⟨A, hAdef⟩ : ∃ A : ℕ → ℝ, A = fun k => S.r * ∑ j ∈ Finset.range k, (S.gam * S.eta) ^ j := ⟨_, rfl⟩
            have hAsucc : ∀ k, A (k+1) = S.r + S.gam * S.eta * A k := by
              intro k
              have hg : ∀ x : ℝ, ∑ j ∈ Finset.range (k+1), x ^ j = 1 + x * ∑ j ∈ Finset.range k, x ^ j := by
                intro x; rw [Finset.sum_range_succ', Finset.mul_sum]
                simp only [pow_succ, pow_zero]; rw [add_comm]; congr 1
                apply Finset.sum_congr rfl; intro j _; ring
              simp only [hAdef]; rw [hg]; ring
            obtain ⟨Eε, hEε⟩ : ∃ E : ℝ, E = ∫ ω, S.eps ω ∂S.P := ⟨_, rfl⟩
            have hR1 : S.InR1 → ∀ k : ℕ, ∃ C : ℝ, (∀ (l M' D' e : ℝ), 0 < l → l ≤ 1 → 0 < M' → 0 ≤ D' → 0 ≤ e →
                l * S.Vto k M' D' + (1 - l) * (A k * e + C) ≤ S.Vto k (l * M') (l * D' + (1 - l) * e)) ∧
                (∀ M' D', 0 < M' → 0 ≤ D' → S.Vto k M' D' ≤ A k * D' + C) := by
              intro h1 k
              induction k with
              | zero => exact ⟨0, fun l M' D' e _ _ _ _ _ => by simp [Sys.Vto, hAdef], fun M' D' _ _ => by simp [Sys.Vto, hAdef]⟩
              | succ k ih =>
                obtain ⟨C, hQ, hB⟩ := ih
                refine ⟨S.gam * (A k * Eε + C), ?_, ?_⟩
                · intro l M' D' e hl0 hl1 hM' hD' he
                  have hlM : 0 < l * M' := mul_pos hl0 hM'
                  have hlD : 0 ≤ l * D' + (1 - l) * e := add_nonneg (mul_nonneg hl0.le hD') (mul_nonneg (sub_nonneg.mpr hl1) he)
                  have key : ∀ y' ∈ Set.Icc 0 D', l * S.stage (S.Vto k) M' D' y' + (1 - l) * (A (k+1) * e + S.gam * (A k * Eε + C))
                      ≤ S.Vto (k+1) (l * M') (l * D' + (1 - l) * e) := by
                    intro y' hy'
                    have hly : l * y' ∈ Set.Icc 0 (l * D' + (1 - l) * e) :=
                      ⟨mul_nonneg hl0.le hy'.1, by linarith only [mul_le_mul_of_nonneg_left hy'.2 hl0.le, mul_nonneg (sub_nonneg.mpr hl1) he]⟩
                    refine le_trans ?_ (hle k _ _ _ hlM hlD hly)
                    rw [hstEq _ M' D' y' hM', hstEq _ _ _ _ hlM]
                    have hIl : Ifn (l * M') (l * y') = l * Ifn M' y' := hIhom l M' y' hl0 hM'
                    have h1i := hint k M' D' y' hM' hD' hy'.1
                    have hg : MeasureTheory.Integrable (fun ω => l * S.Vto k ((S.rho + S.delta * S.R * S.beta ω) * M' + S.delta * S.R * y')
                        (S.eta * D' + S.theta ω * M' + S.eps ω) + ((1 - l) * (A k * (S.eta * e) + C) + (1 - l) * A k * S.eps ω)) S.P :=
                      (h1i.const_mul l).add ((MeasureTheory.integrable_const _).add (hε.const_mul _))
                    have hgI : (∫ ω, (l * S.Vto k ((S.rho + S.delta * S.R * S.beta ω) * M' + S.delta * S.R * y')
                        (S.eta * D' + S.theta ω * M' + S.eps ω) + ((1 - l) * (A k * (S.eta * e) + C) + (1 - l) * A k * S.eps ω)) ∂S.P)
                        = l * (∫ ω, S.Vto k ((S.rho + S.delta * S.R * S.beta ω) * M' + S.delta * S.R * y')
                        (S.eta * D' + S.theta ω * M' + S.eps ω) ∂S.P) + ((1 - l) * (A k * (S.eta * e) + C) + (1 - l) * A k * Eε) := by
                      have hc2 : MeasureTheory.Integrable (fun ω => (1 - l) * (A k * (S.eta * e) + C) + (1 - l) * A k * S.eps ω) S.P :=
                        (MeasureTheory.integrable_const _).add (hε.const_mul _)
                      rw [MeasureTheory.integral_add (h1i.const_mul l) hc2,
                        MeasureTheory.integral_const_mul, MeasureTheory.integral_add (MeasureTheory.integrable_const _) (hε.const_mul _),
                        MeasureTheory.integral_const, MeasureTheory.integral_const_mul]
                      simp [hEε]
                    have hmono : (∫ ω, (l * S.Vto k ((S.rho + S.delta * S.R * S.beta ω) * M' + S.delta * S.R * y')
                        (S.eta * D' + S.theta ω * M' + S.eps ω) + ((1 - l) * (A k * (S.eta * e) + C) + (1 - l) * A k * S.eps ω)) ∂S.P)
                        ≤ ∫ ω, S.Vto k ((S.rho + S.delta * S.R * S.beta ω) * (l * M') + S.delta * S.R * (l * y'))
                          (S.eta * (l * D' + (1 - l) * e) + S.theta ω * (l * M') + S.eps ω) ∂S.P := by
                      apply MeasureTheory.integral_mono_ae hg (hint k _ _ _ hlM hlD hly.1)
                      filter_upwards [hdom M' D' y' hM' hD' hy'.1, hS.eps_nonneg] with ω h hεω
                      have e1 : (S.rho + S.delta * S.R * S.beta ω) * (l * M') + S.delta * S.R * (l * y')
                          = l * ((S.rho + S.delta * S.R * S.beta ω) * M' + S.delta * S.R * y') := by ring
                      have e2 : S.eta * (l * D' + (1 - l) * e) + S.theta ω * (l * M') + S.eps ω
                          = l * (S.eta * D' + S.theta ω * M' + S.eps ω) + (1 - l) * (S.eta * e + S.eps ω) := by ring
                      rw [e1, e2]
                      have := hQ l _ _ (S.eta * e + S.eps ω) hl0 hl1 h.1 h.2 (add_nonneg (mul_nonneg hS.eta_nonneg he) hεω)
                      linarith
                    rw [hgI] at hmono
                    rw [hIl, hAsucc]
                    have := mul_le_mul_of_nonneg_left hmono hgam
                    linear_combination this
                  have : S.Vto (k+1) M' D' ≤ (S.Vto (k+1) (l * M') (l * D' + (1 - l) * e)
                      - (1 - l) * (A (k+1) * e + S.gam * (A k * Eε + C))) / l := by
                    apply hsup k M' D' _ hD'
                    intro y' hy'
                    rw [le_div_iff₀ hl0]; linarith [key y' hy']
                  rw [le_div_iff₀ hl0] at this; linarith
                · intro M' D' hM' hD'
                  apply hsup k M' D' _ hD'
                  intro y' hy'
                  rw [hstEq _ M' D' y' hM']
                  have hZi : MeasureTheory.Integrable (fun ω => A k * (S.eta * D') + C + (A k * M') * S.theta ω + A k * S.eps ω) S.P :=
                    ((MeasureTheory.integrable_const _).add (hθ.const_mul _)).add (hε.const_mul _)
                  have hZ : (∫ ω, S.Vto k ((S.rho + S.delta * S.R * S.beta ω) * M' + S.delta * S.R * y')
                      (S.eta * D' + S.theta ω * M' + S.eps ω) ∂S.P) ≤ A k * (S.eta * D') + C + (A k * M') * S.muTheta + A k * Eε := by
                    have : (∫ ω, (A k * (S.eta * D') + C + (A k * M') * S.theta ω + A k * S.eps ω) ∂S.P)
                        = A k * (S.eta * D') + C + (A k * M') * S.muTheta + A k * Eε := by rw [hEε]; exact hlinint _ _ _
                    rw [← this]
                    apply MeasureTheory.integral_mono_ae (hint k M' D' y' hM' hD' hy'.1) hZi
                    filter_upwards [hdom M' D' y' hM' hD' hy'.1] with ω h
                    have := hB _ _ h.1 h.2
                    linarith
                  -- the static part
                  have hstat := hstatgen M' D' y' hM' hy'.1
                  have hΔ : S.gam * A k * S.muTheta ≤ S.p * S.DeltaFin := by
                    have hge : 0 ≤ S.gam * S.eta := mul_nonneg hgam hS.eta_nonneg
                    have hsum : Summable (fun j : ℕ => (S.gam * S.eta) ^ j) := summable_geometric_of_lt_one hge h1.2.2.1
                    have hle' : ∑ j ∈ Finset.range k, (S.gam * S.eta) ^ j ≤ ∑' j : ℕ, (S.gam * S.eta) ^ j :=
                      Summable.sum_le_tsum (Finset.range k) (fun i _ => pow_nonneg hge i) hsum
                    have : S.p * S.DeltaFin = S.gam * S.r * S.muTheta * ∑' j : ℕ, (S.gam * S.eta) ^ j := hpΔ
                    rw [this]; simp only [hAdef]
                    have := mul_le_mul_of_nonneg_left hle' (mul_nonneg (mul_nonneg hgam hS.r_nonneg) hmuθ)
                    linear_combination this
                  have hreg : S.p * (S.mu - S.R * m2) + S.p * S.R * max (S.mu0 - S.mu) 0 ^ 2 + S.p * S.DeltaFin ≤ 0 := by
                    have := mul_lt_mul_of_pos_left h1.2.2.2 hR
                    rw [mul_add, mul_add, mul_sub, mul_div_cancel₀ _ hR.ne', mul_div_cancel₀ _ hR.ne'] at this
                    have h' : S.mu - S.R * m2 + S.R * max (S.mu0 - S.mu) 0 ^ 2 + S.DeltaFin ≤ 0 := by
                      have := this.le; rw [hm2]; linear_combination this
                    have := mul_le_mul_of_nonneg_left h' hp.le
                    linear_combination this
                  rw [hAsucc]
                  have := mul_le_mul_of_nonneg_left hZ hgam
                  have hM'reg : M' * (S.p * (S.mu - S.R * m2) + S.p * S.R * max (S.mu0 - S.mu) 0 ^ 2 + S.gam * A k * S.muTheta) ≤ 0 :=
                    mul_nonpos_of_nonneg_of_nonpos hM'.le (by linarith)
                  linarith
            have hanti1 : S.InR1 → ∀ k : ℕ, ∀ M₁ M₂ D', 0 < M₁ → M₁ ≤ M₂ → 0 ≤ D' → S.Vto k M₂ D' ≤ S.Vto k M₁ D' := by
              intro h1 k M₁ M₂ D' hM₁ hM12 hD'
              obtain ⟨C, hQ, hB⟩ := hR1 h1 k
              have hM₂ : 0 < M₂ := lt_of_lt_of_le hM₁ hM12
              have hl0 : 0 < M₁ / M₂ := div_pos hM₁ hM₂
              have hl1 : M₁ / M₂ ≤ 1 := (div_le_one hM₂).mpr hM12
              have := hQ (M₁ / M₂) M₂ D' D' hl0 hl1 hM₂ hD' hD'
              have e1 : M₁ / M₂ * M₂ = M₁ := div_mul_cancel₀ M₁ hM₂.ne'
              have e2 : M₁ / M₂ * D' + (1 - M₁ / M₂) * D' = D' := by ring
              rw [e1, e2] at this
              have h3 := mul_le_mul_of_nonneg_left (hB M₂ D' hM₂ hD') (sub_nonneg.mpr hl1)
              linear_combination this + h3
            -- assembly
            have hVk : S.V (t+1) = S.Vto (S.T - t) := by
              show S.Vto (S.T + 1 - (t+1)) = S.Vto (S.T - t)
              congr 1; omega
            have hstage : ∀ y', S.stage (S.V (t+1)) M D y' = S.r * (D - y') + Ifn M y' + S.gam *
                ∫ ω, S.Vto (S.T - t) ((S.rho + S.delta * S.R * S.beta ω) * M + S.delta * S.R * y')
                  (S.eta * D + S.theta ω * M + S.eps ω) ∂S.P := by
              intro y'; rw [hVk, hstEq _ M D y' hM]
            have hHanti : S.InR1 → ∀ y' ∈ Set.Icc 0 D, ∀ z ∈ Set.Icc 0 D, y' ≤ z →
                (∫ ω, S.Vto (S.T - t) ((S.rho + S.delta * S.R * S.beta ω) * M + S.delta * S.R * z)
                  (S.eta * D + S.theta ω * M + S.eps ω) ∂S.P) ≤
                ∫ ω, S.Vto (S.T - t) ((S.rho + S.delta * S.R * S.beta ω) * M + S.delta * S.R * y')
                  (S.eta * D + S.theta ω * M + S.eps ω) ∂S.P := by
              intro h1 y' hy' z hz hyz
              apply MeasureTheory.integral_mono_ae (hint _ M D z hM hD.le hz.1) (hint _ M D y' hM hD.le hy'.1)
              filter_upwards [hdom M D y' hM hD.le hy'.1] with ω h
              apply hanti1 h1 _ _ _ _ h.1 _ h.2
              have := mul_le_mul_of_nonneg_left hyz hdR
              linarith
            have hHmono : S.InR2 → ∀ y' ∈ Set.Icc 0 D, ∀ z ∈ Set.Icc 0 D, y' ≤ z →
                (∫ ω, S.Vto (S.T - t) ((S.rho + S.delta * S.R * S.beta ω) * M + S.delta * S.R * y')
                  (S.eta * D + S.theta ω * M + S.eps ω) ∂S.P) ≤
                ∫ ω, S.Vto (S.T - t) ((S.rho + S.delta * S.R * S.beta ω) * M + S.delta * S.R * z)
                  (S.eta * D + S.theta ω * M + S.eps ω) ∂S.P := by
              intro h2 y' hy' z hz hyz
              apply MeasureTheory.integral_mono_ae (hint _ M D y' hM hD.le hy'.1) (hint _ M D z hM hD.le hz.1)
              filter_upwards [hdom M D y' hM hD.le hy'.1] with ω h
              apply hmono2 h2 _ _ _ _ _ h.1 _ h.2 (le_refl _)
              have := mul_le_mul_of_nonneg_left hyz hdR
              linarith
            have hys : yStatic S M D = min (max ((S.mu0 - S.mu) * M) 0) D := by
              unfold yStatic; rw [max_mul_of_nonneg _ _ hM.le, zero_mul]
            have hysI : yStatic S M D ∈ Set.Icc 0 D := by
              rw [hys]; exact ⟨le_min (le_max_right _ _) hD.le, min_le_right _ _⟩
            have hfz := hmax hysI
            simp only [Set.mem_setOf_eq, hstage] at hfz
            have hk := key y (yStatic S M D)
            have hpRM : 0 < S.p * S.R / M := div_pos (mul_pos hp hR) hM
            generalize yStatic S M D = ys at hfz hk hysI hys ⊢
            refine ⟨fun h1 => ?_, fun h2 => ?_⟩
            · by_contra hlt
              push_neg at hlt
              have hH := hHanti h1 _ hysI y hy hlt.le
              have hlt' : ys < D := lt_of_lt_of_le hlt hy.2
              have ha : (S.mu0 - S.mu) * M ≤ ys := by
                have hcm : max ((S.mu0 - S.mu) * M) 0 ≤ D := by
                  by_contra hc; push_neg at hc; rw [hys, min_eq_right hc.le] at hlt'; exact lt_irrefl _ hlt'
                rw [hys, min_eq_left hcm]; exact le_max_left _ _
              have : 0 < S.p * S.R / M * (ys - y) * (2 * ((S.mu0 - S.mu) * M) - ys - y) := by
                exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hpRM (sub_neg.mpr hlt)) (by linarith only [ha, hlt])
              have h5 := mul_le_mul_of_nonneg_left hH hgam
              linarith only [hfz, hk, this, h5]
            · by_contra hlt
              push_neg at hlt
              have hH := hHmono h2 y hy _ hysI hlt.le
              have ha : ys ≤ (S.mu0 - S.mu) * M := by
                rw [hys] at hlt ⊢
                rcases le_or_gt ((S.mu0 - S.mu) * M) 0 with hc | hc
                · rw [max_eq_right hc, min_eq_left hD.le] at hlt; linarith only [hlt, hy.1]
                · rw [max_eq_left hc.le]; exact min_le_left _ _
              have : 0 < S.p * S.R / M * (ys - y) * (2 * ((S.mu0 - S.mu) * M) - ys - y) := by
                exact mul_pos (mul_pos hpRM (sub_pos.mpr hlt)) (by linarith only [ha, hlt])
              have h5 := mul_le_mul_of_nonneg_left hH hgam
              linarith only [hfz, hk, this, h5]
