-- Prove2me | solution 1 for StrictCQ.Scaled.Supplement.theorem_6_5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:11:44.950903+00:00
-- url     : https://prove2.me/submissions/606ae007-983b-4e72-8a44-8a220047d553

import Mathlib
import Definitions.hex_f2.hex_37.Def_StrictCQ_AGP_LAGP
import Definitions.hex_24.hex_c2.Def_StrictCQ_CAKKT_Setting

open StrictCQ

/-- Theorem 6.5, p. 24: Abadie is equality of the linearized and tangent cones. -/
theorem solution {n m p : ℕ} (C : StrictCQ.AGP.Constraints n m p)
    (xs : EuclideanSpace ℝ (Fin n)) (hC : C.IsC1) (hxs : xs ∈ C.feasible)
    (hreg : C.LAGPRegular xs) :
    (⟨C.h, C.g⟩ : StrictCQ.CAKKT.Constraints n m p).Abadie xs := by
      have _instCS : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin n)) := inferInstance
      open Filter Topology InnerProductSpace in
      -- P1: T ⊆ L
      have P1 : ∀ d ∈ StrictCQ.CAKKT.tangentCone C.feasible xs, d ∈ C.linCone xs := by
        intro d hd
        obtain ⟨t, dk, htpos, ht0, hdk, hmem⟩ := hd
        have key : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ →
            Tendsto (fun k => (t k)⁻¹ • (φ (xs + t k • dk k) - φ xs)) atTop
              (𝓝 ⟪gradient φ xs, d⟫_ℝ) := by
          intro φ hφ
          have hdiff : DifferentiableAt ℝ φ xs := (hφ.differentiable (by norm_num)) xs
          have hF : HasFDerivWithinAt φ (fderiv ℝ φ xs) Set.univ xs :=
            hdiff.hasFDerivAt.hasFDerivWithinAt
          have hdlim : Tendsto (fun k => t k • dk k) atTop (𝓝 0) := by
            simpa using ht0.smul hdk
          have hcd : Tendsto (fun k => (t k)⁻¹ • (t k • dk k)) atTop (𝓝 d) := by
            refine hdk.congr' (Eventually.of_forall fun k => ?_)
            simp [smul_smul, inv_mul_cancel₀ (htpos k).ne']
          have := hF.lim hdlim (Eventually.of_forall fun k => Set.mem_univ _) hcd
          convert this using 2
          simp [gradient, toDual_symm_apply]
        refine ⟨fun i => ?_, fun j hj => ?_⟩
        · have h1 := key (C.h i) (hC.1 i)
          have h0 : (fun k => (t k)⁻¹ • (C.h i (xs + t k • dk k) - C.h i xs)) = fun _ => 0 := by
            funext k; simp [(hmem k).1 i, hxs.1 i]
          rw [h0] at h1
          exact (tendsto_nhds_unique h1 tendsto_const_nhds)
        · have h1 := key (C.g j) (hC.2 j)
          refine le_of_tendsto' h1 fun k => ?_
          have := (hmem k).2 j
          rw [hj, sub_zero, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (htpos k).le) this
      -- P2: normal cone of the linearized polyhedral set at xs lies in polar L
      have P2 : ∀ v ∈ StrictCQ.AGP.normalCone (C.nonlinSet xs ∩ C.linPart) xs,
          ∀ d ∈ C.linCone xs, ⟪v, d⟫_ℝ ≤ 0 := by
        intro v hv d hd
        have haff : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, StrictCQ.AGP.IsAffine φ →
            ∀ (t : ℝ), φ (xs + t • d) = φ xs + t * ⟪gradient φ xs, d⟫_ℝ := by
          intro φ hφ t
          obtain ⟨a, b, hab⟩ := hφ
          have hfun : φ = fun x => ⟪a, x⟫_ℝ + b := funext hab
          have hg : gradient φ xs = a := by
            apply HasGradientAt.gradient
            rw [hasGradientAt_iff_hasFDerivAt, hfun]
            have h1 : HasFDerivAt (fun x => ⟪a, x⟫_ℝ + b) (innerSL ℝ a) xs :=
              ((innerSL ℝ a).hasFDerivAt (x := xs)).add_const b
            exact h1.congr_fderiv (by ext y; simp)
          rw [hg, hab, hab, inner_add_right, inner_smul_right]; ring
        have hev : ∀ j, ∀ᶠ t in 𝓝[>] (0:ℝ),
            C.g j xs < 0 → C.g j xs + t * ⟪gradient (C.g j) xs, d⟫_ℝ ≤ 0 := by
          intro j
          by_cases hj : C.g j xs < 0
          · have hc : Tendsto (fun t : ℝ => C.g j xs + t * ⟪gradient (C.g j) xs, d⟫_ℝ)
                (𝓝[>] (0:ℝ)) (𝓝 (C.g j xs + 0 * ⟪gradient (C.g j) xs, d⟫_ℝ)) := by
              apply Tendsto.mono_left _ nhdsWithin_le_nhds
              exact (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
            simp only [zero_mul, add_zero] at hc
            filter_upwards [hc.eventually (gt_mem_nhds hj)] with t ht _ using ht.le
          · exact Eventually.of_forall fun t h => absurd h hj
        have hall : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ ∀ j,
            C.g j xs < 0 → C.g j xs + t * ⟪gradient (C.g j) xs, d⟫_ℝ ≤ 0 :=
          (eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0)).and (Filter.eventually_all.mpr hev)
        obtain ⟨t, htpos, htj⟩ := hall.exists
        have htpos : (0:ℝ) < t := htpos
        have hmemK : xs + t • d ∈ C.nonlinSet xs ∩ C.linPart := by
          have hsub : xs + t • d - xs = t • d := by abel
          refine ⟨⟨fun i _ => ?_, fun j _ hj => ?_, fun j _ hj => ?_⟩, fun i hi => ?_, fun j hj => ?_⟩
          · rw [hsub, inner_smul_right, hd.1 i, mul_zero]
          · have : C.g j xs = 0 := le_antisymm (hxs.2 j) hj
            rw [hsub, inner_smul_right]
            exact mul_nonpos_of_nonneg_of_nonpos htpos.le (hd.2 j this)
          · rw [hsub, inner_smul_right]; exact htj j hj
          · rw [haff _ hi, hxs.1 i, hd.1 i]; ring
          · rw [haff _ hj]
            rcases (hxs.2 j).lt_or_eq with hlt | heq
            · exact htj j hlt
            · rw [heq, zero_add]
              exact mul_nonpos_of_nonneg_of_nonpos htpos.le (hd.2 j heq)
        have := hv.2 _ hmemK
        have hsub : xs + t • d - xs = t • d := by abel
        rw [hsub, inner_smul_right] at this
        exact nonpos_of_mul_nonpos_right (by linarith) htpos
      -- P3: proximal normals are approximated by normals of linearized sets
      have P3 : ∀ x z : EuclideanSpace ℝ (Fin n), z ∈ C.feasible →
          (∀ y ∈ C.feasible, ‖x - z‖ ≤ ‖x - y‖) → ∀ δ > (0:ℝ),
          ∃ y ω : EuclideanSpace ℝ (Fin n), y ∈ C.linPart ∧ ‖y - z‖ < δ ∧
            ω ∈ StrictCQ.AGP.normalCone (C.nonlinSet y ∩ C.linPart) y ∧ ‖ω - (x - z)‖ < δ := by
        clear P1 P2 hreg
        intro x z hz hprox δ hδ
        -- derivative along a line
        have hD : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 f → ∀ y e : EuclideanSpace ℝ (Fin n),
            Tendsto (fun t : ℝ => (f (y + t • e) - f y) / t) (𝓝[>] 0) (𝓝 ⟪gradient f y, e⟫_ℝ) := by
          intro f hf y e
          have h1 : HasGradientAt f (gradient f y) y :=
            ((hf.differentiable (by norm_num)) y).hasGradientAt
          have h2 : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
            simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add y
          have h1' : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f y)) (y + (0:ℝ) • e) := by
            simpa using h1.hasFDerivAt
          have h3 := h1'.comp_hasDerivAt (0:ℝ) h2
          have h4 := h3.tendsto_slope_zero_right
          refine h4.congr' ?_
          filter_upwards with t
          simp [div_eq_inv_mul]
        have hmaxineq : ∀ a b : ℝ, (max 0 b)^2 ≤ (max 0 a)^2 + 2*(max 0 a)*(b-a) + (b-a)^2 := by
          intro a b
          rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
          · rw [max_eq_right ha, max_eq_right hb]; nlinarith only [ha, hb]
          · rw [max_eq_right ha, max_eq_left hb]; nlinarith only [sq_nonneg b]
          · rw [max_eq_left ha, max_eq_right hb]; nlinarith only [mul_nonneg (neg_nonneg.2 ha) hb, sq_nonneg a]
          · rw [max_eq_left ha, max_eq_left hb]; nlinarith only [sq_nonneg (b-a)]
        have hhc : ∀ i, Continuous (C.h i) := fun i => (hC.1 i).continuous
        have hgc : ∀ j, Continuous (C.g j) := fun j => (hC.2 j).continuous
        have hlinClosed : IsClosed C.linPart := by
          have : C.linPart = (⋂ i, {x | StrictCQ.AGP.IsAffine (C.h i) → C.h i x = 0}) ∩
              ⋂ j, {x | StrictCQ.AGP.IsAffine (C.g j) → C.g j x ≤ 0} := by
            ext w; simp [StrictCQ.AGP.Constraints.linPart]
          rw [this]
          refine (isClosed_iInter fun i => ?_).inter (isClosed_iInter fun j => ?_)
          · by_cases hA : StrictCQ.AGP.IsAffine (C.h i)
            · simp only [hA, true_imp_iff]; exact isClosed_eq (hhc i) continuous_const
            · simp only [hA, false_imp_iff, Set.setOf_true]; exact isClosed_univ
          · by_cases hA : StrictCQ.AGP.IsAffine (C.g j)
            · simp only [hA, true_imp_iff]; exact isClosed_le (hgc j) continuous_const
            · simp only [hA, false_imp_iff, Set.setOf_true]; exact isClosed_univ
        have hzlin : z ∈ C.linPart := ⟨fun i _ => hz.1 i, fun j _ => hz.2 j⟩
        set P : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ∑ i, (C.h i y)^2 + ∑ j, (max 0 (C.g j y))^2 with hPdef
        set F : EuclideanSpace ℝ (Fin n) → ℝ := fun y => ‖x - y‖^2 + ‖y - z‖^2 with hFdef
        have hPc : Continuous P := by
          simp only [hPdef]
          exact (continuous_finset_sum _ fun i _ => (hhc i).pow 2).add
            (continuous_finset_sum _ fun j _ => (continuous_const.max (hgc j)).pow 2)
        have hFc : Continuous F := by
          simp only [hFdef]; fun_prop
        have hP0 : ∀ y, 0 ≤ P y := fun y => by
          simp only [hPdef]; positivity
        have hPz : P z = 0 := by
          simp only [hPdef]
          have h1 : ∀ i, C.h i z = 0 := hz.1
          have h2 : ∀ j, max 0 (C.g j z) = 0 := fun j => max_eq_left (hz.2 j)
          simp [h1, h2]
        have hPfeas : ∀ y, P y ≤ 0 → y ∈ C.feasible := by
          intro y hy
          have hs1 : 0 ≤ ∑ i, (C.h i y)^2 := by positivity
          have hs2 : 0 ≤ ∑ j, (max 0 (C.g j y))^2 := by positivity
          have e1 : ∑ i, (C.h i y)^2 = 0 := by simp only [hPdef] at hy; linarith
          have e2 : ∑ j, (max 0 (C.g j y))^2 = 0 := by simp only [hPdef] at hy; linarith
          rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at e1 e2
          refine ⟨fun i => ?_, fun j => ?_⟩
          · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (e1 i (Finset.mem_univ _))
          · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (e2 j (Finset.mem_univ _))
            exact max_eq_left_iff.1 this
        have hFfeas : ∀ y ∈ C.feasible, ‖x - z‖^2 + ‖y - z‖^2 ≤ F y := by
          intro y hy
          have := hprox y hy
          have : ‖x - z‖^2 ≤ ‖x - y‖^2 := pow_le_pow_left₀ (norm_nonneg _) this 2
          simp only [hFdef]; linarith
        set r : ℝ := δ / 4 with hr
        have hr0 : 0 < r := by positivity
        -- choose the penalty parameter
        set A' : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall z r ∩ {y | r ≤ ‖y - z‖} ∩
          {y | F y ≤ ‖x - z‖^2 + r^2/2} with hA'
        have hA'cpt : IsCompact A' := by
          refine ((isCompact_closedBall z r).inter_right ?_).inter_right ?_
          · exact isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
          · exact isClosed_le hFc continuous_const
        have hc : ∃ c ≥ (0:ℝ), ∀ y, ‖y - z‖ ≤ r → r ≤ ‖y - z‖ → ‖x - z‖^2 < F y + c * P y := by
          by_cases hne : A'.Nonempty
          · obtain ⟨y0, hy0, hmin⟩ := hA'cpt.exists_isMinOn hne hPc.continuousOn
            have hm : 0 < P y0 := by
              by_contra hneg
              push_neg at hneg
              have hf := hFfeas y0 (hPfeas y0 hneg)
              have h2 : r ≤ ‖y0 - z‖ := hy0.1.2
              have h3 : F y0 ≤ ‖x - z‖^2 + r^2/2 := hy0.2
              nlinarith only [hf, h2, h3, hr0, mul_le_mul h2 h2 hr0.le (hr0.le.trans h2)]
            refine ⟨(‖x-z‖^2+1)/P y0, by positivity, fun y h1 h2 => ?_⟩
            have hFy : 0 ≤ F y := by simp only [hFdef]; positivity
            by_cases hyA : F y ≤ ‖x-z‖^2 + r^2/2
            · have hle : P y0 ≤ P y := hmin ⟨⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact h1, h2⟩, hyA⟩
              have : (‖x-z‖^2+1)/P y0 * P y ≥ ‖x-z‖^2+1 := by
                rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hm]
                have : 0 ≤ ‖x-z‖^2+1 := by positivity
                exact mul_le_mul_of_nonneg_left hle this
              linarith only [hFy, this]
            · push_neg at hyA
              have : 0 ≤ (‖x-z‖^2+1)/P y0 * P y := mul_nonneg (by positivity) (hP0 y)
              nlinarith only [hyA, this, hr0]
          · refine ⟨0, le_rfl, fun y h1 h2 => ?_⟩
            have : ¬ F y ≤ ‖x - z‖^2 + r^2/2 := fun h => hne ⟨y, ⟨⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact h1, h2⟩, h⟩⟩
            push_neg at this
            nlinarith only [this, hr0]
        obtain ⟨c, hc0, hcbig⟩ := hc
        set K : Set (EuclideanSpace ℝ (Fin n)) := C.linPart ∩ Metric.closedBall z r with hK
        have hKcpt : IsCompact K := (isCompact_closedBall z r).inter_left hlinClosed
        have hzK : z ∈ K := ⟨hzlin, Metric.mem_closedBall_self hr0.le⟩
        obtain ⟨y, hyK, hymin⟩ := hKcpt.exists_isMinOn ⟨z, hzK⟩ (hFc.add (continuous_const.mul hPc)).continuousOn
        have hylin : y ∈ C.linPart := hyK.1
        have hyball : ‖y - z‖ ≤ r := by
          have := hyK.2; rwa [Metric.mem_closedBall, dist_eq_norm] at this
        have hyz : ‖y - z‖ < r := by
          by_contra hcon
          push_neg at hcon
          have h1 := hcbig y hyball hcon
          have h2 : F y + c * P y ≤ F z + c * P z := hymin hzK
          have h3 : F z = ‖x - z‖^2 := by simp [hFdef]
          rw [h3, hPz] at h2
          linarith
        refine ⟨y, (x - y) - (y - z), hylin, by linarith, ⟨?_, ?_⟩, ?_⟩
        · refine ⟨⟨fun i _ => by simp, fun j _ _ => by simp, fun j _ h => by simp; linarith⟩, hylin⟩
        · rintro z' ⟨hz'n, hz'l⟩
          set ω := (x - y) - (y - z) with hω
          set e := z' - y with he
          -- segment stays in linPart
          have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → y + t • e ∈ C.linPart := by
            intro t ht0 ht1
            refine ⟨fun i hA => ?_, fun j hA => ?_⟩
            · obtain ⟨a, b, hab⟩ := hA
              have h1 := hylin.1 i ⟨a, b, hab⟩
              have h2 := hz'l.1 i ⟨a, b, hab⟩
              rw [hab] at h1 h2 ⊢
              rw [he, inner_add_right, real_inner_smul_right, inner_sub_right]
              linear_combination (1 - t) * h1 + t * h2
            · obtain ⟨a, b, hab⟩ := hA
              have h1 := hylin.2 j ⟨a, b, hab⟩
              have h2 := hz'l.2 j ⟨a, b, hab⟩
              rw [hab] at h1 h2 ⊢
              rw [he, inner_add_right, real_inner_smul_right, inner_sub_right]
              nlinarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht1), mul_le_mul_of_nonneg_left h2 ht0]
          set Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun w => F w + c * P w with hΦ
          set Dh : Fin m → ℝ → ℝ := fun i t => (C.h i (y + t • e) - C.h i y) / t with hDh
          set Dg : Fin p → ℝ → ℝ := fun j t => (C.g j (y + t • e) - C.g j y) / t with hDg
          set B : ℝ → ℝ := fun t => -2 * ⟪ω, e⟫_ℝ + 2 * t * ‖e‖^2 +
            c * (∑ i, (2 * C.h i y * Dh i t + t * (Dh i t)^2) +
              ∑ j, (2 * max 0 (C.g j y) * Dg j t + t * (Dg j t)^2)) with hB
          have hup : ∀ t : ℝ, 0 < t → Φ (y + t • e) - Φ y ≤ t * B t := by
            intro t ht
            have hF : F (y + t • e) - F y = t * (-2 * ⟪ω, e⟫_ℝ + 2 * t * ‖e‖^2) := by
              simp only [hFdef]
              have e1 : x - (y + t • e) = (x - y) - t • e := by abel
              have e2 : y + t • e - z = (y - z) + t • e := by abel
              rw [e1, e2, norm_sub_sq_real, norm_add_sq_real, norm_smul, real_inner_smul_right,
                real_inner_smul_right, hω, Real.norm_eq_abs, mul_pow, sq_abs]
              simp only [inner_sub_left]
              ring
            have hH : ∀ i, (C.h i (y + t • e))^2 - (C.h i y)^2 =
                t * (2 * C.h i y * Dh i t + t * (Dh i t)^2) := by
              intro i
              have hk : t * Dh i t = C.h i (y + t • e) - C.h i y := by
                simp only [hDh]; field_simp
              linear_combination (-(t * Dh i t + C.h i y + C.h i (y + t • e))) * hk
            have hG : ∀ j, (max 0 (C.g j (y + t • e)))^2 - (max 0 (C.g j y))^2 ≤
                t * (2 * max 0 (C.g j y) * Dg j t + t * (Dg j t)^2) := by
              intro j
              have hk : t * Dg j t = C.g j (y + t • e) - C.g j y := by
                simp only [hDg]; field_simp
              have := hmaxineq (C.g j y) (C.g j (y + t • e))
              rw [← hk] at this
              nlinarith only [this]
            have sH : ∑ i, (C.h i (y + t • e))^2 = ∑ i, (C.h i y)^2 +
                t * ∑ i, (2 * C.h i y * Dh i t + t * (Dh i t)^2) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl (fun i _ => by linarith [hH i])
            have sG : ∑ j, (max 0 (C.g j (y + t • e)))^2 ≤ ∑ j, (max 0 (C.g j y))^2 +
                t * ∑ j, (2 * max 0 (C.g j y) * Dg j t + t * (Dg j t)^2) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_le_sum (fun j _ => by linarith [hG j])
            have := mul_le_mul_of_nonneg_left sG hc0
            simp only [hΦ, hPdef, hB]
            nlinarith
          -- eventually nonneg
          set t0 : ℝ := min 1 ((r - ‖y - z‖) / (‖e‖ + 1)) with ht0
          have ht0pos : 0 < t0 := by
            apply lt_min one_pos; apply div_pos (by linarith) (by positivity)
          have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ B t := by
            filter_upwards [Ioo_mem_nhdsGT ht0pos] with t ht
            have htK : y + t • e ∈ K := by
              refine ⟨hseg t ht.1.le (le_trans ht.2.le (min_le_left _ _)), ?_⟩
              rw [Metric.mem_closedBall, dist_eq_norm]
              have h1 : y + t • e - z = (y - z) + t • e := by abel
              rw [h1]
              have h2 := norm_add_le (y - z) (t • e)
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at h2
              have h3 : t ≤ (r - ‖y - z‖) / (‖e‖ + 1) := le_trans ht.2.le (min_le_right _ _)
              rw [le_div_iff₀ (by positivity)] at h3
              nlinarith only [h2, h3, ht.1, norm_nonneg e]
            have h1 : Φ y ≤ Φ (y + t • e) := hymin htK
            have h2 := hup t ht.1
            by_contra hneg
            push_neg at hneg
            nlinarith only [h1, h2, mul_neg_of_pos_of_neg ht.1 hneg]
          have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
          have hlim : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 (-2 * ⟪ω, e⟫_ℝ + 2 * 0 * ‖e‖^2 +
              c * (∑ i, (2 * C.h i y * ⟪gradient (C.h i) y, e⟫_ℝ + 0 * ⟪gradient (C.h i) y, e⟫_ℝ^2) +
                ∑ j, (2 * max 0 (C.g j y) * ⟪gradient (C.g j) y, e⟫_ℝ +
                  0 * ⟪gradient (C.g j) y, e⟫_ℝ^2)))) := by
            refine (tendsto_const_nhds.add ((tendsto_const_nhds.mul ht).mul tendsto_const_nhds)).add
              (tendsto_const_nhds.mul ((tendsto_finset_sum _ fun i _ => ?_).add
                (tendsto_finset_sum _ fun j _ => ?_)))
            · exact (tendsto_const_nhds.mul (hD _ (hC.1 i) y e)).add (ht.mul ((hD _ (hC.1 i) y e).pow 2))
            · exact (tendsto_const_nhds.mul (hD _ (hC.2 j) y e)).add (ht.mul ((hD _ (hC.2 j) y e).pow 2))
          have hL := ge_of_tendsto hlim hev
          have hS1 : ∑ i, (2 * C.h i y * ⟪gradient (C.h i) y, e⟫_ℝ + 0 * ⟪gradient (C.h i) y, e⟫_ℝ^2) ≤ 0 := by
            apply Finset.sum_nonpos
            intro i _
            by_cases hA : StrictCQ.AGP.IsAffine (C.h i)
            · rw [hylin.1 i hA]; simp
            · rw [hz'n.1 i hA]; simp
          have hS2 : ∑ j, (2 * max 0 (C.g j y) * ⟪gradient (C.g j) y, e⟫_ℝ + 0 * ⟪gradient (C.g j) y, e⟫_ℝ^2) ≤ 0 := by
            apply Finset.sum_nonpos
            intro j _
            by_cases hA : StrictCQ.AGP.IsAffine (C.g j)
            · rw [max_eq_left (hylin.2 j hA)]; simp
            · by_cases hg : 0 ≤ C.g j y
              · have h1 := hz'n.2.1 j hA hg
                have h2 : 0 ≤ max 0 (C.g j y) := le_max_left _ _
                nlinarith only [mul_nonneg h2 (neg_nonneg.2 h1)]
              · push_neg at hg
                rw [max_eq_left hg.le]; simp
          have := mul_nonpos_of_nonneg_of_nonpos hc0 (add_nonpos hS1 hS2)
          nlinarith only [hL, this]
        · have : (x - y) - (y - z) - (x - z) = (2:ℝ) • (z - y) := by module
          rw [this, norm_smul, norm_sub_rev]
          simp only [Real.norm_eq_abs, abs_two]
          linarith
      -- P4: uniform bound on proximal normals near xs
      have P4 : ∀ d ∈ C.linCone xs, ∀ ε > (0:ℝ), ∃ ρ > (0:ℝ), ∀ x z : EuclideanSpace ℝ (Fin n),
          z ∈ C.feasible → ‖z - xs‖ < ρ → (∀ y ∈ C.feasible, ‖x - z‖ ≤ ‖x - y‖) →
          ⟪x - z, d⟫_ℝ ≤ ε * ‖x - z‖ := by
        clear P1
        intro d hd ε hε
        by_contra hcon
        push Not at hcon
        have hk : ∀ k : ℕ, ∃ x z : EuclideanSpace ℝ (Fin n), z ∈ C.feasible ∧
            ‖z - xs‖ < 1 / ((k:ℝ) + 1) ∧ (∀ y ∈ C.feasible, ‖x - z‖ ≤ ‖x - y‖) ∧
            ε * ‖x - z‖ < ⟪x - z, d⟫_ℝ := fun k => hcon _ (by positivity)
        choose X Z hZ hZx hprox hgt using hk
        set s : ℕ → ℝ := fun k => ‖X k - Z k‖ with hs_def
        have hs : ∀ k, 0 < s k := by
          intro k
          rcases (norm_nonneg (X k - Z k)).lt_or_eq with h | h
          · exact h
          · exfalso
            have h0 : X k - Z k = 0 := norm_eq_zero.mp h.symm
            have := hgt k
            rw [h0] at this
            simp at this
        set δ : ℕ → ℝ := fun k => min (s k / ((k:ℝ) + 1)) (1 / ((k:ℝ) + 1)) with hδ_def
        have hδ : ∀ k, 0 < δ k := fun k => lt_min (div_pos (hs k) (by positivity)) (by positivity)
        have hP3 : ∀ k, ∃ y ω : EuclideanSpace ℝ (Fin n), y ∈ C.linPart ∧ ‖y - Z k‖ < δ k ∧
            ω ∈ StrictCQ.AGP.normalCone (C.nonlinSet y ∩ C.linPart) y ∧ ‖ω - (X k - Z k)‖ < δ k :=
          fun k => P3 (X k) (Z k) (hZ k) (hprox k) (δ k) (hδ k)
        choose Y W hY hYz hW hWx using hP3
        set u : ℕ → EuclideanSpace ℝ (Fin n) := fun k => (s k)⁻¹ • (X k - Z k) with hu_def
        set W' : ℕ → EuclideanSpace ℝ (Fin n) := fun k => (s k)⁻¹ • W k with hW'_def
        have hu_sph : ∀ k, u k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          intro k
          rw [mem_sphere_iff_norm, sub_zero, hu_def, norm_smul, norm_inv, Real.norm_eq_abs,
            abs_of_pos (hs k)]
          exact inv_mul_cancel₀ (hs k).ne'
        have hu_gt : ∀ k, ε < ⟪u k, d⟫_ℝ := by
          intro k
          simp only [hu_def, real_inner_smul_left]
          rw [lt_inv_mul_iff₀ (hs k)]
          linarith [hgt k, mul_comm ε (s k)]
        have hW'_mem : ∀ k, W' k ∈ StrictCQ.AGP.normalCone (C.nonlinSet (Y k) ∩ C.linPart) (Y k) := by
          intro k
          refine ⟨(hW k).1, fun z hz => ?_⟩
          simp only [hW'_def, real_inner_smul_left]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hs k).le) ((hW k).2 z hz)
        have hW'u : ∀ k, ‖W' k - u k‖ ≤ 1 / ((k:ℝ) + 1) := by
          intro k
          have h1 : W' k - u k = (s k)⁻¹ • (W k - (X k - Z k)) := by
            simp only [hW'_def, hu_def, smul_sub]
          rw [h1, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hs k)]
          have h2 : ‖W k - (X k - Z k)‖ ≤ s k / ((k:ℝ) + 1) := (hWx k).le.trans (min_le_left _ _)
          rw [inv_mul_le_iff₀ (hs k)]
          calc ‖W k - (X k - Z k)‖ ≤ s k / ((k:ℝ) + 1) := h2
            _ = s k * (1 / ((k:ℝ) + 1)) := by ring
        have hYx : ∀ k, ‖Y k - xs‖ ≤ 2 / ((k:ℝ) + 1) := by
          intro k
          have h1 : ‖Y k - Z k‖ ≤ 1 / ((k:ℝ) + 1) := (hYz k).le.trans (min_le_right _ _)
          calc ‖Y k - xs‖ = ‖(Y k - Z k) + (Z k - xs)‖ := by congr 1; abel
            _ ≤ ‖Y k - Z k‖ + ‖Z k - xs‖ := norm_add_le _ _
            _ ≤ 1 / ((k:ℝ) + 1) + 1 / ((k:ℝ) + 1) := add_le_add h1 (hZx k).le
            _ = 2 / ((k:ℝ) + 1) := by ring
        obtain ⟨a, -, φ, hφ, hua⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hu_sph
        have h0 : Filter.Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
        have hYt : Filter.Tendsto (fun k => Y (φ k)) Filter.atTop (nhds xs) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have h2 : Filter.Tendsto (fun k => 2 * (1 / ((φ k : ℝ) + 1))) Filter.atTop (nhds 0) := by
            simpa using h0.const_mul 2
          refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h2
          have := hYx (φ k)
          calc ‖Y (φ k) - xs‖ ≤ 2 / ((φ k : ℝ) + 1) := this
            _ = 2 * (1 / ((φ k : ℝ) + 1)) := by ring
        have hWt : Filter.Tendsto (fun k => W' (φ k)) Filter.atTop (nhds a) := by
          have hd0 : Filter.Tendsto (fun k => W' (φ k) - u (φ k)) Filter.atTop (nhds 0) :=
            squeeze_zero_norm (fun k => hW'u (φ k)) h0
          have := hd0.add hua
          simp only [zero_add] at this
          refine this.congr (fun k => ?_)
          simp
        have ha : a ∈ StrictCQ.AGP.normalCone (C.nonlinSet xs ∩ C.linPart) xs := by
          apply hreg
          refine ⟨fun k => (Y (φ k), 0), fun k => W' (φ k), fun k => hY (φ k), ?_, hWt, fun k => ?_⟩
          · exact hYt.prodMk_nhds tendsto_const_nhds
          · simpa using hW'_mem (φ k)
        have hle := P2 a ha d hd
        have hlim : Filter.Tendsto (fun k => ⟪u (φ k), d⟫_ℝ) Filter.atTop (nhds ⟪a, d⟫_ℝ) :=
          hua.inner tendsto_const_nhds
        have hge : ε ≤ ⟪a, d⟫_ℝ := ge_of_tendsto' hlim (fun k => (hu_gt (φ k)).le)
        linarith
      -- P5: L ⊆ T
      have P5 : ∀ d ∈ C.linCone xs, d ∈ StrictCQ.CAKKT.tangentCone C.feasible xs := by
        clear P1 P2 P3 hreg
        intro d hd
        have hclosed : IsClosed C.feasible := by
          have e : C.feasible = (⋂ i, {x | C.h i x = 0}) ∩ ⋂ j, {x | C.g j x ≤ 0} := by
            ext x; simp [StrictCQ.AGP.Constraints.feasible]
          rw [e]
          refine IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_iInter fun j => ?_)
          · exact isClosed_eq (hC.1 i).continuous continuous_const
          · exact isClosed_le (hC.2 j).continuous continuous_const
        have hne : C.feasible.Nonempty := ⟨xs, hxs⟩
        set φ : ℝ → ℝ := fun t => Metric.infDist (xs + t • d) C.feasible with hφ
        have hφc : Continuous φ :=
          (Metric.continuous_infDist_pt _).comp (continuous_const.add (continuous_id.smul continuous_const))
        have hφle : ∀ t, 0 ≤ t → φ t ≤ t * ‖d‖ := by
          intro t ht
          have := Metric.infDist_le_dist_of_mem (x := xs + t • d) hxs
          simpa [dist_eq_norm, norm_smul, abs_of_nonneg ht] using this
        have hφ0 : ∀ t, 0 ≤ φ t := fun t => Metric.infDist_nonneg
        have KC : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ t, 0 ≤ t → t ≤ δ → φ t ≤ ε * t := by
          intro ε hε
          obtain ⟨ρ, hρ, hP⟩ := P4 d hd (ε / 2) (by linarith)
          have hD : 0 < 2 * ‖d‖ + 1 := by positivity
          refine ⟨ρ / (2 * ‖d‖ + 1), by positivity, ?_⟩
          intro t ht htδ
          have main : ∀ η > (0:ℝ), φ t ≤ ε * t + η := by
            intro η hη
            refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f := φ)
              (f' := fun x => if 0 < φ x then ε / 2 else ‖d‖) (a := 0) (b := ρ / (2 * ‖d‖ + 1))
              hφc.continuousOn ?_ (B := fun x => ε * x + η) (B' := fun _ => ε) ?_
              (by fun_prop) (fun x _ => ((hasDerivAt_id x).const_mul ε |>.add_const η |>.hasDerivWithinAt.congr_deriv (by simp))) ?_ ⟨ht, htδ⟩
            · intro x hx r hr
              apply Filter.Eventually.frequently
              by_cases hpos : 0 < φ x
              · simp only [hpos, if_true] at hr
                obtain ⟨z, hzΩ, hz⟩ := hclosed.exists_infDist_eq_dist hne (xs + x • d)
                set w := xs + x • d - z with hw
                have hwn : ‖w‖ = φ x := by rw [hφ]; simp only; rw [hz, dist_eq_norm]
                have hwpos : 0 < ‖w‖ := hwn ▸ hpos
                have hprox : ∀ y ∈ C.feasible, ‖xs + x • d - z‖ ≤ ‖xs + x • d - y‖ := by
                  intro y hy
                  rw [← dist_eq_norm, ← dist_eq_norm, ← hz]
                  exact Metric.infDist_le_dist_of_mem hy
                have hzx : ‖z - xs‖ < ρ := by
                  have h1 : ‖z - xs‖ ≤ ‖w‖ + ‖x • d‖ := by
                    have : z - xs = x • d - w := by rw [hw]; abel
                    rw [this]; exact norm_sub_le_of_le le_rfl le_rfl |>.trans (by rw [add_comm])
                  have h2 : ‖x • d‖ = x * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx.1]
                  have h3 := hφle x hx.1
                  have h4 : x * (2 * ‖d‖ + 1) < ρ := by
                    have := hx.2; rw [lt_div_iff₀ hD] at this; exact this
                  nlinarith [norm_nonneg d, hx.1]
                have hin : inner ℝ w d ≤ ε / 2 * ‖w‖ := hP _ _ hzΩ hzx hprox
                have hs : (0:ℝ) < 2 * ‖w‖ * (r - ε / 2) / (‖d‖ ^ 2 + 1) := by
                  have : 0 < r - ε / 2 := by linarith
                  positivity
                filter_upwards [Ioo_mem_nhdsGT (show x < x + 2 * ‖w‖ * (r - ε / 2) / (‖d‖ ^ 2 + 1) by linarith)] with y hy
                have hyx : 0 < y - x := by linarith [hy.1]
                set s := y - x with hsdef
                have hφy : φ y ≤ ‖w + s • d‖ := by
                  have : xs + y • d - z = w + s • d := by rw [hw, hsdef, sub_smul]; abel
                  rw [hφ]; simp only
                  rw [← this, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hzΩ
                have hsq : ‖w + s • d‖ ^ 2 = ‖w‖ ^ 2 + 2 * s * inner ℝ w d + s ^ 2 * ‖d‖ ^ 2 := by
                  rw [@norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hyx]
                  ring
                have hbound : ‖w + s • d‖ ≤ ‖w‖ + s * (ε / 2) + s ^ 2 * ‖d‖ ^ 2 / (2 * ‖w‖) := by
                  have hB : 0 ≤ ‖w‖ + s * (ε / 2) + s ^ 2 * ‖d‖ ^ 2 / (2 * ‖w‖) := by positivity
                  have key : ‖w + s • d‖ ^ 2 ≤ (‖w‖ + s * (ε / 2) + s ^ 2 * ‖d‖ ^ 2 / (2 * ‖w‖)) ^ 2 := by
                    rw [hsq]
                    have e1 : (‖w‖ + s * (ε / 2) + s ^ 2 * ‖d‖ ^ 2 / (2 * ‖w‖)) ^ 2 =
                        ‖w‖ ^ 2 + s * ε * ‖w‖ + s ^ 2 * ‖d‖ ^ 2 + (s * (ε / 2) + s ^ 2 * ‖d‖ ^ 2 / (2 * ‖w‖)) ^ 2 := by
                      have hc : 2 * ‖w‖ * (s ^ 2 * ‖d‖ ^ 2 / (2 * ‖w‖)) = s ^ 2 * ‖d‖ ^ 2 :=
                        mul_div_cancel₀ _ (by positivity)
                      linear_combination hc
                    have hm := mul_le_mul_of_nonneg_left hin hyx.le
                    rw [e1]; nlinarith only [hm, sq_nonneg (s * (ε / 2) + s ^ 2 * ‖d‖ ^ 2 / (2 * ‖w‖))]
                  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB (by norm_num : (2:ℕ) ≠ 0)).1 key
                rw [slope_def_field, ← hsdef, div_lt_iff₀ hyx]
                have hs2 : s * ‖d‖ ^ 2 / (2 * ‖w‖) < r - ε / 2 := by
                  rw [div_lt_iff₀ (by positivity)]
                  have := hy.2
                  have h5 : s < 2 * ‖w‖ * (r - ε / 2) / (‖d‖ ^ 2 + 1) := by linarith
                  rw [lt_div_iff₀ (by positivity)] at h5
                  linarith only [h5, hyx]
                have e2 : s ^ 2 * ‖d‖ ^ 2 / (2 * ‖w‖) = s * (s * ‖d‖ ^ 2 / (2 * ‖w‖)) := by ring
                have h6 := mul_lt_mul_of_pos_left hs2 hyx
                linarith only [hφy, hbound, hwn, e2, h6]
              · simp only [hpos, if_false] at hr
                filter_upwards [self_mem_nhdsWithin] with y hy
                have hy' : (0:ℝ) < y - x := sub_pos.2 hy
                rw [slope_def_field, div_lt_iff₀ hy']
                have h1 : φ y ≤ φ x + dist (xs + y • d) (xs + x • d) := Metric.infDist_le_infDist_add_dist
                have h2 : dist (xs + y • d) (xs + x • d) = (y - x) * ‖d‖ := by
                  rw [dist_eq_norm, show xs + y • d - (xs + x • d) = (y - x) • d by rw [sub_smul]; abel,
                    norm_smul, Real.norm_eq_abs, abs_of_pos hy']
                have h3 := mul_lt_mul_of_pos_left hr hy'
                linarith only [h1, h2, h3]
            · have := hφle 0 le_rfl
              simp only [zero_mul] at this
              show φ 0 ≤ ε * 0 + η
              linarith
            · intro x hx hfx
              have h0 := mul_nonneg hε.le hx.1
              have : 0 < φ x := by rw [hfx]; show 0 < ε * x + η; linarith only [h0, hη]
              simp only [this, if_true]; linarith
          exact le_of_forall_pos_le_add fun η hη => (main η hη)
        choose δ hδ hδφ using fun k : ℕ => KC (1 / ((k:ℝ) + 1)) (by positivity)
        set t : ℕ → ℝ := fun k => min (δ k) (1 / ((k:ℝ) + 1)) with ht
        have htpos : ∀ k, 0 < t k := fun k => lt_min (hδ k) (by positivity)
        choose z hzΩ hz using fun k => hclosed.exists_infDist_eq_dist hne (xs + t k • d)
        refine ⟨t, fun k => (t k)⁻¹ • (z k - xs), htpos, ?_, ?_, ?_⟩
        · refine squeeze_zero (fun k => (htpos k).le) (fun k => min_le_right _ _) ?_
          exact tendsto_one_div_add_atTop_nhds_zero_nat
        · rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
          have hk := htpos k
          have e : (t k)⁻¹ • (z k - xs) - d = (t k)⁻¹ • (z k - (xs + t k • d)) := by
            rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]; abel
          rw [e, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hk, norm_sub_rev, ← dist_eq_norm, ← hz]
          have := hδφ k (t k) hk.le (min_le_left _ _)
          rw [inv_mul_le_iff₀ hk]
          simpa [hφ, mul_comm] using this
        · intro k
          have hk := htpos k
          rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul, add_sub_cancel]
          exact hzΩ k
      exact Set.Subset.antisymm P5 P1
