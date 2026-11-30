-- Prove2me | solution 1 for StrictCQ.Scaled.Supplement.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:10:23.160084+00:00
-- url     : https://prove2.me/submissions/e5d739c4-1a69-4ec6-b936-072c9e8c1290

import Mathlib
import Definitions.hex_f2.hex_37.Def_StrictCQ_AGP_LAGP
import Definitions.hex_24.hex_c2.Def_StrictCQ_CAKKT_Setting

open Filter Topology

open StrictCQ

/-- Lemma 6.3, p. 23: normals live in ℝⁿ, correcting the printed ℝᵐ. -/
theorem solution {n m p : ℕ} (C : StrictCQ.AGP.Constraints n m p)
    (xb y : EuclideanSpace ℝ (Fin n)) (hC : C.IsC1) (hxb : xb ∈ C.feasible)
    (hy : y ∈ StrictCQ.AGP.polar (StrictCQ.CAKKT.tangentCone C.feasible xb)) :
    ∃ x omega : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, x k ∈ C.linPart) ∧ Tendsto x atTop (𝓝 xb) ∧
      Tendsto omega atTop (𝓝 y) ∧
      ∀ k, omega k ∈ StrictCQ.AGP.normalCone (C.nonlinSet (x k) ∩ C.linPart) (x k) := by
        classical
        have hhd : ∀ i, Differentiable ℝ (C.h i) := fun i => (hC.1 i).differentiable (by norm_num)
        have hgd : ∀ j, Differentiable ℝ (C.g j) := fun j => (hC.2 j).differentiable (by norm_num)
        have hhc : ∀ i, Continuous (C.h i) := fun i => (hC.1 i).continuous
        have hgc : ∀ j, Continuous (C.g j) := fun j => (hC.2 j).continuous
        -- affine functions along segments
        have haff : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, StrictCQ.AGP.IsAffine φ →
            ∀ (u v : EuclideanSpace ℝ (Fin n)) (a b : ℝ), a + b = 1 →
              φ (a • u + b • v) = a * φ u + b * φ v := by
          rintro φ ⟨c, e, hce⟩ u v a b hab
          rw [hce, hce, hce, inner_add_right, inner_smul_right, inner_smul_right]
          have : b = 1 - a := by linarith
          subst this
          ring
        have hLconv : Convex ℝ C.linPart := by
          intro u hu v hv a b ha hb hab
          refine ⟨fun i hi => ?_, fun j hj => ?_⟩
          · rw [haff _ hi u v a b hab, hu.1 i hi, hv.1 i hi]; ring
          · rw [haff _ hj u v a b hab]
            have h1 := mul_nonneg ha (neg_nonneg.2 (hu.2 j hj))
            have h2 := mul_nonneg hb (neg_nonneg.2 (hv.2 j hj))
            linarith
        have hLclosed : IsClosed C.linPart := by
          have : C.linPart = (⋂ i, ⋂ (_ : StrictCQ.AGP.IsAffine (C.h i)), {x | C.h i x = 0}) ∩
              (⋂ j, ⋂ (_ : StrictCQ.AGP.IsAffine (C.g j)), {x | C.g j x ≤ 0}) := by
            ext x
            simp [StrictCQ.AGP.Constraints.linPart]
          rw [this]
          refine IsClosed.inter ?_ ?_
          · exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (hhc i) continuous_const
          · exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le (hgc j) continuous_const
        have hxbL : xb ∈ C.linPart := ⟨fun i _ => hxb.1 i, fun j _ => hxb.2 j⟩
        have hNconv : ∀ x, Convex ℝ (C.nonlinSet x) := by
          intro x u hu v hv a b ha hb hab
          have key : a • u + b • v - x = a • (u - x) + b • (v - x) := by
            have : b = 1 - a := by linarith
            subst this
            module
          refine ⟨fun i hi => ?_, fun j hj hg => ?_, fun j hj hg => ?_⟩
          · rw [key, inner_add_right, inner_smul_right, inner_smul_right, hu.1 i hi, hv.1 i hi]; ring
          · rw [key, inner_add_right, inner_smul_right, inner_smul_right]
            have h1 := mul_nonneg ha (neg_nonneg.2 (hu.2.1 j hj hg))
            have h2 := mul_nonneg hb (neg_nonneg.2 (hv.2.1 j hj hg))
            linarith
          · rw [key, inner_add_right, inner_smul_right, inner_smul_right]
            have h1 := mul_nonneg ha (neg_nonneg.2 (hu.2.2 j hj hg))
            have h2 := mul_nonneg hb (neg_nonneg.2 (hv.2.2 j hj hg))
            have : b = 1 - a := by linarith
            subst this
            linarith
        have hNself : ∀ x, x ∈ C.nonlinSet x := by
          intro x
          refine ⟨fun i hi => by simp, fun j hj hg => by simp, fun j hj hg => ?_⟩
          simp only [sub_self, inner_zero_right, add_zero]
          exact hg.le
        -- regular normal
        have hreg : ∀ ε > (0:ℝ), ∃ r > 0, ∀ x ∈ C.feasible, ‖x - xb‖ ≤ r →
            inner ℝ y (x - xb) ≤ ε * ‖x - xb‖ := by
          intro ε hε
          by_contra hcon
          push Not at hcon
          have h1 : ∀ k : ℕ, ∃ x ∈ C.feasible, ‖x - xb‖ ≤ 1 / ((k:ℝ) + 1) ∧
              ε * ‖x - xb‖ < inner ℝ y (x - xb) := fun k => hcon _ (by positivity)
          choose u huF hur hui using h1
          have hupos : ∀ k, 0 < ‖u k - xb‖ := by
            intro k
            rw [norm_pos_iff]
            intro h0
            have := hui k
            rw [h0] at this
            simp at this
          have hsph : ∀ k, (‖u k - xb‖)⁻¹ • (u k - xb) ∈
              Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
            intro k
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
            exact inv_mul_cancel₀ (hupos k).ne'
          obtain ⟨d, -, σ, hσ, hd⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hsph
          have hlim0 : Tendsto (fun k => ‖u k - xb‖) atTop (𝓝 0) :=
            squeeze_zero (fun k => norm_nonneg _) hur tendsto_one_div_add_atTop_nhds_zero_nat
          have hdT : d ∈ StrictCQ.CAKKT.tangentCone C.feasible xb := by
            refine ⟨fun k => ‖u (σ k) - xb‖, fun k => (‖u (σ k) - xb‖)⁻¹ • (u (σ k) - xb),
              fun k => hupos _, hlim0.comp hσ.tendsto_atTop, hd, fun k => ?_⟩
            rw [smul_smul, mul_inv_cancel₀ (hupos _).ne', one_smul, add_sub_cancel]
            exact huF _
          have hle := hy d hdT
          have hge : ε ≤ inner ℝ y d := by
            have ht : Tendsto (fun k => inner ℝ y ((‖u (σ k) - xb‖)⁻¹ • (u (σ k) - xb))) atTop
                (𝓝 (inner ℝ y d)) := tendsto_const_nhds.inner hd
            refine ge_of_tendsto' ht fun k => ?_
            rw [inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ (hupos _)]
            exact (hui _).le
          linarith
        -- the penalty
        obtain ⟨P, hP⟩ : ∃ P : EuclideanSpace ℝ (Fin n) → ℝ,
            P = fun x => ∑ i, (C.h i x) ^ 2 + ∑ j, (max 0 (C.g j x)) ^ 2 := ⟨_, rfl⟩
        have hPc : Continuous P := by
          rw [hP]
          refine Continuous.add ?_ ?_
          · exact continuous_finsetSum _ fun i _ => (hhc i).pow 2
          · exact continuous_finsetSum _ fun j _ => (continuous_const.max (hgc j)).pow 2
        have hP0 : ∀ x, 0 ≤ P x := by
          intro x; rw [hP]; positivity
        have hPxb : P xb = 0 := by
          rw [hP]
          have h1 : ∀ i, C.h i xb = 0 := hxb.1
          have h2 : ∀ j, max 0 (C.g j xb) = 0 := fun j => max_eq_left (hxb.2 j)
          simp [h1, h2]
        have hPF : ∀ x, P x ≤ 0 → x ∈ C.feasible := by
          intro x hx
          rw [hP] at hx
          have a1 : 0 ≤ ∑ i, (C.h i x) ^ 2 := by positivity
          have a2 : 0 ≤ ∑ j, (max 0 (C.g j x)) ^ 2 := by positivity
          have e1 : ∑ i, (C.h i x) ^ 2 = 0 := by simp only at hx; linarith
          have e2 : ∑ j, (max 0 (C.g j x)) ^ 2 = 0 := by simp only at hx; linarith
          rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at e1 e2
          refine ⟨fun i => ?_, fun j => ?_⟩
          · exact pow_eq_zero_iff (two_ne_zero) |>.1 (e1 i (Finset.mem_univ _))
          · have := pow_eq_zero_iff (two_ne_zero) |>.1 (e2 j (Finset.mem_univ _))
            exact max_eq_left_iff.1 this
        -- key claim
        have hkey : ∀ ε > (0:ℝ), ∃ x ∈ C.linPart, ‖x - xb‖ < ε ∧
            ∀ z ∈ C.nonlinSet x ∩ C.linPart, inner ℝ y (z - x) ≤ ε * ‖z - x‖ := by
          intro ε hε
          obtain ⟨r0, hr0, hr⟩ := hreg (ε / 2) (by positivity)
          obtain ⟨r, hrdef⟩ : ∃ r, r = min r0 ε := ⟨_, rfl⟩
          have hrpos : 0 < r := by rw [hrdef]; exact lt_min hr0 hε
          have hrr0 : r ≤ r0 := by rw [hrdef]; exact min_le_left _ _
          have hrε : r ≤ ε := by rw [hrdef]; exact min_le_right _ _
          have hKc : IsCompact (C.linPart ∩ Metric.closedBall xb r) :=
            (isCompact_closedBall xb r).inter_left hLclosed
          have hKne : (C.linPart ∩ Metric.closedBall xb r).Nonempty :=
            ⟨xb, hxbL, Metric.mem_closedBall_self hrpos.le⟩
          have hmin : ∀ k : ℕ, ∃ x ∈ C.linPart ∩ Metric.closedBall xb r,
              IsMinOn (fun x => -inner ℝ y (x - xb) + ε * ‖x - xb‖ + (k:ℝ) * P x)
                (C.linPart ∩ Metric.closedBall xb r) x := by
            intro k
            refine hKc.exists_isMinOn hKne (Continuous.continuousOn ?_)
            fun_prop
          choose u huK humin using hmin
          have hu0 : ∀ k, -inner ℝ y (u k - xb) + ε * ‖u k - xb‖ + (k:ℝ) * P (u k) ≤ 0 := by
            intro k
            have h := humin k (show xb ∈ _ from ⟨hxbL, Metric.mem_closedBall_self hrpos.le⟩)
            simp only [Set.mem_ofPred_eq, sub_self, inner_zero_right, norm_zero, hPxb] at h
            linarith
          have hunorm : ∀ k, ‖u k - xb‖ ≤ r := by
            intro k
            have := (huK k).2
            rwa [Metric.mem_closedBall, dist_eq_norm] at this
          have hex : ∃ k, ‖u k - xb‖ < r := by
            by_contra hcon
            push Not at hcon
            obtain ⟨xs, hxs, σ, hσ, hlim⟩ := hKc.tendsto_subseq huK
            have hlim' : Tendsto (fun k => u (σ k) - xb) atTop (𝓝 (xs - xb)) :=
              hlim.sub tendsto_const_nhds
            have hPlim : Tendsto (fun k => P (u (σ k))) atTop (𝓝 (P xs)) :=
              (hPc.tendsto xs).comp hlim
            have hxsr : r ≤ ‖xs - xb‖ := ge_of_tendsto' hlim'.norm fun k => hcon _
            have hxsr' : ‖xs - xb‖ ≤ r := le_of_tendsto' hlim'.norm fun k => hunorm _
            have hPk : ∀ k, P (u (σ k)) ≤ (‖y‖ * r) * (1 / (k:ℝ)) ∨ k = 0 := by
              intro k
              rcases Nat.eq_zero_or_pos k with h | h
              · exact Or.inr h
              · left
                have hk : (0:ℝ) < k := by exact_mod_cast h
                have hk2 : (k:ℝ) ≤ (σ k : ℕ) := by exact_mod_cast hσ.id_le k
                have h1 := hu0 (σ k)
                have h2 : inner ℝ y (u (σ k) - xb) ≤ ‖y‖ * r :=
                  (real_inner_le_norm _ _).trans
                    (mul_le_mul_of_nonneg_left (hunorm _) (norm_nonneg _))
                have h3 : 0 ≤ ε * ‖u (σ k) - xb‖ := by positivity
                have h4 : (k:ℝ) * P (u (σ k)) ≤ (σ k : ℕ) * P (u (σ k)) :=
                  mul_le_mul_of_nonneg_right hk2 (hP0 _)
                rw [mul_one_div, le_div_iff₀ hk]
                linarith
            have hP00 : P xs ≤ 0 := by
              have ht : Tendsto (fun k : ℕ => (‖y‖ * r) * (1 / (k:ℝ))) atTop (𝓝 ((‖y‖ * r) * 0)) :=
                tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat
              rw [mul_zero] at ht
              refine le_of_tendsto_of_tendsto hPlim ht ?_
              filter_upwards [eventually_gt_atTop 0] with k hk
              rcases hPk k with h | h
              · exact h
              · omega
            have hxsF := hPF xs hP00
            have hle : -inner ℝ y (xs - xb) + ε * ‖xs - xb‖ ≤ 0 := by
              have ht : Tendsto (fun k => -inner ℝ y (u (σ k) - xb) + ε * ‖u (σ k) - xb‖) atTop
                  (𝓝 (-inner ℝ y (xs - xb) + ε * ‖xs - xb‖)) :=
                ((tendsto_const_nhds.inner hlim').neg).add (hlim'.norm.const_mul ε)
              refine le_of_tendsto' ht fun k => ?_
              have h1 := hu0 (σ k)
              have h2 : (0:ℝ) ≤ (σ k : ℕ) * P (u (σ k)) := mul_nonneg (Nat.cast_nonneg _) (hP0 _)
              linarith
            have h5 := hr xs hxsF (hxsr'.trans hrr0)
            have h6 : 0 < ε * ‖xs - xb‖ := mul_pos hε (hrpos.trans_le hxsr)
            linarith
          obtain ⟨k, hk⟩ := hex
          obtain ⟨x, hx⟩ : ∃ x, x = u k := ⟨_, rfl⟩
          have hxK := huK k
          have hxmin := humin k
          rw [← hx] at hk hxK hxmin
          refine ⟨x, hxK.1, hk.trans_le hrε, ?_⟩
          rintro z ⟨hzN, hzL⟩
          obtain ⟨d, hd⟩ : ∃ d, d = z - x := ⟨_, rfl⟩
          rw [← hd]
          -- comparison function
          obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ → ℝ, Θ = fun t => t * (-inner ℝ y d + ε * ‖d‖) +
              (k:ℝ) * (∑ i, (2 * C.h i x * (C.h i (x + t • d) - C.h i x) +
                  (C.h i (x + t • d) - C.h i x) ^ 2) +
                ∑ j, (2 * max 0 (C.g j x) * (C.g j (x + t • d) - C.g j x) +
                  (C.g j (x + t • d) - C.g j x) ^ 2)) := ⟨_, rfl⟩
          have hline : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, Differentiable ℝ φ →
              HasDerivAt (fun t : ℝ => φ (x + t • d)) (inner ℝ (gradient φ x) d) 0 := by
            intro φ hφ
            have h1 : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
              have := ((hasDerivAt_id (0:ℝ)).smul_const d).const_add x
              simpa using this
            have h2 : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x))
                (x + (0:ℝ) • d) := by
              rw [zero_smul, add_zero]
              exact (hφ x).hasGradientAt.hasFDerivAt
            have h3 := h2.comp_hasDerivAt (0:ℝ) h1
            simpa [InnerProductSpace.toDual_apply_apply, Function.comp_def] using h3
          have hterm : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ), Differentiable ℝ φ →
              HasDerivAt (fun t : ℝ => 2 * c * (φ (x + t • d) - φ x) + (φ (x + t • d) - φ x) ^ 2)
                (2 * c * inner ℝ (gradient φ x) d) 0 := by
            intro φ c hφ
            have h1 := (hline φ hφ).sub_const (φ x)
            have h2 := (h1.const_mul (2 * c)).add (h1.pow 2)
            refine HasDerivAt.congr_deriv (f' := _) h2 ?_
            simp
          have hΘd : HasDerivAt Θ ((-inner ℝ y d + ε * ‖d‖) +
              (k:ℝ) * (∑ i, 2 * C.h i x * inner ℝ (gradient (C.h i) x) d +
                ∑ j, 2 * max 0 (C.g j x) * inner ℝ (gradient (C.g j) x) d)) 0 := by
            rw [hΘ]
            refine HasDerivAt.add ?_ (HasDerivAt.const_mul _ (HasDerivAt.add ?_ ?_))
            · simpa using (hasDerivAt_id (0:ℝ)).mul_const (-inner ℝ y d + ε * ‖d‖)
            · exact HasDerivAt.fun_sum fun i _ => hterm (C.h i) _ (hhd i)
            · exact HasDerivAt.fun_sum fun j _ => hterm (C.g j) _ (hgd j)
          have hΘ0 : Θ 0 = 0 := by rw [hΘ]; simp
          have hΘnn : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ Θ t := by
            have hcont : Tendsto (fun t : ℝ => ‖x + t • d - xb‖) (𝓝[>] 0) (𝓝 ‖x - xb‖) := by
              have : Continuous (fun t : ℝ => ‖x + t • d - xb‖) := by fun_prop
              have h := this.tendsto 0
              simp only [zero_smul, add_zero] at h
              exact h.mono_left nhdsWithin_le_nhds
            have hlt1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
              nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
            filter_upwards [hcont.eventually (gt_mem_nhds hk), self_mem_nhdsWithin, hlt1] with t ht1 ht0 ht2
            have ht0' : (0:ℝ) < t := ht0
            have hmem : x + t • d ∈ C.linPart ∩ Metric.closedBall xb r := by
              refine ⟨?_, ?_⟩
              · have := hLconv hxK.1 hzL (a := 1 - t) (b := t) (by linarith) ht0'.le (by ring)
                have e : x + t • d = (1 - t) • x + t • z := by rw [hd]; module
                rw [e]; exact this
              · rw [Metric.mem_closedBall, dist_eq_norm]; exact ht1.le
            have hm := hxmin hmem
            simp only [Set.mem_ofPred_eq] at hm
            have hn : ‖x + t • d - xb‖ ≤ ‖x - xb‖ + t * ‖d‖ := by
              have e : x + t • d - xb = (x - xb) + t • d := by abel
              rw [e]
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, Real.norm_of_nonneg ht0'.le]
            have hin : inner ℝ y (x + t • d - xb) = inner ℝ y (x - xb) + t * inner ℝ y d := by
              have e : x + t • d - xb = (x - xb) + t • d := by abel
              rw [e, inner_add_right, inner_smul_right]
            have hPle : P (x + t • d) ≤ P x + (∑ i, (2 * C.h i x * (C.h i (x + t • d) - C.h i x) +
                  (C.h i (x + t • d) - C.h i x) ^ 2) +
                ∑ j, (2 * max 0 (C.g j x) * (C.g j (x + t • d) - C.g j x) +
                  (C.g j (x + t • d) - C.g j x) ^ 2)) := by
              rw [hP]
              have e1 : ∑ i, (C.h i (x + t • d)) ^ 2 ≤ ∑ i, (C.h i x) ^ 2 +
                  ∑ i, (2 * C.h i x * (C.h i (x + t • d) - C.h i x) +
                  (C.h i (x + t • d) - C.h i x) ^ 2) := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_le_sum fun i _ => le_of_eq (by ring)
              have e2 : ∑ j, (max 0 (C.g j (x + t • d))) ^ 2 ≤ ∑ j, (max 0 (C.g j x)) ^ 2 +
                  ∑ j, (2 * max 0 (C.g j x) * (C.g j (x + t • d) - C.g j x) +
                  (C.g j (x + t • d) - C.g j x) ^ 2) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun j _ => ?_
                generalize C.g j (x + t • d) = b
                generalize C.g j x = a
                rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
                · rw [max_eq_right ha, max_eq_right hb]; nlinarith
                · rw [max_eq_right ha, max_eq_left hb]; nlinarith [sq_nonneg b]
                · rw [max_eq_left ha, max_eq_right hb]; nlinarith
                · rw [max_eq_left ha, max_eq_left hb]; nlinarith [sq_nonneg (b - a)]
              simp only
              linarith
            have hkP := mul_le_mul_of_nonneg_left hPle (Nat.cast_nonneg (α := ℝ) k)
            have hεn := mul_le_mul_of_nonneg_left hn hε.le
            rw [hin] at hm
            rw [hΘ]
            simp only
            nlinarith
          have hder := hΘd.tendsto_slope_zero_right
          have hge : 0 ≤ (-inner ℝ y d + ε * ‖d‖) +
              (k:ℝ) * (∑ i, 2 * C.h i x * inner ℝ (gradient (C.h i) x) d +
                ∑ j, 2 * max 0 (C.g j x) * inner ℝ (gradient (C.g j) x) d) := by
            refine ge_of_tendsto hder ?_
            filter_upwards [hΘnn, self_mem_nhdsWithin] with t ht ht0
            have ht0' : (0:ℝ) < t := ht0
            rw [zero_add, hΘ0, sub_zero, smul_eq_mul]
            exact mul_nonneg (inv_nonneg.2 ht0'.le) ht
          have hs1 : ∑ i, 2 * C.h i x * inner ℝ (gradient (C.h i) x) d = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases hi : StrictCQ.AGP.IsAffine (C.h i)
            · rw [hxK.1.1 i hi]; ring
            · rw [hd, hzN.1 i hi]; ring
          have hs2 : ∑ j, 2 * max 0 (C.g j x) * inner ℝ (gradient (C.g j) x) d ≤ 0 := by
            refine Finset.sum_nonpos fun j _ => ?_
            by_cases hj : StrictCQ.AGP.IsAffine (C.g j)
            · rw [max_eq_left (hxK.1.2 j hj)]; simp
            · rcases le_or_gt 0 (C.g j x) with h | h
              · have := hzN.2.1 j hj h
                rw [← hd] at this
                exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
              · rw [max_eq_left h.le]; simp
          rw [hs1, zero_add] at hge
          have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) k) hs2
          linarith
        -- projection onto the closed convex cone
        have hproj : ∀ ε > (0:ℝ), ∃ x w : EuclideanSpace ℝ (Fin n), x ∈ C.linPart ∧ ‖x - xb‖ < ε ∧
            ‖w - y‖ ≤ ε ∧ w ∈ StrictCQ.AGP.normalCone (C.nonlinSet x ∩ C.linPart) x := by
          intro ε hε
          obtain ⟨x, hxL, hxε, hx⟩ := hkey ε hε
          have hSconv : Convex ℝ (C.nonlinSet x ∩ C.linPart) := (hNconv x).inter hLconv
          have hxS : x ∈ C.nonlinSet x ∩ C.linPart := ⟨hNself x, hxL⟩
          obtain ⟨S, hS⟩ : ∃ S, S = C.nonlinSet x ∩ C.linPart := ⟨_, rfl⟩
          rw [← hS] at hSconv hxS hx
          obtain ⟨T, hT⟩ : ∃ T : Set (EuclideanSpace ℝ (Fin n)),
            T = {d | ∃ t : ℝ, 0 ≤ t ∧ ∃ z ∈ S, d = t • (z - x)} := ⟨_, rfl⟩
          have hTsmul : ∀ d ∈ T, ∀ s : ℝ, 0 ≤ s → s • d ∈ T := by
            rw [hT]
            rintro d ⟨t, ht, z, hz, rfl⟩ s hs
            exact ⟨s * t, mul_nonneg hs ht, z, hz, by rw [smul_smul]⟩
          have hTadd : ∀ d ∈ T, ∀ e ∈ T, d + e ∈ T := by
            rw [hT]
            rintro d ⟨t, ht, z, hz, rfl⟩ e ⟨s, hs, v, hv, rfl⟩
            rcases eq_or_lt_of_le (add_nonneg ht hs) with h0 | h0
            · have h1 : t = 0 := by linarith
              have h2 : s = 0 := by linarith
              exact ⟨0, le_rfl, z, hz, by rw [h1, h2]; simp⟩
            · refine ⟨t + s, h0.le, (t / (t + s)) • z + (s / (t + s)) • v,
                hSconv hz hv (by positivity) (by positivity) (by field_simp), ?_⟩
              rw [smul_sub (t + s), smul_add (t + s), smul_smul, smul_smul, mul_div_cancel₀ _ h0.ne',
                mul_div_cancel₀ _ h0.ne']
              module
          have hTconv : Convex ℝ T := by
            intro d hd e he a b ha hb hab
            exact hTadd _ (hTsmul d hd a ha) _ (hTsmul e he b hb)
          have hTx : ∀ z ∈ S, z - x ∈ T := by
            intro z hz
            rw [hT]
            exact ⟨1, zero_le_one, z, hz, by rw [one_smul]⟩
          have hTne : (closure T).Nonempty := ⟨x - x, subset_closure (hTx x hxS)⟩
          have hTy : ∀ d ∈ closure T, inner ℝ y d ≤ ε * ‖d‖ := by
            intro d hd
            refine closure_minimal (s := T) (t := {d | inner ℝ y d ≤ ε * ‖d‖}) ?_ ?_ hd
            · rw [hT]
              rintro d ⟨t, ht, z, hz, rfl⟩
              have := mul_le_mul_of_nonneg_left (hx z hz) ht
              simp only [Set.mem_ofPred_eq]
              rw [inner_smul_right, norm_smul, Real.norm_of_nonneg ht]
              linarith
            · exact isClosed_le (by fun_prop) (by fun_prop)
          have hcsmul : ∀ d ∈ closure T, ∀ s : ℝ, 0 ≤ s → s • d ∈ closure T := by
            intro d hd s hs
            exact map_mem_closure (f := fun d => s • d) (by fun_prop) hd (fun e he => hTsmul e he s hs)
          have hcadd : ∀ d ∈ closure T, ∀ e ∈ closure T, d + e ∈ closure T := by
            intro d hd e he
            exact map_mem_closure₂ (f := fun a b => a + b) (by fun_prop) hd he
              (fun a ha b hb => hTadd a ha b hb)
          obtain ⟨p0, hp0, hpmin⟩ := exists_norm_eq_iInf_of_complete_convex hTne
            isClosed_closure.isComplete hTconv.closure y
          rw [norm_eq_iInf_iff_real_inner_le_zero hTconv.closure hp0] at hpmin
          have horth : inner ℝ (y - p0) p0 ≤ 0 := by
            have := hpmin ((2:ℝ) • p0) (hcsmul p0 hp0 2 (by norm_num))
            rwa [two_smul, add_sub_cancel_right] at this
          have horth2 : 0 ≤ inner ℝ (y - p0) p0 := by
            have := hpmin ((0:ℝ) • p0) (hcsmul p0 hp0 0 le_rfl)
            rw [zero_smul, zero_sub, inner_neg_right] at this
            linarith
          have hpn : ‖p0‖ ≤ ε := by
            have h1 := hTy p0 hp0
            rw [inner_sub_left, real_inner_self_eq_norm_sq] at horth horth2
            by_contra hcon
            push Not at hcon
            have : 0 < ‖p0‖ := hε.trans hcon
            nlinarith
          refine ⟨x, y - p0, hxL, hxε, ?_, ?_⟩
          · have e : y - p0 - y = -p0 := by abel
            rw [e, norm_neg]; exact hpn
          · rw [← hS]
            refine ⟨hxS, fun z hz => ?_⟩
            have := hpmin (p0 + (z - x)) (hcadd p0 hp0 _ (subset_closure (hTx z hz)))
            rwa [add_sub_cancel_left] at this
        have hfin : ∀ k : ℕ, ∃ x w : EuclideanSpace ℝ (Fin n), x ∈ C.linPart ∧
            ‖x - xb‖ < 1 / ((k:ℝ) + 1) ∧ ‖w - y‖ ≤ 1 / ((k:ℝ) + 1) ∧
            w ∈ StrictCQ.AGP.normalCone (C.nonlinSet x ∩ C.linPart) x :=
          fun k => hproj _ (by positivity)
        choose x omega h1 h2 h3 h4 using hfin
        refine ⟨x, omega, h1, ?_, ?_, h4⟩
        · rw [tendsto_iff_norm_sub_tendsto_zero]
          exact squeeze_zero (fun k => norm_nonneg _) (fun k => (h2 k).le)
            tendsto_one_div_add_atTop_nhds_zero_nat
        · rw [tendsto_iff_norm_sub_tendsto_zero]
          exact squeeze_zero (fun k => norm_nonneg _) h3 tendsto_one_div_add_atTop_nhds_zero_nat
