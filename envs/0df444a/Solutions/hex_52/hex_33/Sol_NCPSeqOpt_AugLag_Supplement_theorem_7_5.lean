-- Prove2me | solution 1 for NCPSeqOpt.AugLag.Supplement.theorem_7_5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:11:33.475035+00:00
-- url     : https://prove2.me/submissions/d512b7f1-01c8-476e-8d98-26147b680888

import Mathlib
import Definitions.hex_4f.hex_b4.Def_MoreauProx_Decomposition_Cones
import Definitions.hex_2b.hex_af.Def_NCPSeqOpt_AugLag_Setting
import Definitions.hex_24.hex_c2.Def_StrictCQ_CAKKT_Setting
import Definitions.hex_5f.hex_ee.Def_NCPSeqOpt_AugLag_Supplement_Setting

open NCPSeqOpt
open NCPSeqOpt.AugLag
open NCPSeqOpt.AugLag.Supplement

open MoreauProx.Decomposition NCPSeqOpt.AugLag
open scoped InnerProductSpace
open Filter Topology

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → E) (hG : ContDiff ℝ 1 G)
    (K : Set E) (hK : IsClosedConvexCone K)
    (xbar : EuclideanSpace ℝ (Fin n)) (hfeas : G xbar ∈ K)
    (hreg : IsCAKKTRegular G K xbar) :
    IsAbadieCQ G K xbar := by
      set_option maxHeartbeats 4000000 in
      focus
        classical
        have hKne : K.Nonempty := hK.1
        have hKcl : IsClosed K := hK.2.1
        have hKconv : Convex ℝ K := hK.2.2.1
        have hGc : Continuous G := hG.continuous
        have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
        -- projection onto K
        have hproj : ∀ y : E, proj K y ∈ K ∧ ∀ u ∈ K, ‖y - proj K y‖ ≤ ‖y - u‖ := by
          intro y
          have hex : ∃ v, IsProj K y v := by
            obtain ⟨v, hv, hd⟩ := hKcl.exists_infDist_eq_dist hKne y
            refine ⟨v, hv, fun u hu => ?_⟩
            rw [← dist_eq_norm, ← dist_eq_norm, ← hd]
            exact Metric.infDist_le_dist_of_mem hu
          have : proj K y = hex.choose := by
            unfold proj; rw [dif_pos hex]
          rw [this]; exact hex.choose_spec
        have hinf : ∀ y : E, Metric.infDist y K = ‖y - proj K y‖ := by
          intro y
          obtain ⟨hP, hmin⟩ := hproj y
          apply le_antisymm
          · rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hP
          · obtain ⟨v, hv, hd⟩ := hKcl.exists_infDist_eq_dist hKne y
            rw [hd, dist_eq_norm]; exact hmin v hv
        have hcone : ∀ y : E, (y - proj K y) ∈ polarCone K ∧ ⟪y - proj K y, proj K y⟫_ℝ = 0 := by
          intro y
          obtain ⟨hP, hmin⟩ := hproj y
          set P := proj K y with hPdef
          set q := y - P with hqdef
          have vi : ∀ u ∈ K, ⟪q, u - P⟫_ℝ ≤ 0 := by
            intro u hu
            by_contra hcon
            push Not at hcon
            set a := ⟪q, u - P⟫_ℝ with ha
            set b := ‖u - P‖ ^ 2 with hb
            have hb0 : 0 ≤ b := by positivity
            set s := min 1 (a / (b + 1)) with hs
            have hs0 : 0 < s := lt_min one_pos (div_pos hcon (by positivity))
            have hs1 : s ≤ 1 := min_le_left _ _
            have hs2 : s ≤ a / (b + 1) := min_le_right _ _
            have hmem : P + s • (u - P) ∈ K := by
              have := hKconv hP hu (by linarith : 0 ≤ 1 - s) hs0.le (by ring)
              convert this using 1
              rw [smul_sub, sub_smul, one_smul]; abel
            have h1 := hmin _ hmem
            have h2 : ‖y - (P + s • (u - P))‖ ^ 2 = ‖q‖ ^ 2 - 2 * s * a + s ^ 2 * b := by
              have : y - (P + s • (u - P)) = q - s • (u - P) := by rw [hqdef]; abel
              rw [this, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
                sq_abs]
              ring
            have h3 : ‖q‖ ^ 2 ≤ ‖y - (P + s • (u - P))‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            rw [h2] at h3
            have h4 : 2 * a ≤ s * b := by
              have h3' : s * (2 * a) ≤ s * (s * b) := by linarith
              exact le_of_mul_le_mul_left h3' hs0
            have h5 : a / (b + 1) * b ≤ a := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
            have h6 : s * b ≤ a / (b + 1) * b := mul_le_mul_of_nonneg_right hs2 hb0
            linarith
          have hqP1 : ⟪q, P⟫_ℝ ≤ 0 := by
            have := vi ((2:ℝ) • P) (hK.2.2.2 P hP 2 (by norm_num))
            rw [show (2:ℝ) • P - P = P by rw [two_smul]; abel] at this
            exact this
          have hqP2 : 0 ≤ ⟪q, P⟫_ℝ := by
            have := vi 0 (by simpa using hK.2.2.2 P hP 0 le_rfl)
            rw [zero_sub, inner_neg_right] at this
            linarith
          have hqP : ⟪q, P⟫_ℝ = 0 := le_antisymm hqP1 hqP2
          refine ⟨fun u hu => ?_, hqP⟩
          have hmem : u + P ∈ K := by
            have := hKconv hu hP (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2)
              (by norm_num)
            have h2 := hK.2.2.2 _ this 2 (by norm_num)
            convert h2 using 1
            rw [smul_add, smul_smul, smul_smul]; norm_num
          have := vi _ hmem
          rw [add_sub_cancel_right] at this
          rw [real_inner_comm]; exact this
        have hpolarproj : ∀ y : E, proj (polarCone K) y = y - proj K y := by
          intro y
          obtain ⟨hq, hqP⟩ := hcone y
          obtain ⟨hP, -⟩ := hproj y
          set P := proj K y with hPdef
          set q := y - P with hqdef
          have hge : ∀ p ∈ polarCone K, ‖P‖ ^ 2 + ‖q - p‖ ^ 2 ≤ ‖y - p‖ ^ 2 := by
            intro p hp
            have hPp : ⟪P, p⟫_ℝ ≤ 0 := hp P hP
            have : y - p = P + (q - p) := by rw [hqdef]; abel
            rw [this, norm_add_sq_real, inner_sub_right]
            have hPq : ⟪P, q⟫_ℝ = 0 := by rw [real_inner_comm]; exact hqP
            nlinarith
          have hyq : y - q = P := by rw [hqdef]; abel
          have hex : ∃ v, IsProj (polarCone K) y v := by
            refine ⟨q, hq, fun u hu => ?_⟩
            rw [hyq]
            have := hge u hu
            by_contra hc; push Not at hc
            nlinarith [norm_nonneg P, norm_nonneg (y - u), sq_nonneg ‖q - u‖]
          have heq : proj (polarCone K) y = hex.choose := by
            unfold proj; rw [dif_pos hex]
          rw [heq]
          obtain ⟨hp, hpmin⟩ := hex.choose_spec
          have h1 := hpmin q hq
          rw [hyq] at h1
          have h2 := hge _ hp
          have h3 : ‖y - hex.choose‖ ^ 2 ≤ ‖P‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          have h4 : ‖q - hex.choose‖ ^ 2 ≤ 0 := by linarith
          have h5 : ‖q - hex.choose‖ = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h4 (sq_nonneg _))
          exact (sub_eq_zero.mp (norm_eq_zero.mp h5)).symm
        have hGxbar : proj K (G xbar) = G xbar := by
          have := (hproj (G xbar)).2 _ hfeas
          rw [sub_self, norm_zero] at this
          exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm this (norm_nonneg _)))).symm
        -- Part 1: closedness
        have hclosed : IsClosed (KC G K xbar 0) := by
          rw [← closure_subset_iff_isClosed]
          intro w hw
          obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hw
          exact hreg ⟨fun _ => (xbar, 0), u, fun _ => Set.mem_univ _, tendsto_const_nhds, hlim, hu⟩
        -- Part 2: T ⊆ L
        have hTL : StrictCQ.CAKKT.tangentCone (feasSet G K) xbar ⊆ linTangentCone G K xbar := by
          intro d hd
          obtain ⟨t, dk, ht, ht0, hdk, hmem⟩ := hd
          refine ⟨t, fun k => (t k)⁻¹ • (G (xbar + t k • dk k) - G xbar), ht, ht0, ?_, fun k => ?_⟩
          · have hder : HasFDerivWithinAt G (fderiv ℝ G xbar) Set.univ xbar :=
              (hGd xbar).hasFDerivAt.hasFDerivWithinAt
            have h0 : Tendsto (fun k => t k • dk k) atTop (𝓝 0) := by
              have := ht0.smul hdk
              simpa using this
            have hcd : Tendsto (fun k => (t k)⁻¹ • (t k • dk k)) atTop (𝓝 d) := by
              refine hdk.congr' (Eventually.of_forall fun k => ?_)
              show dk k = (t k)⁻¹ • (t k • dk k)
              rw [smul_smul, inv_mul_cancel₀ (ht k).ne', one_smul]
            exact hder.lim h0 (Eventually.of_forall fun _ => Set.mem_univ _) hcd
          · have := hmem k
            show G xbar + t k • ((t k)⁻¹ • (G (xbar + t k • dk k) - G xbar)) ∈ K
            rw [smul_smul, mul_inv_cancel₀ (ht k).ne', one_smul, add_sub_cancel]
            exact this
        -- polar inequality
        have hLpolar : ∀ Λ ∈ polarCone K, ⟪Λ, G xbar⟫_ℝ = 0 →
            ∀ d ∈ linTangentCone G K xbar, ⟪adjD G xbar Λ, d⟫_ℝ ≤ 0 := by
          intro Λ hΛ hc d hd
          obtain ⟨t, e, ht, -, he, hmem⟩ := hd
          simp only [adjD]
          rw [ContinuousLinearMap.adjoint_inner_left]
          have hk : ∀ k, ⟪Λ, e k⟫_ℝ ≤ 0 := by
            intro k
            have h1 : ⟪Λ, G xbar + t k • e k⟫_ℝ ≤ 0 := by
              rw [real_inner_comm]; exact hΛ _ (hmem k)
            rw [inner_add_right, hc, inner_smul_right] at h1
            by_contra hh; push Not at hh
            nlinarith [mul_pos (ht k) hh]
          exact le_of_tendsto' (tendsto_const_nhds.inner he) hk
        -- penalty lemma
        have hQ : ∀ z : EuclideanSpace ℝ (Fin n), G z ∈ K → ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
            ∀ τ : ℝ, 0 < τ → (∀ w, G w ∈ K → τ ≤ ‖z + τ • v - w‖) → ∀ ε > (0:ℝ),
            ∃ x' : EuclideanSpace ℝ (Fin n), ∃ Λ : E, Λ ∈ polarCone K ∧ ‖x' - z‖ < ε ∧
              ‖adjD G x' Λ - v‖ < ε ∧
              max |⟪Λ, proj K (G x')⟫_ℝ| |⟪Λ, proj (polarCone K) (G x')⟫_ℝ| < ε := by
          intro z hz v hv τ hτ hnear ε hε
          set a := z + τ • v with ha
          set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ‖x - a‖ ^ 2 + ‖x - z‖ ^ 2 with hψdef
          set pen : EuclideanSpace ℝ (Fin n) → ℝ := fun x => Metric.infDist (G x) K ^ 2 with hpendef
          have hψc : Continuous ψ := by rw [hψdef]; fun_prop
          have hpenc : Continuous pen := ((Metric.continuous_infDist_pt K).comp hGc).pow 2
          have hpen0 : ∀ x, 0 ≤ pen x := fun x => by rw [hpendef]; positivity
          have hψnn : ∀ x, 0 ≤ ψ x := fun x => by rw [hψdef]; positivity
          have hψz : ψ z = τ ^ 2 := by
            show ‖z - a‖ ^ 2 + ‖z - z‖ ^ 2 = τ ^ 2
            rw [ha, sub_add_cancel_left, norm_neg, norm_smul, hv, sub_self, norm_zero,
              Real.norm_eq_abs, abs_of_pos hτ]
            ring
          have hψlow : ∀ w, G w ∈ K → τ ^ 2 + ‖w - z‖ ^ 2 ≤ ψ w := by
            intro w hw
            have h1 := hnear w hw
            have h2 : τ ^ 2 ≤ ‖a - w‖ ^ 2 := pow_le_pow_left₀ hτ.le h1 2
            rw [hψdef]; simp only
            rw [norm_sub_rev w a]; linarith
          have hmin : ∀ k : ℕ, ∃ x ∈ Metric.closedBall z 1,
              IsMinOn (fun x => ψ x + ((k:ℝ) + 1) * pen x) (Metric.closedBall z 1) x := by
            intro k
            exact (isCompact_closedBall z 1).exists_isMinOn ⟨z, Metric.mem_closedBall_self zero_le_one⟩
              (hψc.add (continuous_const.mul hpenc)).continuousOn
          choose xk hxkB hxkmin using hmin
          have hpenz : pen z = 0 := by
            rw [hpendef]; simp only; rw [Metric.infDist_zero_of_mem hz]; norm_num
          have hFle : ∀ k : ℕ, ψ (xk k) + ((k:ℝ) + 1) * pen (xk k) ≤ τ ^ 2 := by
            intro k
            have : ψ (xk k) + ((k:ℝ) + 1) * pen (xk k) ≤ ψ z + ((k:ℝ) + 1) * pen z :=
              isMinOn_iff.mp (hxkmin k) z (Metric.mem_closedBall_self zero_le_one)
            rw [hpenz, hψz] at this; simpa using this
          obtain ⟨xs, hxsB, φ, hφ, hlim⟩ := (isCompact_closedBall z 1).tendsto_subseq hxkB
          have hpenle : ∀ k : ℕ, pen (xk k) ≤ τ ^ 2 / ((k:ℝ) + 1) := by
            intro k; rw [le_div_iff₀ (by positivity)]; linarith [hFle k, hψnn (xk k)]
          have hφtop : Tendsto (fun k : ℕ => ((φ k : ℝ) + 1)) atTop atTop :=
            tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
          have hpen_tend : Tendsto (fun k => pen (xk (φ k))) atTop (𝓝 0) := by
            apply squeeze_zero (fun k => hpen0 _) (fun k => hpenle (φ k))
            exact tendsto_const_nhds.div_atTop hφtop
          have hpen_xs : pen xs = 0 := tendsto_nhds_unique ((hpenc.tendsto xs).comp hlim) hpen_tend
          have hGxs : G xs ∈ K := by
            rw [hKcl.mem_iff_infDist_zero hKne]
            have : Metric.infDist (G xs) K ^ 2 = 0 := hpen_xs
            exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
          have hψxs : ψ xs ≤ τ ^ 2 := by
            refine le_of_tendsto ((hψc.tendsto xs).comp hlim) (Eventually.of_forall fun k => ?_)
            have h1 := hFle (φ k); have h2 := hpen0 (xk (φ k))
            have h3 := mul_nonneg (by positivity : (0:ℝ) ≤ (φ k : ℝ) + 1) h2
            exact (le_add_of_nonneg_right h3).trans h1
          have hxs : xs = z := by
            have h1 := hψlow xs hGxs
            have h2 : ‖xs - z‖ ^ 2 ≤ 0 := by linarith
            have h3 : ‖xs - z‖ = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h2 (sq_nonneg _))
            exact sub_eq_zero.mp (norm_eq_zero.mp h3)
          have hxtend : Tendsto (fun k => xk (φ k)) atTop (𝓝 z) := hxs ▸ hlim
          have hψtend : Tendsto (fun k => ψ (xk (φ k))) atTop (𝓝 (τ ^ 2)) := by
            rw [← hψz]; exact (hψc.tendsto z).comp hxtend
          have hc_tend : Tendsto (fun k => ((φ k : ℝ) + 1) * pen (xk (φ k))) atTop (𝓝 0) := by
            have h2 : Tendsto (fun k => τ ^ 2 - ψ (xk (φ k))) atTop (𝓝 0) := by
              have := (tendsto_const_nhds (x := τ ^ 2)).sub hψtend
              simpa using this
            apply squeeze_zero (fun k => mul_nonneg (by positivity) (hpen0 _))
              (fun k => by have := hFle (φ k); linarith) h2
          have ev1 : ∀ᶠ k in atTop, ‖xk (φ k) - z‖ < min (ε * τ / 3) (min ε (1 / 2)) := by
            have := tendsto_iff_norm_sub_tendsto_zero.mp hxtend
            exact this.eventually (gt_mem_nhds (by positivity))
          have ev2 : ∀ᶠ k in atTop, ((φ k : ℝ) + 1) * pen (xk (φ k)) < ε * τ / 2 :=
            hc_tend.eventually (gt_mem_nhds (by positivity))
          obtain ⟨k, hk1, hk2⟩ := (ev1.and ev2).exists
          set x0 := xk (φ k) with hx0
          set ρ : ℝ := (φ k : ℝ) + 1 with hρ
          set P := proj K (G x0) with hPdef
          set q := G x0 - P with hqdef
          have hρpos : 0 < ρ := by positivity
          have hk1a : ‖x0 - z‖ < ε * τ / 3 := lt_of_lt_of_le hk1 (min_le_left _ _)
          have hk1b : ‖x0 - z‖ < 1 / 2 :=
            lt_of_lt_of_le hk1 ((min_le_right _ _).trans (min_le_right _ _))
          have hk1c : ‖x0 - z‖ < ε :=
            lt_of_lt_of_le hk1 ((min_le_right _ _).trans (min_le_left _ _))
          have hpenx0 : pen x0 = ‖q‖ ^ 2 := by rw [hpendef]; simp only; rw [hinf (G x0)]
          have hloc : IsLocalMin (fun x => ‖x - a‖ ^ 2 + ‖x - z‖ ^ 2 + ρ * ‖G x - P‖ ^ 2) x0 := by
            have hball : Metric.ball z 1 ∈ 𝓝 x0 :=
              Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
            filter_upwards [hball] with x hx
            have hxB : x ∈ Metric.closedBall z 1 := Metric.ball_subset_closedBall hx
            have h1 : ψ x0 + ρ * pen x0 ≤ ψ x + ρ * pen x := isMinOn_iff.mp (hxkmin (φ k)) x hxB
            have h2 : pen x ≤ ‖G x - P‖ ^ 2 := by
              have := Metric.infDist_le_dist_of_mem (x := G x) (hproj (G x0)).1
              rw [dist_eq_norm] at this
              exact pow_le_pow_left₀ Metric.infDist_nonneg this 2
            show ‖x0 - a‖ ^ 2 + ‖x0 - z‖ ^ 2 + ρ * ‖G x0 - P‖ ^ 2 ≤
              ‖x - a‖ ^ 2 + ‖x - z‖ ^ 2 + ρ * ‖G x - P‖ ^ 2
            have h3 : ψ x0 = ‖x0 - a‖ ^ 2 + ‖x0 - z‖ ^ 2 := rfl
            have h4 : ψ x = ‖x - a‖ ^ 2 + ‖x - z‖ ^ 2 := rfl
            rw [hpenx0] at h1
            have h5 := mul_le_mul_of_nonneg_left h2 hρpos.le
            linarith
          have h1 := ((hasFDerivAt_id x0).sub_const a).norm_sq
          have h2 := ((hasFDerivAt_id x0).sub_const z).norm_sq
          have h3 := (((hGd x0).hasFDerivAt).sub_const P).norm_sq
          have hD := (h1.add h2).add (h3.const_mul ρ)
          have hzero := hloc.hasFDerivAt_eq_zero hD
          have hfor : ∀ h, 2 * ⟪x0 - a, h⟫_ℝ + 2 * ⟪x0 - z, h⟫_ℝ + ρ * (2 * ⟪q, fderiv ℝ G x0 h⟫_ℝ) = 0 := by
            intro h
            have := congrArg (fun L => L h) hzero
            simp only [id_eq, map_sub, ContinuousLinearMap.comp_id, ContinuousLinearMap.sub_comp,
              ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.sub_apply, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat,
              ContinuousLinearMap.comp_apply, smul_eq_mul, ContinuousLinearMap.zero_apply] at this
            rw [hqdef, inner_sub_left, inner_sub_left, inner_sub_left]
            linarith
          set Λ : E := (ρ / τ) • q with hΛdef
          obtain ⟨hqpol, hqP⟩ := hcone (G x0)
          refine ⟨x0, Λ, ?_, hk1c, ?_, ?_⟩
          · intro u hu
            rw [hΛdef, inner_smul_right]
            exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hρpos.le hτ.le) (hqpol u hu)
          · have hadj : adjD G x0 Λ - v = (2 / τ) • (z - x0) := by
              apply ext_inner_right ℝ
              intro h
              rw [inner_sub_left]
              simp only [adjD]
              rw [ContinuousLinearMap.adjoint_inner_left, hΛdef, inner_smul_left, real_inner_smul_left,
                inner_sub_left]
              have := hfor h
              have hxa : ⟪x0 - a, h⟫_ℝ = ⟪x0 - z, h⟫_ℝ - τ * ⟪v, h⟫_ℝ := by
                rw [ha, show x0 - (z + τ • v) = (x0 - z) - τ • v by abel, inner_sub_left,
                  real_inner_smul_left]
              rw [hxa, inner_sub_left] at this
              simp only [conj_trivial]
              rw [hqdef, inner_sub_left] at this
              rw [inner_sub_left]
              generalize ⟪G x0, (fderiv ℝ G x0) h⟫_ℝ = g1 at this ⊢
              generalize ⟪P, (fderiv ℝ G x0) h⟫_ℝ = g2 at this ⊢
              generalize ⟪x0, h⟫_ℝ = g3 at this ⊢
              generalize ⟪z, h⟫_ℝ = g4 at this ⊢
              generalize ⟪v, h⟫_ℝ = g5 at this ⊢
              have key : ρ * (g1 - g2) = 2 * (g4 - g3) + τ * g5 := by linarith
              have hτ0 : τ ≠ 0 := hτ.ne'
              calc ρ / τ * (g1 - g2) - g5 = τ⁻¹ * (ρ * (g1 - g2)) - g5 := by ring
                _ = τ⁻¹ * (2 * (g4 - g3)) + (τ⁻¹ * τ) * g5 - g5 := by rw [key]; ring
                _ = 2 / τ * (g4 - g3) := by rw [inv_mul_cancel₀ hτ0]; ring
            rw [hadj, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_sub_rev]
            rw [div_mul_eq_mul_div, div_lt_iff₀ hτ]
            linarith [mul_pos hε hτ]
          · rw [hpolarproj (G x0), ← hqdef, ← hPdef, hΛdef, inner_smul_left, inner_smul_left, hqP]
            simp only [conj_trivial, mul_zero, abs_zero]
            rw [real_inner_self_eq_norm_sq, ← hpenx0]
            rw [max_eq_right (abs_nonneg _), abs_of_nonneg (by positivity)]
            rw [div_mul_eq_mul_div, div_lt_iff₀ hτ]
            linarith [mul_pos hε hτ]
        -- key claim
        have hP : ∀ d ∈ linTangentCone G K xbar, ∀ η > (0:ℝ), ∃ ρ0 > (0:ℝ), ∀ z, G z ∈ K →
            ‖z - xbar‖ < ρ0 → ∀ y, (∀ w, G w ∈ K → ‖y - z‖ ≤ ‖y - w‖) →
            ⟪y - z, d⟫_ℝ ≤ η * ‖y - z‖ := by
          intro d hd η hη
          by_contra hcon
          push Not at hcon
          have hseq : ∀ k : ℕ, ∃ z, G z ∈ K ∧ ‖z - xbar‖ < 1 / ((k:ℝ) + 1) ∧ ∃ y,
              (∀ w, G w ∈ K → ‖y - z‖ ≤ ‖y - w‖) ∧ η * ‖y - z‖ < ⟪y - z, d⟫_ℝ :=
            fun k => hcon _ (by positivity)
          choose zs hzK hzx ys hyn hyd using hseq
          have hτpos : ∀ k, 0 < ‖ys k - zs k‖ := by
            intro k
            rcases (norm_nonneg (ys k - zs k)).lt_or_eq with h | h
            · exact h
            · exfalso
              have := hyd k
              have h0 : ys k - zs k = 0 := norm_eq_zero.mp h.symm
              rw [h0, inner_zero_left, norm_zero] at this
              linarith
          set vs := fun k => ‖ys k - zs k‖⁻¹ • (ys k - zs k) with hvsdef
          have hvs1 : ∀ k, ‖vs k‖ = 1 := fun k => by
            simp only [hvsdef, norm_smul, norm_inv, norm_norm]
            exact inv_mul_cancel₀ (hτpos k).ne'
          have hvsd : ∀ k, η < ⟪vs k, d⟫_ℝ := by
            intro k
            simp only [hvsdef]
            rw [real_inner_smul_left, inv_mul_eq_div, lt_div_iff₀ (hτpos k)]
            linarith [hyd k]
          have hys : ∀ k, zs k + ‖ys k - zs k‖ • vs k = ys k := by
            intro k
            simp only [hvsdef]
            rw [smul_smul, mul_inv_cancel₀ (hτpos k).ne', one_smul]; abel
          obtain ⟨v, -, φ, hφ, hvlim⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq
            (x := vs) (fun k => by simpa [mem_sphere_zero_iff_norm] using hvs1 k)
          have hvd : η ≤ ⟪v, d⟫_ℝ :=
            ge_of_tendsto (hvlim.inner tendsto_const_nhds)
              (Eventually.of_forall fun k => (hvsd (φ k)).le)
          have hQk : ∀ k : ℕ, ∃ x' : EuclideanSpace ℝ (Fin n), ∃ Λ : E, Λ ∈ polarCone K ∧
              ‖x' - zs (φ k)‖ < 1 / ((k:ℝ) + 1) ∧ ‖adjD G x' Λ - vs (φ k)‖ < 1 / ((k:ℝ) + 1) ∧
              max |⟪Λ, proj K (G x')⟫_ℝ| |⟪Λ, proj (polarCone K) (G x')⟫_ℝ| < 1 / ((k:ℝ) + 1) := by
            intro k
            refine hQ (zs (φ k)) (hzK (φ k)) (vs (φ k)) (hvs1 (φ k)) ‖ys (φ k) - zs (φ k)‖
              (hτpos (φ k)) (fun w hw => ?_) (1 / ((k:ℝ) + 1)) (by positivity)
            rw [hys]; exact hyn _ w hw
          choose xs' Λs hΛs hx1 hx2 hx3 using hQk
          have hone : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hφle : ∀ k, 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k:ℝ) + 1) := by
            intro k
            apply one_div_le_one_div_of_le (by positivity)
            have := hφ.id_le k
            simp only [id] at this
            exact_mod_cast Nat.add_le_add_right this 1
          have hmemOL : v ∈ StrictCQ.AGP.outerLimitWithin
              (fun p : EuclideanSpace ℝ (Fin n) × ℝ => KC G K p.1 p.2) Set.univ (xbar, 0) := by
            refine ⟨fun k => (xs' k, max |⟪Λs k, proj K (G (xs' k))⟫_ℝ|
                |⟪Λs k, proj (polarCone K) (G (xs' k))⟫_ℝ|), fun k => adjD G (xs' k) (Λs k),
              fun _ => Set.mem_univ _, ?_, ?_, fun k => ⟨Λs k, hΛs k, le_rfl, rfl⟩⟩
            · apply Tendsto.prodMk_nhds
              · rw [tendsto_iff_norm_sub_tendsto_zero]
                refine squeeze_zero (g := fun k : ℕ => 2 * (1 / ((k:ℝ) + 1))) (fun k => norm_nonneg _)
                  (fun k => ?_) (by have := hone.const_mul 2; rwa [mul_zero] at this)
                have e1 := norm_sub_le_norm_sub_add_norm_sub (xs' k) (zs (φ k)) xbar
                have e2 := hx1 k
                have e3 := hzx (φ k)
                have e4 := hφle k
                show ‖xs' k - xbar‖ ≤ 2 * (1 / ((k:ℝ) + 1))
                linarith
              · refine squeeze_zero (fun k => le_max_of_le_left (abs_nonneg _)) (fun k => (hx3 k).le) hone
            · rw [tendsto_iff_norm_sub_tendsto_zero]
              have hvn : Tendsto (fun k => ‖vs (φ k) - v‖) atTop (𝓝 0) :=
                tendsto_iff_norm_sub_tendsto_zero.mp hvlim
              refine squeeze_zero (g := fun k : ℕ => 1 / ((k:ℝ) + 1) + ‖vs (φ k) - v‖)
                (fun k => norm_nonneg _) (fun k => ?_) (by have := hone.add hvn; rwa [add_zero] at this)
              have e1 := norm_sub_le_norm_sub_add_norm_sub (adjD G (xs' k) (Λs k)) (vs (φ k)) v
              have e2 := hx2 k
              show ‖adjD G (xs' k) (Λs k) - v‖ ≤ 1 / ((k:ℝ) + 1) + ‖vs (φ k) - v‖
              linarith
          obtain ⟨Λ, hΛ, hmax, hadj⟩ := hreg hmemOL
          have hc : ⟪Λ, G xbar⟫_ℝ = 0 := by
            have := le_trans (le_max_left _ _) hmax
            rw [hGxbar] at this
            exact abs_nonpos_iff.mp this
          have := hLpolar Λ hΛ hc d hd
          rw [hadj] at this
          linarith
        have hΩcl : IsClosed {x : EuclideanSpace ℝ (Fin n) | G x ∈ K} := hKcl.preimage hGc
        have hΩne : ({x | G x ∈ K} : Set (EuclideanSpace ℝ (Fin n))).Nonempty := ⟨xbar, hfeas⟩
        have hdist : ∀ d ∈ linTangentCone G K xbar, ∀ η > (0:ℝ), ∃ t0 > (0:ℝ), ∀ t, 0 < t → t ≤ t0 →
            Metric.infDist (xbar + t • d) {x | G x ∈ K} ≤ 2 * η * t := by
          intro d hd η hη
          obtain ⟨ρ0, hρ0, hρ⟩ := hP d hd η hη
          refine ⟨ρ0 / (2 * ‖d‖ + 1), by positivity, fun t ht htt => ?_⟩
          obtain ⟨Ω, hΩ⟩ : ∃ Ω : Set (EuclideanSpace ℝ (Fin n)), Ω = {x | G x ∈ K} := ⟨_, rfl⟩
          rw [← hΩ]
          have hΩcl' : IsClosed Ω := hΩ ▸ hΩcl
          have hΩne' : Ω.Nonempty := hΩ ▸ hΩne
          have hxΩ : xbar ∈ Ω := by rw [hΩ]; exact hfeas
          have hmemΩ : ∀ w ∈ Ω, G w ∈ K := fun w hw => by rw [hΩ] at hw; exact hw
          have hΩmem : ∀ w, G w ∈ K → w ∈ Ω := fun w hw => by rw [hΩ]; exact hw
          obtain ⟨h, hhdef⟩ : ∃ h : ℝ → ℝ, h = fun s => Metric.infDist (xbar + s • d) Ω := ⟨_, rfl⟩
          have hcont : Continuous h := by
            rw [hhdef]; exact (Metric.continuous_infDist_pt Ω).comp (by fun_prop)
          have hlip : ∀ s s', h s' ≤ h s + |s' - s| * ‖d‖ := by
            intro s s'
            have := Metric.infDist_le_infDist_add_dist (s := Ω) (x := xbar + s' • d) (y := xbar + s • d)
            rw [dist_eq_norm (xbar + s' • d) (xbar + s • d)] at this
            rw [hhdef]
            have e : xbar + s' • d - (xbar + s • d) = (s' - s) • d := by rw [sub_smul]; abel
            rw [e, norm_smul, Real.norm_eq_abs] at this
            exact this
          have h0 : h 0 = 0 := by
            rw [hhdef]; simp only [zero_smul, add_zero]
            exact Metric.infDist_zero_of_mem hxΩ
          have hnn : ∀ s, 0 ≤ h s := fun s => by rw [hhdef]; exact Metric.infDist_nonneg
          have hsmall : ∀ s, 0 ≤ s → s ≤ t → 2 * s * ‖d‖ < ρ0 := by
            intro s hs hst
            have h1 : t * (2 * ‖d‖ + 1) ≤ ρ0 := by rwa [le_div_iff₀ (by positivity)] at htt
            linarith [norm_nonneg d, mul_le_mul_of_nonneg_right hst (norm_nonneg d)]
          apply le_of_forall_pos_le_add
          intro c hc
          have hf' : ∀ x ∈ Set.Ico 0 t, ∀ r, (fun s => if 0 < h s then η else ‖d‖) x < r →
              ∃ᶠ z in 𝓝[>] x, slope h x z < r := by
            intro x hx r hr
            by_cases hpos : 0 < h x
            · simp only [hpos, if_true] at hr
              obtain ⟨zx, hzx, hzd⟩ := hΩcl'.exists_infDist_eq_dist hΩne' (xbar + x • d)
              set e := xbar + x • d - zx with hedef
              have hen : ‖e‖ = h x := by
                rw [hhdef]; show _ = Metric.infDist _ Ω; rw [hzd, dist_eq_norm]
              have hepos : 0 < ‖e‖ := hen ▸ hpos
              have hed : ⟪e, d⟫_ℝ ≤ η * ‖e‖ := by
                apply hρ zx (hmemΩ zx hzx) ?_ (xbar + x • d) ?_
                · have h1 : ‖zx - xbar‖ ≤ ‖e‖ + x * ‖d‖ := by
                    have : zx - xbar = -(e) + x • d := by rw [hedef]; abel
                    rw [this]
                    calc ‖-e + x • d‖ ≤ ‖-e‖ + ‖x • d‖ := norm_add_le _ _
                      _ = ‖e‖ + x * ‖d‖ := by
                        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hx.1]
                  have h2 : ‖e‖ ≤ x * ‖d‖ := by
                    have := hlip 0 x
                    rw [h0, sub_zero, abs_of_nonneg hx.1] at this
                    linarith
                  have := hsmall x hx.1 hx.2.le
                  linarith
                · intro w hw
                  rw [← dist_eq_norm, ← dist_eq_norm, ← hzd]
                  exact Metric.infDist_le_dist_of_mem (hΩmem w hw)
              apply Eventually.frequently
              set D := ‖d‖ ^ 2 with hD
              have hD0 : 0 ≤ D := by positivity
              set δ := (r - η) * (2 * ‖e‖) / (D + 1) with hδ
              have hδpos : 0 < δ := by
                apply div_pos _ (by positivity)
                apply mul_pos (by linarith) (by positivity)
              filter_upwards [Ioo_mem_nhdsGT (show x < x + δ by linarith)] with z hz
              rw [slope_def_field]
              have hs : 0 < z - x := by linarith [hz.1]
              have hsδ : z - x < δ := by linarith [hz.2]
              have hbound : h z ≤ ‖e + (z - x) • d‖ := by
                rw [hhdef]; show Metric.infDist _ Ω ≤ _
                have := Metric.infDist_le_dist_of_mem (x := xbar + z • d) hzx
                rw [dist_eq_norm, show xbar + z • d - zx = e + (z - x) • d by
                  rw [hedef, sub_smul]; abel] at this
                exact this
              have hW : 2 * ‖e‖ * ((z - x) ^ 2 * D / (2 * ‖e‖)) = (z - x) ^ 2 * D := by
                field_simp
              have hWnn : 0 ≤ (z - x) ^ 2 * D / (2 * ‖e‖) := by positivity
              have hsq : ‖e + (z - x) • d‖ ≤ ‖e‖ + (z - x) * η + (z - x) ^ 2 * D / (2 * ‖e‖) := by
                rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero]
                rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
                have hη' : (z - x) * ⟪e, d⟫_ℝ ≤ (z - x) * (η * ‖e‖) := mul_le_mul_of_nonneg_left hed hs.le
                have hexp : (‖e‖ + (z - x) * η + (z - x) ^ 2 * D / (2 * ‖e‖)) ^ 2 = ‖e‖ ^ 2 + 2 * ‖e‖ * ((z - x) * η) + 2 * ‖e‖ * ((z - x) ^ 2 * D / (2 * ‖e‖)) + ((z - x) * η + (z - x) ^ 2 * D / (2 * ‖e‖)) ^ 2 := by ring
                rw [hexp, hW]
                linarith [sq_nonneg ((z - x) * η + (z - x) ^ 2 * D / (2 * ‖e‖)), hη']
              have hkey : (z - x) ^ 2 * D / (2 * ‖e‖) < (r - η) * (z - x) := by
                rw [div_lt_iff₀ (by positivity)]
                have : (z - x) * (D + 1) < (r - η) * (2 * ‖e‖) := by
                  rw [hδ, lt_div_iff₀ (by positivity)] at hsδ; linarith
                have h7 := mul_lt_mul_of_pos_left this hs
                linarith [sq_nonneg (z - x)]
              rw [div_lt_iff₀ hs]
              linarith
            · have hx0 : h x = 0 := le_antisymm (not_lt.mp hpos) (hnn x)
              simp only [hpos, if_false] at hr
              apply Eventually.frequently
              filter_upwards [self_mem_nhdsWithin] with z (hz : x < z)
              rw [slope_def_field, div_lt_iff₀ (by linarith)]
              have := hlip x z
              rw [hx0, abs_of_pos (by linarith)] at this
              linarith [mul_lt_mul_of_pos_left hr (sub_pos.mpr hz)]
          have hB' : ∀ x ∈ Set.Ico 0 t, HasDerivWithinAt (fun s => 2 * η * s + c) ((fun _ => 2 * η) x)
              (Set.Ici x) x := by
            intro x _
            have := ((hasDerivAt_id x).const_mul (2 * η)).add_const c
            simpa using this.hasDerivWithinAt
          have hbd : ∀ x ∈ Set.Ico 0 t, h x = (fun s => 2 * η * s + c) x →
              (fun s => if 0 < h s then η else ‖d‖) x < (fun _ => 2 * η) x := by
            intro x hx heq
            show (if 0 < h x then η else ‖d‖) < 2 * η
            have : 0 < h x := by rw [heq]; nlinarith [hx.1]
            simp only [this, if_true]
            linarith
          have := image_le_of_liminf_slope_right_lt_deriv_boundary' hcont.continuousOn hf'
            (B := fun s => 2 * η * s + c) (by show h 0 ≤ 2 * η * 0 + c; rw [h0]; linarith) (by fun_prop) hB' hbd
            (Set.right_mem_Icc.mpr ht.le)
          rw [hhdef] at this
          simpa using this
        have hLT : linTangentCone G K xbar ⊆ StrictCQ.CAKKT.tangentCone (feasSet G K) xbar := by
          intro d hd
          have hex : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t ≤ 1 / ((k:ℝ) + 1) ∧
              Metric.infDist (xbar + t • d) {x | G x ∈ K} ≤ 2 * (1 / ((k:ℝ) + 1)) * t := by
            intro k
            obtain ⟨t0, ht0, hh⟩ := hdist d hd (1 / ((k:ℝ) + 1)) (by positivity)
            exact ⟨min t0 (1 / ((k:ℝ) + 1)), lt_min ht0 (by positivity), min_le_right _ _,
              hh _ (lt_min ht0 (by positivity)) (min_le_left _ _)⟩
          choose t ht0 ht1 htd using hex
          have hz : ∀ k, ∃ zk ∈ {x : EuclideanSpace ℝ (Fin n) | G x ∈ K},
              Metric.infDist (xbar + t k • d) {x | G x ∈ K} = dist (xbar + t k • d) zk :=
            fun k => hΩcl.exists_infDist_eq_dist hΩne _
          choose zk hzk hzkd using hz
          have hone : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          refine ⟨t, fun k => (t k)⁻¹ • (zk k - xbar), ht0, ?_, ?_, fun k => ?_⟩
          · exact squeeze_zero (fun k => (ht0 k).le) ht1 hone
          · rw [tendsto_iff_norm_sub_tendsto_zero]
            refine squeeze_zero (g := fun k : ℕ => 2 * (1 / ((k:ℝ) + 1))) (fun _ => norm_nonneg _)
              (fun k => ?_) (by have := hone.const_mul 2; rwa [mul_zero] at this)
            have e1 : (t k)⁻¹ • (zk k - (xbar + t k • d)) = (t k)⁻¹ • (zk k - xbar) - d := by
              rw [show zk k - (xbar + t k • d) = (zk k - xbar) - t k • d by abel, smul_sub, smul_smul,
                inv_mul_cancel₀ (ht0 k).ne', one_smul]
            show ‖(t k)⁻¹ • (zk k - xbar) - d‖ ≤ 2 * (1 / ((k:ℝ) + 1))
            rw [← e1, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (ht0 k), norm_sub_rev,
              ← dist_eq_norm, ← hzkd k, inv_mul_le_iff₀ (ht0 k)]
            have := htd k
            linarith
          · show G (xbar + t k • ((t k)⁻¹ • (zk k - xbar))) ∈ K
            rw [smul_smul, mul_inv_cancel₀ (ht0 k).ne', one_smul, add_sub_cancel]
            exact hzk k
        exact ⟨Set.Subset.antisymm hTL hLT, hclosed⟩
