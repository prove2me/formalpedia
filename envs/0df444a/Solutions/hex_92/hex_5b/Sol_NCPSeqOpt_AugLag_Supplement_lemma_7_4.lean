-- Prove2me | solution 1 for NCPSeqOpt.AugLag.Supplement.lemma_7_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:11:04.315511+00:00
-- url     : https://prove2.me/submissions/af099125-f937-4929-b781-a028bfeab258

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
    (xbar : EuclideanSpace ℝ (Fin n)) (hfeas : G xbar ∈ K) :
    StrictCQ.CAKKT.limNormal (feasSet G K) xbar ⊆
      StrictCQ.AGP.outerLimitWithin (fun p => KC G K p.1 p.2) Set.univ (xbar, 0) := by
        · classical
          obtain ⟨hKne, hKcl, hKcv, hKsm⟩ := hK
          have key3 : ∀ a b c : E, ⟪a - b, c - b⟫_ℝ + ⟪a - c, b - c⟫_ℝ = ⟪c - b, c - b⟫_ℝ := by
            intro a b c
            rw [show b - c = -(c - b) by abel, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
            congr 1; abel
          have hproj : ∀ u : E, proj K u ∈ K ∧ ‖u - proj K u‖ = Metric.infDist u K ∧
              ⟪u - proj K u, proj K u⟫_ℝ = 0 ∧ (∀ k ∈ K, ⟪k, u - proj K u⟫_ℝ ≤ 0) ∧
              proj (polarCone K) u = u - proj K u := by
            intro u
            obtain ⟨y, hyK, hyd⟩ := hKcl.exists_infDist_eq_dist hKne u
            have hex : ∃ v, IsProj K u v := ⟨y, hyK, fun w hw => by
              rw [← dist_eq_norm, ← dist_eq_norm, ← hyd]; exact Metric.infDist_le_dist_of_mem hw⟩
            have hP : IsProj K u (proj K u) := by
              unfold proj; rw [dif_pos hex]; exact hex.choose_spec
            have hexP' : ∀ q, IsProj (polarCone K) u q → IsProj (polarCone K) u (proj (polarCone K) u) := by
              intro q hq
              have hexP : ∃ v, IsProj (polarCone K) u v := ⟨q, hq⟩
              unfold proj; rw [dif_pos hexP]; exact hexP.choose_spec
            set p := proj K u with hp
            have hpK : p ∈ K := hP.1
            have hdist : ‖u - p‖ = Metric.infDist u K := by
              apply le_antisymm
              · rw [hyd, dist_eq_norm]; exact hP.2 y hyK
              · rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hpK
            haveI : Nonempty K := ⟨⟨p, hpK⟩⟩
            have hinf : ‖u - p‖ = ⨅ w : K, ‖u - (w:E)‖ := by
              apply le_antisymm
              · exact le_ciInf (fun w => hP.2 w w.2)
              · exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨p, hpK⟩ : K)
            have hVI := (norm_eq_iInf_iff_real_inner_le_zero hKcv hpK).1 hinf
            have h0 := hVI 0 (by simpa using hKsm p hpK 0 le_rfl)
            have h2 := hVI ((2:ℝ) • p) (hKsm p hpK 2 (by norm_num))
            have horth : ⟪u - p, p⟫_ℝ = 0 := by
              have e1 : (0:E) - p = -p := by simp
              have e2 : (2:ℝ) • p - p = p := by rw [two_smul]; abel
              rw [e1, inner_neg_right] at h0
              rw [e2] at h2
              linarith
            have hpol : ∀ k ∈ K, ⟪k, u - p⟫_ℝ ≤ 0 := by
              intro k hk
              have := hVI k hk
              rw [inner_sub_right, horth, sub_zero, real_inner_comm] at this
              exact this
            have hKpcv : Convex ℝ (polarCone K) := by
              intro a ha b hb s t hs ht hst k hk
              have h1 : ⟪k, a⟫_ℝ ≤ 0 := ha k hk
              have h2 : ⟪k, b⟫_ℝ ≤ 0 := hb k hk
              show ⟪k, s • a + t • b⟫_ℝ ≤ 0
              rw [inner_add_right, inner_smul_right, inner_smul_right]
              nlinarith [mul_nonneg hs (neg_nonneg.2 h1), mul_nonneg ht (neg_nonneg.2 h2)]
            have hwP : u - p ∈ polarCone K := fun k hk => hpol k hk
            have hwIs : IsProj (polarCone K) u (u - p) := by
              refine ⟨hwP, fun k' hk' => ?_⟩
              have hpk' : ⟪p, k'⟫_ℝ ≤ 0 := hk' p hpK
              have e : u - (u - p) = p := by abel
              rw [e]
              have hpo : ⟪p, u - p⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
              have hexp : ‖u - k'‖^2 = ‖p‖^2 + 2 * (⟪p, u - p⟫_ℝ - ⟪p, k'⟫_ℝ) + ‖u - p - k'‖^2 := by
                have : u - k' = p + (u - p - k') := by abel
                rw [this, norm_add_sq_real, inner_sub_right]
              have : ‖p‖^2 ≤ ‖u - k'‖^2 := by rw [hexp, hpo]; nlinarith [sq_nonneg ‖u - p - k'‖]
              exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
            have hQ := hexP' _ hwIs
            haveI : Nonempty (polarCone K) := ⟨⟨u - p, hwP⟩⟩
            have isProj_inf : ∀ q, IsProj (polarCone K) u q →
                ‖u - q‖ = ⨅ w : polarCone K, ‖u - (w:E)‖ := fun q hq =>
              le_antisymm (le_ciInf (fun w => hq.2 w w.2))
                (ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨q, hq.1⟩ : polarCone K))
            set q := proj (polarCone K) u
            have v1 := (norm_eq_iInf_iff_real_inner_le_zero hKpcv hQ.1).1 (isProj_inf q hQ) (u - p) hwP
            have v2 := (norm_eq_iInf_iff_real_inner_le_zero hKpcv hwP).1 (isProj_inf _ hwIs) q hQ.1
            have hk3 := key3 u q (u - p)
            have hle : ⟪(u - p) - q, (u - p) - q⟫_ℝ ≤ 0 := by linarith
            have := real_inner_self_nonpos.1 hle
            refine ⟨hpK, hdist, horth, hpol, ?_⟩
            exact (sub_eq_zero.1 this).symm
          have hGd : Differentiable ℝ G := hG.differentiable one_ne_zero
          have hGc : Continuous G := hG.continuous
          have hdc : Continuous fun x => Metric.infDist (G x) K :=
            (Metric.continuous_infDist_pt K).comp hGc
          have core : ∀ z, G z ∈ K → ∀ v ∈ StrictCQ.CAKKT.regNormal (feasSet G K) z, ∀ ε : ℝ,
              0 < ε → ε ≤ 1 →
              ∃ x : EuclideanSpace ℝ (Fin n), ∃ Λ : E, Λ ∈ polarCone K ∧ ‖x - z‖ ≤ ε ∧
                ‖adjD G x Λ - v‖ ≤ ε ∧
                max |⟪Λ, proj K (G x)⟫_ℝ| |⟪Λ, proj (polarCone K) (G x)⟫_ℝ| ≤ ε := by
            · intro z hz v hv ε hε hε1
              obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhdsWithin_iff.1 (hv.2 (ε/8) (by positivity))
              set r := δ / 2 with hr
              have hr0 : 0 < r := by positivity
              set M : ℝ := 1 + ε / r with hM
              have hM1 : 1 ≤ M := by have : 0 ≤ ε / r := by positivity
                                     linarith
              have hM0 : 0 < M := by linarith
              have hMr : M * r = r + ε := by rw [hM]; field_simp
              set η : ℝ := ε^2 / (16 * M) with hη
              have hη0 : 0 < η := by positivity
              have hMη : M * η = ε^2/16 := by rw [hη]; field_simp
              have hηle : η ≤ ε^2/16 := by
                rw [hη]; exact div_le_div_of_nonneg_left (sq_nonneg ε) (by norm_num) (by linarith)
              set B := Metric.closedBall z r
              have hBc : IsCompact B := isCompact_closedBall z r
              set g : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ⟪v, x - z⟫_ℝ - ε/8 * ‖x - z‖ with hg
              have hgc : Continuous g := by fun_prop
              set S := B ∩ {x | η ≤ g x}
              have hSc : IsCompact S := hBc.inter_right (isClosed_le continuous_const hgc)
              have hSout : ∀ x ∈ S, G x ∉ K := by
                rintro x ⟨hxB, hxg⟩ hxK
                have hxball : x ∈ Metric.ball z δ := by
                  rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hxB; linarith
                have h1 : ⟪v, x - z⟫_ℝ ≤ ε / 8 * ‖x - z‖ := hδS ⟨hxball, hxK⟩
                have h2 : η ≤ ⟪v, x - z⟫_ℝ - ε/8 * ‖x - z‖ := hxg
                linarith
              obtain ⟨c, hc0, hcS⟩ : ∃ c > 0, ∀ x ∈ S, c ≤ Metric.infDist (G x) K := by
                rcases S.eq_empty_or_nonempty with hS | hS
                · exact ⟨1, one_pos, by simp [hS]⟩
                · obtain ⟨x0, hx0, hmin⟩ := hSc.exists_isMinOn hS hdc.continuousOn
                  exact ⟨_, (hKcl.notMem_iff_infDist_pos hKne).1 (hSout x0 hx0), fun x hx => hmin hx⟩
              set ρ : ℝ := (2 * ‖v‖ * r + 1) / c^2 with hρ
              have hρ0 : 0 < ρ := by positivity
              have hρc : ρ * c^2 = 2 * ‖v‖ * r + 1 := by rw [hρ]; field_simp
              set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => -⟪v, x - z⟫_ℝ + M/2 * ‖x - z‖^2 +
                ρ/2 * (Metric.infDist (G x) K)^2 with hφ
              have hφc : Continuous φ := by
                have := hdc
                fun_prop
              obtain ⟨xs, hxsB, hxmin⟩ :=
                hBc.exists_isMinOn ⟨z, Metric.mem_closedBall_self hr0.le⟩ hφc.continuousOn
              have hφz : φ z = 0 := by simp [hφ, Metric.infDist_zero_of_mem hz]
              have hφxs : φ xs ≤ 0 := hφz ▸ hxmin (Metric.mem_closedBall_self hr0.le)
              set s := ‖xs - z‖ with hs
              set d := Metric.infDist (G xs) K with hd
              have hs0 : 0 ≤ s := norm_nonneg _
              have hd0 : 0 ≤ d := Metric.infDist_nonneg
              have hsr : s ≤ r := by
                have := hxsB
                rw [Metric.mem_closedBall, dist_eq_norm] at this
                exact this
              have hφxs' : -⟪v, xs - z⟫_ℝ + M/2 * s^2 + ρ/2 * d^2 ≤ 0 := hφxs
              have hvle : ⟪v, xs - z⟫_ℝ ≤ ‖v‖ * s := real_inner_le_norm _ _
              have hdc' : d < c := by
                have h1 : ρ * d^2 ≤ 2 * ‖v‖ * r := by
                  have : 0 ≤ M/2 * s^2 := by positivity
                  linarith [mul_le_mul_of_nonneg_left hsr (norm_nonneg v)]
                have h2 : ρ * d^2 < ρ * c^2 := by linarith
                have h3 : d^2 < c^2 := lt_of_mul_lt_mul_left h2 hρ0.le
                exact (pow_lt_pow_iff_left₀ hd0 hc0.le two_ne_zero).1 h3
              have hgxs : g xs < η := by
                by_contra hcon
                push_neg at hcon
                have := hcS xs ⟨hxsB, hcon⟩
                linarith
              have hgxs' : ⟪v, xs - z⟫_ℝ < ε/8 * s + η := by
                have : ⟪v, xs - z⟫_ℝ - ε/8 * s < η := hgxs
                linarith
              have hmain : M/2 * s^2 + ρ/2 * d^2 < ε/8 * s + η := by linarith
              have hρd2 : 0 ≤ ρ/2 * d^2 := by positivity
              have hMs : M * s ≤ ε/2 := by
                by_contra hcon; push_neg at hcon
                have h0 : M/2 * s^2 < ε/8 * s + η := by linarith
                have h1 := mul_lt_mul_of_pos_left h0 hM0
                have hprod := mul_pos (by linarith : 0 < M * s - ε/2) (by positivity : 0 < M*s/2 + ε/8)
                have hexp : (M*s - ε/2)*(M*s/2+ε/8) = M*(M/2*s^2) - M*(ε/8*s+η) := by
                  rw [mul_add M, hMη]; ring
                linarith
              have hs_lt : s < r := by
                have : M * s < M * r := by rw [hMr]; linarith
                exact lt_of_mul_lt_mul_left this hM0.le
              have hsε2 : s ≤ ε/2 := by
                have := mul_le_mul_of_nonneg_right hM1 hs0
                rw [one_mul] at this
                linarith
              have hsε : s ≤ ε := by linarith
              have hρd : ρ * d^2 ≤ ε := by
                have h1 : ρ/2 * d^2 < ε/8 * s + η := by
                  have : 0 ≤ M/2 * s^2 := by positivity
                  linarith
                have h2 : ε/8 * s ≤ ε/8 * (ε/2) := mul_le_mul_of_nonneg_left hsε2 (by positivity)
                have h3 : ε^2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_left hε.le hε1
                linarith
              have hxs_ball : xs ∈ Metric.ball z r := by
                rw [Metric.mem_ball, dist_eq_norm]; exact hs_lt
              have hloc : IsLocalMin φ xs := hxmin.isLocalMin
                (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hxs_ball) Metric.ball_subset_closedBall)
              obtain ⟨hpK, hpd, horth, hpol, hq⟩ := hproj (G xs)
              set p := proj K (G xs) with hp
              set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => -⟪v, y - z⟫_ℝ + M/2 * ‖y - z‖^2 +
                ρ/2 * ‖G y - p‖^2 with hψ
              have hψloc : IsLocalMin ψ xs := by
                have hl : ∀ᶠ y in 𝓝 xs, φ xs ≤ φ y := hloc
                show ∀ᶠ y in 𝓝 xs, ψ xs ≤ ψ y
                refine hl.mono fun y hy => ?_
                have e1 : ψ xs = φ xs := by simp only [hψ, hφ, hpd]
                have e2 : φ y ≤ ψ y := by
                  simp only [hψ, hφ]
                  have h1 : Metric.infDist (G y) K ≤ ‖G y - p‖ := by
                    rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hpK
                  have h2 := pow_le_pow_left₀ Metric.infDist_nonneg h1 2
                  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ ρ/2)
                  linarith
                linarith
              have h1 : HasFDerivAt (fun y => ⟪v, y - z⟫_ℝ) (innerSL ℝ v) xs := by
                have := ((innerSL ℝ v).hasFDerivAt (x := xs)).sub_const (⟪v, z⟫_ℝ)
                have hfun : (fun y => ⟪v, y - z⟫_ℝ) = fun y => innerSL ℝ v y - ⟪v, z⟫_ℝ := by
                  funext y; rw [innerSL_apply_apply, inner_sub_right]
                rw [hfun]; exact this
              have h2 := ((hasFDerivAt_id xs).sub_const z).norm_sq
              have h3 := ((hGd xs).hasFDerivAt.sub_const p).norm_sq
              have hD := (h1.neg.add (h2.const_mul (M/2))).add (h3.const_mul (ρ/2))
              have hzero := hψloc.hasFDerivAt_eq_zero hD
              set Λ : E := ρ • (G xs - p) with hΛ
              set gv := adjD G xs Λ - v + M • (xs - z) with hgv
              have hev := congrArg (fun L => L gv) hzero
              simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
                ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
                ContinuousLinearMap.zero_apply, id, ContinuousLinearMap.id_apply, smul_eq_mul, two_smul] at hev
              have hgg : ⟪gv, gv⟫_ℝ = 0 := by
                have ha : ⟪adjD G xs Λ, gv⟫_ℝ = ρ * ⟪G xs - p, fderiv ℝ G xs gv⟫_ℝ := by
                  rw [adjD, ContinuousLinearMap.adjoint_inner_left, hΛ, real_inner_smul_left]
                conv_lhs => rw [hgv]
                rw [inner_add_left, inner_sub_left, real_inner_smul_left, ha]
                rw [← hgv]
                linarith
              have hgv0 : gv = 0 := by
                have := real_inner_self_nonpos.1 (le_of_eq hgg)
                exact this
              have hres : adjD G xs Λ - v = -(M • (xs - z)) := by
                rw [← add_eq_zero_iff_eq_neg]; exact hgv0
              refine ⟨xs, Λ, ?_, hsε, ?_, ?_⟩
              · intro k hk
                show ⟪k, ρ • (G xs - p)⟫_ℝ ≤ 0
                rw [real_inner_smul_right]
                have := mul_le_mul_of_nonneg_left (hpol k hk) hρ0.le
                rwa [mul_zero] at this
              · rw [hres, norm_neg, norm_smul, Real.norm_of_nonneg hM0.le, ← hs]
                exact hMs.trans (by linarith)
              · apply max_le
                · rw [hΛ, real_inner_smul_left, horth, mul_zero, abs_zero]; exact hε.le
                · rw [hq, hΛ, real_inner_smul_left, real_inner_self_eq_norm_sq, hpd, ← hd]
                  rw [abs_of_nonneg (by positivity)]
                  exact hρd
          intro w hw
          obtain ⟨zs, vs, hzΩ, hzt, hvt, hvN⟩ := hw
          have hc := fun k : ℕ => core (zs k) (hzΩ k) (vs k) (hvN k) (1 / ((k:ℝ) + 1)) (by positivity)
            (by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
          choose x Λ hΛ hxz hav hmax using hc
          refine ⟨fun k => (x k, 1 / ((k:ℝ) + 1)), fun k => adjD G (x k) (Λ k), fun _ => Set.mem_univ _,
            ?_, ?_, fun k => ⟨Λ k, hΛ k, hmax k, rfl⟩⟩
          · apply Tendsto.prodMk_nhds
            · have h1 : Tendsto (fun k => x k - zs k) atTop (𝓝 0) :=
                squeeze_zero_norm hxz tendsto_one_div_add_atTop_nhds_zero_nat
              simpa using h1.add hzt
            · exact tendsto_one_div_add_atTop_nhds_zero_nat
          · have h1 : Tendsto (fun k => adjD G (x k) (Λ k) - vs k) atTop (𝓝 0) :=
              squeeze_zero_norm hav tendsto_one_div_add_atTop_nhds_zero_nat
            simpa using h1.add hvt
