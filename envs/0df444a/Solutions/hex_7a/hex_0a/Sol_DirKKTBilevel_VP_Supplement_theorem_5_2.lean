-- Prove2me | solution 1 for DirKKTBilevel.VP.Supplement.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:36:36.595167+00:00
-- url     : https://prove2.me/submissions/9dae2f6a-74ee-41f4-9bed-5e565ce30c4c

import Mathlib
import Definitions.hex_b3.hex_0e.Def_DirKKTBilevel_VP_Model
import Definitions.hex_93.hex_83.Def_DirKKTBilevel_VP_Supplement_Variational
import Definitions.hex_5a.hex_17.Def_DirKKTBilevel_VP_Supplement_Sensitivity

open Filter Topology
open NonconvexSplitting.Shared SetConstrSOC.Directional DirKKTBilevel.VP

open DirKKTBilevel
open DirKKTBilevel.VP
open DirKKTBilevel.VP.Supplement
set_option maxHeartbeats 0

/-- Theorem 5.2, p. 25: let `(x̄, ȳ)` be a local minimizer of (BP), let `V` be directionally
Lipschitz continuous and directionally differentiable at `x̄` in direction `u` (with
`V'(x̄; u) = dV`), let `(u, v) ∈ C(x̄, ȳ)`, and let the directional quasi-normality (35)–(38) hold
at `(x̄, ȳ)` in direction `(u, v)`. Then the directional KKT condition of Theorem 5.1 holds, and
moreover there are `(λ_V, λ_g, λ_G)` with
`0 ∈ ∇F(x̄,ȳ) + λ_V∇f(x̄,ȳ) − λ_V∂ᶜV(x̄; u) × {0} + ∇g(x̄,ȳ)ᵀλ_g + ∇G(x̄,ȳ)ᵀλ_G`, `λ_V ≥ 0`,
`0 ≤ λ_g ⊥ g(x̄,ȳ)`, `λ_g ⊥ ∇g(x̄,ȳ)(u,v)`, `0 ≤ λ_G ⊥ G(x̄,ȳ)`, `λ_G ⊥ ∇G(x̄,ȳ)(u,v)`. -/
theorem solution {n m p q : ℕ} (F f : Z n m → ℝ) (g : Z n m → E p) (G : Z n m → E q)
    (hF : ContDiff ℝ 1 F) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hG : ContDiff ℝ 1 G)
    (x : E n) (y : E m) (u : E n) (v : E m) (dV : ℝ)
    (hmin : IsLocalMinBP F f g G x y)
    (hLip : DirLipschitzAtEReal (valueFn f g) x u)
    (hdiff : HasDirDerivAt (fun x' => (valueFn f g x').toReal) x u dV)
    (hcrit : criticalConeVP F f g G x y dV (WithLp.toLp 2 (u, v)))
    (hQN : IsDirQNVP f g G x y u v (dirClarke (valueFn f g) x u)) :
    DirKKTVP F f g G x y u v ∧
      DirKKTVPWith F f g G x y u v (dirClarke (valueFn f g) x u) := by
        set_option maxHeartbeats 5000000 in
          exact (by
            classical
            have hfeas : FeasBP f g G (WithLp.toLp 2 (x, y)) := hmin.1
            have hsol : y ∈ solMap f g x := hfeas.1
            have hgfeas : ∀ i, g (WithLp.toLp 2 (x, y)) i ≤ 0 := hsol.1
            have hGfeas : ∀ j, G (WithLp.toLp 2 (x, y)) j ≤ 0 := hfeas.2
            have hval : valueFn f g x = (f (WithLp.toLp 2 (x, y)) : EReal) := by
              apply le_antisymm
              · exact iInf_le_of_le y (iInf_le_of_le hsol.1 le_rfl)
              · apply le_iInf
                intro y'
                apply le_iInf
                intro hy'
                exact EReal.coe_le_coe_iff.mpr (hsol.2 y' hy')
            have hfinite : valueFn f g x ≠ ⊥ ∧ valueFn f g x ≠ ⊤ := by
              rw [hval]
              simp
            have hregular : ∀ (h : E n → ℝ) (a : E n), DifferentiableAt ℝ h a →
                IsRegularSubgrad (fun z => (h z : EReal)) a (gradient h a) := by
              intro h a hd
              refine ⟨by simp, ?_⟩
              intro e he
              have hb := hd.hasFDerivAt.isLittleO.bound he
              filter_upwards [hb] with z hz
              rw [← EReal.coe_add, EReal.coe_le_coe_iff]
              have hh : inner ℝ (gradient h a) (z - a) = fderiv ℝ h a (z - a) :=
                inner_gradient_left
              rw [hh]
              have hz' := (abs_le.mp (show |h z - h a - fderiv ℝ h a (z - a)| ≤
                e * ‖z - a‖ from hz)).1
              linarith
            have hVPiff : ∀ z : Z n m,
                FeasBP f g G z ↔
                  (∀ i, g z i ≤ 0) ∧ (∀ j, G z j ≤ 0) ∧
                  (f z : EReal) ≤ valueFn f g (WithLp.ofLp z).1 := by
              intro z
              constructor
              · rintro ⟨⟨hg', hf'⟩, hG'⟩
                refine ⟨hg', hG', ?_⟩
                apply le_iInf
                intro y'
                apply le_iInf
                intro hy'
                exact EReal.coe_le_coe_iff.mpr (hf' y' hy')
              · rintro ⟨hg', hG', hf'⟩
                refine ⟨⟨hg', ?_⟩, hG'⟩
                intro y' hy'
                apply EReal.coe_le_coe_iff.mp
                exact hf'.trans (iInf_le_of_le y' (iInf_le_of_le hy' le_rfl))
            have hregcongr : ∀ (φ ψ : E n → EReal) (a b : E n),
                φ =ᶠ[𝓝 a] ψ → IsRegularSubgrad φ a b → IsRegularSubgrad ψ a b := by
              intro φ ψ a b he hr
              have he0 := he.eq_of_nhds
              refine ⟨by simpa only [← he0] using hr.1, ?_⟩
              intro e he'
              filter_upwards [hr.2 e he', he] with z hz hez
              simpa only [← he0, ← hez] using hz
            have hsubnonempty : ∀ (φ : E n → EReal), DirLipschitzAtEReal φ x u →
                ∃ ξ : E n, ξ ∈ dirSubdiff φ x u ∧
                  -ξ ∈ dirSubdiff (fun a => -φ a) x u := by
              intro φ hφ
              rcases hφ with ⟨L, e, d, hL, he, hd, hfin, hl⟩
              let S : Set (E n) := {a | a - x ∈ DirKKTBilevel.VP.dirNbhd e d u}
              have hxS : x ∈ S := by
                change ‖x - x‖ < e ∧ _
                simp [he]
              have hφfin : φ x ≠ ⊥ ∧ φ x ≠ ⊤ := hfin x hxS
              have hls : LipschitzOnWith (NNReal.mk L hL.le) (fun a => (φ a).toReal) S := by
                apply LipschitzOnWith.of_dist_le_mul
                intro a ha b hb
                simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mk] using hl a b ha hb
              obtain ⟨H, hHlip, hHeq⟩ := hls.extend_real
              have hHφ : ∀ a ∈ S, (H a : EReal) = φ a := by
                intro a ha
                rw [← hHeq ha]
                exact EReal.coe_toReal (hfin a ha).2 (hfin a ha).1
              have hHφlocal : ∀ a ∈ interior S,
                  (fun z => (H z : EReal)) =ᶠ[𝓝 a] φ := by
                intro a ha
                filter_upwards [mem_interior_iff_mem_nhds.mp ha] with z hz
                exact hHφ z hz
              have hcenter : ∀ t : ℝ, 0 < t → t * ‖u‖ < e → x + t • u ∈ interior S := by
                intro t ht hte
                apply mem_interior_iff_mem_nhds.mpr
                have hnorm : Continuous (fun a : E n => ‖a - x‖) := by fun_prop
                have hc1 : ∀ᶠ a : E n in 𝓝 (x + t • u), ‖a - x‖ < e :=
                  (hnorm.continuousAt.eventually_lt_const (by simpa [norm_smul, abs_of_pos ht] using hte))
                by_cases hu : u = 0
                · filter_upwards [hc1] with a ha
                  change ‖a - x‖ < e ∧ _
                  simp [hu, ha]
                · have hc2 : Continuous (fun a : E n => ‖‖u‖ • (a - x) - ‖a - x‖ • u‖) := by fun_prop
                  have hc3 : Continuous (fun a : E n => d * ‖a - x‖ * ‖u‖) := by fun_prop
                  have hstrict : ‖‖u‖ • ((x + t • u) - x) - ‖(x + t • u) - x‖ • u‖ <
                      d * ‖(x + t • u) - x‖ * ‖u‖ := by
                    have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
                    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
                      smul_smul, mul_comm ‖u‖ t, sub_self, norm_zero]
                    exact mul_pos (mul_pos hd (mul_pos ht hnu)) hnu
                  have hangle := (hc2.continuousAt.eventually_lt hc3.continuousAt hstrict)
                  filter_upwards [hc1, hangle] with a ha hb
                  exact ⟨ha, hb.le⟩
              let c : ℝ := e / (2 * (‖u‖ + 1))
              have hc : 0 < c := by dsimp [c]; positivity
              let t : ℕ → ℝ := fun k => c / (k + 1 : ℝ)
              have ht : ∀ k, 0 < t k := by intro k; dsimp [t]; positivity
              have ht0 : Tendsto t atTop (𝓝 0) := by
                simpa [t, div_eq_mul_inv] using
                  tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
              have htbound : ∀ k, t k * ‖u‖ < e := by
                intro k
                have htk : t k ≤ c := by
                  dsimp [t]
                  exact div_le_self hc.le (by have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)
                have hce : c * ‖u‖ < e := by
                  dsimp [c]
                  rw [div_mul_eq_mul_div]
                  apply (div_lt_iff₀ (by positivity : 0 < 2 * (‖u‖ + 1))).mpr
                  nlinarith [norm_nonneg u]
                exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right htk (norm_nonneg u)) hce
              have hdense : Dense {a : E n | DifferentiableAt ℝ H a} := by
                exact MeasureTheory.Measure.dense_of_ae
                  (hHlip.ae_differentiableAt (μ := MeasureTheory.volume))
              have hchoose : ∀ k : ℕ, ∃ a : E n,
                  a ∈ interior S ∧ dist a (x + t k • u) < t k / (k + 1 : ℝ) ∧
                    DifferentiableAt ℝ H a := by
                intro k
                obtain ⟨a, ha, hda⟩ := hdense.inter_open_nonempty
                  (interior S ∩ Metric.ball (x + t k • u) (t k / (k + 1 : ℝ)))
                  (isOpen_interior.inter Metric.isOpen_ball)
                  ⟨x + t k • u, hcenter (t k) (ht k) (htbound k), Metric.mem_ball_self (by positivity)⟩
                exact ⟨a, ha.1, ha.2, hda⟩
              choose a haS hab hda using hchoose
              let us : ℕ → E n := fun k => (t k)⁻¹ • (a k - x)
              have haeq : ∀ k, x + t k • us k = a k := by
                intro k
                dsimp [us]
                rw [smul_smul, mul_inv_cancel₀ (ht k).ne', one_smul, add_sub_cancel]
              have husbound : ∀ k, ‖us k - u‖ ≤ 1 / (k + 1 : ℝ) := by
                intro k
                have heq : us k - u = (t k)⁻¹ • (a k - (x + t k • u)) := by
                  dsimp [us]
                  simp only [sub_add_eq_sub_sub, smul_sub, smul_smul, inv_mul_cancel₀ (ht k).ne', one_smul]
                rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ht k))]
                have hb := hab k
                rw [dist_eq_norm] at hb
                have hh := mul_lt_mul_of_pos_left hb (inv_pos.mpr (ht k))
                have hcalc : (t k)⁻¹ * (t k / (k + 1 : ℝ)) = 1 / (k + 1 : ℝ) := by
                  field_simp [(ht k).ne']
                rw [hcalc] at hh
                exact hh.le
              have hus : Tendsto us atTop (𝓝 u) := by
                apply tendsto_iff_norm_sub_tendsto_zero.mpr
                exact squeeze_zero (fun k => norm_nonneg _) husbound
                  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
              have ha0 : Tendsto a atTop (𝓝 x) := by
                have hh := (tendsto_const_nhds (x := x) (f := atTop)).add (ht0.smul hus)
                simpa only [zero_smul, add_zero, haeq] using hh
              have hgradbound : ∀ k, gradient H (a k) ∈ Metric.closedBall (0 : E n) L := by
                intro k
                rw [Metric.mem_closedBall, dist_zero_right, gradient]
                simpa only [LinearIsometryEquiv.norm_map, NNReal.coe_mk] using
                  norm_fderiv_le_of_lipschitz ℝ (x₀ := a k) hHlip
              obtain ⟨ξ, hξball, r, hr, hgr⟩ := (isCompact_closedBall (0 : E n) L).tendsto_subseq hgradbound
              have hr0 := hr.tendsto_atTop
              have hvals : Tendsto (fun k => φ (a k)) atTop (𝓝 (φ x)) := by
                have hh := EReal.tendsto_coe.mpr (hHlip.continuous.continuousAt.tendsto.comp ha0)
                have heq : (fun k => (H (a k) : EReal)) = (fun k => φ (a k)) := by
                  funext k
                  exact hHφ (a k) (interior_subset (haS k))
                simp only [Function.comp_def] at hh
                rw [heq, hHφ x hxS] at hh
                exact hh
              have hreg : ∀ k, IsRegularSubgrad φ (a k) (gradient H (a k)) := by
                intro k
                exact hregcongr _ _ _ _ (hHφlocal (a k) (haS k)) (hregular H (a k) (hda k))
              have hregneg : ∀ k, IsRegularSubgrad (fun z => -φ z) (a k) (-gradient H (a k)) := by
                intro k
                have hneg : gradient (fun z => -H z) (a k) = -gradient H (a k) := by
                  simp only [gradient, fderiv_fun_neg, map_neg]
                rw [← hneg]
                apply hregcongr (fun z => ((-H z : ℝ) : EReal)) (fun z => -φ z) (a k) _
                · filter_upwards [hHφlocal (a k) (haS k)] with z hz
                  simpa only [EReal.coe_neg] using congrArg Neg.neg hz
                · exact hregular (fun z => -H z) (a k) (hda k).neg
              refine ⟨ξ, ?_, ?_⟩
              · refine ⟨hφfin.2, hφfin.1, t ∘ r, us ∘ r, (fun k => gradient H (a k)) ∘ r,
                  (fun k => ht (r k)), ht0.comp hr0, hus.comp hr0, hgr, ?_, ?_⟩
                · simpa only [Function.comp_def, haeq] using hvals.comp hr0
                · intro k
                  simpa only [Function.comp_def, haeq] using hreg (r k)
              · refine ⟨by simpa using hφfin.1, by simpa using hφfin.2,
                  t ∘ r, us ∘ r, (fun k => -gradient H (a k)) ∘ r,
                  (fun k => ht (r k)), ht0.comp hr0, hus.comp hr0, hgr.neg, ?_, ?_⟩
                · simpa only [Function.comp_def, haeq] using (hvals.neg).comp hr0
                · intro k
                  simpa only [Function.comp_def, haeq] using hregneg (r k)
            have hregbound : ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
                (φ : X → EReal) (T : Set X) (a ξ : X) (L : ℝ),
                0 ≤ L → T ∈ 𝓝 a →
                (∀ z ∈ T, φ z ≠ ⊥ ∧ φ z ≠ ⊤) →
                (∀ z ∈ T, |(φ z).toReal - (φ a).toReal| ≤ L * ‖z - a‖) →
                IsRegularSubgrad φ a ξ → ‖ξ‖ ≤ L := by
              intro X _ _ φ T a ξ L hL hTa hfin hl hr
              have haT : a ∈ T := mem_of_mem_nhds hTa
              have haFin := hfin a haT
              apply le_of_forall_pos_le_add
              intro e he
              have hineq : ∀ᶠ z in 𝓝 a,
                  inner ℝ ξ (z - a) ≤ (L + e) * ‖z - a‖ := by
                filter_upwards [hr.2 e he, hTa] with z hz hzT
                have hzFin := hfin z hzT
                have hzr : (φ a).toReal + (inner ℝ ξ (z - a) - e * ‖z - a‖) ≤ (φ z).toReal := by
                  apply EReal.coe_le_coe_iff.mp
                  simpa only [EReal.coe_add, EReal.coe_toReal haFin.2 haFin.1,
                    EReal.coe_toReal hzFin.2 hzFin.1] using hz
                have hzl := (le_abs_self ((φ z).toReal - (φ a).toReal)).trans (hl z hzT)
                nlinarith
              have hpath : Tendsto (fun t : ℝ => a + t • ξ) (𝓝[>] 0) (𝓝 a) := by
                have hh : Tendsto (fun t : ℝ => a + t • ξ) (𝓝 0) (𝓝 (a + (0 : ℝ) • ξ)) :=
                  tendsto_const_nhds.add (tendsto_id.smul tendsto_const_nhds)
                simpa using hh.mono_left nhdsWithin_le_nhds
              have htmem : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
              obtain ⟨t, ht, htineq⟩ := Filter.Eventually.exists (Filter.Eventually.and htmem
                (hpath.eventually hineq))
              have ht' : 0 < t := ht
              have hh : t * ‖ξ‖ ^ 2 ≤ t * ((L + e) * ‖ξ‖) := by
                simpa only [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq,
                  norm_smul, Real.norm_eq_abs, abs_of_pos ht', mul_assoc, mul_left_comm (L + e) t]
                  using htineq
              have hh' := (mul_le_mul_iff_right₀ ht').mp hh
              by_cases hξ : ξ = 0
              · simpa only [hξ, norm_zero] using add_nonneg hL he.le
              · have hξ' : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
                nlinarith
            have hseqinterior : ∀ (e d : ℝ), 0 < e → 0 < d →
                ∀ (t : ℕ → ℝ) (us : ℕ → E n), (∀ k, 0 < t k) →
                Tendsto t atTop (𝓝 0) → Tendsto us atTop (𝓝 u) →
                ∀ᶠ k in atTop, x + t k • us k ∈
                  interior {a : E n | a - x ∈ DirKKTBilevel.VP.dirNbhd e d u} := by
              intro e d he hd t us ht ht0 hus
              let T : Set (E n) := {a | a - x ∈ DirKKTBilevel.VP.dirNbhd e d u}
              have hnorm0 : Tendsto (fun k => ‖t k • us k‖) atTop (𝓝 0) := by
                simpa using (ht0.smul hus).norm
              have hn := hnorm0.eventually_lt_const he
              by_cases hu : u = 0
              · filter_upwards [hn] with k hk
                apply mem_interior_iff_mem_nhds.mpr
                have hcont : Continuous (fun a : E n => ‖a - x‖) := by fun_prop
                have he' : ‖(x + t k • us k) - x‖ < e := by simpa using hk
                filter_upwards [hcont.continuousAt.eventually_lt_const he'] with a ha
                change ‖a - x‖ < e ∧ _
                simp [hu, ha]
              · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
                have ha : Tendsto (fun k => ‖‖u‖ • us k - ‖us k‖ • u‖) atTop (𝓝 0) := by
                  simpa only [sub_self, norm_zero] using
                    (((tendsto_const_nhds (x := ‖u‖) (f := atTop)).smul hus).sub
                      (hus.norm.smul (tendsto_const_nhds (x := u) (f := atTop)))).norm
                have hb : Tendsto (fun k => d * ‖us k‖ * ‖u‖) atTop (𝓝 (d * ‖u‖ * ‖u‖)) :=
                  (tendsto_const_nhds.mul hus.norm).mul_const _
                have hab := ha.eventually_lt hb (mul_pos (mul_pos hd hnu) hnu)
                filter_upwards [hn, hab] with k hk hka
                apply mem_interior_iff_mem_nhds.mpr
                have hnorm : Continuous (fun a : E n => ‖a - x‖) := by fun_prop
                have hc1 : ∀ᶠ a : E n in 𝓝 (x + t k • us k), ‖a - x‖ < e :=
                  hnorm.continuousAt.eventually_lt_const (by simpa using hk)
                have hc2 : Continuous (fun a : E n => ‖‖u‖ • (a - x) - ‖a - x‖ • u‖) := by fun_prop
                have hc3 : Continuous (fun a : E n => d * ‖a - x‖ * ‖u‖) := by fun_prop
                have hscale : ‖‖u‖ • ((x + t k • us k) - x) - ‖(x + t k • us k) - x‖ • u‖ =
                    t k * ‖‖u‖ • us k - ‖us k‖ • u‖ := by
                  calc
                    _ = ‖t k • (‖u‖ • us k - ‖us k‖ • u)‖ := by
                      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (ht k),
                        smul_sub, smul_smul, mul_comm ‖u‖ (t k)]
                    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht k)]
                have hstrict : ‖‖u‖ • ((x + t k • us k) - x) - ‖(x + t k • us k) - x‖ • u‖ <
                    d * ‖(x + t k • us k) - x‖ * ‖u‖ := by
                  rw [hscale]
                  simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (ht k),
                    mul_assoc, mul_left_comm d (t k)] using mul_lt_mul_of_pos_left hka (ht k)
                filter_upwards [hc1, hc2.continuousAt.eventually_lt hc3.continuousAt hstrict] with a ha hb
                exact ⟨ha, hb.le⟩
            obtain ⟨ξ₀, hξ₀, hnegξ₀⟩ := hsubnonempty (valueFn f g) hLip
            have hsubbounded : ∀ (φ : E n → EReal), DirLipschitzAtEReal φ x u →
                ∃ L : ℝ, 0 < L ∧ ∀ ξ ∈ dirSubdiff φ x u, ‖ξ‖ ≤ L := by
              intro φ hφ
              rcases hφ with ⟨L, e, d, hL, he, hd, hfin, hl⟩
              refine ⟨L, hL, ?_⟩
              intro ξ hξ
              rcases hξ with ⟨hxt, hxb, t, us, ξs, ht, ht0, hus, hξs, hvals, hreg⟩
              have hi := hseqinterior e d he hd t us ht ht0 hus
              have hbound : ∀ᶠ k in atTop, ‖ξs k‖ ≤ L := by
                filter_upwards [hi] with k hk
                apply hregbound φ {a : E n | a - x ∈ DirKKTBilevel.VP.dirNbhd e d u}
                  (x + t k • us k) (ξs k) L hL.le (mem_interior_iff_mem_nhds.mp hk) hfin
                  (fun z hz => hl z _ hz ((interior_subset (s := {a : E n | a - x ∈ DirKKTBilevel.VP.dirNbhd e d u})) hk)) (hreg k)
              exact le_of_tendsto hξs.norm hbound
            have hsubclosed : ∀ (φ : E n → EReal), DirLipschitzAtEReal φ x u →
                IsClosed (dirSubdiff φ x u) := by
              intro φ hφ
              apply IsSeqClosed.isClosed
              intro ξs ξ hmem hlim
              rcases hφ with ⟨L, e, d, hL, he, hd, hfin, hl⟩
              let eps : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
              have heps : ∀ k, 0 < eps k := by intro k; dsimp [eps]; positivity
              have heps0 : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
              have hchoose : ∀ k : ℕ, ∃ (t : ℝ) (a b : E n),
                  0 < t ∧ t < eps k ∧ ‖a - u‖ < eps k ∧ ‖b - ξs k‖ < eps k ∧
                  IsRegularSubgrad φ (x + t • a) b := by
                intro k
                rcases hmem k with ⟨_, _, t, a, b, ht, ht0, ha, hb, _, hr⟩
                have ht' := ht0.eventually_lt_const (heps k)
                have ha' : ∀ᶠ r in atTop, ‖a r - u‖ < eps k := by
                  simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp ha (eps k) (heps k))
                have hb' : ∀ᶠ r in atTop, ‖b r - ξs k‖ < eps k := by
                  simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hb (eps k) (heps k))
                obtain ⟨r, htr, har, hbr⟩ := (ht'.and (ha'.and hb')).exists
                exact ⟨t r, a r, b r, ht r, htr, har, hbr, hr r⟩
              choose t a b ht hte ha hb hr using hchoose
              have ht0 : Tendsto t atTop (𝓝 0) :=
                squeeze_zero (fun k => (ht k).le) (fun k => (hte k).le) heps0
              have ha0 : Tendsto a atTop (𝓝 u) := by
                apply tendsto_iff_norm_sub_tendsto_zero.mpr
                exact squeeze_zero (fun k => norm_nonneg _) (fun k => (ha k).le) heps0
              have hb0 : Tendsto b atTop (𝓝 ξ) := by
                apply tendsto_iff_norm_sub_tendsto_zero.mpr
                have hξs0 := tendsto_iff_norm_sub_tendsto_zero.mp hlim
                have hbound : ∀ k, ‖b k - ξ‖ ≤ eps k + ‖ξs k - ξ‖ := by
                  intro k
                  exact (norm_sub_le_norm_sub_add_norm_sub (b k) (ξs k) ξ).trans (add_le_add_left (hb k).le _)
                exact squeeze_zero (fun k => norm_nonneg _) hbound (by simpa using heps0.add hξs0)
              have haPos : Tendsto (fun k => x + t k • a k) atTop (𝓝 x) := by
                simpa only [zero_smul, add_zero] using
                  (tendsto_const_nhds (x := x) (f := atTop)).add (ht0.smul ha0)
              have hxin : x - x ∈ DirKKTBilevel.VP.dirNbhd e d u := by
                change ‖x - x‖ < e ∧ _
                simp [he]
              have hfx := hfin x hxin
              have hi := hseqinterior e d he hd t a ht ht0 ha0
              have hpoint : ∀ᶠ k in atTop,
                  x + t k • a k - x ∈ DirKKTBilevel.VP.dirNbhd e d u := by
                filter_upwards [hi] with k hk
                exact (interior_subset (s := {a : E n | a - x ∈ DirKKTBilevel.VP.dirNbhd e d u})) hk
              have hvalsreal : Tendsto (fun k => (φ (x + t k • a k)).toReal) atTop (𝓝 (φ x).toReal) := by
                apply tendsto_iff_norm_sub_tendsto_zero.mpr
                have hbound : ∀ᶠ k in atTop,
                    ‖(φ (x + t k • a k)).toReal - (φ x).toReal‖ ≤ L * ‖t k • a k‖ := by
                  filter_upwards [hpoint] with k hk
                  simpa only [Real.norm_eq_abs, add_sub_cancel_left] using hl _ x hk hxin
                apply squeeze_zero' (Filter.Eventually.of_forall (fun k => norm_nonneg _)) hbound
                simpa only [zero_smul, norm_zero, mul_zero] using tendsto_const_nhds.mul (ht0.smul ha0).norm
              have hvals : Tendsto (fun k => φ (x + t k • a k)) atTop (𝓝 (φ x)) := by
                have hh := EReal.tendsto_coe.mpr hvalsreal
                rw [EReal.coe_toReal hfx.2 hfx.1] at hh
                apply hh.congr'
                filter_upwards [hpoint] with k hk
                exact EReal.coe_toReal (hfin _ hk).2 (hfin _ hk).1
              exact ⟨hfx.2, hfx.1, t, a, b, ht, ht0, ha0, hb0, hvals, hr⟩
            have hsubcompact : ∀ (φ : E n → EReal), DirLipschitzAtEReal φ x u →
                IsCompact (dirSubdiff φ x u) := by
              intro φ hφ
              obtain ⟨L, hL, hbound⟩ := hsubbounded φ hφ
              apply (isCompact_closedBall (0 : E n) L).of_isClosed_subset (hsubclosed φ hφ)
              intro ξ hξ
              simpa only [Metric.mem_closedBall, dist_zero_right] using hbound ξ hξ
            have hcompactHull : ∀ (T : Set (E n)), IsCompact T → IsCompact (convexHull ℝ T) := by
              intro T hT
              let N := Module.finrank ℝ (E n) + 1
              let A : ℕ → Set (E n) := fun k =>
                (fun p : (Fin k → E n) × (Fin k → ℝ) => ∑ i, p.2 i • p.1 i) ''
                  ({a : Fin k → E n | ∀ i, a i ∈ T} ×ˢ stdSimplex ℝ (Fin k))
              have hAcompact : ∀ k, IsCompact (A k) := by
                intro k
                apply ((isCompact_pi_infinite fun i : Fin k => hT).prod
                  (isCompact_stdSimplex ℝ (Fin k))).image
                fun_prop
              have hrepr : convexHull ℝ T = ⋃ k : Fin (N + 1), A k.val := by
                apply Set.Subset.antisymm
                · intro z hz
                  rw [convexHull_eq_union] at hz
                  rcases Set.mem_iUnion.mp hz with ⟨t, hz⟩
                  rcases Set.mem_iUnion.mp hz with ⟨htT, hz⟩
                  rcases Set.mem_iUnion.mp hz with ⟨htI, hz⟩
                  have hcard : Fintype.card t ≤ N :=
                    htI.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
                  let k : Fin (N + 1) := ⟨Fintype.card t, Nat.lt_succ_iff.mpr hcard⟩
                  apply Set.mem_iUnion.mpr
                  refine ⟨k, ?_⟩
                  rw [t.finite_toSet.convexHull_eq_image] at hz
                  rcases hz with ⟨w, hw, hwz⟩
                  let e : t ≃ Fin (Fintype.card t) := Fintype.equivFin t
                  let a : Fin (Fintype.card t) → E n := fun i => (e.symm i).val
                  let b : Fin (Fintype.card t) → ℝ := fun i => w (e.symm i)
                  refine ⟨(a, b), ⟨?_, ?_⟩, ?_⟩
                  · intro i
                    exact htT (e.symm i).property
                  · refine ⟨fun i => hw.1 (e.symm i), ?_⟩
                    have hw2 : ∑ i : t, w i = 1 := by
                      convert hw.2 using 1 <;> congr 1 <;> ext i <;> simp
                    simpa only [b] using (e.symm.sum_comp w).trans hw2
                  · have hsum : ∑ i : Fin (Fintype.card t), b i • a i = ∑ i : t, w i • (i : E n) := by
                      exact e.symm.sum_comp (fun i : t => w i • (i : E n))
                    change ∑ i : Fin (Fintype.card t), b i • a i = z
                    rw [hsum]
                    have hwz2 : (∑ i : t, w i • (i : E n)) = z := by
                      convert hwz using 1 <;> simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
                      congr 1 <;> ext i <;> simp
                    exact hwz2
                · intro z hz
                  obtain ⟨k, hzk⟩ := Set.mem_iUnion.mp hz
                  rcases hzk with ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩
                  exact mem_convexHull_of_exists_fintype b a hb.1 hb.2 ha hab
              rw [hrepr]
              exact isCompact_iUnion fun k => hAcompact k.val
            have hmean : ∀ (H : E n → ℝ) (K : NNReal) (a w : E n) (R c t : ℝ),
                LipschitzWith K H → 0 < R → 0 ≤ t → t * ‖w‖ < R / 2 →
                (∀ z ∈ Metric.ball a R, DifferentiableAt ℝ H z → fderiv ℝ H z w ≤ c) →
                H (a + t • w) - H a ≤ c * t := by
              intro H K a w R c t hH hR ht htR hder
              let M : ℝ →L[ℝ] E n := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w
              have hae : ∀ᵐ p : E n ∂MeasureTheory.volume,
                  ∀ᵐ s : ℝ ∂MeasureTheory.volume, DifferentiableAt ℝ H (p + s • w) :=
                (MeasureTheory.ae_ae_add_linearMap_mem_iff M.toLinearMap
                  MeasureTheory.volume MeasureTheory.volume (measurableSet_of_differentiableAt ℝ H)).mpr
                    (hH.ae_differentiableAt (μ := MeasureTheory.volume))
              have hdense := MeasureTheory.Measure.dense_of_ae hae
              have hpbound : ∀ p ∈ Metric.ball a (R / 2),
                  (∀ᵐ s : ℝ ∂MeasureTheory.volume, DifferentiableAt ℝ H (p + s • w)) →
                  H (p + t • w) - H p ≤ c * t := by
                intro p hp hpd
                have hl := hH.comp ((LipschitzWith.const p).add M.lipschitz)
                have hac : AbsolutelyContinuousOnInterval (fun s : ℝ => H (p + s • w)) 0 t :=
                  hl.lipschitzOnWith.absolutelyContinuousOnInterval
                have hb : (fun s : ℝ => deriv (fun r : ℝ => H (p + r • w)) s) ≤ᵐ[
                    MeasureTheory.volume.restrict (Set.Icc 0 t)] (fun _ => c) := by
                  apply (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
                  filter_upwards [hpd] with s hs hst
                  have hz : p + s • w ∈ Metric.ball a R := by
                    rw [Metric.mem_ball, dist_eq_norm]
                    have hpn : ‖p - a‖ < R / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hp
                    have heq : p + s • w - a = (p - a) + s • w := by abel
                    rw [heq]
                    calc
                      ‖(p - a) + s • w‖ ≤ ‖p - a‖ + ‖s • w‖ := norm_add_le _ _
                      _ = ‖p - a‖ + s * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hst.1]
                      _ ≤ ‖p - a‖ + t * ‖w‖ := add_le_add_right (mul_le_mul_of_nonneg_right hst.2 (norm_nonneg w)) _
                      _ < R := by linarith
                  have hslope := hs.hasFDerivAt.comp_hasDerivAt s
                    (((hasDerivAt_id s).smul_const w).const_add p)
                  rw [show deriv (fun r : ℝ => H (p + r • w)) s = fderiv ℝ H (p + s • w) w by
                    simpa only [one_smul, Function.comp_def, id_eq] using hslope.deriv]
                  exact hder _ hz hs
                have hi := intervalIntegral.integral_mono_ae_restrict ht
                  hac.intervalIntegrable_deriv (intervalIntegrable_const) hb
                rw [hac.integral_deriv_eq_sub] at hi
                simpa only [zero_smul, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
                  mul_comm t c] using hi
              by_contra hn
              have hgt : c * t < H (a + t • w) - H a := lt_of_not_ge hn
              let U : Set (E n) := Metric.ball a (R / 2) ∩ {p | c * t < H (p + t • w) - H p}
              have hU : IsOpen U := Metric.isOpen_ball.inter
                (isOpen_lt continuous_const ((hH.continuous.comp (continuous_id.add continuous_const)).sub hH.continuous))
              have haU : a ∈ U := ⟨Metric.mem_ball_self (by linarith), hgt⟩
              obtain ⟨p, hpU, hpd⟩ := hdense.inter_open_nonempty U hU ⟨a, haU⟩
              exact (not_lt_of_ge (hpbound p hpU.1 hpd)) hpU.2
            have hsuper : ∀ (H : E n → ℝ) (K : NNReal) (a ξ w : E n) (R c : ℝ),
                LipschitzWith K H → 0 < R →
                (∀ z ∈ Metric.ball a R, DifferentiableAt ℝ H z → fderiv ℝ H z w ≤ c) →
                IsRegularSubgrad (fun z => ((-H z : ℝ) : EReal)) a ξ →
                inner ℝ (-ξ) w ≤ c := by
              intro H K a ξ w R c hH hR hder hreg
              have hbound : ∀ e : ℝ, 0 < e → inner ℝ (-ξ) w ≤ c + e * ‖w‖ := by
                intro e he
                have hpath : Tendsto (fun t : ℝ => a - t • w) (𝓝[>] 0) (𝓝 a) := by
                  have hh := (tendsto_const_nhds (x := a) (f := 𝓝[>] (0 : ℝ))).sub
                    ((tendsto_id.mono_left nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := w) (f := 𝓝[>] (0 : ℝ))))
                  simpa only [zero_smul, sub_zero, id_eq] using hh
                have htime : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
                  tendsto_id.mono_left nhdsWithin_le_nhds
                have htSmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖w‖ < R / 4 := by
                  have hh : Tendsto (fun t : ℝ => t * ‖w‖) (𝓝[>] 0) (𝓝 0) := by
                    simpa using htime.mul_const ‖w‖
                  exact hh.eventually_lt_const (by linarith)
                have htpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
                obtain ⟨t, ht, hts, htr⟩ := (htpos.and
                  (htSmall.and (hpath.eventually (hreg.2 e he)))).exists
                have hm : H a - H (a - t • w) ≤ c * t := by
                  have hh := hmean H K (a - t • w) w (R / 2) c t hH (by linarith) ht.le
                    (by linarith) ?_
                  · simpa only [sub_add_cancel] using hh
                  · intro z hz hzd
                    apply hder z _ hzd
                    rw [Metric.mem_ball] at hz ⊢
                    have hd : dist (a - t • w) a = t * ‖w‖ := by
                      rw [dist_eq_norm]
                      have heq : a - t • w - a = -(t • w) := by abel
                      rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
                    exact (dist_triangle z (a - t • w) a).trans_lt (by rw [hd]; linarith)
                rw [← EReal.coe_add, EReal.coe_le_coe_iff] at htr
                have heq : a - t • w - a = -(t • w) := by abel
                rw [heq, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
                  Real.norm_eq_abs, abs_of_pos ht] at htr
                rw [inner_neg_left]
                nlinarith
              have hlim : Tendsto (fun e : ℝ => c + e * ‖w‖) (𝓝[>] 0) (𝓝 c) := by
                have htime : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
                  tendsto_id.mono_left nhdsWithin_le_nhds
                have hh := (tendsto_const_nhds (x := c) (f := 𝓝[>] (0 : ℝ))).add (htime.mul_const ‖w‖)
                simpa only [zero_mul, add_zero] using hh
              have htpos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
              exact ge_of_tendsto hlim (by filter_upwards [htpos] with e he using hbound e he)
            have hsign : ∀ (φ : E n → EReal), DirLipschitzAtEReal φ x u →
                ∀ ξ ∈ dirSubdiff (fun z => -φ z) x u, -ξ ∈ dirClarke φ x u := by
              intro φ hφ ξ hξ
              have hcompact := hcompactHull _ (hsubcompact φ hφ)
              rcases hφ with ⟨L, e, d, hL, he, hd, hfin, hl⟩
              let T : Set (E n) := {a | a - x ∈ DirKKTBilevel.VP.dirNbhd e d u}
              have hxT : x ∈ T := by
                change ‖x - x‖ < e ∧ _
                simp [he]
              have hls : LipschitzOnWith (NNReal.mk L hL.le) (fun a => (φ a).toReal) T := by
                apply LipschitzOnWith.of_dist_le_mul
                intro a ha b hb
                simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mk] using hl a b ha hb
              obtain ⟨H, hHlip, hHeq⟩ := hls.extend_real
              have hHφ : ∀ a ∈ T, (H a : EReal) = φ a := by
                intro a ha
                rw [← hHeq ha]
                exact EReal.coe_toReal (hfin a ha).2 (hfin a ha).1
              have hHφlocal : ∀ a ∈ interior T,
                  (fun z => (H z : EReal)) =ᶠ[𝓝 a] φ := by
                intro a ha
                filter_upwards [mem_interior_iff_mem_nhds.mp ha] with z hz
                exact hHφ z hz
              by_contra hbad
              obtain ⟨ℓ, c, hsep, hsepξ⟩ := geometric_hahn_banach_closed_point
                (convex_convexHull ℝ (dirSubdiff φ x u)) hcompact.isClosed hbad
              let w : E n := (InnerProductSpace.toDual ℝ (E n)).symm ℓ
              have hℓ : ∀ z : E n, ℓ z = inner ℝ z w := by
                intro z
                rw [real_inner_comm]
                change ℓ z = (InnerProductSpace.toDual ℝ (E n) w) z
                rw [show InnerProductSpace.toDual ℝ (E n) w = ℓ from
                  (InnerProductSpace.toDual ℝ (E n)).apply_symm_apply ℓ]
              let eps : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
              have heps : ∀ k, 0 < eps k := by intro k; dsimp [eps]; positivity
              have heps0 : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
              have hnear : ∃ N : ℕ, ∀ t : ℝ, 0 < t → t < eps N →
                  ∀ a : E n, ‖a - u‖ < eps N → x + t • a ∈ interior T →
                  DifferentiableAt ℝ H (x + t • a) → ℓ (gradient H (x + t • a)) ≤ c := by
                by_contra hn
                push_neg at hn
                choose ts hts htse as has hT hds hgrad using hn
                have ht0 : Tendsto ts atTop (𝓝 0) :=
                  squeeze_zero (fun k => (hts k).le) (fun k => (htse k).le) heps0
                have ha0 : Tendsto as atTop (𝓝 u) := by
                  apply tendsto_iff_norm_sub_tendsto_zero.mpr
                  exact squeeze_zero (fun k => norm_nonneg _) (fun k => (has k).le) heps0
                let zs : ℕ → E n := fun k => x + ts k • as k
                have hz0 : Tendsto zs atTop (𝓝 x) := by
                  simpa only [zs, zero_smul, add_zero] using
                    (tendsto_const_nhds (x := x) (f := atTop)).add (ht0.smul ha0)
                have hgb : ∀ k, gradient H (zs k) ∈ Metric.closedBall (0 : E n) L := by
                  intro k
                  rw [Metric.mem_closedBall, dist_zero_right, gradient]
                  simpa only [LinearIsometryEquiv.norm_map, NNReal.coe_mk] using
                    norm_fderiv_le_of_lipschitz ℝ (x₀ := zs k) hHlip
                obtain ⟨η, hηball, r, hr, hηlim⟩ :=
                  (isCompact_closedBall (0 : E n) L).tendsto_subseq hgb
                have hr0 := hr.tendsto_atTop
                have hvals : Tendsto (fun k => φ (zs k)) atTop (𝓝 (φ x)) := by
                  have hh := EReal.tendsto_coe.mpr (hHlip.continuous.tendsto x |>.comp hz0)
                  rw [hHφ x hxT] at hh
                  apply hh.congr'
                  filter_upwards with k
                  exact hHφ (zs k) (interior_subset (hT k))
                have hreg : ∀ k, IsRegularSubgrad φ (zs k) (gradient H (zs k)) := by
                  intro k
                  exact hregcongr _ _ _ _ (hHφlocal _ (hT k)) (hregular H _ (hds k))
                have hη : η ∈ dirSubdiff φ x u := by
                  refine ⟨(hfin x hxT).2, (hfin x hxT).1, ts ∘ r, as ∘ r,
                    (fun k => gradient H (zs k)) ∘ r, (fun k => hts (r k)), ht0.comp hr0,
                    ha0.comp hr0, hηlim, ?_, ?_⟩
                  · exact hvals.comp hr0
                  · intro k
                    exact hreg (r k)
                have hcη : c ≤ ℓ η := ge_of_tendsto (ℓ.continuous.tendsto η |>.comp hηlim)
                  (Filter.Eventually.of_forall (fun k => (hgrad (r k)).le))
                exact (not_lt_of_ge hcη) (hsep η (subset_convexHull ℝ _ hη))
              obtain ⟨N, hN⟩ := hnear
              rcases hξ with ⟨hξtop, hξbot, ts, as, ξs, hts, ht0, has, hξs, hvals, hregs⟩
              have hTseq := hseqinterior e d he hd ts as hts ht0 has
              have htN := ht0.eventually_lt_const (heps N)
              have haN : ∀ᶠ k in atTop, ‖as k - u‖ < eps N := by
                simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp has (eps N) (heps N)
              have hbound : ∀ᶠ k in atTop, ℓ (-ξs k) ≤ c := by
                filter_upwards [hTseq, htN, haN] with k hk htk hak
                let a := x + ts k • as k
                have haT : a ∈ interior T := hk
                have hball : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ Metric.ball a R,
                    z ∈ interior T ∧ ‖(ts k)⁻¹ • (z - x) - u‖ < eps N := by
                  have hcont : Continuous (fun z : E n => ‖(ts k)⁻¹ • (z - x) - u‖) := by fun_prop
                  have heq : (ts k)⁻¹ • (a - x) = as k := by
                    dsimp only [a]
                    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hts k).ne', one_smul]
                  have hevent : ∀ᶠ z in 𝓝 a, ‖(ts k)⁻¹ • (z - x) - u‖ < eps N :=
                    hcont.continuousAt.eventually_lt_const (by change ‖(ts k)⁻¹ • (a - x) - u‖ < eps N; rwa [heq])
                  exact Metric.mem_nhds_iff.mp (Filter.inter_mem (isOpen_interior.mem_nhds haT) hevent)
                obtain ⟨R, hR, hRb⟩ := hball
                rw [hℓ]
                apply hsuper H _ a (ξs k) w R c hHlip hR
                · intro z hz hzd
                  rw [← inner_gradient_left, ← hℓ]
                  have hrepr : x + ts k • ((ts k)⁻¹ • (z - x)) = z := by
                    rw [smul_smul, mul_inv_cancel₀ (hts k).ne', one_smul, add_sub_cancel]
                  have hb := hN (ts k) (hts k) htk ((ts k)⁻¹ • (z - x)) (hRb z hz).2
                  rw [hrepr] at hb
                  exact hb (hRb z hz).1 hzd
                · apply hregcongr (fun z => -φ z) (fun z => ((-H z : ℝ) : EReal)) a _ _ (hregs k)
                  filter_upwards [hHφlocal a haT] with z hz
                  rw [EReal.coe_neg, hz]
              have hlimit := ℓ.continuous.tendsto (-ξ) |>.comp hξs.neg
              exact (not_lt_of_ge (le_of_tendsto hlimit hbound)) hsepξ
            have hnormalized : ∀ (a b : ℝ) (lg : E p) (lG : E q) (ξ : E n),
                0 < a → ξ ∈ dirSubdiff (fun z => -valueFn f g z) x u →
                -ξ ∈ dirClarke (valueFn f g) x u →
                a • gradient F (WithLp.toLp 2 (x, y)) + b • gradient f (WithLp.toLp 2 (x, y))
                  + b • (WithLp.toLp 2 (ξ, 0) : Z n m)
                  + ∑ i, lg i • gradient (fun z => g z i) (WithLp.toLp 2 (x, y))
                  + ∑ j, lG j • gradient (fun z => G z j) (WithLp.toLp 2 (x, y)) = 0 →
                0 ≤ b → (∀ i, 0 ≤ lg i) →
                (∑ i, lg i * g (WithLp.toLp 2 (x, y)) i = 0) →
                (∑ i, lg i * fderiv ℝ (fun z => g z i) (WithLp.toLp 2 (x, y))
                  (WithLp.toLp 2 (u, v)) = 0) →
                (∀ j, 0 ≤ lG j) →
                (∑ j, lG j * G (WithLp.toLp 2 (x, y)) j = 0) →
                (∑ j, lG j * fderiv ℝ (fun z => G z j) (WithLp.toLp 2 (x, y))
                  (WithLp.toLp 2 (u, v)) = 0) →
                DirKKTVP F f g G x y u v ∧
                  DirKKTVPWith F f g G x y u v (dirClarke (valueFn f g) x u) := by
              intro a b lg lG ξ ha hξ hξ' hstat hb hlg hlgc hlgd hlG hlGc hlGd
              have hscale : ∀ {r : ℕ} (l : E r) (w : Fin r → ℝ),
                  (∑ i, l i * w i = 0) → ∑ i, (a⁻¹ • l) i * w i = 0 := by
                intro r l w hw
                simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hw, mul_zero]
              have hscalestat := congrArg (fun z : Z n m => a⁻¹ • z) hstat
              have hstat' : gradient F (WithLp.toLp 2 (x, y)) + (a⁻¹ * b) • gradient f (WithLp.toLp 2 (x, y))
                  + (a⁻¹ * b) • (WithLp.toLp 2 (ξ, 0) : Z n m)
                  + ∑ i, (a⁻¹ • lg) i • gradient (fun z => g z i) (WithLp.toLp 2 (x, y))
                  + ∑ j, (a⁻¹ • lG) j • gradient (fun z => G z j) (WithLp.toLp 2 (x, y)) = 0 := by
                simpa only [smul_add, Finset.smul_sum, smul_smul, inv_mul_cancel₀ ha.ne', one_smul,
                  smul_zero, PiLp.smul_apply, smul_eq_mul] using hscalestat
              have hconditions :
                  0 ≤ a⁻¹ * b ∧
                  (∀ i, 0 ≤ (a⁻¹ • lg) i) ∧
                  (∑ i, (a⁻¹ • lg) i * g (WithLp.toLp 2 (x, y)) i = 0) ∧
                  (∑ i, (a⁻¹ • lg) i * fderiv ℝ (fun z => g z i) (WithLp.toLp 2 (x, y))
                    (WithLp.toLp 2 (u, v)) = 0) ∧
                  (∀ j, 0 ≤ (a⁻¹ • lG) j) ∧
                  (∑ j, (a⁻¹ • lG) j * G (WithLp.toLp 2 (x, y)) j = 0) ∧
                  (∑ j, (a⁻¹ • lG) j * fderiv ℝ (fun z => G z j) (WithLp.toLp 2 (x, y))
                    (WithLp.toLp 2 (u, v)) = 0) := by
                refine ⟨mul_nonneg (inv_nonneg.mpr ha.le) hb, ?_, hscale lg _ hlgc,
                  hscale lg _ hlgd, ?_, hscale lG _ hlGc, hscale lG _ hlGd⟩
                · intro i
                  simpa only [PiLp.smul_apply, smul_eq_mul] using
                    mul_nonneg (inv_nonneg.mpr ha.le) (hlg i)
                · intro j
                  simpa only [PiLp.smul_apply, smul_eq_mul] using
                    mul_nonneg (inv_nonneg.mpr ha.le) (hlG j)
              refine ⟨⟨a⁻¹ * b, a⁻¹ • lg, a⁻¹ • lG, ξ, hξ, hstat', hconditions⟩,
                a⁻¹ * b, a⁻¹ • lg, a⁻¹ • lG, -ξ, hξ', ?_, hconditions⟩
              have hnegpair : (WithLp.toLp 2 (-ξ, 0) : Z n m) = -(WithLp.toLp 2 (ξ, 0) : Z n m) := by
                apply WithLp.ofLp_injective
                simp
              simpa only [hnegpair, smul_neg, sub_neg_eq_add] using hstat'
            have hregProject : ∀ (φ : E n → ℝ) (a ξ : E n) (b η : E m),
                IsRegularSubgrad (fun z : Z n m => (φ (WithLp.ofLp z).1 : EReal))
                  (WithLp.toLp 2 (a, b)) (WithLp.toLp 2 (ξ, η)) →
                η = 0 ∧ IsRegularSubgrad (fun a => (φ a : EReal)) a ξ := by
              intro φ a ξ b η hr
              have hXcont : Continuous (fun a' : E n => (WithLp.toLp 2 (a', b) : Z n m)) :=
                (WithLp.prodContinuousLinearEquiv 2 ℝ (E n) (E m)).symm.continuous.comp
                  (continuous_id.prodMk continuous_const)
              have hYcont : Continuous (fun b' : E m => (WithLp.toLp 2 (a, b') : Z n m)) :=
                (WithLp.prodContinuousLinearEquiv 2 ℝ (E n) (E m)).symm.continuous.comp
                  (continuous_const.prodMk continuous_id)
              have hregX : IsRegularSubgrad (fun a => (φ a : EReal)) a ξ := by
                refine ⟨by simp, ?_⟩
                intro e he
                have hh := (hXcont.tendsto a).eventually (hr.2 e he)
                filter_upwards [hh] with a' ha'
                have hnorm : ‖(WithLp.toLp 2 (a', b) : Z n m) - WithLp.toLp 2 (a, b)‖ = ‖a' - a‖ := by
                  rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, WithLp.norm_toLp_fst]
                simpa only [WithLp.prod_inner_apply, WithLp.ofLp_sub, WithLp.ofLp_toLp,
                  Prod.fst_sub, Prod.snd_sub, sub_self, inner_zero_right, add_zero, hnorm] using ha'
              have hregY : IsRegularSubgrad (fun _ : E m => (φ a : EReal)) b η := by
                refine ⟨by simp, ?_⟩
                intro e he
                have hh := (hYcont.tendsto b).eventually (hr.2 e he)
                filter_upwards [hh] with b' hb'
                have hnorm : ‖(WithLp.toLp 2 (a, b') : Z n m) - WithLp.toLp 2 (a, b)‖ = ‖b' - b‖ := by
                  rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, WithLp.norm_toLp_snd]
                simpa only [WithLp.prod_inner_apply, WithLp.ofLp_sub, WithLp.ofLp_toLp,
                  Prod.fst_sub, Prod.snd_sub, sub_self, inner_zero_right, zero_add, hnorm] using hb'
              have hηnorm : ‖η‖ ≤ 0 := by
                apply hregbound (fun _ : E m => (φ a : EReal)) Set.univ b η 0 le_rfl Filter.univ_mem
                · intro z hz
                  simp
                · intro z hz
                  simp
                · exact hregY
              exact ⟨norm_le_zero_iff.mp hηnorm, hregX⟩
            have hchain : ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
                (φ : X → ℝ) (P : X × ℝ → ℝ) (a : X) (A : X →L[ℝ] ℝ) (α L : ℝ),
                0 ≤ L → ContinuousAt φ a →
                (∀ᶠ z in 𝓝 a, |φ z - φ a| ≤ L * ‖z - a‖) →
                HasFDerivAt P
                  (A.comp (ContinuousLinearMap.fst ℝ X ℝ) + α • ContinuousLinearMap.snd ℝ X ℝ)
                  (a, φ a) → IsLocalMin (fun z => P (z, φ z)) a →
                (α = 0 → A = 0) ∧
                (0 < α → IsRegularSubgrad (fun z => (φ z : EReal)) a
                  ((InnerProductSpace.toDual ℝ X).symm (-α⁻¹ • A))) := by
              intro X _ _ _ φ P a A α L hL hφ hl hP hminP
              have hpair : Tendsto (fun z => (z, φ z)) (𝓝 a) (𝓝 (a, φ a)) :=
                tendsto_id.prodMk_nhds hφ
              have hbig : (fun z : X => (z, φ z) - (a, φ a)) =O[𝓝 a] (fun z => z - a) := by
                apply Asymptotics.IsBigO.of_bound (L + 1)
                filter_upwards [hl] with z hz
                simp only [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs]
                apply max_le
                · nlinarith [norm_nonneg (z - a)]
                · nlinarith [norm_nonneg (z - a)]
              have hrem : (fun z : X => P (z, φ z) - P (a, φ a) -
                  (A (z - a) + α * (φ z - φ a))) =o[𝓝 a] (fun z => z - a) := by
                have hh := (hP.isLittleO.comp_tendsto hpair).trans_isBigO hbig
                change (fun z : X => P (z, φ z) - P (a, φ a) -
                  (A (z - a) + α * (φ z - φ a))) =o[𝓝 a] (fun z => z - a) at hh
                exact hh
              constructor
              · intro hα
                have hd : HasFDerivAt (fun z => P (z, φ z)) A a := by
                  apply HasFDerivAt.of_isLittleO
                  simpa only [hα, zero_mul, add_zero] using hrem
                exact hminP.hasFDerivAt_eq_zero hd
              · intro hα
                refine ⟨by simp, ?_⟩
                intro e he
                have hb := hrem.bound (mul_pos hα he)
                filter_upwards [hb, hminP] with z hz hzm
                rw [← EReal.coe_add, EReal.coe_le_coe_iff]
                have hinner : inner ℝ ((InnerProductSpace.toDual ℝ X).symm (-α⁻¹ • A)) (z - a) =
                    -α⁻¹ * A (z - a) := by
                  change (InnerProductSpace.toDual ℝ X
                    ((InnerProductSpace.toDual ℝ X).symm (-α⁻¹ • A))) (z - a) = _
                  rw [LinearIsometryEquiv.apply_symm_apply]
                  rfl
                rw [hinner]
                have hz' := (abs_le.mp (show |P (z, φ z) - P (a, φ a) -
                  (A (z - a) + α * (φ z - φ a))| ≤ α * e * ‖z - a‖ from hz)).2
                apply (mul_le_mul_iff_right₀ hα).mp
                have hαinv : α * α⁻¹ = 1 := mul_inv_cancel₀ hα.ne'
                calc
                  α * (φ a + (-α⁻¹ * A (z - a) - e * ‖z - a‖)) =
                      α * φ a - A (z - a) - α * e * ‖z - a‖ := by
                    ring_nf
                    simp only [hαinv, one_mul]
                    <;> ring
                  _ ≤ α * φ z := by nlinarith
            have hpossq : ∀ a : ℝ, HasDerivAt (fun t : ℝ => (max t 0) ^ 2) (2 * max a 0) a := by
              intro a
              by_cases ha : a = 0
              · subst a
                have hh : HasFDerivAt (fun t : ℝ => (max t 0) ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
                  apply HasFDerivAt.of_isLittleO
                  apply Asymptotics.isLittleO_iff.mpr
                  intro c hc
                  have hn : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ < c := by
                    exact (continuous_norm.tendsto (0 : ℝ)).eventually_lt_const (by simpa using hc)
                  filter_upwards [hn] with t ht
                  simp only [max_self, zero_pow (by decide : 2 ≠ 0), ContinuousLinearMap.zero_apply,
                    sub_zero, Real.norm_eq_abs, abs_pow]
                  have hm : |max t 0| ≤ |t| := by
                    rw [abs_of_nonneg (le_max_right _ _)]
                    exact max_le (le_abs_self _) (abs_nonneg _)
                  calc
                    |max t 0| ^ 2 ≤ |t| ^ 2 := sq_le_sq₀ (abs_nonneg _) (abs_nonneg _) |>.mpr hm
                    _ ≤ c * |t| := by
                      have ht' : |t| < c := by simpa only [Real.norm_eq_abs] using ht
                      nlinarith [abs_nonneg t]
                simpa using hh.hasDerivAt
              · rcases lt_or_gt_of_ne ha with ha | ha
                · have he : (fun t : ℝ => (max t 0) ^ 2) =ᶠ[𝓝 a] (fun _ => (0 : ℝ)) := by
                    filter_upwards [eventually_lt_nhds ha] with t ht
                    simp only [max_eq_right ht.le, zero_pow (by decide : 2 ≠ 0)]
                  simpa only [max_eq_right ha.le, mul_zero] using
                    (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq he
                · have he : (fun t : ℝ => (max t 0) ^ 2) =ᶠ[𝓝 a] (fun t => t ^ 2) := by
                    filter_upwards [eventually_gt_nhds ha] with t ht
                    rw [max_eq_left ht.le]
                  simpa only [max_eq_left ha.le, Nat.cast_ofNat, pow_one, id_eq, Nat.reduceSub, mul_one] using
                    ((hasDerivAt_id a).pow 2).congr_of_eventuallyEq he
            have hpenDeriv : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
                {ι : Type} [Fintype ι] (r : ι → X → ℝ) (r' : ι → X →L[ℝ] ℝ) (a : X),
                (∀ i, HasFDerivAt (r i) (r' i) a) →
                0 < ∑ i, (max (r i a) 0) ^ 2 →
                HasFDerivAt (fun z => Real.sqrt (∑ i, (max (r i z) 0) ^ 2))
                  (∑ i, (max (r i a) 0 / Real.sqrt (∑ j, (max (r j a) 0) ^ 2)) • r' i) a := by
              intro X _ _ ι _ r r' a hr hpos
              have hs : HasFDerivAt (fun z => ∑ i, (max (r i z) 0) ^ 2)
                  (∑ i, (2 * max (r i a) 0) • r' i) a := by
                apply HasFDerivAt.fun_sum
                intro i hi
                exact (hpossq (r i a)).comp_hasFDerivAt a (hr i)
              have hh := hs.sqrt hpos.ne'
              convert hh using 1
              ext z
              simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
                ← Finset.mul_sum]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              field_simp
              <;> ring
            have hproxMin : ∀ {X : Type} [NormedAddCommGroup X] [ProperSpace X]
                (h : X → ℝ) (z c : X) (R e d : ℝ),
                Continuous h → (∀ a, 0 ≤ h a) → 0 < e → 0 < d →
                c ∈ Metric.closedBall z R →
                ∃ a ∈ Metric.closedBall z R,
                  IsMinOn (fun b => h b + e * Real.sqrt (‖b - c‖ ^ 2 + d ^ 2)) (Metric.closedBall z R) a ∧
                  ‖a - c‖ ≤ h c / e + d := by
              intro X _ _ h z c R e d hh hnon he hd hc
              have hcont : Continuous (fun b => h b + e * Real.sqrt (‖b - c‖ ^ 2 + d ^ 2)) := by
                fun_prop
              obtain ⟨a, ha, hmina⟩ := (isCompact_closedBall z R).exists_isMinOn ⟨c, hc⟩ hcont.continuousOn
              refine ⟨a, ha, hmina, ?_⟩
              have hcomp : h a + e * Real.sqrt (‖a - c‖ ^ 2 + d ^ 2) ≤
                  h c + e * Real.sqrt (‖c - c‖ ^ 2 + d ^ 2) := hmina hc
              have hcval : Real.sqrt (‖c - c‖ ^ 2 + d ^ 2) = d := by
                simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
                  Real.sqrt_sq_eq_abs, abs_of_pos hd]
              rw [hcval] at hcomp
              have hs : ‖a - c‖ ≤ Real.sqrt (‖a - c‖ ^ 2 + d ^ 2) := by
                apply Real.le_sqrt_of_sq_le
                nlinarith [sq_nonneg d]
              apply (mul_le_mul_iff_right₀ he).mp
              have heq : e * (h c / e + d) = h c + e * d := by field_simp <;> ring
              rw [heq]
              nlinarith [hnon a]
            have hproxDeriv : ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
                (c a : X) (e d : ℝ), 0 ≤ e → 0 < d →
                ∃ A : X →L[ℝ] ℝ,
                  HasFDerivAt (fun z => e * Real.sqrt (‖z - c‖ ^ 2 + d ^ 2)) A a ∧ ‖A‖ ≤ e := by
              intro X _ _ _ c a e d he hd
              let s := Real.sqrt (‖a - c‖ ^ 2 + d ^ 2)
              have hs : 0 < s := by dsimp [s]; apply Real.sqrt_pos.mpr; positivity
              refine ⟨(e / s) • innerSL ℝ (a - c), ?_, ?_⟩
              · have hnorm := ((hasFDerivAt_id (𝕜 := ℝ) a).sub_const c).norm_sq
                have hsum := hnorm.add_const (d ^ 2)
                have hsqrt := (hsum.sqrt (by positivity : ‖a - c‖ ^ 2 + d ^ 2 ≠ 0)).const_mul e
                convert! hsqrt using 1
                ext b
                simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
                  ContinuousLinearMap.id_apply, smul_eq_mul, s]
                simp only [id_eq, add_comm]
                try field_simp
                <;> ring
              · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg he hs.le)]
                have hn : ‖innerSL ℝ (a - c)‖ = ‖a - c‖ := by
                  exact (InnerProductSpace.toDual ℝ X).norm_map (a - c)
                rw [hn]
                have hle : ‖a - c‖ ≤ s := by
                  dsimp [s]
                  apply Real.le_sqrt_of_sq_le
                  nlinarith [sq_nonneg d]
                calc
                  e / s * ‖a - c‖ ≤ e / s * s := mul_le_mul_of_nonneg_left hle (div_nonneg he hs.le)
                  _ = e := div_mul_cancel₀ _ hs.ne'
            have hdirSmooth : ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
                (h : X → ℝ) (a w : X), DifferentiableAt ℝ h a →
                HasDirDerivAt h a w (fderiv ℝ h a w) := by
              intro X _ _ h a w hh
              have hcurve : HasDerivAt (fun t : ℝ => a + t • w) w 0 := by
                simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a
              have hh' : HasFDerivAt h (fderiv ℝ h a) (a + (0 : ℝ) • w) := by simpa using hh.hasFDerivAt
              have hcomp := hh'.comp_hasDerivAt 0 hcurve
              simpa only [HasDirDerivAt, zero_add, zero_smul, add_zero, Function.comp_def] using hcomp.tendsto_slope_zero_right
            have hposDir : ∀ (h : ℝ → ℝ) (D : ℝ), ContinuousAt h 0 → h 0 ≤ 0 → (h 0 = 0 → D ≤ 0) →
                Tendsto (fun t : ℝ => t⁻¹ * (h t - h 0)) (𝓝[>] 0) (𝓝 D) →
                Tendsto (fun t : ℝ => t⁻¹ * max (h t) 0) (𝓝[>] 0) (𝓝 0) := by
              intro h D hcont hzero hD hder
              rcases lt_or_eq_of_le hzero with hz | hz
              · have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, h t < 0 :=
                  (hcont.eventually_lt_const hz).filter_mono nhdsWithin_le_nhds
                apply tendsto_const_nhds.congr'
                filter_upwards [hh] with t ht
                simp only [max_eq_right ht.le, mul_zero]
              · have hmax := hder.max (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] 0))
                rw [max_eq_right (hD hz)] at hmax
                apply hmax.congr'
                have htmem : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
                filter_upwards [htmem] with t ht
                rw [hz, sub_zero]
                by_cases hh : 0 ≤ h t
                · simp only [max_eq_left hh, max_eq_left (mul_nonneg (inv_nonneg.mpr ht.le) hh)]
                · have hh' : h t < 0 := lt_of_not_ge hh
                  simp only [max_eq_right hh'.le, mul_zero,
                    max_eq_right (mul_neg_of_pos_of_neg (inv_pos.mpr ht) hh').le]
            let z₀ : Z n m := WithLp.toLp 2 (x, y)
            let w₀ : Z n m := WithLp.toLp 2 (u, v)
            let C : E p → E q → Prop := fun lg lG =>
              (∀ i, 0 ≤ lg i) ∧ (∑ i, lg i * g z₀ i = 0) ∧
              (∑ i, lg i * fderiv ℝ (fun z => g z i) z₀ w₀ = 0) ∧
              (∀ j, 0 ≤ lG j) ∧ (∑ j, lG j * G z₀ j = 0) ∧
              (∑ j, lG j * fderiv ℝ (fun z => G z j) z₀ w₀ = 0)
            let S : ℝ → E p → E q → Prop := fun b lg lG =>
              ∃ (t : ℕ → ℝ) (us : ℕ → E n) (vs : ℕ → E m),
                (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
                Tendsto us atTop (𝓝 u) ∧ Tendsto vs atTop (𝓝 v) ∧
                ∀ k, (0 < b → valueFn f g (x + t k • us k) <
                    (f (WithLp.toLp 2 (x + t k • us k, y + t k • vs k)) : EReal)) ∧
                  (∀ i, g z₀ i = 0 → 0 < lg i →
                    0 < g (WithLp.toLp 2 (x + t k • us k, y + t k • vs k)) i) ∧
                  (∀ j, G z₀ j = 0 → 0 < lG j →
                    0 < G (WithLp.toLp 2 (x + t k • us k, y + t k • vs k)) j)
            have hFJ : ∃ (a b : ℝ) (lg : E p) (lG : E q) (ξ : E n),
                0 ≤ a ∧ 0 ≤ b ∧ ¬ (a = 0 ∧ b = 0 ∧ lg = 0 ∧ lG = 0) ∧
                ξ ∈ dirSubdiff (fun z => -valueFn f g z) x u ∧
                -ξ ∈ dirClarke (valueFn f g) x u ∧
                a • gradient F z₀ + b • gradient f z₀ + b • (WithLp.toLp 2 (ξ, 0) : Z n m)
                  + ∑ i, lg i • gradient (fun z => g z i) z₀
                  + ∑ j, lG j • gradient (fun z => G z j) z₀ = 0 ∧
                C lg lG ∧ (a = 0 → S b lg lG) := by
              by_cases hzero : gradient F z₀ = 0
              · refine ⟨1, 0, 0, 0, -ξ₀, by norm_num, le_rfl, by simp, hnegξ₀,
                  by simpa only [neg_neg, dirClarke] using subset_convexHull ℝ _ hξ₀, ?_, ?_, ?_⟩
                · simp only [one_smul, hzero, zero_smul, add_zero, PiLp.zero_apply]
                  simp
                · simp [C]
                · intro hbad
                  norm_num at hbad
              have hLipSaved := hLip
              rcases hLip with ⟨L, e, d, hL, he, hd, hfin, hl⟩
              let T : Set (E n) := {a | a - x ∈ DirKKTBilevel.VP.dirNbhd e d u}
              have hxT : x ∈ T := by
                change ‖x - x‖ < e ∧ _
                simp [he]
              have hls : LipschitzOnWith (NNReal.mk L hL.le) (fun a => (valueFn f g a).toReal) T := by
                apply LipschitzOnWith.of_dist_le_mul
                intro a ha b hb
                simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mk] using hl a b ha hb
              obtain ⟨H, hHLip, hHeq⟩ := hls.extend_real
              have hHV : ∀ a ∈ T, (H a : EReal) = valueFn f g a := by
                intro a ha
                rw [← hHeq ha]
                exact EReal.coe_toReal (hfin a ha).2 (hfin a ha).1
              have hHx : H x = f z₀ := by
                apply EReal.coe_injective
                exact (hHV x hxT).trans hval
              let I : Type := Option (Option (Fin p ⊕ Fin q))
              let r : ℝ → I → Z n m × ℝ → ℝ := fun η i a =>
                match i with
                | none => F a.1 - F z₀ + η
                | some none => f a.1 + a.2
                | some (some (Sum.inl j)) => g a.1 j
                | some (some (Sum.inr j)) => G a.1 j
              let φ : Z n m → ℝ := fun z => -H (WithLp.ofLp z).1
              let Q : ℝ → Z n m → ℝ := fun η z => Real.sqrt (∑ i : I, (max (r η i (z, φ z)) 0) ^ 2)
              have hQnon : ∀ η z, 0 ≤ Q η z := fun η z => Real.sqrt_nonneg _
              have hproj : Continuous (fun z : Z n m => (WithLp.ofLp z).1) := by
                exact continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (E n) (E m)).continuous
              have hφcont : Continuous φ := hHLip.continuous.comp hproj |>.neg
              have hFcont : Continuous F := hF.continuous
              have hfcont : Continuous f := hf.continuous
              have hgcont : ∀ i, Continuous (fun z => g z i) := by
                intro i
                exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin p => ℝ) i).continuous.comp hg.continuous
              have hGcont : ∀ j, Continuous (fun z => G z j) := by
                intro j
                exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin q => ℝ) j).continuous.comp hG.continuous
              have hQcont : ∀ η, Continuous (Q η) := by
                intro η
                apply Real.continuous_sqrt.comp
                apply continuous_finset_sum
                intro i hi
                have hri : Continuous (fun z => r η i (z, φ z)) := by
                  rcases i with _ | (_ | (i | j))
                  · exact (hFcont.sub continuous_const).add continuous_const
                  · exact hfcont.add hφcont
                  · exact hgcont i
                  · exact hGcont j
                exact (hri.max continuous_const).pow 2
              have hQrows : ∀ η z, Q η z = 0 → ∀ i : I, r η i (z, φ z) ≤ 0 := by
                intro η z hz i
                have hsum : ∑ j : I, (max (r η j (z, φ z)) 0) ^ 2 = 0 := by
                  apply (Real.sqrt_eq_zero (Finset.sum_nonneg (fun j hj => sq_nonneg _))).mp
                  exact hz
                have hsq : (max (r η i (z, φ z)) 0) ^ 2 ≤ 0 := by
                  calc
                    _ ≤ ∑ j : I, (max (r η j (z, φ z)) 0) ^ 2 :=
                      Finset.single_le_sum (fun j hj => sq_nonneg _) (Finset.mem_univ i)
                    _ = 0 := hsum
                have hm0 := le_max_right (r η i (z, φ z)) 0
                have hm1 := le_max_left (r η i (z, φ z)) 0
                nlinarith
              have hQpos : ∀ η z, 0 < η → (WithLp.ofLp z).1 ∈ T →
                  (FeasBP f g G z → F z₀ ≤ F z) → 0 < Q η z := by
                intro η z hη hzT hlocal
                apply lt_of_le_of_ne (hQnon η z)
                intro hz0
                have hrows := hQrows η z hz0.symm
                have hlow : f z - H (WithLp.ofLp z).1 ≤ 0 := hrows (some none)
                have hgl : ∀ i, g z i ≤ 0 := fun i => hrows (some (some (Sum.inl i)))
                have hGl : ∀ j, G z j ≤ 0 := fun j => hrows (some (some (Sum.inr j)))
                have hfeas' : FeasBP f g G z := by
                  apply (hVPiff z).mpr
                  refine ⟨hgl, hGl, ?_⟩
                  rw [← hHV _ hzT]
                  exact EReal.coe_le_coe_iff.mpr (sub_nonpos.mp hlow)
                have hFo : F z₀ ≤ F z := hlocal hfeas'
                have hFr : F z - F z₀ + η ≤ 0 := hrows none
                linarith
              have hlocal : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ Metric.closedBall z₀ R,
                  FeasBP f g G z → F z₀ ≤ F z := by
                obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp hmin.2
                refine ⟨R / 2, by positivity, ?_⟩
                intro z hz
                apply hball z
                rw [Metric.mem_closedBall] at hz
                rw [Metric.mem_ball]
                linarith
              obtain ⟨R, hR, hRmin⟩ := hlocal
              have hQmin : ∀ (η c δ : ℝ) (z : Z n m), 0 < c → 0 < δ →
                  z ∈ Metric.closedBall z₀ R →
                  ∃ a ∈ Metric.closedBall z₀ R,
                    IsMinOn (fun b => Q η b + c * Real.sqrt (‖b - z‖ ^ 2 + δ ^ 2))
                      (Metric.closedBall z₀ R) a ∧ ‖a - z‖ ≤ Q η z / c + δ := by
                intro η c δ z hc hδ hz
                exact hproxMin (Q η) z₀ z R c δ (hQcont η) (hQnon η) hc hδ hz
              have htime : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
                tendsto_id.mono_left nhdsWithin_le_nhds
              have hZray : Continuous (fun t : ℝ => z₀ + t • w₀) := by fun_prop
              have hXray : Continuous (fun t : ℝ => x + t • u) := by fun_prop
              have hraymem : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • u ∈ T := by
                have hn : Tendsto (fun t : ℝ => ‖t • u‖) (𝓝[>] 0) (𝓝 0) := by
                  simpa only [zero_smul, norm_zero] using
                    (htime.smul (tendsto_const_nhds (x := u))).norm
                have htmem : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
                filter_upwards [hn.eventually_lt_const he, htmem] with t htn ht
                change ‖(x + t • u) - x‖ < e ∧ _
                refine ⟨by simpa using htn, ?_⟩
                simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
                  smul_smul, mul_comm ‖u‖ t, sub_self, norm_zero]
                positivity
              have hdH : HasDirDerivAt H x u dV := by
                apply hdiff.congr'
                filter_upwards [hraymem] with t ht
                have h1 : (valueFn f g (x + t • u)).toReal = H (x + t • u) := hHeq ht
                have h2 : (valueFn f g x).toReal = H x := hHeq hxT
                rw [h1, h2]
              have hdF := hdirSmooth F z₀ w₀ ((hF.differentiable one_ne_zero) z₀)
              have hdf := hdirSmooth f z₀ w₀ ((hf.differentiable one_ne_zero) z₀)
              have hdg : ∀ i, HasDirDerivAt (fun z => g z i) z₀ w₀
                  (fderiv ℝ (fun z => g z i) z₀ w₀) := by
                intro i
                apply hdirSmooth
                exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin p => ℝ) i).differentiableAt.comp z₀
                  ((hg.differentiable one_ne_zero) z₀)
              have hdG : ∀ j, HasDirDerivAt (fun z => G z j) z₀ w₀
                  (fderiv ℝ (fun z => G z j) z₀ w₀) := by
                intro j
                apply hdirSmooth
                exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin q => ℝ) j).differentiableAt.comp z₀
                  ((hG.differentiable one_ne_zero) z₀)
              have hrates : ∀ i : I,
                  Tendsto (fun t : ℝ => t⁻¹ * max (r (t ^ 2) i (z₀ + t • w₀, φ (z₀ + t • w₀))) 0)
                    (𝓝[>] 0) (𝓝 0) := by
                intro i
                rcases i with _ | (_ | (i | j))
                · change Tendsto (fun t : ℝ => t⁻¹ * max (F (z₀ + t • w₀) - F z₀ + t ^ 2) 0)
                    (𝓝[>] 0) (𝓝 0)
                  apply hposDir (fun t => F (z₀ + t • w₀) - F z₀ + t ^ 2) (fderiv ℝ F z₀ w₀)
                  · fun_prop
                  · simp
                  · intro _
                    exact hcrit.2.2.2
                  · have hh : Tendsto (fun t : ℝ => t⁻¹ * (F (z₀ + t • w₀) - F z₀) + t)
                        (𝓝[>] 0) (𝓝 (fderiv ℝ F z₀ w₀)) := by
                      simpa only [add_zero, smul_eq_mul] using hdF.add htime
                    apply hh.congr'
                    filter_upwards [] with t
                    by_cases ht : t = 0
                    · simp [ht]
                    · simp only [zero_smul, add_zero, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero]
                      field_simp
                      <;> ring
                · change Tendsto (fun t : ℝ => t⁻¹ * max (f (z₀ + t • w₀) - H (x + t • u)) 0)
                    (𝓝[>] 0) (𝓝 0)
                  apply hposDir (fun t => f (z₀ + t • w₀) - H (x + t • u))
                    (fderiv ℝ f z₀ w₀ - dV)
                  · exact ((hfcont.comp hZray).sub (hHLip.continuous.comp hXray)).continuousAt
                  · simp only [zero_smul, add_zero, hHx, sub_self]; exact le_rfl
                  · intro _
                    linarith [hcrit.1]
                  · have hh := hdf.sub hdH
                    convert hh using 1
                    ext t
                    simp only [zero_smul, add_zero, smul_eq_mul]
                    ring
                · change Tendsto (fun t : ℝ => t⁻¹ * max (g (z₀ + t • w₀) i) 0) (𝓝[>] 0) (𝓝 0)
                  apply hposDir (fun t => g (z₀ + t • w₀) i) (fderiv ℝ (fun z => g z i) z₀ w₀)
                  · exact ((hgcont i).comp hZray).continuousAt
                  · simpa using hgfeas i
                  · intro hi
                    exact hcrit.2.1 i (by simpa using hi)
                  · simpa only [HasDirDerivAt, zero_smul, add_zero, smul_eq_mul] using hdg i
                · change Tendsto (fun t : ℝ => t⁻¹ * max (G (z₀ + t • w₀) j) 0) (𝓝[>] 0) (𝓝 0)
                  apply hposDir (fun t => G (z₀ + t • w₀) j) (fderiv ℝ (fun z => G z j) z₀ w₀)
                  · exact ((hGcont j).comp hZray).continuousAt
                  · simpa using hGfeas j
                  · intro hj
                    exact hcrit.2.2.1 j (by simpa using hj)
                  · simpa only [HasDirDerivAt, zero_smul, add_zero, smul_eq_mul] using hdG j
              let B : ℝ → EuclideanSpace ℝ I := fun t =>
                WithLp.toLp 2 (fun i => t⁻¹ * max (r (t ^ 2) i (z₀ + t • w₀, φ (z₀ + t • w₀))) 0)
              have hB : Tendsto B (𝓝[>] 0) (𝓝 0) := by
                have hfun := tendsto_pi_nhds.mpr hrates
                exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.continuous.tendsto
                  (0 : I → ℝ)).comp hfun
              have hrate : Tendsto (fun t : ℝ => t⁻¹ * Q (t ^ 2) (z₀ + t • w₀)) (𝓝[>] 0) (𝓝 0) := by
                have hh := hB.norm
                simp only [norm_zero] at hh
                apply hh.congr'
                have htmem : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
                filter_upwards [htmem] with t ht
                rw [EuclideanSpace.norm_eq]
                simp only [B, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, mul_pow]
                rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
                  abs_of_pos (inv_pos.mpr ht)]
              let κ : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
              have hκ : ∀ k, 0 < κ k := by intro k; dsimp [κ]; positivity
              have hκ0 : Tendsto κ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
              have hsmall : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < κ k ∧
                  z₀ + t • w₀ ∈ Metric.closedBall z₀ R ∧ Q (t ^ 2) (z₀ + t • w₀) ≤ (κ k) ^ 3 * t := by
                intro k
                have htmem : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
                have htlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < κ k :=
                  (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const (hκ k)
                have hzt : Tendsto (fun t : ℝ => z₀ + t • w₀) (𝓝[>] 0) (𝓝 z₀) := by
                  simpa only [zero_smul, add_zero] using
                    (tendsto_const_nhds (x := z₀) (f := 𝓝[>] 0)).add
                      (htime.smul (tendsto_const_nhds (x := w₀)))
                have hball := hzt.eventually (Metric.ball_mem_nhds z₀ hR)
                have hQsmall := hrate.eventually_lt_const (pow_pos (hκ k) 3)
                obtain ⟨t, ht, htl, htb, htq⟩ := (htmem.and (htlt.and (hball.and hQsmall))).exists
                refine ⟨t, ht, htl, Metric.ball_subset_closedBall htb, ?_⟩
                have heq : t * (t⁻¹ * Q (t ^ 2) (z₀ + t • w₀)) = Q (t ^ 2) (z₀ + t • w₀) := by
                  rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
                have hh := mul_le_mul_of_nonneg_left htq.le ht.le
                rw [heq] at hh
                nlinarith
              choose t ht htk htz htr using hsmall
              have ht0 : Tendsto t atTop (𝓝 0) :=
                squeeze_zero (fun k => (ht k).le) (fun k => (htk k).le) hκ0
              have hchooseMin : ∀ k : ℕ, ∃ a ∈ Metric.closedBall z₀ R,
                  IsMinOn (fun b => Q ((t k) ^ 2) b + κ k *
                    Real.sqrt (‖b - (z₀ + t k • w₀)‖ ^ 2 + ((κ k) ^ 2 * t k) ^ 2))
                    (Metric.closedBall z₀ R) a ∧
                  ‖a - (z₀ + t k • w₀)‖ ≤ 2 * (κ k) ^ 2 * t k := by
                intro k
                obtain ⟨a, ha, hmina, hbound⟩ := hQmin ((t k) ^ 2) (κ k) ((κ k) ^ 2 * t k)
                  (z₀ + t k • w₀) (hκ k) (mul_pos (sq_pos_of_pos (hκ k)) (ht k)) (htz k)
                refine ⟨a, ha, hmina, hbound.trans ?_⟩
                have hdiv : Q ((t k) ^ 2) (z₀ + t k • w₀) / κ k ≤ (κ k) ^ 2 * t k := by
                  apply (div_le_iff₀ (hκ k)).mpr
                  nlinarith [htr k]
                nlinarith
              choose a ha hmina habound using hchooseMin
              let ws : ℕ → Z n m := fun k => (t k)⁻¹ • (a k - z₀)
              have haeq : ∀ k, z₀ + t k • ws k = a k := by
                intro k
                dsimp [ws]
                rw [smul_smul, mul_inv_cancel₀ (ht k).ne', one_smul, add_sub_cancel]
              have hwsbound : ∀ k, ‖ws k - w₀‖ ≤ 2 * (κ k) ^ 2 := by
                intro k
                have heq : ws k - w₀ = (t k)⁻¹ • (a k - (z₀ + t k • w₀)) := by
                  dsimp [ws]
                  simp only [sub_add_eq_sub_sub, smul_sub, smul_smul, inv_mul_cancel₀ (ht k).ne', one_smul]
                rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ht k))]
                have hh := mul_le_mul_of_nonneg_left (habound k) (inv_nonneg.mpr (ht k).le)
                have hcancel : (t k)⁻¹ * (2 * (κ k) ^ 2 * t k) = 2 * (κ k) ^ 2 := by
                  field_simp [(ht k).ne']
                rwa [hcancel] at hh
              have hws : Tendsto ws atTop (𝓝 w₀) := by
                apply tendsto_iff_norm_sub_tendsto_zero.mpr
                apply squeeze_zero (fun k => norm_nonneg _) hwsbound
                simpa using (hκ0.pow 2).const_mul 2
              have ha0 : Tendsto a atTop (𝓝 z₀) := by
                simpa only [haeq, zero_smul, add_zero] using
                  (tendsto_const_nhds (x := z₀) (f := atTop)).add (ht0.smul hws)
              have hxs : Tendsto (fun k => (WithLp.ofLp (ws k)).1) atTop (𝓝 u) := by
                exact (hproj.tendsto w₀).comp hws
              have haxeq : ∀ k, (WithLp.ofLp (a k)).1 = x + t k • (WithLp.ofLp (ws k)).1 := by
                intro k
                rw [← haeq k]
                rfl
              have hxc : ∀ᶠ k in atTop, (WithLp.ofLp (a k)).1 ∈ T := by
                have hh := hseqinterior e d he hd t (fun k => (WithLp.ofLp (ws k)).1) ht ht0 hxs
                filter_upwards [hh] with k hk
                rw [haxeq]
                exact interior_subset hk
              have hpenmin : ∀ᶠ k in atTop,
                  IsLocalMin (fun b => Q ((t k) ^ 2) b + κ k *
                    Real.sqrt (‖b - (z₀ + t k • w₀)‖ ^ 2 + ((κ k) ^ 2 * t k) ^ 2)) (a k) ∧
                    0 < Q ((t k) ^ 2) (a k) := by
                have hball := ha0.eventually (Metric.ball_mem_nhds z₀ hR)
                filter_upwards [hball, hxc] with k hk hkx
                refine ⟨(hmina k).isLocalMin ?_, hQpos _ _ (sq_pos_of_pos (ht k)) hkx (hRmin _ (ha k))⟩
                exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hk) Metric.ball_subset_closedBall
              let fstZ : Z n m × ℝ →L[ℝ] Z n m := ContinuousLinearMap.fst ℝ (Z n m) ℝ
              let sndR : Z n m × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Z n m) ℝ
              let dr : I → Z n m × ℝ → (Z n m × ℝ →L[ℝ] ℝ) := fun i z =>
                match i with
                | none => (fderiv ℝ F z.1).comp fstZ
                | some none => (fderiv ℝ f z.1).comp fstZ + sndR
                | some (some (Sum.inl j)) => (fderiv ℝ (fun z => g z j) z.1).comp fstZ
                | some (some (Sum.inr j)) => (fderiv ℝ (fun z => G z j) z.1).comp fstZ
              have hdr : ∀ η i z, HasFDerivAt (r η i) (dr i z) z := by
                intro η i z
                rcases i with _ | (_ | (i | j))
                · exact (((hF.differentiable one_ne_zero) z.1).hasFDerivAt.comp z fstZ.hasFDerivAt).sub_const (F z₀) |>.add_const η
                · exact (((hf.differentiable one_ne_zero) z.1).hasFDerivAt.comp z fstZ.hasFDerivAt).add sndR.hasFDerivAt
                · have hg' : DifferentiableAt ℝ (fun z => g z i) z.1 :=
                    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin p => ℝ) i).differentiableAt.comp z.1
                      ((hg.differentiable one_ne_zero) z.1)
                  exact hg'.hasFDerivAt.comp z fstZ.hasFDerivAt
                · have hG' : DifferentiableAt ℝ (fun z => G z j) z.1 :=
                    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin q => ℝ) j).differentiableAt.comp z.1
                      ((hG.differentiable one_ne_zero) z.1)
                  exact hG'.hasFDerivAt.comp z fstZ.hasFDerivAt
              have hφbound : ∀ z a : Z n m, |φ z - φ a| ≤ L * ‖z - a‖ := by
                intro z a
                have hh := hHLip.dist_le_mul (WithLp.ofLp z).1 (WithLp.ofLp a).1
                have hprojbd : ‖(WithLp.ofLp z).1 - (WithLp.ofLp a).1‖ ≤ ‖z - a‖ :=
                  WithLp.norm_fst_le (E n) (z - a)
                have hh' : |H (WithLp.ofLp z).1 - H (WithLp.ofLp a).1| ≤
                    L * ‖(WithLp.ofLp z).1 - (WithLp.ofLp a).1‖ := by
                  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mk] using hh
                have heq : |φ z - φ a| = |H (WithLp.ofLp z).1 - H (WithLp.ofLp a).1| := by
                  dsimp [φ]
                  rw [neg_sub_neg, abs_sub_comm]
                rw [heq]
                exact hh'.trans (mul_le_mul_of_nonneg_left hprojbd hL.le)
              let coeff : ℕ → I → ℝ := fun k i =>
                max (r ((t k) ^ 2) i (a k, φ (a k))) 0 / Q ((t k) ^ 2) (a k)
              have hcoeffnon : ∀ k i, 0 ≤ coeff k i := by
                intro k i
                exact div_nonneg (le_max_right _ _) (hQnon _ _)
              have hcoeffnorm : ∀ k, 0 < Q ((t k) ^ 2) (a k) → ∑ i : I, (coeff k i) ^ 2 = 1 := by
                intro k hk
                have hs : 0 ≤ ∑ i : I, (max (r ((t k) ^ 2) i (a k, φ (a k))) 0) ^ 2 :=
                  Finset.sum_nonneg (fun i hi => sq_nonneg _)
                have hQsq : Q ((t k) ^ 2) (a k) ^ 2 =
                    ∑ i : I, (max (r ((t k) ^ 2) i (a k, φ (a k))) 0) ^ 2 := Real.sq_sqrt hs
                simp only [coeff, div_pow, ← Finset.sum_div]
                rw [← hQsq, div_self (pow_ne_zero 2 hk.ne')]
              have hfirst : ∀ᶠ k in atTop, ∃ A : Z n m →L[ℝ] ℝ,
                  ‖A‖ ≤ κ k ∧
                  let B : Z n m →L[ℝ] ℝ :=
                    coeff k none • fderiv ℝ F (a k) + coeff k (some none) • fderiv ℝ f (a k) +
                      ∑ i, coeff k (some (some (Sum.inl i))) • fderiv ℝ (fun z => g z i) (a k) +
                      ∑ j, coeff k (some (some (Sum.inr j))) • fderiv ℝ (fun z => G z j) (a k) + A
                  (coeff k (some none) = 0 → B = 0) ∧
                  (0 < coeff k (some none) → IsRegularSubgrad (fun z : Z n m => (φ z : EReal)) (a k)
                    ((InnerProductSpace.toDual ℝ (Z n m)).symm (-(coeff k (some none))⁻¹ • B))) := by
                filter_upwards [hpenmin] with k hk
                obtain ⟨A, hA, hAnorm⟩ := hproxDeriv (z₀ + t k • w₀) (a k) (κ k)
                  ((κ k) ^ 2 * t k) (hκ k).le (mul_pos (sq_pos_of_pos (hκ k)) (ht k))
                refine ⟨A, hAnorm, ?_⟩
                dsimp only
                apply hchain φ
                  (fun z : Z n m × ℝ => Real.sqrt (∑ i : I, (max (r ((t k) ^ 2) i z) 0) ^ 2) +
                    κ k * Real.sqrt (‖z.1 - (z₀ + t k • w₀)‖ ^ 2 + ((κ k) ^ 2 * t k) ^ 2))
                  (a k) _ (coeff k (some none)) L hL.le hφcont.continuousAt
                  (Filter.Eventually.of_forall (fun z => hφbound z (a k))) _ hk.1
                have hsumpos : 0 < ∑ i : I, (max (r ((t k) ^ 2) i (a k, φ (a k))) 0) ^ 2 :=
                  (Real.sqrt_pos).mp hk.2
                have hderiv := (hpenDeriv (r ((t k) ^ 2)) (fun i => dr i (a k, φ (a k))) (a k, φ (a k))
                  (fun i => hdr _ i _) hsumpos).add
                  (hA.comp (a k, φ (a k)) fstZ.hasFDerivAt)
                convert! hderiv using 1
                apply ContinuousLinearMap.ext
                intro z
                simp only [I, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
                  ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply, coeff, Q, dr,
                  Fintype.sum_option, Fintype.sum_sum_type, smul_eq_mul, fstZ, sndR,
                  ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
                ring
              let M : ℝ := L + ‖ξ₀‖
              have hM : 0 < M := add_pos_of_pos_of_nonneg hL (norm_nonneg _)
              have hvector : ∀ᶠ k in atTop, ∃ (A : Z n m →L[ℝ] ℝ) (ξ : E n),
                  ‖A‖ ≤ κ k ∧ ‖ξ‖ ≤ M ∧
                  (0 < coeff k (some none) →
                    IsRegularSubgrad (fun x => ((-H x : ℝ) : EReal)) (WithLp.ofLp (a k)).1 ξ) ∧
                  let B : Z n m →L[ℝ] ℝ :=
                    coeff k none • fderiv ℝ F (a k) + coeff k (some none) • fderiv ℝ f (a k) +
                      ∑ i, coeff k (some (some (Sum.inl i))) • fderiv ℝ (fun z => g z i) (a k) +
                      ∑ j, coeff k (some (some (Sum.inr j))) • fderiv ℝ (fun z => G z j) (a k) + A
                  (InnerProductSpace.toDual ℝ (Z n m)).symm B +
                    coeff k (some none) • (WithLp.toLp 2 (ξ, 0) : Z n m) = 0 := by
                filter_upwards [hfirst] with k hk
                obtain ⟨A, hA, hBzero, hBreg⟩ := hk
                let b := coeff k (some none)
                let B : Z n m →L[ℝ] ℝ :=
                    coeff k none • fderiv ℝ F (a k) + coeff k (some none) • fderiv ℝ f (a k) +
                      ∑ i, coeff k (some (some (Sum.inl i))) • fderiv ℝ (fun z => g z i) (a k) +
                      ∑ j, coeff k (some (some (Sum.inr j))) • fderiv ℝ (fun z => G z j) (a k) + A
                by_cases hb : b = 0
                · refine ⟨A, -ξ₀, hA, ?_, ?_, ?_⟩
                  · dsimp [M]
                    simp only [norm_neg]
                    linarith
                  · intro hpos
                    exact (not_lt_of_ge (le_of_eq hb) hpos).elim
                  · change (InnerProductSpace.toDual ℝ (Z n m)).symm B + b • WithLp.toLp 2 (-ξ₀, 0) = 0
                    have hB : B = 0 := hBzero hb
                    rw [hb, zero_smul, add_zero, hB, map_zero]
                · have hbpos : 0 < b := lt_of_le_of_ne (hcoeffnon k (some none)) (Ne.symm hb)
                  let W : Z n m := (InnerProductSpace.toDual ℝ (Z n m)).symm (-b⁻¹ • B)
                  have hWreg : IsRegularSubgrad (fun z : Z n m => (φ z : EReal)) (a k) W := hBreg hbpos
                  have hp := hregProject (fun x => -H x) (WithLp.ofLp (a k)).1
                    (WithLp.ofLp W).1 (WithLp.ofLp (a k)).2 (WithLp.ofLp W).2 hWreg
                  let ξ := (WithLp.ofLp W).1
                  have hW : W = (WithLp.toLp 2 (ξ, 0) : Z n m) := by
                    apply WithLp.ofLp_injective
                    exact Prod.ext rfl hp.1
                  have hξbound : ‖ξ‖ ≤ L := by
                    apply hregbound (fun x => ((-H x : ℝ) : EReal)) Set.univ (WithLp.ofLp (a k)).1 ξ L hL.le Filter.univ_mem
                    · intro z hz
                      simp
                    · intro z hz
                      have h := hHLip.dist_le_mul z (WithLp.ofLp (a k)).1
                      simpa only [EReal.toReal_coe, Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, neg_sub_neg,
                        abs_sub_comm, NNReal.coe_mk] using h
                    · exact hp.2
                  refine ⟨A, ξ, hA, hξbound.trans (by dsimp [M]; nlinarith [norm_nonneg ξ₀]),
                    (fun _ => hp.2), ?_⟩
                  change (InnerProductSpace.toDual ℝ (Z n m)).symm B + b • WithLp.toLp 2 (ξ, 0) = 0
                  rw [← hW]
                  dsimp [W]
                  simp only [map_smul, smul_smul]
                  have hbinv : b * -b⁻¹ = -1 := by field_simp
                  rw [hbinv, neg_one_smul, add_neg_cancel]
              let lc : ℕ → EuclideanSpace ℝ I := fun k => WithLp.toLp 2 (coeff k)
              have hlc : ∀ᶠ k in atTop, lc k ∈ Metric.closedBall (0 : EuclideanSpace ℝ I) 1 := by
                filter_upwards [hpenmin] with k hk
                rw [Metric.mem_closedBall, dist_zero_right]
                have heq : ‖lc k‖ ^ 2 = 1 := by
                  rw [EuclideanSpace.real_norm_sq_eq]
                  exact hcoeffnorm k hk.2
                nlinarith [norm_nonneg (lc k)]
              obtain ⟨N, hN⟩ := eventually_atTop.mp (hvector.and (hlc.and hpenmin))
              choose As ξs hAs hξs hregs hstats using fun k => (hN (k + N) (by omega)).1
              have hcompseq : ∀ k : ℕ,
                  (lc (k + N), ξs k) ∈ Metric.closedBall (0 : EuclideanSpace ℝ I) 1 ×ˢ
                    Metric.closedBall (0 : E n) M := by
                intro k
                refine ⟨(hN (k + N) (by omega)).2.1, ?_⟩
                simpa only [Metric.mem_closedBall, dist_zero_right] using hξs k
              obtain ⟨⟨l, ξ⟩, hlimitball, ρ, hρ, hlim⟩ :=
                ((isCompact_closedBall (0 : EuclideanSpace ℝ I) 1).prod (isCompact_closedBall (0 : E n) M)).tendsto_subseq hcompseq
              have hl : Tendsto (fun k => lc (ρ k + N)) atTop (𝓝 l) :=
                (continuous_fst.tendsto (l, ξ)).comp hlim
              have hξlim : Tendsto (ξs ∘ ρ) atTop (𝓝 ξ) :=
                (continuous_snd.tendsto (l, ξ)).comp hlim
              have hli : ∀ i : I, Tendsto (fun k => coeff (ρ k + N) i) atTop (𝓝 (l i)) := by
                intro i
                exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : I => ℝ) i).continuous.tendsto l).comp hl
              have hlnon : ∀ i : I, 0 ≤ l i := by
                intro i
                exact ge_of_tendsto (hli i) (Filter.Eventually.of_forall (fun k => hcoeffnon (ρ k + N) i))
              have hlunit : ∑ i : I, (l i) ^ 2 = 1 := by
                have hh : Tendsto (fun k => ∑ i : I, (coeff (ρ k + N) i) ^ 2) atTop
                    (𝓝 (∑ i : I, (l i) ^ 2)) := by
                  apply tendsto_finset_sum
                  intro i hi
                  exact (hli i).pow 2
                have hh' : Tendsto (fun k => ∑ i : I, (coeff (ρ k + N) i) ^ 2) atTop (𝓝 (1 : ℝ)) := by
                  apply tendsto_const_nhds.congr'
                  filter_upwards [] with k
                  exact (hcoeffnorm (ρ k + N) (hN (ρ k + N) (by omega)).2.2.2).symm
                exact tendsto_nhds_unique hh hh'
              have htail : Tendsto (fun k => ρ k + N) atTop atTop :=
                (show StrictMono (fun k : ℕ => k + N) from fun a b hab => Nat.add_lt_add_right hab N).tendsto_atTop.comp hρ.tendsto_atTop
              have hAs0 : Tendsto (fun k => As (ρ k)) atTop (𝓝 0) := by
                apply tendsto_zero_iff_norm_tendsto_zero.mpr
                have hh : Tendsto (fun k => κ (ρ k + N)) atTop (𝓝 0) := hκ0.comp htail
                exact squeeze_zero (fun k => norm_nonneg _) (fun k => hAs (ρ k)) hh
              have haTail : Tendsto (fun k => a (ρ k + N)) atTop (𝓝 z₀) := ha0.comp htail
              have htTail : Tendsto (fun k => t (ρ k + N)) atTop (𝓝 0) := ht0.comp htail
              have hwTail : Tendsto (fun k => ws (ρ k + N)) atTop (𝓝 w₀) := hws.comp htail
              let D : I → Z n m → Z n m := fun i z =>
                match i with
                | none => gradient F z
                | some none => gradient f z
                | some (some (Sum.inl j)) => gradient (fun z => g z j) z
                | some (some (Sum.inr j)) => gradient (fun z => G z j) z
              have hgradcont : ∀ h : Z n m → ℝ, ContDiff ℝ 1 h → Continuous (gradient h) := by
                intro h hh
                exact (InnerProductSpace.toDual ℝ (Z n m)).symm.continuous.comp
                  (hh.continuous_fderiv one_ne_zero)
              have hDcont : ∀ i : I, Continuous (D i) := by
                intro i
                rcases i with _ | (_ | (i | j))
                · exact hgradcont F hF
                · exact hgradcont f hf
                · exact hgradcont _ ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin p => ℝ) i).contDiff.comp hg)
                · exact hgradcont _ ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin q => ℝ) j).contDiff.comp hG)
              have hstationary : (∑ i : I, l i • D i z₀) +
                  l (some none) • (WithLp.toLp 2 (ξ, 0) : Z n m) = 0 := by
                have hsumlim : Tendsto (fun k => ∑ i : I, coeff (ρ k + N) i • D i (a (ρ k + N)))
                    atTop (𝓝 (∑ i : I, l i • D i z₀)) := by
                  apply tendsto_finset_sum
                  intro i hi
                  exact (hli i).smul ((hDcont i).tendsto z₀ |>.comp haTail)
                have hAlim : Tendsto (fun k => (InnerProductSpace.toDual ℝ (Z n m)).symm (As (ρ k)))
                    atTop (𝓝 0) := by
                  simpa only [map_zero, Function.comp_def] using
                    ((InnerProductSpace.toDual ℝ (Z n m)).symm.continuous.tendsto 0).comp hAs0
                have hξlift : Tendsto (fun k => (WithLp.toLp 2 (ξs (ρ k), 0) : Z n m)) atTop
                    (𝓝 (WithLp.toLp 2 (ξ, 0))) :=
                  ((WithLp.prodContinuousLinearEquiv 2 ℝ (E n) (E m)).symm.continuous.tendsto (ξ, 0)).comp
                    (hξlim.prodMk_nhds tendsto_const_nhds)
                have hs := (hsumlim.add hAlim).add ((hli (some none)).smul hξlift)
                simp only [add_zero] at hs
                have hz : Tendsto (fun k =>
                    (∑ i : I, coeff (ρ k + N) i • D i (a (ρ k + N))) +
                    (InnerProductSpace.toDual ℝ (Z n m)).symm (As (ρ k)) +
                    coeff (ρ k + N) (some none) • (WithLp.toLp 2 (ξs (ρ k), 0) : Z n m)) atTop (𝓝 0) := by
                  apply tendsto_const_nhds.congr'
                  filter_upwards [] with k
                  have hh := hstats (ρ k)
                  simp only [map_add, map_smul, map_sum] at hh
                  simpa only [I, D, Fintype.sum_option, Fintype.sum_sum_type, gradient, add_assoc] using hh.symm
                exact tendsto_nhds_unique hs hz
              have hcoeffpos : ∀ k i, 0 < coeff k i → 0 < r ((t k) ^ 2) i (a k, φ (a k)) := by
                intro k i hp
                by_contra hn
                have hrle : r ((t k) ^ 2) i (a k, φ (a k)) ≤ 0 := le_of_not_gt hn
                have hz : coeff k i = 0 := by simp only [coeff, max_eq_right hrle, zero_div]
                linarith
              have hrowsign : ∀ᶠ k in atTop, ∀ i : I, 0 < l i →
                  0 < r ((t (ρ k + N)) ^ 2) i (a (ρ k + N), φ (a (ρ k + N))) := by
                apply Filter.eventually_all.mpr
                intro i
                by_cases hi : 0 < l i
                · filter_upwards [(hli i).eventually_const_lt hi] with k hk
                  exact fun _ => hcoeffpos _ _ hk
                · exact Filter.Eventually.of_forall (fun k hk => (hi hk).elim)
              have hdirSeq : ∀ h : Z n m → ℝ, DifferentiableAt ℝ h z₀ →
                  Tendsto (fun k => (t (ρ k + N))⁻¹ * (h (a (ρ k + N)) - h z₀)) atTop
                    (𝓝 (fderiv ℝ h z₀ w₀)) := by
                intro h hh
                have hrem := hh.hasFDerivAt.isLittleO.comp_tendsto haTail
                have hsc := (Asymptotics.isBigO_refl (fun k => (t (ρ k + N))⁻¹) atTop).smul_isLittleO hrem
                have hden : (fun k => (t (ρ k + N))⁻¹ • (a (ρ k + N) - z₀)) =O[atTop] (fun _ => (1 : ℝ)) := by
                  simpa only [ws] using hwTail.isBigO_one ℝ
                have herr := (Asymptotics.isLittleO_one_iff ℝ).mp (hsc.trans_isBigO hden)
                have hlin := ((fderiv ℝ h z₀).continuous.tendsto w₀).comp hwTail
                have hsum := herr.add hlin
                simp only [zero_add] at hsum
                convert hsum using 1
                funext k
                simp only [Function.comp_def, ws, map_smul, smul_eq_mul]
                ring
              have hcompOne : ∀ (h : Z n m → ℝ) (i : I),
                  DifferentiableAt ℝ h z₀ → Continuous h → h z₀ ≤ 0 →
                  (h z₀ = 0 → fderiv ℝ h z₀ w₀ ≤ 0) →
                  (∀ᶠ k in atTop, 0 < l i → 0 < h (a (ρ k + N))) →
                  l i * h z₀ = 0 ∧ l i * fderiv ℝ h z₀ w₀ = 0 := by
                intro h i hh hc hfeas hlin hsign
                by_cases hi : 0 < l i
                · have hpos : ∀ᶠ k in atTop, 0 < h (a (ρ k + N)) := hsign.mono (fun k hk => hk hi)
                  have hz : h z₀ = 0 := by
                    apply le_antisymm hfeas
                    exact ge_of_tendsto (hc.tendsto z₀ |>.comp haTail) (hpos.mono (fun k hk => hk.le))
                  have hd : fderiv ℝ h z₀ w₀ = 0 := by
                    apply le_antisymm (hlin hz)
                    apply ge_of_tendsto (hdirSeq h hh)
                    filter_upwards [hpos] with k hk
                    rw [hz, sub_zero]
                    exact mul_nonneg (inv_nonneg.mpr (ht _).le) hk.le
                  simp only [hz, hd, mul_zero, and_self]
                · have hi0 : l i = 0 := le_antisymm (le_of_not_gt hi) (hlnon i)
                  simp only [hi0, zero_mul, and_self]
              let lg : E p := WithLp.toLp 2 (fun i => l (some (some (Sum.inl i))))
              let lG : E q := WithLp.toLp 2 (fun j => l (some (some (Sum.inr j))))
              have hc : C lg lG := by
                refine ⟨fun i => hlnon _, ?_, ?_, fun j => hlnon _, ?_, ?_⟩
                · apply Finset.sum_eq_zero
                  intro i hi
                  exact (hcompOne (fun z => g z i) (some (some (Sum.inl i)))
                    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin p => ℝ) i).differentiableAt.comp z₀
                      ((hg.differentiable one_ne_zero) z₀)) (hgcont i) (hgfeas i) (hcrit.2.1 i)
                    (hrowsign.mono (fun k hk => hk _))).1
                · apply Finset.sum_eq_zero
                  intro i hi
                  exact (hcompOne (fun z => g z i) (some (some (Sum.inl i)))
                    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin p => ℝ) i).differentiableAt.comp z₀
                      ((hg.differentiable one_ne_zero) z₀)) (hgcont i) (hgfeas i) (hcrit.2.1 i)
                    (hrowsign.mono (fun k hk => hk _))).2
                · apply Finset.sum_eq_zero
                  intro j hj
                  exact (hcompOne (fun z => G z j) (some (some (Sum.inr j)))
                    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin q => ℝ) j).differentiableAt.comp z₀
                      ((hG.differentiable one_ne_zero) z₀)) (hGcont j) (hGfeas j) (hcrit.2.2.1 j)
                    (hrowsign.mono (fun k hk => hk _))).1
                · apply Finset.sum_eq_zero
                  intro j hj
                  exact (hcompOne (fun z => G z j) (some (some (Sum.inr j)))
                    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin q => ℝ) j).differentiableAt.comp z₀
                      ((hG.differentiable one_ne_zero) z₀)) (hGcont j) (hGfeas j) (hcrit.2.2.1 j)
                    (hrowsign.mono (fun k hk => hk _))).2
              have hS : S (l (some none)) lg lG := by
                have hh := hrowsign.and (htail.eventually hxc)
                obtain ⟨K, hK⟩ := eventually_atTop.mp hh
                let j : ℕ → ℕ := fun k => ρ (k + K) + N
                have hj : Tendsto j atTop atTop := htail.comp
                  (show StrictMono (fun k : ℕ => k + K) from fun a b hab => Nat.add_lt_add_right hab K).tendsto_atTop
                have hyv : Tendsto (fun k => (WithLp.ofLp (ws k)).2) atTop (𝓝 v) :=
                  ((continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (E n) (E m)).continuous).tendsto w₀).comp hws
                refine ⟨t ∘ j, (fun k => (WithLp.ofLp (ws (j k))).1),
                  (fun k => (WithLp.ofLp (ws (j k))).2), (fun k => ht _), ht0.comp hj,
                  hxs.comp hj, hyv.comp hj, ?_⟩
                intro k
                have hk := hK (k + K) (by omega)
                have hpair : (WithLp.toLp 2
                    (x + t (j k) • (WithLp.ofLp (ws (j k))).1,
                      y + t (j k) • (WithLp.ofLp (ws (j k))).2) : Z n m) = a (j k) := by
                  rw [← haeq (j k)]
                  rfl
                refine ⟨?_, ?_, ?_⟩
                · intro hb
                  dsimp only [Function.comp_apply]
                  rw [hpair, ← haxeq]
                  rw [← hHV _ hk.2]
                  apply EReal.coe_lt_coe_iff.mpr
                  have hv := hk.1 (some none) hb
                  change 0 < f (a (j k)) - H (WithLp.ofLp (a (j k))).1 at hv
                  linarith
                · intro i hi hli
                  dsimp only [Function.comp_apply]
                  rw [hpair]
                  exact hk.1 (some (some (Sum.inl i))) hli
                · intro j' hj' hlj
                  dsimp only [Function.comp_apply]
                  rw [hpair]
                  exact hk.1 (some (some (Sum.inr j'))) hlj
              have hξsub : 0 < l (some none) → ξ ∈ dirSubdiff (fun x => -valueFn f g x) x u := by
                intro hb
                have hbpos := (hli (some none)).eventually_const_lt hb
                have hxt := hseqinterior e d he hd (fun k => t (ρ k + N))
                  (fun k => (WithLp.ofLp (ws (ρ k + N))).1) (fun k => ht _) htTail (hxs.comp htail)
                have hreg : ∀ᶠ k in atTop, IsRegularSubgrad (fun x => -valueFn f g x)
                    (WithLp.ofLp (a (ρ k + N))).1 (ξs (ρ k)) := by
                  filter_upwards [hbpos, hxt] with k hk hkt
                  apply hregcongr (fun x => ((-H x : ℝ) : EReal)) _ _ _ _ (hregs (ρ k) hk)
                  have hint : (WithLp.ofLp (a (ρ k + N))).1 ∈ interior T := by
                    rw [haxeq]
                    exact hkt
                  filter_upwards [mem_interior_iff_mem_nhds.mp hint] with z hz
                  rw [EReal.coe_neg, hHV z hz]
                have hvals : Tendsto (fun k => -valueFn f g (WithLp.ofLp (a (ρ k + N))).1)
                    atTop (𝓝 (-valueFn f g x)) := by
                  have hh := EReal.tendsto_coe.mpr
                    (((hHLip.continuous.comp hproj).tendsto z₀ |>.comp haTail).neg)
                  change Tendsto (fun k => ((-H (WithLp.ofLp (a (ρ k + N))).1 : ℝ) : EReal))
                    atTop (𝓝 ((-H x : ℝ) : EReal)) at hh
                  have hhx : ((-H x : ℝ) : EReal) = -valueFn f g x := by rw [EReal.coe_neg, hHV x hxT]
                  rw [hhx] at hh
                  apply hh.congr'
                  filter_upwards [htail.eventually hxc] with k hk
                  rw [EReal.coe_neg, hHV _ hk]
                obtain ⟨K, hK⟩ := eventually_atTop.mp hreg
                have hshift : Tendsto (fun k : ℕ => k + K) atTop atTop :=
                  (show StrictMono (fun k : ℕ => k + K) from fun a b hab => Nat.add_lt_add_right hab K).tendsto_atTop
                refine ⟨by simpa only [ne_eq, EReal.neg_eq_top_iff] using hfinite.1,
                  by simpa only [ne_eq, EReal.neg_eq_bot_iff] using hfinite.2,
                  (fun k => t (ρ (k + K) + N)),
                  (fun k => (WithLp.ofLp (ws (ρ (k + K) + N))).1),
                  (fun k => ξs (ρ (k + K))), (fun k => ht _), htTail.comp hshift,
                  (hxs.comp htail).comp hshift, hξlim.comp hshift, ?_, ?_⟩
                · simpa only [Function.comp_def, ← haxeq] using hvals.comp hshift
                · intro k
                  simpa only [← haxeq] using hK (k + K) (by omega)
              have hξvalid : ∃ ζ : E n,
                  ζ ∈ dirSubdiff (fun x => -valueFn f g x) x u ∧
                  -ζ ∈ dirClarke (valueFn f g) x u ∧
                  (∑ i : I, l i • D i z₀) + l (some none) • (WithLp.toLp 2 (ζ, 0) : Z n m) = 0 := by
                by_cases hb : l (some none) = 0
                · refine ⟨-ξ₀, hnegξ₀, ?_, ?_⟩
                  · simpa only [neg_neg, dirClarke] using subset_convexHull ℝ _ hξ₀
                  · simpa only [hb, zero_smul, add_zero] using hstationary
                · have hbpos : 0 < l (some none) := lt_of_le_of_ne (hlnon _) (Ne.symm hb)
                  refine ⟨ξ, hξsub hbpos, ?_, hstationary⟩
                  exact hsign (valueFn f g) hLipSaved ξ (hξsub hbpos)
              obtain ⟨ζ, hζ, hζD, hζstat⟩ := hξvalid
              refine ⟨l none, l (some none), lg, lG, ζ, hlnon _, hlnon _, ?_, hζ, hζD, ?_, hc, fun _ => hS⟩
              · intro hz
                have hzall : ∀ i : I, l i = 0 := by
                  intro i
                  rcases i with _ | (_ | (i | j))
                  · exact hz.1
                  · exact hz.2.1
                  · exact congrArg (fun a : E p => a i) hz.2.2.1
                  · exact congrArg (fun a : E q => a j) hz.2.2.2
                simp only [hzall, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at hlunit
                norm_num at hlunit
              · have hh := hζstat
                simp only [I, D, Fintype.sum_option, Fintype.sum_sum_type] at hh
                simp only [lg, lG, PiLp.toLp_apply]
                convert hh using 1 <;> abel
            obtain ⟨a, b, lg, lG, ξ, ha, hb, hne, hξ, hξ', hstat, hc, hs⟩ := hFJ
            have ha' : 0 < a := by
              by_contra hna
              have ha0 : a = 0 := le_antisymm (le_of_not_gt hna) ha
              apply hQN
              refine ⟨b, lg, lG, ?_, hb, hc.1, hc.2.2.2.1, ?_, hc.2.1, hc.2.2.1,
                hc.2.2.2.2.1, hc.2.2.2.2.2, hs ha0⟩
              · intro hz
                exact hne ⟨ha0, hz⟩
              · refine ⟨-ξ, hξ', ?_⟩
                have hnegpair : (WithLp.toLp 2 (-ξ, 0) : Z n m) = -(WithLp.toLp 2 (ξ, 0) : Z n m) := by
                  apply WithLp.ofLp_injective
                  simp
                simpa only [ha0, zero_smul, zero_add, hnegpair, smul_neg, sub_neg_eq_add] using hstat
            exact hnormalized a b lg lG ξ ha' hξ hξ' hstat hb hc.1 hc.2.1 hc.2.2.1
              hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2
          )
