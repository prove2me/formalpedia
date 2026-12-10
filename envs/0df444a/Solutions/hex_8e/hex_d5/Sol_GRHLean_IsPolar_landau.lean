-- Prove2me | solution 1 for GRHLean.IsPolar.landau
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-10T07:53:23.8174+00:00
-- url     : https://prove2.me/submissions/565060c6-490d-42e7-a750-b7f26641de8f

import Mathlib
import Definitions.hex_22.hex_43.Def_GRHLeanT001
import Definitions.hex_37.hex_75.Def_GRHLeanT002
import Definitions.hex_64.hex_42.Def_GRHLeanT009
import Definitions.hex_e4.hex_77.Def_GRHLeanT339
import Definitions.hex_6b.hex_a0.Def_GRHLeanT366
import Definitions.hex_48.hex_a3.Def_GRHLeanT370
import Definitions.hex_e7.hex_df.Def_GRHLeanT377
import Theorems.hex_b9.hex_b8.Thm_GRHLean_LSeriesHasSum_mul_vonMangoldt
import Theorems.hex_b7.hex_c4.Thm_GRHLean_entireL_ne_zero
import Theorems.hex_a8.hex_86.Thm_GRHLean_exists_pos_le_norm_gaussianMellin
import Theorems.hex_ea.hex_19.Thm_GRHLean_gaussianMellin_differentiableOn_and_bdd
import Theorems.hex_d1.hex_98.Thm_GRHLean_gaussianMellin_eq
import Theorems.hex_91.hex_df.Thm_GRHLean_gaussianTheta_poisson_summation
import Theorems.hex_30.hex_f3.Thm_GRHLean_integrableOn_laplace_of_abs_le
import Theorems.hex_1b.hex_7c.Thm_GRHLean_isPolar_primeError
import Theorems.hex_2f.hex_16.Thm_GRHLean_lambdaClass_nonneg_and_abs_le
import Theorems.hex_e8.hex_21.Thm_GRHLean_mellin_differentiableOn_and_bounded
import Theorems.hex_d3.hex_e1.Thm_GRHLean_mellin_gaussianTheta
import Theorems.hex_f2.hex_52.Thm_GRHLean_mellin_gaussianTheta_char
import Theorems.hex_06.hex_32.Thm_GRHLean_norm_gaussianMonomial_le
import Theorems.hex_a0.hex_8b.Thm_GRHLean_norm_gaussianTheta_char_le
import Theorems.hex_ff.hex_c1.Thm_GRHLean_poisson_summation_gaussianMonomial
import Theorems.hex_31.hex_ea.Thm_GRHLean_summable_and_norm_gaussianTheta_le
import Theorems.hex_b5.hex_90.Thm_GRHLean_summable_taylor_of_removable
import Theorems.hex_64.hex_7e.Thm_GRHLean_two_mul_gaussianTheta

-- from GRHLean.Lib.Analytic.Landau.PolarLandau

section
-- module Lib.Analytic.Landau.PolarLandau
attribute [-instance] _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

open _root_.ArithmeticFunction _root_.DirichletCharacter _root_.Complex _root_.Set _root_.Filter _root_.MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Nat _root_.Set.Nat _root_.Filter.Nat _root_.Topology _root_.ComplexOrder _root_.AnalyticOnNhd _root_.Real _root_.GRHLean.Calc

variable {N} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

/-- Landau's lemma. Let E satisfy `IsPolar` with residues r, and let β > 0. If re r(x) ≥ 0 for
all real x > β and E(v) ≤ e^{(β−1)v} for large v, then r(ρ) = 0 whenever re ρ > β.

Known result: Landau's lemma on Dirichlet integrals of one sign. -/
lemma IsPolar.landau {r} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β) (hr : ∀ x, β < x → 0 ≤ (r x).re)
    (hw : ∀ᶠ v in atTop, E v ≤ ((β - 1) * v).exp) {ρ} (hρ : β < ρ.re) : r ρ = 0 := by
  obtain ⟨⟨m, C, Φ, M, hC, e, -, h⟩, Y, hY⟩ := h, eventually_atTop.1 hw
  let K := 1 ⊔ |C| * Y.exp ^ 2
  let μ := (volume.restrict (Ioi 0)).withDensity fun v ↦ (K * (β * v).exp - E v * v.exp).toNNReal
  let S := integrableExpSet (-|·|) μ; let Ψ s := K / (s - β) - Φ s
  have e s (u : 2 < s.re) (w : β - s.re < 0) : s.re ∈ S ∧ complexMGF (-|·|) μ s = Ψ s := by
    obtain ⟨i, j⟩ := (@integrableOn_exp_mul_complex_Ioi (β - s) w 0).const_mul K,
      integrableOn_laplace_of_abs_le m hC u
    refine ⟨((integrable_withDensity_iff_integrable_coe_smul (by fun_prop)).2 ((i.sub j).congr ?q)
      ).norm.congr (by simp), (integral_withDensity_eq_integral_smul (by fun_prop) _).trans (
      integral_congr_ae ?q ▸ by simp [integral_sub i j, integral_exp_mul_complex_Ioi, w]; grind)⟩
    filter_upwards [ae_restrict_mem (by simp)] with v u
    rw [coe_toNNReal, abs_of_pos u]
    simp [sub_mul, mul_assoc, ← Complex.exp_add]; rfl
    cases le_total Y v <;> [grw [hY, sub_mul, Real.exp_sub]; grw [le_of_abs_le (hC ..),
      ← one_le_exp]] <;> simp [field, *, u.out.le] <;> bound
  have H ρ u := ((ContinuousWithinAt.tendsto (by fun_prop (disch := aesop))).sub (h ρ
    (hβ.trans u))).congr fun z ↦ (.symm (mul_sub ..) : _ = _ * Ψ z)
  obtain ⟨a, ha⟩ := exists_isLUB (Sᶜ.insert_nonempty β) ⟨2 + β, (by grind [e ⟨·, 0⟩])⟩
  obtain ⟨A, T⟩ := interior_maximal (fun x ↦ (·.not_ge.imp_symm (ha.1 <| .inr ·))) isOpen_Ioi,
    ((hasDerivAt_id' a).ofReal_comp.tendsto_nhdsNE one_ne_zero).mono_left (nhdsGT_le_nhdsNE a)
  obtain ⟨N : Meromorphic Ψ, G⟩ := fun _ ↦ by fun_prop, analyticOnNhd_complexMGF.mono (@A ·.re)
  have I {ρ} hρ := eventuallyEq_iff_sub.2 <| meromorphicOrderAt_eq_top_iff.1 <| ((
   N.meromorphicOn.fun_sub G.meromorphicOn).meromorphicOrderAt_ne_top_of_isPreconnected (x := ρ)
   (convex_halfSpace_re_gt a).isPreconnected hρ (by grind : a < re ⟨a ⊔ β + 3, 0⟩)).mtr <|
   meromorphicOrderAt_eq_top_iff.2 (mem_nhdsWithin.2 ⟨_, isOpen_re_gt (2 + β), by clear hr; grind⟩)
  obtain rfl | p := (ha.1 (.inl rfl)).eq_or_lt
  simpa using tendsto_nhds_unique ((H ρ hρ).congr' (I hρ).mul_left)
    (tendsto_inf_left (.mul (.sub_const le_rfl ρ) (G _ hρ).continuousAt))
  have J := (T.eventually (N a).eventually_analyticAt).mp (mem_inf_of_right
    fun z u B ↦ (B.frequently_eq_iff_eventually_eq (G _ u)).1 (I u).frequently)
  obtain ⟨ε, o, D⟩ := (MeromorphicAt.analyticAt (by fun_prop) (continuousWithinAt_compl_self.1
    ((H a p).trans_eq congr(𝓝 $((ge_of_tendsto ((H a p).comp T) (J.mp (mem_inf_of_right fun z u B ↦
    by simp [B.self_of_nhds, complexMGF_ofReal, mul_nonneg, u.out.le, mgf_nonneg]))).eq_of_not_lt'
    (·.1.not_ge (by simp_all))))))).exists_ball_analyticOnNhd
  obtain ⟨z, J, w, g⟩ := (J.and (Ioo_mem_nhdsGT (by bound : a < ε / 2 + a))).exists
  obtain ⟨⟨σ, n, v⟩, _⟩ := ha.exists_between (max_lt p (sub_left_lt_of_lt_add g)),
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet (A w)
  use n.elim (by order) <| absurd ⟨by fun_prop, (((lintegral_tsum (by fun_prop)).trans (tsum_congr
   fun k ↦ ?_)).trans_lt
    ((summable_taylor_of_removable σ (D.mono (ball_half_subset ↑z ?_)) ?_).mapL reCLM
   ).tsum_ofReal_lt_top).trans_le' <| lintegral_mono fun y ↦ ((NormedSpace.exp_series_hasSum_exp'
   (𝕂 := ℝ) ((σ - z) * -|y|)).mul_right (z * -|y|).exp).tsum_eq.trans ?_ ▸ enorm_tsum_le_tsum_enorm⟩
  rw [EventuallyEq.iteratedDeriv_eq k J, iteratedDeriv_complexMGF]
  simp_rw [← integral_smul, smul_eq_mul, ← ofReal_natCast, mul_pow, mul_assoc]
  rw_mod_cast [← ofReal_integral_norm_eq_lintegral_enorm (by fun_prop)]
  all_goals simp [← mul_pow, ← mul_assoc, ← neg_mul, dist_eq_norm, ← ofReal_sub,
    ← exp_eq_exp_ℝ, ← Real.exp_add]; clear e H; grind

end GRHLean
end

alias solution := GRHLean.IsPolar.landau
