-- Prove2me | solution 1 for DirichletTransform.TwoVariable.rIntegral_firstQuadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:22:12.829593+00:00
-- url     : https://prove2.me/submissions/15ebdc41-f07d-4856-90b7-4dd576a65656

module
public import Definitions.hex_4b.hex_b4.Def_Carlson_TwoVariable_Quadratic_Polynomial
public import Definitions.hex_cf.hex_83.Def_Carlson_TwoVariable_R
public import Definitions.hex_92.hex_48.Def_Carlson_TwoVariable_QuadraticSeries
public import Definitions.hex_58.hex_9f.Def_Carlson_TwoVariable_Quadratic_Integral
public import Theorems.hex_f0.hex_6b.Thm_Complex_mvBeta_ofReal
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_69.hex_2d.Thm_DirichletTransform_TwoVariable_FirstQuadraticDomain_affine
public import Theorems.hex_08.hex_4f.Thm_DirichletTransform_TwoVariable_SecondQuadraticDomain_affine
public import Theorems.hex_17.hex_b3.Thm_DirichletTransform_TwoVariable_pair_comp_swap
public import Theorems.hex_2c.hex_7b.Thm_DirichletTransform_TwoVariable_pair_one
public import Theorems.hex_9d.hex_2c.Thm_DirichletTransform_TwoVariable_pair_zero
public import Theorems.hex_98.hex_7a.Thm_DirichletTransform_TwoVariable_regRPolynomial_eq_zero_of_odd
public import Theorems.hex_d5.hex_a9.Thm_DirichletTransform_TwoVariable_sum_pair
public import Theorems.hex_62.hex_a3.Thm_DirichletTransform_analyticOnNhd_carlsonRIntegral
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_8c.hex_b7.Thm_DirichletTransform_carlsonRIntegral_smul_of_re_pos
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_70.hex_d3.Thm_DirichletTransform_hasSum_regCarlsonRIntegral_near_one
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_87.hex_5e.Thm_P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__swap_bf9f40a226dc
public import Theorems.hex_70.hex_d7.Thm_P2M_DirichletTransform_TwoVariable_numerator__even_opposite_1d1711c4e079
public import Theorems.hex_4c.hex_16.Thm_P2M_DirichletTransform_TwoVariable_numerator__zero_right_63ab00459ba3
public import Theorems.hex_b4.hex_0e.Thm_P2M_DirichletTransform_TwoVariable_regRPolynomial_eq_numerator__mul_one_div_Gamma_4fdeca848135
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_d5.hex_b7.Thm_ascPochhammer_eval_double
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Complex.mvBeta_ofReal
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] DirichletTransform.TwoVariable.pair_comp_swap
attribute [local simp] DirichletTransform.TwoVariable.pair_one
attribute [local simp] DirichletTransform.TwoVariable.pair_zero
attribute [local simp] DirichletTransform.TwoVariable.sum_pair
attribute [local simp] DirichletTransform.carlsonAffineForm_perm
attribute [local simp] DirichletTransform.carlsonEulerPoissonOperator_self
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_one
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_zero
attribute [local simp] DirichletTransform.carlsonRPolynomialNumerator_zero
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero_variables
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] DirichletTransform.stdSimplexCoordMap_face_apply_self
attribute [local simp] DirichletTransform.stdSimplexTangentVector_self
attribute [local simp] DirichletTransform.sum_addDirichletUnit
attribute [local simp] DirichletTransform.sum_stdSimplexTangentVector
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
private lemma pochhammer_ne_zero_of_re_pos {c : ℂ} (hc : 0 < c.re) (n : ℕ) :
    (ascPochhammer ℂ n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hk⟩
  have h := congrArg Complex.re hk
  simp only [natCast_re, neg_re] at h
  linarith
private lemma Gamma_mul_regRPolynomial (n : ℕ) (p q x y : ℂ)
    (hc : 0 < (p + q).re) :
    Gamma (p + q) * regRPolynomial n p q x y =
      carlsonRPolynomialNumerator₂ n p q x y /
        (ascPochhammer ℂ n).eval (p + q) := by
  have hreg (k : ℕ) : p + q ≠ -(k : ℂ) := by
    intro h
    have h' := congrArg Complex.re h
    simp only [neg_re, natCast_re] at h'
    linarith
  have hG := Gamma_add_nat_div_Gamma_eq (n := n) (p + q) hreg
  have hG0 := Gamma_ne_zero_of_re_pos hc
  have hp0 := pochhammer_ne_zero_of_re_pos hc n
  have hG' : Gamma (p + q + n) =
      (ascPochhammer ℂ n).eval (p + q) * Gamma (p + q) :=
    (div_eq_iff hG0).mp hG
  rw [regRPolynomial_eq_numerator₂_mul_one_div_Gamma, hG']
  field_simp
private lemma Gamma_mul_regRPolynomial_even_opposite
    (n : ℕ) {β : ℂ} (hβ : 0 < β.re) (w : ℂ) :
    Gamma (β + β) * regRPolynomial (2 * n) β β w (-w) =
      (ascPochhammer ℂ n).eval (1 / 2) /
        (ascPochhammer ℂ n).eval (β + 1 / 2) * w ^ (2 * n) := by
  have hb : 0 < (β + β).re := by simpa using add_pos hβ hβ
  rw [Gamma_mul_regRPolynomial _ _ _ _ _ hb,
    numerator₂_even_opposite, show β + β = 2 * β by ring,
    ascPochhammer_eval_double]
  have hp := pochhammer_ne_zero_of_re_pos hβ n
  have hq := pochhammer_ne_zero_of_re_pos (c := β + 1 / 2) (by
    simp only [add_re, div_ofNat_re, one_re]; linarith) n
  field_simp
private lemma rIntegral_firstQuadratic_near_one (t β w : ℂ)
    (hbleft : pair β β ∈ mvBetaConvergent)
    (hbright : pair (β + t) (1 / 2 - t) ∈ mvBetaConvergent)
    (hw : ‖w‖ < 1) :
    rIntegral (2 * t) β β (1 - w) (1 + w) =
      rIntegral t (β + t) (1 / 2 - t) 1 (1 - w ^ 2) := by
  let L : ℕ → ℂ := fun n => Gamma (β + β) *
    ((ascPochhammer ℂ n).eval (-(2 * t)) / (n.factorial : ℂ) *
      regRPolynomial n β β w (-w))
  let R : ℕ → ℂ := fun n => Gamma ((β + t) + (1 / 2 - t)) *
    ((ascPochhammer ℂ n).eval (-t) / (n.factorial : ℂ) *
      regRPolynomial n (β + t) (1 / 2 - t) 0 (w ^ 2))
  have hl : HasSum L (rIntegral (2 * t) β β (1 - w) (1 + w)) := by
    have H := (hasSum_regCarlsonRIntegral_near_one (-(2 * t))
      (pair β β) (pair w (-w)) hbleft (by
        intro i; fin_cases i <;> simpa [pair] using hw)).mul_left (Gamma (β + β))
    have hnodes : (fun i => 1 - pair w (-w) i) = pair (1 - w) (1 + w) := by
      ext i; fin_cases i <;> simp [pair]
    simpa only [hnodes, neg_neg, carlsonRIntegral, sum_pair, L] using H
  have hr : HasSum R (rIntegral t (β + t) (1 / 2 - t) 1 (1 - w ^ 2)) := by
    have H := (hasSum_regCarlsonRIntegral_near_one (-t)
      (pair (β + t) (1 / 2 - t)) (pair 0 (w ^ 2)) hbright (by
        intro i; fin_cases i
        · simp [pair]
        · simpa [pair, norm_pow] using pow_lt_one₀ (norm_nonneg w) hw (by decide : 2 ≠ 0)
      )).mul_left (Gamma ((β + t) + (1 / 2 - t)))
    have hnodes : (fun i => 1 - pair 0 (w ^ 2) i) = pair 1 (1 - w ^ 2) := by
      ext i; fin_cases i <;> simp [pair]
    simpa only [hnodes, neg_neg, carlsonRIntegral, sum_pair, R] using H
  have hodd (n : ℕ) (hn : n ∉ Set.range (fun m : ℕ => 2 * m)) : L n = 0 := by
    obtain ⟨m, hm | hm⟩ := n.even_or_odd'
    · exact (hn ⟨m, hm.symm⟩).elim
    · subst n
      simp [L, regRPolynomial_eq_zero_of_odd _ (by exact ⟨m, rfl⟩)]
  have hi : Function.Injective (fun m : ℕ => 2 * m) := by
    intro i j h
    dsimp only at h
    omega
  have he := (hi.hasSum_iff hodd).mpr hl
  have hβ : 0 < β.re := hbleft 0
  have hc : 0 < (β + 1 / 2).re := by
    simp only [add_re, div_ofNat_re, one_re]; linarith
  have heq (n : ℕ) : L (2 * n) = R n := by
    have hfac : ((2 * n).factorial : ℂ) =
        4 ^ n * (ascPochhammer ℂ n).eval (1 / 2) * (n.factorial : ℂ) := by
      have H := ascPochhammer_eval_double (1 / 2 : ℂ) n
      norm_num [ascPochhammer_eval_one] at H ⊢
      exact H
    have hhalf := pochhammer_ne_zero_of_re_pos (c := (1 / 2 : ℂ)) (by norm_num) n
    have hsum : β + t + (1 / 2 - t) = β + 1 / 2 := by ring
    have hsingle : Gamma ((β + t) + (1 / 2 - t)) *
        regRPolynomial n (β + t) (1 / 2 - t) 0 (w ^ 2) =
        (ascPochhammer ℂ n).eval (1 / 2 - t) * (w ^ 2) ^ n /
          (ascPochhammer ℂ n).eval (β + 1 / 2) := by
      rw [Gamma_mul_regRPolynomial _ _ _ _ _ (by rwa [hsum]), hsum,
        ← carlsonRPolynomialNumerator₂_swap, numerator₂_zero_right]
    dsimp only [L, R]
    rw [show Gamma (β + β) *
        ((ascPochhammer ℂ (2 * n)).eval (-(2 * t)) / ((2 * n).factorial : ℂ) *
          regRPolynomial (2 * n) β β w (-w)) =
        (ascPochhammer ℂ (2 * n)).eval (-(2 * t)) / ((2 * n).factorial : ℂ) *
          (Gamma (β + β) * regRPolynomial (2 * n) β β w (-w)) by ring]
    rw [Gamma_mul_regRPolynomial_even_opposite n hβ w,
      show -(2 * t) = 2 * (-t) by ring, ascPochhammer_eval_double, hfac]
    have hrw := congrArg (fun v : ℂ => (ascPochhammer ℂ n).eval (-t) /
      (n.factorial : ℂ) * v) hsingle
    rw [show -t + (1 : ℂ) / 2 = 1 / 2 - t by ring]
    convert! hrw.symm using 1 <;> field_simp
    all_goals ring
  have hs : HasSum R (rIntegral (2 * t) β β (1 - w) (1 + w)) := by
    simpa only [Function.comp_def, heq] using he
  exact hs.unique hr
private lemma rIntegral_smul_of_re_pos (t p q x y : ℂ) {m : ℂ} (hm : 0 < m.re)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    rIntegral t p q (m * x) (m * y) = m ^ t * rIntegral t p q x y := by
  change carlsonRIntegral t (pair p q) (pair (m * x) (m * y)) = _
  rw [show pair (m * x) (m * y) = (fun i => m * pair x y i) by
    ext i; fin_cases i <;> rfl]
  exact carlsonRIntegral_smul_of_re_pos t hm hz
private lemma rIntegral_firstQuadratic_of_normalized (t β x y : ℂ)
    (hbleft : pair β β ∈ mvBetaConvergent)
    (hbright : pair (β + t) (1 / 2 - t) ∈ mvBetaConvergent)
    (hm : 0 < ((x + y) / 2).re) (hm2 : 0 < (arithmeticMeanSq x y).re)
    (hw : ‖(y - x) / (x + y)‖ < 1) :
    rIntegral (2 * t) β β x y =
      rIntegral t (β + t) (1 / 2 - t) (arithmeticMeanSq x y) (geometricMeanSq x y) := by
  let m := (x + y) / 2
  let w := (y - x) / (x + y)
  have hsub {v : ℂ} (hv : ‖v‖ < 1) : 0 < (1 - v).re := by
    have h := re_le_norm v
    simp only [sub_re, one_re]
    linarith
  have hl : pair (1 - w) (1 + w) ∈ carlsonRVariableDomain := by
    intro i; fin_cases i
    · exact hsub hw
    · change 0 < (1 + w).re
      simpa only [sub_neg_eq_add] using
        hsub (v := -w) (by simpa only [norm_neg] using (hw : ‖w‖ < 1))
  have hr : pair 1 (1 - w ^ 2) ∈ carlsonRVariableDomain := by
    intro i; fin_cases i
    · norm_num [pair, carlsonRightHalfPlane]
    · exact hsub (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw (by decide))
  have hsum : x + y ≠ 0 := by
    intro h
    simp [h] at hm
  have hx : m * (1 - w) = x := by dsimp [m, w]; field_simp; ring
  have hy : m * (1 + w) = y := by dsimp [m, w]; field_simp; ring
  have hg : m ^ 2 * (1 - w ^ 2) = geometricMeanSq x y := by
    dsimp [m, w, geometricMeanSq]; field_simp; ring
  have harg := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hm))
  have hpow : (m ^ (2 : ℕ)) ^ t = m ^ (2 * t) := by
    symm
    exact cpow_ofNat_mul' (by linarith [harg.1]) (by linarith [harg.2]) t
  have H := rIntegral_firstQuadratic_near_one t β w hbleft hbright hw
  have Hleft := rIntegral_smul_of_re_pos (2 * t) β β (1 - w) (1 + w) hm hl
  have Hright := rIntegral_smul_of_re_pos t (β + t) (1 / 2 - t) 1 (1 - w ^ 2) hm2 hr
  rw [hx, hy, H] at Hleft
  change rIntegral t (β + t) (1 / 2 - t) (m ^ 2 * 1) (m ^ 2 * (1 - w ^ 2)) =
    (m ^ (2 : ℕ)) ^ t * rIntegral t (β + t) (1 / 2 - t) 1 (1 - w ^ 2) at Hright
  rw [mul_one, hg, hpow] at Hright
  exact Hleft.trans Hright.symm
end DirichletTransform.TwoVariable
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t β x y : ℂ)
    (hbleft : pair β β ∈ mvBetaConvergent)
    (hbright : pair (β + t) (1 / 2 - t) ∈ mvBetaConvergent)
    (hz : FirstQuadraticDomain x y) :
    rIntegral (2 * t) β β x y =
      rIntegral t (β + t) (1 / 2 - t)
        (arithmeticMeanSq x y) (geometricMeanSq x y) := by
  let X : ℂ → ℂ := fun s => 1 - s + s * x
  let Y : ℂ → ℂ := fun s => 1 - s + s * y
  let S : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1
  have hX (s : ℂ) : AnalyticAt ℂ X s :=
    (analyticAt_const.sub analyticAt_id).add (analyticAt_id.mul analyticAt_const)
  have hY (s : ℂ) : AnalyticAt ℂ Y s :=
    (analyticAt_const.sub analyticAt_id).add (analyticAt_id.mul analyticAt_const)
  have hpath (s : ℂ) (hs : s ∈ S) : FirstQuadraticDomain (X s) (Y s) := by
    obtain ⟨r, hr, rfl⟩ := hs
    exact hz.affine hr
  have hleft : AnalyticOnNhd ℂ (fun s => rIntegral (2 * t) β β (X s) (Y s)) S := by
    intro s hs
    apply (analyticOnNhd_carlsonRIntegral (2 * t) hbleft _ (hpath s hs).1).comp
      (f := fun u => pair (X u) (Y u))
    apply analyticAt_pi_iff.mpr
    intro i; fin_cases i
    · exact hX s
    · exact hY s
  have hright : AnalyticOnNhd ℂ (fun s => rIntegral t (β + t) (1 / 2 - t)
      (arithmeticMeanSq (X s) (Y s)) (geometricMeanSq (X s) (Y s))) S := by
    intro s hs
    apply (analyticOnNhd_carlsonRIntegral t hbright _ (hpath s hs).2).comp
      (f := fun u => pair (arithmeticMeanSq (X u) (Y u)) (geometricMeanSq (X u) (Y u)))
    apply analyticAt_pi_iff.mpr
    intro i; fin_cases i
    · exact (((hX s).add (hY s)).div_const (c := 2)).pow 2
    · exact (hX s).mul (hY s)
  have hS : IsPreconnected S := isPreconnected_Icc.image _ continuous_ofReal.continuousOn
  have h0 : (0 : ℂ) ∈ S := ⟨0, by norm_num, by simp⟩
  have h1 : (1 : ℂ) ∈ S := ⟨1, by norm_num, by simp⟩
  have hlocal : (fun s => rIntegral (2 * t) β β (X s) (Y s)) =ᶠ[𝓝 0]
      (fun s => rIntegral t (β + t) (1 / 2 - t)
        (arithmeticMeanSq (X s) (Y s)) (geometricMeanSq (X s) (Y s))) := by
    have hm := (Complex.continuous_re.continuousAt.comp
      (((hX 0).continuousAt.add (hY 0).continuousAt).div_const 2)).eventually_const_lt
      (by norm_num [X, Y] : (0 : ℝ) < (((X 0 + Y 0) / 2 : ℂ)).re)
    have hm2 := (Complex.continuous_re.continuousAt.comp
      ((((hX 0).continuousAt.add (hY 0).continuousAt).div_const 2).pow 2)).eventually_const_lt
      (by norm_num [X, Y] : (0 : ℝ) < ((((X 0 + Y 0) / 2 : ℂ) ^ 2)).re)
    have hw := ((((hY 0).continuousAt.sub (hX 0).continuousAt).div
      ((hX 0).continuousAt.add (hY 0).continuousAt) (by norm_num [X, Y])).norm).eventually_lt_const
      (by norm_num [X, Y] : ‖(Y 0 - X 0) / (X 0 + Y 0)‖ < 1)
    filter_upwards [hm, hm2, hw] with s hs hs2 hw
    exact rIntegral_firstQuadratic_of_normalized t β (X s) (Y s) hbleft hbright hs hs2 hw
  have H := hleft.eqOn_of_preconnected_of_eventuallyEq hright hS h0 hlocal h1
  simpa [X, Y] using H
end DirichletTransform.TwoVariable
