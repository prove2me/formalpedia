-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.jointlyConvexOn_sandwichedQuasi_re_pdSetLM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:30:18.042669+00:00
-- url     : https://prove2.me/submissions/27eb6050-b2b5-4a17-9e7d-71be9acc61b2

import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
import Theorems.hex_e6.hex_6d.Thm_SandwichedRenyiRelativeEntropy_quasiVarOpt_pdSetLM
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_76.hex_14.Thm_LiebAndoTrace_jointlyConcaveOn_liebTraceMap_pdSetLM
import Theorems.hex_cd.hex_b8.Thm_LiebAndoTrace_jointlyConvexOn_liebTraceMap_pdSetLM
import Theorems.hex_d9.hex_1d.Thm_SandwichedRenyiRelativeEntropy_isUnit_of_pdSetLM
import Theorems.hex_67.hex_a3.Thm_SandwichedRenyiRelativeEntropy_nonneg_of_pdSetLM
import Theorems.hex_32.hex_22.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_strictPositivity_certificate
import Theorems.hex_96.hex_f8.Thm_SandwichedRenyiRelativeEntropy_quasiVarOpt_eq_quasi_gt
import Theorems.hex_d9.hex_2e.Thm_SandwichedRenyiRelativeEntropy_quasiVar_eq_direct
import Theorems.hex_67.hex_5b.Thm_SandwichedRenyiRelativeEntropy_quasiVar_le_quasi
import Theorems.hex_a4.hex_26.Thm_SandwichedRenyiRelativeEntropy_traceConjPow_eq_direct
import Theorems.hex_6b.hex_19.Thm_SandwichedRenyiRelativeEntropy_trace_mul_comm
import Theorems.hex_86.hex_75.Thm_matrix_trace_rpow_eq_sum_eigenvalues
import Theorems.hex_aa.hex_9e.Thm_toMatrixOrthonormal_rpow_of_nonneg
import Theorems.hex_25.hex_10.Thm_tr_eq_matrix_trace_orthonormal
import Theorems.hex_8a.hex_e9.Thm_trace_reverse_young_inequality
import Theorems.hex_63.hex_b0.Thm_trace_young_inequality
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
open QuantumState
open scoped ComplexOrder NNReal Topology
namespace SandwichedRenyiRelativeEntropy
section JointConvexity
open LiebAndoTrace GeneralizedPerspectiveFunction
open scoped MatrixOrder
universe u₃
variable {ℋ : Type u₃} [Qudit ℋ]
private lemma isPositive_of_pdSetLM {A : L ℋ} (hA : A ∈ pdSetLM (ℋ := ℋ)) :
    A.IsPositive :=
  (LinearMap.nonneg_iff_isPositive A).mp (nonneg_of_pdSetLM hA)
variable [Nontrivial ℋ]
omit [Nontrivial ℋ] in
private lemma trace_re_convexCombo_linear (X Y : L ℋ) (θ : ℝ) :
    (Tr ((1 - θ) • X + θ • Y)).re = (1 - θ) * (Tr X).re + θ * (Tr Y).re := by
  have hsmul (r : ℝ) (A : L ℋ) : (Tr (r • A)).re = r * (Tr A).re := by
    change (Tr ((r : ℂ) • A)).re = _
    rw [map_smul]
    simp only [smul_eq_mul, Complex.re_ofReal_mul]
  rw [map_add, Complex.add_re, hsmul, hsmul]
omit [Nontrivial ℋ] in
private lemma pdSet_convexCombo_linear {A B : L ℋ} {t : ℝ}
    (hA : A ∈ pdSetLM (ℋ := ℋ)) (hB : B ∈ pdSetLM (ℋ := ℋ))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (1 - t) • A + t • B ∈ pdSetLM (ℋ := ℋ) := by
  have hA_pos := (pdSetLM_strictPositivity_certificate A).1 hA
  have hB_pos := (pdSetLM_strictPositivity_certificate B).1 hB
  apply (pdSetLM_strictPositivity_certificate _).2
  by_cases ht : t = 1
  · subst t
    simpa using hB_pos
  · exact (hA_pos.smul (sub_pos.mpr (lt_of_le_of_ne ht1 ht))).add_nonneg
      (smul_nonneg ht0 hB_pos.nonneg)
omit [Nontrivial ℋ] in
private lemma conjugatePowerVar_eq (p : ℝ) (B A X : L ℋ) :
    conjugatePowerVar p B A X =
      (Tr ((star B * CFC.rpow A p * B) * CFC.rpow X (1 - p))).re -
        (1 - p) * (Tr X).re := by
  unfold conjugatePowerVar liebTraceMap
  rw [star_star]
  congr 2
  have h := LinearMap.trace_mul_comm (R := ℂ) (M := ℋ)
    (CFC.rpow A p * B * CFC.rpow X (1 - p)) (star B)
  simpa only [mul_assoc, CFC.rpow_eq_pow] using h
omit [Nontrivial ℋ] in
private lemma conjugatePowerVar_le_neg {p : ℝ} (hp0 : p < 0)
    {B A X : L ℋ} (hB : IsUnit B) (hA : A ∈ pdSetLM (ℋ := ℋ))
    (hX : X ∈ pdSetLM (ℋ := ℋ)) :
    p * traceConjPow p B A ≤ conjugatePowerVar p B A X := by
  let M := star B * CFC.rpow A p * B
  let N := CFC.rpow X (1 - p)
  have hM_nn : 0 ≤ M := star_left_conjugate_nonneg CFC.rpow_nonneg B
  have hM_unit : IsUnit M :=
    (hB.star.mul ((isUnit_of_pdSetLM hA).cfcRpow p (nonneg_of_pdSetLM hA))).mul hB
  have hM_pos := (LinearMap.nonneg_iff_isPositive M).mp hM_nn
  have hN_pos := (LinearMap.nonneg_iff_isPositive N).mp CFC.rpow_nonneg
  have h1p : 0 < 1 - p := by linarith
  have hr : 1 / p < 0 := div_neg_of_pos_of_neg one_pos hp0
  have hs0 : 0 < 1 / (1 - p) := by positivity
  have hs1 : 1 / (1 - p) < 1 := by rw [div_lt_one h1p]; linarith
  have hrs : 1 / (1 / p) + 1 / (1 / (1 - p)) = 1 := by field_simp; ring
  have hNs : CFC.rpow N (1 / (1 - p)) = X := by
    change CFC.rpow (CFC.rpow X (1 - p)) (1 / (1 - p)) = X
    rw [CFC.rpow_eq_pow, CFC.rpow_eq_pow,
      CFC.rpow_rpow_of_exponent_nonneg X (1 - p) (1 / (1 - p)) h1p.le hs0.le (nonneg_of_pdSetLM hX),
      show (1 - p) * (1 / (1 - p)) = 1 from by field_simp]
    exact CFC.rpow_one X (nonneg_of_pdSetLM hX)
  have h := (RCLike.le_iff_re_im.mp
    (trace_reverse_young_inequality hr hs0 hs1 hrs M N hM_pos hM_unit hN_pos)).1
  change (Tr (CFC.rpow M (1 / p)) / ↑(1 / p) +
    Tr (CFC.rpow N (1 / (1 - p))) / ↑(1 / (1 - p))).re ≤ (Tr (M * N)).re at h
  rw [Complex.add_re, Complex.div_ofReal_re, Complex.div_ofReal_re, hNs] at h
  rw [conjugatePowerVar_eq, traceConjPow_eq_direct]
  change p * (Tr (CFC.rpow M (1 / p))).re ≤
    (Tr (M * N)).re - (1 - p) * (Tr X).re
  have hr_eq : (Tr (CFC.rpow M (1 / p))).re / (1 / p) =
      p * (Tr (CFC.rpow M (1 / p))).re := by field_simp
  have hs_eq : (Tr X).re / (1 / (1 - p)) = (1 - p) * (Tr X).re := by field_simp
  rw [hr_eq, hs_eq] at h
  linarith
omit [Nontrivial ℋ] in
private lemma conjugatePowerVar_le_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {B A X : L ℋ} (hX : X ∈ pdSetLM (ℋ := ℋ)) :
    conjugatePowerVar p B A X ≤ p * traceConjPow p B A := by
  let M := star B * CFC.rpow A p * B
  let N := CFC.rpow X (1 - p)
  have hM_pos := (LinearMap.nonneg_iff_isPositive M).mp
    (star_left_conjugate_nonneg CFC.rpow_nonneg B)
  have hN_pos := (LinearMap.nonneg_iff_isPositive N).mp CFC.rpow_nonneg
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hpq : (1 / p).HolderConjugate (1 / (1 - p)) :=
    Real.holderConjugate_one_div hp0 h1p (by ring)
  have hNs : CFC.rpow N (1 / (1 - p)) = X := by
    change CFC.rpow (CFC.rpow X (1 - p)) (1 / (1 - p)) = X
    rw [CFC.rpow_eq_pow, CFC.rpow_eq_pow,
      CFC.rpow_rpow_of_exponent_nonneg X (1 - p) (1 / (1 - p)) h1p.le
        (by positivity) (nonneg_of_pdSetLM hX),
      show (1 - p) * (1 / (1 - p)) = 1 from by field_simp]
    exact CFC.rpow_one X (nonneg_of_pdSetLM hX)
  have h := (RCLike.le_iff_re_im.mp (trace_young_inequality hpq M N hM_pos hN_pos)).1
  change (Tr (M * N)).re ≤ (Tr (CFC.rpow M (1 / p)) / ↑(1 / p) +
    Tr (CFC.rpow N (1 / (1 - p))) / ↑(1 / (1 - p))).re at h
  rw [Complex.add_re, Complex.div_ofReal_re, Complex.div_ofReal_re, hNs] at h
  rw [conjugatePowerVar_eq, traceConjPow_eq_direct]
  change (Tr (M * N)).re - (1 - p) * (Tr X).re ≤
    p * (Tr (CFC.rpow M (1 / p))).re
  have hr_eq : (Tr (CFC.rpow M (1 / p))).re / (1 / p) =
      p * (Tr (CFC.rpow M (1 / p))).re := by field_simp
  have hs_eq : (Tr X).re / (1 / (1 - p)) = (1 - p) * (Tr X).re := by field_simp
  rw [hr_eq, hs_eq] at h
  linarith
omit [Nontrivial ℋ] in
private lemma exists_conjugatePowerVar_eq {p : ℝ} (hp : p ≠ 0)
    {B A : L ℋ} (hB : IsUnit B) (hA : A ∈ pdSetLM (ℋ := ℋ)) :
    ∃ X ∈ pdSetLM (ℋ := ℋ), p * traceConjPow p B A = conjugatePowerVar p B A X := by
  let M := star B * CFC.rpow A p * B
  have hM_nn : 0 ≤ M := star_left_conjugate_nonneg CFC.rpow_nonneg B
  have hM_unit : IsUnit M :=
    (hB.star.mul ((isUnit_of_pdSetLM hA).cfcRpow p (nonneg_of_pdSetLM hA))).mul hB
  let X := CFC.rpow M (1 / p)
  have hX_pd : X ∈ pdSetLM (ℋ := ℋ) :=
    (pdSetLM_strictPositivity_certificate X).2
      (IsStrictlyPositive.rpow M (1 / p) ((IsStrictlyPositive.iff_of_unital).mpr ⟨hM_nn, hM_unit⟩))
  refine ⟨X, hX_pd, ?_⟩
  have hXp : CFC.rpow X (1 - p) = CFC.rpow M ((1 - p) / p) := by
    change CFC.rpow (CFC.rpow M (1 / p)) (1 - p) = _
    rw [CFC.rpow_eq_pow, CFC.rpow_eq_pow,
      CFC.rpow_rpow M (1 / p) (1 - p) (one_div_ne_zero hp) (hM_unit.isStrictlyPositive hM_nn)]
    congr 1
    ring
  have hMX : M * CFC.rpow M ((1 - p) / p) = X := by
    conv_lhs => lhs; rw [← CFC.rpow_one M hM_nn]
    simp only [CFC.rpow_eq_pow]
    rw [← CFC.rpow_add hM_unit]
    change CFC.rpow M (1 + (1 - p) / p) = CFC.rpow M (1 / p)
    congr 1
    field_simp
    ring
  rw [conjugatePowerVar_eq, traceConjPow_eq_direct]
  change p * (Tr X).re = (Tr (M * CFC.rpow X (1 - p))).re - (1 - p) * (Tr X).re
  rw [hXp, hMX]
  ring
private lemma conjugatePowerVar_jointlyConvex {p : ℝ} (hpm1 : -1 ≤ p) (hp0 : p < 0)
    (B : L ℋ) :
    JointlyConvexOn pdSetLM pdSetLM (conjugatePowerVar p B) := by
  have hcyc (A X : L ℋ) : liebTraceMap p (star B) A X =
      liebTraceMap (1 - p) B X A := by
    unfold liebTraceMap
    rw [star_star, show (1 : ℝ) - (1 - p) = p from by ring]
    have h := LinearMap.trace_mul_comm (R := ℂ) (M := ℋ)
      (CFC.rpow A p * B) (CFC.rpow X (1 - p) * star B)
    simpa only [mul_assoc, CFC.rpow_eq_pow] using congrArg Complex.re h
  intro A₁ A₂ X₁ X₂ θ hA₁ hA₂ hX₁ hX₂ hθ0 hθ1
  simp only [conjugatePowerVar, hcyc, smul_eq_mul]
  have h := jointlyConvexOn_liebTraceMap_pdSetLM (by linarith : 1 ≤ 1 - p)
    (by linarith : 1 - p ≤ 2) B hX₁ hX₂ hA₁ hA₂ hθ0 hθ1
  simp only [smul_eq_mul] at h
  have htr := trace_re_convexCombo_linear X₁ X₂ θ
  nlinarith
private lemma conjugatePowerVar_jointlyConcave {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (B : L ℋ) :
    JointlyConcaveOn pdSetLM pdSetLM (conjugatePowerVar p B) := by
  intro A₁ A₂ X₁ X₂ θ hA₁ hA₂ hX₁ hX₂ hθ0 hθ1
  simp only [conjugatePowerVar, smul_eq_mul]
  have h := jointlyConcaveOn_liebTraceMap_pdSetLM hp0 hp1 (star B)
    hA₁ hA₂ hX₁ hX₂ hθ0 hθ1
  simp only [smul_eq_mul] at h
  have htr := trace_re_convexCombo_linear X₁ X₂ θ
  nlinarith
private lemma traceConjPow_concave_linear {p : ℝ} (hpm1 : -1 ≤ p) (hp1 : p < 1)
    (hp : p ≠ 0) (B : L ℋ) (hB : IsUnit B) :
    ConcaveOn ℝ pdSetLM (traceConjPow p B) := by
  have hconv : Convex ℝ (pdSetLM (ℋ := ℋ)) := by
    intro x hx y hy a b ha hb hab
    rw [show a = 1 - b from by linarith]
    exact pdSet_convexCombo_linear hx hy hb (by linarith)
  refine ⟨hconv, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  obtain ⟨Xx, hXx, heqx⟩ := exists_conjugatePowerVar_eq hp hB hx
  obtain ⟨Xy, hXy, heqy⟩ := exists_conjugatePowerVar_eq hp hB hy
  have hcombo := hconv hx hy ha hb hab
  have hXcombo := hconv hXx hXy ha hb hab
  have haeq : a = 1 - b := by linarith
  have hb1 : b ≤ 1 := by linarith
  rcases lt_or_gt_of_ne hp with hp0 | hp0
  · have hbound := conjugatePowerVar_le_neg hp0 hB hcombo hXcombo
    rw [haeq] at hbound
    have hjoint := conjugatePowerVar_jointlyConvex hpm1 hp0 B hx hy hXx hXy hb hb1
    simp only [smul_eq_mul] at hjoint
    rw [← heqx, ← heqy] at hjoint
    rw [haeq]
    nlinarith
  · have hbound := conjugatePowerVar_le_pos hp0 hp1 (B := B) (A := a • x + b • y) hXcombo
    rw [haeq] at hbound
    have hjoint := conjugatePowerVar_jointlyConcave hp0 hp1 B hx hy hXx hXy hb hb1
    simp only [smul_eq_mul] at hjoint
    rw [← heqx, ← heqy] at hjoint
    rw [haeq]
    nlinarith
omit [Nontrivial ℋ] in
private lemma trace_rpow_star_mul_comm_linear {C : L ℋ} (q : ℝ) :
    traceLinear (ℋ := ℋ) (CFC.rpow (star C * C) q) =
      traceLinear (ℋ := ℋ) (CFC.rpow (C * star C) q) := by
  have h1_nn : (0 : L ℋ) ≤ 1 := zero_le_one
  have h_sCC_nn : (0 : L ℋ) ≤ star C * C := by
    have := star_left_conjugate_nonneg h1_nn C
    rwa [mul_one] at this
  have h_CsC_nn : (0 : L ℋ) ≤ C * star C := by
    have := star_left_conjugate_nonneg h1_nn (star C)
    rwa [star_star, mul_one] at this
  let b := stdOrthonormalBasis ℂ ℋ
  set M := LinearMap.toMatrixOrthonormal b C
  have hH1 : (star M * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  have hH2 : (M * star M).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  have hNN1 : 0 ≤ star M * M := (Matrix.posSemidef_conjTranspose_mul_self M).nonneg
  have hNN2 : 0 ≤ M * star M := (Matrix.posSemidef_self_mul_conjTranspose M).nonneg
  have h_matrix_sCC :
      LinearMap.toMatrixOrthonormal b (star C * C) = star M * M := by
    change LinearMap.toMatrixOrthonormal b (star C * C) =
      star M * M
    rw [map_mul, map_star]
  have h_matrix_CsC :
      LinearMap.toMatrixOrthonormal b (C * star C) = M * star M := by
    change LinearMap.toMatrixOrthonormal b (C * star C) =
      M * star M
    rw [map_mul, map_star]
  have h_eig : hH1.eigenvalues = hH2.eigenvalues := by
    rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff]
    exact Matrix.charpoly_mul_comm (star M) M
  apply congrArg Complex.re
  calc Tr (CFC.rpow (star C * C) q)
      = Matrix.trace (LinearMap.toMatrixOrthonormal b
          (CFC.rpow (star C * C) q)) :=
        tr_eq_matrix_trace_orthonormal b _
    _ = ∑ i, (((hH1.eigenvalues i) ^ q : ℝ) : ℂ) := by
        have hmap := congrArg Matrix.trace
          (toMatrixOrthonormal_rpow_of_nonneg b (star C * C) h_sCC_nn q)
        have htrace := matrix_trace_rpow_eq_sum_eigenvalues (star M * M) hH1 hNN1 q
        rw [h_matrix_sCC] at hmap
        exact hmap.trans htrace
    _ = ∑ i, (((hH2.eigenvalues i) ^ q : ℝ) : ℂ) := by rw [h_eig]
    _ = Matrix.trace (LinearMap.toMatrixOrthonormal b
        (CFC.rpow (C * star C) q)) := by
        have htrace := (matrix_trace_rpow_eq_sum_eigenvalues (M * star M) hH2 hNN2 q).symm
        have hmap := congrArg Matrix.trace
          (toMatrixOrthonormal_rpow_of_nonneg b (C * star C) h_CsC_nn q)
        rw [h_matrix_CsC] at hmap
        exact htrace.trans hmap.symm
    _ = Tr (CFC.rpow (C * star C) q) :=
        (tr_eq_matrix_trace_orthonormal b _).symm
omit [Nontrivial ℋ] in
/-- The σ-dependent part of quasiVar equals traceConjPow via eigenvalue similarity:
    Re Tr((σ^β H σ^β)^q) = traceConjPow((α-1)/α, H^{1/2}, σ)
    where β = (α-1)/(2α), q = α/(α-1). -/
private lemma quasiVar_sigma_eq_traceConjPow_linear {α : ℝ} (hα0 : 0 < α)
    {H σ : L ℋ} (hH : H ∈ pdSetLM (ℋ := ℋ)) (hσ : σ ∈ pdSetLM (ℋ := ℋ)) :
    traceLinear (ℋ := ℋ) (CFC.rpow
        (CFC.rpow σ ((α - 1) / (2 * α)) * H * CFC.rpow σ ((α - 1) / (2 * α)))
        (α / (α - 1))) =
      traceConjPow (ℋ := ℋ) ((α - 1) / α)
        ((CFC.rpow H (1 / 2) : L ℋ) : L ℋ) (σ : L ℋ) := by
  set P := CFC.rpow σ ((α - 1) / (2 * α))
  set Q := CFC.rpow H (1 / 2)
  set C := P * Q
  have hH_nn : (0 : L ℋ) ≤ H := nonneg_of_pdSetLM hH
  have hσ_nn : (0 : L ℋ) ≤ σ := nonneg_of_pdSetLM hσ
  have hH_unit : IsUnit H := isUnit_of_pdSetLM hH
  have hσ_unit : IsUnit σ := isUnit_of_pdSetLM hσ
  have hP_sa : IsSelfAdjoint P := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hQ_sa : IsSelfAdjoint Q := IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have h_QQ : Q * Q = H := by
    calc
      CFC.rpow H (1 / 2) * CFC.rpow H (1 / 2) =
          CFC.rpow H (1 / 2 + 1 / 2) :=
        (CFC.rpow_add hH_unit).symm
      _ = CFC.rpow H 1 := by norm_num
      _ = H := CFC.rpow_one H hH_nn
  have h_PP : P * P = CFC.rpow σ ((α - 1) / α) := by
    change CFC.rpow σ ((α - 1) / (2 * α)) *
        CFC.rpow σ ((α - 1) / (2 * α)) = CFC.rpow σ ((α - 1) / α)
    calc
      _ = CFC.rpow σ
          ((α - 1) / (2 * α) + (α - 1) / (2 * α)) :=
        (CFC.rpow_add hσ_unit).symm
      _ = CFC.rpow σ ((α - 1) / α) := by
        congr 1
        field_simp
        ring
  have h_star_C : star C = Q * P := by
    change star (P * Q) = Q * P
    rw [star_mul, hP_sa.star_eq, hQ_sa.star_eq]
  have h_CsC : C * star C = P * H * P := by
    rw [h_star_C]
    change P * Q * (Q * P) = P * H * P
    rw [← mul_assoc (P * Q) Q P, mul_assoc P Q Q, h_QQ]
  have h_sCC : star C * C = Q * CFC.rpow σ ((α - 1) / α) * Q := by
    rw [h_star_C]
    change Q * P * (P * Q) = Q * CFC.rpow σ ((α - 1) / α) * Q
    rw [← mul_assoc (Q * P) P Q, mul_assoc Q P P, h_PP]
  rw [traceConjPow_eq_direct,
    hQ_sa.star_eq,
    show (1 : ℝ) / ((α - 1) / α) = α / (α - 1) from by field_simp,
    ← h_CsC, ← h_sCC]
  exact (trace_rpow_star_mul_comm_linear _).symm
private lemma sigma_term_concaveOn_linear {α : ℝ} (hα0 : 0 < α) (hα_ne1 : α ≠ 1) (hα_ge : 1 / 2 ≤ α)
    {H : L ℋ} (hH : H ∈ pdSetLM (ℋ := ℋ)) :
    ConcaveOn ℝ (pdSetLM (ℋ := ℋ)) (fun σ =>
      traceLinear (ℋ := ℋ) (CFC.rpow
        (CFC.rpow σ ((α - 1) / (2 * α)) * H * CFC.rpow σ ((α - 1) / (2 * α)))
        (α / (α - 1)))) := by
  set p := (α - 1) / α with hp_def
  have hp_ge : -1 ≤ p := by rw [hp_def]; rw [le_div_iff₀ hα0]; linarith
  have hp_lt : p < 1 := by rw [hp_def]; rw [div_lt_one hα0]; linarith
  have hp_ne : p ≠ 0 := by rw [hp_def]; exact div_ne_zero (sub_ne_zero.mpr hα_ne1) (ne_of_gt
    hα0)
  have hH_nn : (0 : L ℋ) ≤ H := nonneg_of_pdSetLM hH
  have hH_unit : IsUnit H := isUnit_of_pdSetLM hH
  have hHsq_unit : IsUnit (CFC.rpow H (1 / 2)) :=
    hH_unit.cfcRpow _ hH_nn
  have h_concave := traceConjPow_concave_linear hp_ge hp_lt hp_ne
    (CFC.rpow H (1 / 2)) hHsq_unit
  have hconvex : Convex ℝ (pdSetLM (ℋ := ℋ)) := by
    intro x hx y hy a b ha hb hab
    rw [show a = 1 - b from by linarith]
    exact pdSet_convexCombo_linear hx hy hb (by linarith)
  refine ⟨hconvex, ?_⟩
  intro σ₁ hσ₁ σ₂ hσ₂ a b ha hb hab
  simp only [smul_eq_mul]
  have h_combo : a • σ₁ + b • σ₂ ∈ pdSetLM (ℋ := ℋ) :=
    hconvex hσ₁ hσ₂ ha hb hab
  rw [quasiVar_sigma_eq_traceConjPow_linear hα0 hH hσ₁,
      quasiVar_sigma_eq_traceConjPow_linear hα0 hH hσ₂,
      quasiVar_sigma_eq_traceConjPow_linear hα0 hH h_combo]
  exact h_concave.2 hσ₁ hσ₂ ha hb hab
omit [Nontrivial ℋ] in
private lemma trace_mul_convexCombo_re_linear (H ρ₁ ρ₂ : L ℋ) (θ : ℝ) :
    (Tr (H * ((1 - θ) • ρ₁ + θ • ρ₂))).re =
      (1 - θ) * (Tr (H * ρ₁)).re + θ * (Tr (H * ρ₂)).re := by
  rw [mul_add, mul_smul_comm, mul_smul_comm]
  exact trace_re_convexCombo_linear _ _ θ
private lemma quasiVar_re_jointlyConvex_linear {α : ℝ} (hα : 1 < α)
    {H : L ℋ} (hH : H ∈ pdSetLM (ℋ := ℋ)) :
    JointlyConvexOn (pdSetLM (ℋ := ℋ)) (pdSetLM (ℋ := ℋ))
      (fun ρ σ => (quasiVar α
        (ρ : L ℋ)
        (σ : L ℋ)
        (H : L ℋ)).re) := by
  intro ρ₁ ρ₂ σ₁ σ₂ θ hρ₁ hρ₂ hσ₁ hσ₂ hθ0 hθ1
  simp only [smul_eq_mul]
  have hα0 : (0 : ℝ) < α := by linarith
  have hα_ne1 : α ≠ 1 := ne_of_gt hα
  have hα_ge : (1 : ℝ) / 2 ≤ α := by linarith
  set ρ_c := (1 - θ) • ρ₁ + θ • ρ₂ with hρc_def
  set σ_c := (1 - θ) • σ₁ + θ • σ₂ with hσc_def
  have h_sigma_concave := sigma_term_concaveOn_linear hα0 hα_ne1 hα_ge hH
  have h_sigma_ineq : (1 - θ) * traceLinear (ℋ := ℋ) (CFC.rpow (CFC.rpow σ₁ ((α - 1) / (2
    * α)) * H *
          CFC.rpow σ₁ ((α - 1) / (2 * α))) (α / (α - 1))) +
      θ * traceLinear (ℋ := ℋ) (CFC.rpow
        (CFC.rpow σ₂ ((α - 1) / (2 * α)) * H *
          CFC.rpow σ₂ ((α - 1) / (2 * α))) (α / (α - 1))) ≤
      traceLinear (ℋ := ℋ) (CFC.rpow
        (CFC.rpow σ_c ((α - 1) / (2 * α)) * H *
          CFC.rpow σ_c ((α - 1) / (2 * α))) (α / (α - 1))) :=
    h_sigma_concave.2 hσ₁ hσ₂ (by linarith : (0 : ℝ) ≤ 1 - θ) hθ0 (by linarith)
  have h_trace_lin : traceLinear (ℋ := ℋ) (H * ρ_c) =
      (1 - θ) * traceLinear (ℋ := ℋ) (H * ρ₁) +
        θ * traceLinear (ℋ := ℋ) (H * ρ₂) := by
    change traceLinear (ℋ := ℋ) (H * ((1 - θ) • ρ₁ + θ • ρ₂)) = _
    exact trace_mul_convexCombo_re_linear H ρ₁ ρ₂ θ
  change (quasiVar α ρ_c σ_c H).re ≤
    (1 - θ) * (quasiVar α ρ₁ σ₁ H).re +
      θ * (quasiVar α ρ₂ σ₂ H).re
  rw [quasiVar_eq_direct α ρ_c σ_c H,
    quasiVar_eq_direct α ρ₁ σ₁ H,
    quasiVar_eq_direct α ρ₂ σ₂ H]
  simp only [Complex.sub_re, Complex.re_ofReal_mul]
  have hα1_pos : (0 : ℝ) < α - 1 := by linarith
  simp only [traceLinear] at h_trace_lin h_sigma_ineq
  nlinarith [h_trace_lin, h_sigma_ineq]
end JointConvexity
section UnitaryInvariance
universe u₄
variable {ℋ : Type u₄} [Qudit ℋ]
open scoped NNReal
end UnitaryInvariance
section TensorMultiplicativity
open QuantumChannel TensorProduct
universe u₁ u₂
variable {ℋ₁ : Type u₁} {ℋ₂ : Type u₂} [Qudit ℋ₁] [Qudit ℋ₂]
end TensorMultiplicativity
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open LiebAndoTrace GeneralizedPerspectiveFunction
open scoped MatrixOrder
universe u₃
variable {ℋ : Type u₃} [Qudit ℋ]
variable [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {α : ℝ} (hα : 1 < α) :
    JointlyConvexOn pdSetLM pdSetLM (fun ρ σ : L ℋ => (sandwichedQuasi α ρ σ).re) := by
  intro ρ₁ ρ₂ σ₁ σ₂ θ hρ₁ hρ₂ hσ₁ hσ₂ hθ0 hθ1
  simp only [smul_eq_mul]
  set ρ_c := (1 - θ) • ρ₁ + θ • ρ₂
  set σ_c := (1 - θ) • σ₁ + θ • σ₂
  have hρ_c : ρ_c ∈ pdSetLM (ℋ := ℋ) := pdSet_convexCombo_linear hρ₁ hρ₂ hθ0 hθ1
  have hσ_c : σ_c ∈ pdSetLM (ℋ := ℋ) := pdSet_convexCombo_linear hσ₁ hσ₂ hθ0 hθ1
  set H_c := quasiVarOpt α ρ_c σ_c
  have hH_c_pd := quasiVarOpt_pdSetLM (by linarith : (0 : ℝ) < α) (ne_of_gt hα) hρ_c hσ_c
  have hH_c_pos := isPositive_of_pdSetLM hH_c_pd
  have hH_c_eq := quasiVarOpt_eq_quasi_gt hα
    (isPositive_of_pdSetLM hρ_c) (isPositive_of_pdSetLM hσ_c) (isUnit_of_pdSetLM hσ_c)
  have h_combo_eq : (sandwichedQuasi α ρ_c σ_c).re =
      (quasiVar α ρ_c σ_c H_c).re := by
    exact congrArg Complex.re hH_c_eq.symm
  have h_ub1 : (quasiVar α ρ₁ σ₁ H_c).re ≤
      (sandwichedQuasi α ρ₁ σ₁).re :=
    (RCLike.le_iff_re_im.mp (quasiVar_le_quasi hα (isPositive_of_pdSetLM hρ₁)
      (isPositive_of_pdSetLM hσ₁) hH_c_pos (isUnit_of_pdSetLM hσ₁))).1
  have h_ub2 : (quasiVar α ρ₂ σ₂ H_c).re ≤
      (sandwichedQuasi α ρ₂ σ₂).re :=
    (RCLike.le_iff_re_im.mp (quasiVar_le_quasi hα (isPositive_of_pdSetLM hρ₂)
      (isPositive_of_pdSetLM hσ₂) hH_c_pos (isUnit_of_pdSetLM hσ₂))).1
  have h_convex : (quasiVar α ρ_c σ_c H_c).re ≤
      (1 - θ) * (quasiVar α ρ₁ σ₁ H_c).re +
        θ * (quasiVar α ρ₂ σ₂ H_c).re := by
    exact (quasiVar_re_jointlyConvex_linear hα hH_c_pd)
      hρ₁ hρ₂ hσ₁ hσ₂ hθ0 hθ1
  rw [h_combo_eq]
  calc (quasiVar α ρ_c σ_c H_c).re
      ≤ (1 - θ) * (quasiVar α ρ₁ σ₁ H_c).re +
          θ * (quasiVar α ρ₂ σ₂ H_c).re := h_convex
    _ ≤ (1 - θ) * (sandwichedQuasi α ρ₁ σ₁).re +
        θ * (sandwichedQuasi α ρ₂ σ₂).re := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left h_ub1 (by linarith)
        · exact mul_le_mul_of_nonneg_left h_ub2 hθ0
end SandwichedRenyiRelativeEntropy
