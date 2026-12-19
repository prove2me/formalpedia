-- Prove2me | solution 1 for CVQKD.Discrete.exists_branch_root
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:02.481176+00:00
-- url     : https://prove2.me/submissions/fda81a0e-20d8-4b4f-b5f6-c5327cd61892

import Definitions.hex_f9.hex_9a.Def_CVQKD_Discrete_Recovery_BranchForm
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_fa.hex_85.Def_CVQKD_TraceClass_PositiveBasis
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_ec.hex_85.Def_CVQKD_VirtualSymmetry_MeasuredRecovery

noncomputable section

section
/-! Quadratic realization of the probability of a recovery branch. The
operator constructed here only represents its trace. The state-valued
output is still the actual channel block. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem form_hermitian (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (h : ∀ x, (B x x).im = 0)
    (x y : H) : conj (B y x) = B x y := by
  have ha := h (x + y)
  have hi := h (x + Complex.I • y)
  simp only [map_add, LinearMap.add_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    Complex.conj_I, RingHom.id_apply, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, h] at ha hi
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith
  · rw [Complex.conj_im]
    linarith

omit [CompleteSpace H] in
private theorem form_bound (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (h : ∀ x, (B x x).im = 0)
    (hp : ∀ x, 0 ≤ (B x x).re) (hu : ∀ x, (B x x).re ≤ ‖x‖ ^ 2)
    (x y : H) : ‖B x y‖ ≤ 1 * ‖x‖ * ‖y‖ := by
  let core : PreInnerProductSpace.Core ℂ H := {
    inner := fun u v => B u v
    conj_inner_symm := form_hermitian B h
    re_inner_nonneg := hp
    add_left := fun u v z => by rw [map_add, LinearMap.add_apply]
    smul_left := fun u v r => by rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] }
  have hc : ‖B x y‖ * ‖B y x‖ ≤ (B x x).re * (B y y).re :=
    @InnerProductSpace.Core.inner_mul_inner_self_le ℂ H _ _ _ core x y
  have hn : ‖B y x‖ = ‖B x y‖ := by
    rw [← form_hermitian B h x y, Complex.norm_conj]
  rw [hn, ← sq] at hc
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact hc.trans (mul_le_mul (hu x) (hu y) (hp y) (sq_nonneg _))
end CVQKD.Discrete
end

/-! Quadratic realization of the probability of a recovery branch. The
operator constructed here only represents its trace. The state-valued
output is still the actual channel block. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem solution (φ : TC H →ₗ[ℂ] ℂ)
    (hr : ∀ z, (φ (rankOneTC z z)).im = 0) (hp : ∀ z, 0 ≤ (φ (rankOneTC z z)).re)
    (hu : ∀ z, (φ (rankOneTC z z)).re ≤ ‖z‖ ^ 2) :
    ∃ R : H →L[ℂ] H, ∀ z, ‖R z‖ ^ 2 = (φ (rankOneTC z z)).re := by
  let B := (branchForm φ).mkContinuous₂ 1 (form_bound (branchForm φ) hr hp hu)
  let A := continuousLinearMapOfBilin B
  have he (z : H) : inner ℂ (A z) z = φ (rankOneTC z z) :=
    continuousLinearMapOfBilin_apply B z z
  have ha : A.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff_complex]
    intro z
    rw [he]
    exact ⟨Complex.ext rfl (hr z).symm, hp z⟩
  refine ⟨CFC.sqrt A, fun z => ?_⟩
  rw [← positive_sqrt_diagonal ha, ← inner_conj_symm z (A z), Complex.conj_re, he]
