-- Prove2me | solution 1 for GlobalTheory.Proof.theta_zero_one_lower_vanish.thetaZeroOne_lower_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:19:15.854809+00:00
-- url     : https://prove2.me/submissions/66e5078d-fbb0-4498-bc14-24ed7fed8495

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_ab.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaZeroOneLowerVanish
import Theorems.hex_b0.hex_02.Thm_GlobalTheory_Proof_theta_zero_one_lower_vanish_inv_mul_upper
import Theorems.hex_12.hex_79.Thm_GlobalTheory_Proof_theta_zero_one_lower_vanish_inv_upper
import Theorems.hex_7e.hex_fa.Thm_GlobalTheory_HermFrame_mdbar_mul
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_4c.hex_62.Thm_GlobalTheory_dbar_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open Filter Topology
noncomputable section
open GlobalTheory.Proof.theta_zero_one_lower_vanish
namespace GlobalTheory.Proof.theta_zero_one_lower_vanish
theorem _root_.solution :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] (ι : Type) [Fintype ι] (n : ℕ) (U : Set (ι → ℂ))
    (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (Y : Set E) (π : E → ι → ℂ)
    (A e : E → Matrix (Fin n) (Fin n) ℂ),
    IsPosFrame U H → IsFlagFamily Y U π A → IsUnitaryFlagFrame Y H π A e → ∀ y ∈ Y, ∀ k l η, k < l → thetaZeroOne e y η l k = 0 := by
  intro E _ _ _ _ _ ι _ n U H Y π A e _ hA he y hy k l η hkl
  classical
  have hYn : Y ∈ 𝓝 y := hA.isOpen.mem_nhds hy

  have hAh : ∀ a b, DifferentiableAt ℂ (fun x => A x a b) y := fun a b =>
    ((hA.hol_frame a b).contDiffAt hYn).differentiableAt (by simp)
  have hA1 : MContDiffAt 1 A y := fun a b =>
    (((hA.hol_frame a b).contDiffAt hYn).restrict_scalars ℝ).of_le (by simp)
  have he1 : MContDiffAt 1 e y := fun a b =>
    ((he.smooth a b).contDiffAt hYn).of_le (by simp)
  have hAu := hA.isUnit y hy
  set T : E → Matrix (Fin n) (Fin n) ℂ := fun x => (A x)⁻¹ * e x with hTdef
  have hT1 : MContDiffAt 1 T y := (hA1.inv hAu).mul he1
  have hTup : ∀ x ∈ Y, (T x).BlockTriangular id := fun x hx =>
    inv_mul_upper (A x) (e x) (hA.isUnit x hx) (he.mem x hx)
  have heq : e =ᶠ[𝓝 y] fun x => A x * T x := Filter.mem_of_superset hYn fun x hx => by
    simp only [Set.mem_setOf_eq, hTdef, ← Matrix.mul_assoc, mul_nonsing_inv _ (hA.isUnit x hx),
      Matrix.one_mul]
  have hAbar : mdbar A y η = 0 := by
    ext a b; simp [dbar_eq_zero (hAh a b)]
  have hTbar : (mdbar T y η).BlockTriangular id := by
    intro a b hab
    rw [mdbar_apply, dbar_congr (g := fun _ => (0 : ℂ))
      (Filter.mem_of_superset hYn fun x hx => hTup x hx hab)]
    simp
  have hebar : mdbar e y η = A y * mdbar T y η := by
    rw [mdbar_congr heq, mdbar_mul hA1 hT1, hAbar, Matrix.zero_mul, add_zero]
  have hth : thetaZeroOne e y η = (T y)⁻¹ * mdbar T y η := by
    have hey : e y = A y * T y := heq.self_of_nhds
    rw [thetaZeroOne, hebar, hey, Matrix.mul_inv_rev, Matrix.mul_assoc,
      ← Matrix.mul_assoc (A y)⁻¹, nonsing_inv_mul _ hAu, Matrix.one_mul]
  rw [hth]
  exact ((inv_upper (hTup y hy)).mul hTbar) hkl
end GlobalTheory.Proof.theta_zero_one_lower_vanish
