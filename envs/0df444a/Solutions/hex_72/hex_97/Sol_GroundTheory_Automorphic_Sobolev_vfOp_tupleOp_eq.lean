-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.vfOp_tupleOp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:54:03.669546+00:00
-- url     : https://prove2.me/submissions/7ddb4a95-45ef-4986-82e8-52ebeec974a3

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
import Theorems.hex_37.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_fderiv_apply_eq_sum
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_71.hex_35.Thm_GroundTheory_Automorphic_Sobolev_contDiff_pdT
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_67.hex_95.Thm_GroundTheory_Automorphic_Sobolev_pdT_cons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {Ω : Set 𝔼} {c : 𝔼 → 𝔼} {m : ℕ}
    {a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ} (ha : ∀ k J, AnalyticOnNhd ℝ (a k J) Ω)
    {u : 𝔼 → ℂ} (hu : ContDiff ℝ ∞ u) {x : 𝔼} (hx : x ∈ Ω) :
    vfOp c (tupleOp m a u) x = ∑ k ∈ range (m + 1), ∑ J : Fin k → Fin n,
      (fderiv ℝ (a k J) x (c x) * pdT J u x +
        a k J x * ∑ j : Fin n, ((c x j : ℝ) : ℂ) * pdT (Fin.cons j J) u x) := by
  have hterm : ∀ (k : ℕ) (J : Fin k → Fin n), HasFDerivAt (fun y => a k J y * pdT J u y)
      (a k J x • fderiv ℝ (pdT J u) x + pdT J u x • fderiv ℝ (a k J) x) x := fun k J =>
    ((ha k J x hx).differentiableAt.hasFDerivAt).mul
      (((contDiff_pdT hu J).differentiable (by simp)) x).hasFDerivAt
  have hsum : HasFDerivAt (tupleOp m a u) (∑ k ∈ range (m + 1), ∑ J : Fin k → Fin n,
      (a k J x • fderiv ℝ (pdT J u) x + pdT J u x • fderiv ℝ (a k J) x)) x :=
    HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun J _ => hterm k J
  rw [vfOp, hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  refine sum_congr rfl fun k _ => sum_congr rfl fun J _ => ?_
  rw [fderiv_apply_eq_sum (pdT J u) x (c x)]
  have e : ∀ j, fderiv ℝ (pdT J u) x (ev j) = pdT (Fin.cons j J) u x := fun j => by
    rw [pdT_cons hu j J]; rfl
  simp only [e]
  ring
end GroundTheory.Automorphic.Sobolev
