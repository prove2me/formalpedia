-- Prove2me | solution 1 for GlobalTheory.EnvCommLie.sm_transl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:42:52.146755+00:00
-- url     : https://prove2.me/submissions/f538bd00-db94-49d3-abd6-4fd6cf771e1b

import Mathlib
import Definitions.hex_5d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvRepAllEnvIncl
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_8b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation
import Theorems.hex_b2.hex_d0.Thm_GlobalTheory_EnvCommLie_unit_mul
import Theorems.hex_92.hex_b4.Thm_GlobalTheory_SmoothForms_DerLinear_contDiff_exp
import Theorems.hex_9a.hex_e5.Thm_GlobalTheory_SmoothForms_DerLinear_exp_unitary
import Theorems.hex_77.hex_8d.Thm_GlobalTheory_SmoothForms_contDiff_family
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology TensorProduct
open GlobalTheory GlobalTheory.EnvCommLie
open GlobalTheory.SmoothForms
variable {𝔸 L G : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [Group G] {σ : 𝔸 →ₗ[ℝ] 𝔸} {j : L →ₗ[ℝ] 𝔸} {s : 𝔸 → G}
theorem solution (H : IsLieData σ j s) (hl : HasLog σ j) {φ : G → ℂ} (hφ : Sm (expMap j s) φ) {b : 𝔸}
    (hb : σ b * b = 1) : Sm (expMap j s) (fun x => φ (x * s b)) := by
  intro g
  have hc : ContDiff ℝ ∞ fun Z : L => NormedSpace.exp (j Z) * b := (DerLinear.contDiff_exp H).mul contDiff_const
  have := contDiff_family H hl (fun g => (hφ g).contDiffAt) hc (fun Z => unit_mul H (DerLinear.exp_unitary H Z) hb) g
  convert this using 2 with Z
  simp only [expMap]
  rw [H.mul _ _ (DerLinear.exp_unitary H Z) hb, mul_assoc]
