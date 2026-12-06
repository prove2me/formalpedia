-- Prove2me | solution 1 for GlobalTheory.EnvCommLie.goodOp_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:23:58.848583+00:00
-- url     : https://prove2.me/submissions/14296ec4-5379-47e2-9b93-d18e85522993

import Mathlib
import Definitions.hex_5d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvRepAllEnvIncl
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_8b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation
import Theorems.hex_f6.hex_0c.Thm_GlobalTheory_EnvCommLie_goodOp_add
import Theorems.hex_54.hex_9e.Thm_GlobalTheory_EnvCommLie_goodOp_algebraMap
import Theorems.hex_59.hex_74.Thm_GlobalTheory_EnvCommLie_goodOp_derOp
import Theorems.hex_ea.hex_e1.Thm_GlobalTheory_EnvCommLie_goodOp_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
theorem solution (H : IsLieData σ j s) (hl : HasLog σ j) {A : Module.End ℂ (smSub (expMap j s))}
    (hA : A ∈ Algebra.adjoin ℂ (Set.range (derOp H hl))) : GoodOp σ j s A := by
  induction hA using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨Y, rfl⟩ := hx; exact goodOp_derOp H hl Y
  | algebraMap c => exact goodOp_algebraMap c
  | add x y _ _ hx hy => exact goodOp_add hx hy
  | mul x y _ _ hx hy => exact goodOp_mul hx hy
