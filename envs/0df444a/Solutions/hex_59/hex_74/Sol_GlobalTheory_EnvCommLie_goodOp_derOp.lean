-- Prove2me | solution 1 for GlobalTheory.EnvCommLie.goodOp_derOp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:48:58.645085+00:00
-- url     : https://prove2.me/submissions/9f2b18db-a260-4c54-b36d-091336688e4a

import Mathlib
import Definitions.hex_5d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvRepAllEnvIncl
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_8b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation
import Theorems.hex_7a.hex_68.Thm_GlobalTheory_EnvCommLie_hasDerivAt_der
import Theorems.hex_c0.hex_a8.Thm_GlobalTheory_EnvCommLie_jointSm_der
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
theorem solution (H : IsLieData σ j s) (hl : HasLog σ j) (Y : L) : GoodOp σ j s (derOp H hl Y) := by
  exact fun _ _ h1 h2 h3 => ⟨jointSm_der H Y h1, jointSm_der H Y h2, hasDerivAt_der H Y h1 h3⟩
