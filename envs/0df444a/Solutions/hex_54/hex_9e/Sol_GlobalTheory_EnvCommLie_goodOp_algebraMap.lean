-- Prove2me | solution 1 for GlobalTheory.EnvCommLie.goodOp_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:34:15.8012+00:00
-- url     : https://prove2.me/submissions/406e7ca3-d867-4133-945c-237224025634

import Mathlib
import Definitions.hex_5d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvRepAllEnvIncl
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_8b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation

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
theorem solution (c : ℂ) : GoodOp σ j s (algebraMap ℂ (Module.End ℂ (smSub (expMap j s))) c) := by
  intro Ψ Ψ' h1 h2 h3
  simp only [Module.algebraMap_end_apply, Submodule.coe_smul]
  exact ⟨fun g P _ _ c' hc hu => (h1 g P c' hc hu).const_smul c, fun g P _ _ c' hc hu => (h2 g P c' hc hu).const_smul c,
    fun t x => (h3 t x).const_smul c⟩
