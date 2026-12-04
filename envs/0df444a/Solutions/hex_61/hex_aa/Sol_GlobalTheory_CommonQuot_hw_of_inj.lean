-- Prove2me | solution 1 for GlobalTheory.CommonQuot.hw_of_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:16:56.585738+00:00
-- url     : https://prove2.me/submissions/55c8f692-013f-42f9-b03e-58091d499c04

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Theorems.hex_e8.hex_53.Thm_P2M_GlobalTheory_CommonQuot_mem_hwSub__e03945fbcba9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
namespace GlobalTheory.CommonQuot
theorem _root_.solution {a : Mat p q →ₗ[ℂ] Module.End ℂ V} {b : Mat p q →ₗ[ℂ] Module.End ℂ V'}
    (g : V →ₗ[ℂ] V') (hg : ∀ Z v, g (a Z v) = b Z (g v)) (hinj : Function.Injective g)
    {μ : Ix p q → ℚ} {u : V} (h : g u ∈ hwSub b μ) : u ∈ hwSub a μ := by
  rw [mem_hwSub'] at h ⊢
  refine ⟨fun c => hinj ?_, fun c d hcd => hinj ?_⟩
  · rw [map_sub, map_smul, hg, map_zero]; exact h.1 c
  · rw [hg, map_zero]; exact h.2 c d hcd
end GlobalTheory.CommonQuot
