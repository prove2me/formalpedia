-- Prove2me | solution 1 for GlobalTheory.T.trace_ringOfIntegers_action_sum_embeddings_eigenspace
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:40:07.414339+00:00
-- url     : https://prove2.me/submissions/0aaf736c-8342-4a9f-aa27-7841552ebbd1

import Mathlib
import Definitions.hex_be.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceRingOfIntegersActionSumEmbeddingsEigenspace
import Definitions.hex_87.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemEigSp
import Definitions.hex_f4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceRingOfIntegersActionSumEmbeddingsEigenspaceStatement
import Theorems.hex_5b.hex_0a.Thm_GlobalTheory_UPel_HT_LieType_trace_eq_sum_finrank_eigSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieType
set_option maxHeartbeats 1000000
theorem solution : ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (φ : 𝓞 F →+* Matrix (Fin g) (Fin g) ℂ) (c : 𝓞 F), (φ c).trace = ∑ τ : F →+* ℂ, (Module.finrank ℂ (eigSp φ τ) : ℂ) * τ (c : F) := by
  first | exact @GlobalTheory.UPel.HT.LieType.trace_eq_sum_finrank_eigSp | (intros; apply GlobalTheory.UPel.HT.LieType.trace_eq_sum_finrank_eigSp <;> all_goals assumption)
