-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Cpt.latN_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:17:00.782253+00:00
-- url     : https://prove2.me/submissions/5df3d1e9-ef79-4222-b9ea-d78408dfd7f9

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_8e.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleCompactSets
import Theorems.hex_ab.hex_8d.Thm_GlobalTheory_CompanionTheory_SW_Cpt_mem_latN_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Cpt
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.Cpt
theorem _root_.solution {N N' : ℕ} (h : N ∣ N') : latN F N ⊆ latN F N' := by
  obtain ⟨c, rfl⟩ := h
  intro y hy
  rw [mem_latN_iff] at hy ⊢
  intro v
  have := mul_mem (natCast_mem (v.adicCompletionIntegers F) c) (hy v)
  convert this using 1
  push_cast
  ring
end GlobalTheory.CompanionTheory.SW.Cpt
