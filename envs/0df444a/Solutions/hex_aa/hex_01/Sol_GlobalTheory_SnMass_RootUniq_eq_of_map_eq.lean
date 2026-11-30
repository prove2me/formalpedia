-- Prove2me | solution 1 for GlobalTheory.SnMass.RootUniq.eq_of_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:55.83258+00:00
-- url     : https://prove2.me/submissions/625f9076-e768-4f8d-8c9d-60373f6a96a3

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq
namespace GlobalTheory.SnMass.RootUniq
theorem _root_.solution {α β : Type} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [T2Space β] [MeasurableSpace β] [BorelSpace β] {S : Set α} (hS : MeasurableSet S)
    {f : α → β} (hf : Continuous f) (hi : Set.InjOn f S) {μ ν : Measure α} (hμ : μ Sᶜ = 0) (hν : ν Sᶜ = 0)
    (h : μ.map f = ν.map f) : μ = ν := by
  have hE := hf.continuousOn.measurableEmbedding hS hi
  have key : ∀ μ : Measure α, μ Sᶜ = 0 → (μ.comap (Subtype.val : S → α)).map Subtype.val = μ := fun μ hμ => by
    rw [map_comap_subtype_coe hS, Measure.restrict_eq_self_of_ae_mem hμ]
  rw [← key μ hμ, ← key ν hν] at h ⊢
  rw [Measure.map_map hf.measurable measurable_subtype_coe, Measure.map_map hf.measurable measurable_subtype_coe] at h
  rw [hE.map_injective h]
end GlobalTheory.SnMass.RootUniq
