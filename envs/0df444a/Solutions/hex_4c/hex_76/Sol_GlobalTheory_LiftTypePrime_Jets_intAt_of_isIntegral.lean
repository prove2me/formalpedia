-- Prove2me | solution 1 for GlobalTheory.LiftTypePrime.Jets.intAt_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:57:33.700539+00:00
-- url     : https://prove2.me/submissions/54f4e90d-aa1b-4a6e-b91d-0835d58bf830

import Mathlib
import Definitions.hex_03.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TranslateJets
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_09.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterTrivialNearOne
import Definitions.hex_19.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffInLetters
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelJetsOfTranslateJets
import Theorems.hex_b1.hex_48.Thm_GlobalTheory_LiftTypePrime_Jets_intAt_iff
import Theorems.hex_d4.hex_a6.Thm_GlobalTheory_LiftTypePrime_Jets_norm_le_one_of_isIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LiftTypePrime GlobalTheory.LiftTypePrime.Jets
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta GlobalTheory.IndefiniteRowSideFullHecke.IntegralityWeylConditions GlobalTheory.GalTheta
variable {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
theorem solution {x : ℂ} (hx : IsIntegral ℤ x) : IntAt lam x := by
  have h : x ∈ Qbar := mem_algebraicClosure_iff'.2 hx.tower_top
  refine intAt_iff.2 ⟨h, ?_⟩
  have h1 : IsIntegral ℤ (⟨x, h⟩ : Qbar) :=
    (isIntegral_algHom_iff ((algebraMap Qbar ℂ).toIntAlgHom) Subtype.val_injective).1 hx
  exact norm_le_one_of_isIntegral (map_isIntegral_int lam h1)
