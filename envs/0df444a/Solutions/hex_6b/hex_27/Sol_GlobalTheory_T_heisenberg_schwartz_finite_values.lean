-- Prove2me | solution 1 for GlobalTheory.T.heisenberg_schwartz_finite_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:07:23.259479+00:00
-- url     : https://prove2.me/submissions/4061babc-ff80-4242-b3b2-da5d3c1a268c

import Mathlib
import Definitions.hex_7d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSchwartzFiniteValues
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_79.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSchwartzFiniteValuesStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_6f.hex_39.Thm_GlobalTheory_HeisFinFin_finS_image_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (ψ : AddChar (AF F) ℂ), Continuous ψ →
    ∀ g ∈ SB (κ → Af F), ∀ Ω : Set ((κ → Af F) × (κ → Af F) × Af F), IsCompact Ω →
      ((fun w : (κ → Af F) × (κ → Af F) × Af F => GlobalTheory.HeisSchA.finS ψ g w.1 w.2.1 w.2.2) '' Ω).Finite := by
  first | exact @GlobalTheory.HeisFinFin.finS_image_finite | exact GlobalTheory.HeisFinFin.finS_image_finite | (intros; apply GlobalTheory.HeisFinFin.finS_image_finite <;> assumption)
end _root_.GlobalTheory.T
