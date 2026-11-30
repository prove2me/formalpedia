-- Prove2me | solution 1 for GlobalTheory.DensityProductCompare.conclusions_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:22:57.976755+00:00
-- url     : https://prove2.me/submissions/0b61424f-90b4-4397-af08-1674289790f1

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_93.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultipliableEulerFac
import Theorems.hex_a0.hex_12.Thm_GlobalTheory_DensityProductCompare_second_of_first
import Theorems.hex_66.hex_4a.Thm_GlobalTheory_DensityProductCompare_first_of_second

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DensityProductCompare
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
namespace GlobalTheory.DensityProductCompare
theorem _root_.solution (σ : E →ₐ[F] E) (h : IsCMExt F E σ) (hE : Formalism.HermitianLatticesTheory.IsCMUnram E) :
    FirstConclusion F E ↔ SecondConclusion F E :=
  haveI := h.1
  ⟨second_of_first F E hE, first_of_second F E⟩
end GlobalTheory.DensityProductCompare
