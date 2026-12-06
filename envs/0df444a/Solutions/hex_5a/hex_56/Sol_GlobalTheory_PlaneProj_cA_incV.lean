-- Prove2me | solution 1 for GlobalTheory.PlaneProj.cA_incV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T01:55:54.319647+00:00
-- url     : https://prove2.me/submissions/f8dd0ffa-f7d6-4abc-a4f1-ee2f33afcbee

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_39.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerLeviDecomposition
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
open GlobalTheory GlobalTheory.PlaneProj
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem solution (σ : E →ₐ[F] E) {n : ℕ} (v : Fin n → E) :
    ⇑((cA σ : AE F E →ₐ[AF F] AE F E) : AE F E →+* AE F E) ∘ incV F v = incV F (⇑σ ∘ v) := by
  ext i; simp [incV, cA, inclR]
