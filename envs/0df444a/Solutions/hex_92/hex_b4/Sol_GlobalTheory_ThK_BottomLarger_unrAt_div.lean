-- Prove2me | solution 1 for GlobalTheory.ThK.BottomLarger.unrAt_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T05:37:29.428266+00:00
-- url     : https://prove2.me/submissions/82daa0d2-472c-40f5-88e7-801303f17525

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingLFunctionSpecialValueStatement
import Definitions.hex_04.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleDoublingPeriodFirstStatement
import Definitions.hex_b2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaLiftAnisotropic
import Theorems.hex_2d.hex_ad.Thm_GlobalTheory_ThK_BottomLarger_locChar_div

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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.BottomLarger
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.BottomLarger
theorem _root_.solution {χ χ' : Chr F E} {w : HeightOneSpectrum (𝓞 E)} (h : UnrAt χ w) (h' : UnrAt χ' w) : UnrAt (χ / χ') w :=
  fun x hx => by rw [locChar_div, h x hx, h' x hx, div_one]
end GlobalTheory.ThK.BottomLarger
