-- Prove2me | solution 1 for GlobalTheory.ThK.BottomLarger.unrAt_div_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T05:37:30.606982+00:00
-- url     : https://prove2.me/submissions/7d3b2737-8321-46f0-a08f-42bafacf5010

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingLFunctionSpecialValueStatement
import Definitions.hex_04.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleDoublingPeriodFirstStatement
import Definitions.hex_b2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaLiftAnisotropic
import Theorems.hex_2d.hex_ad.Thm_GlobalTheory_ThK_BottomLarger_locChar_div
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at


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
theorem _root_.solution {χ χ' : Chr F E} {w : HeightOneSpectrum (𝓞 E)} (h : UnrAt (χ / χ') w) : UnrAt (χ' / χ) w :=
  fun x hx => by
    have := h x hx
    rw [locChar_div] at this ⊢
    rw [← inv_div, this, inv_one]
end GlobalTheory.ThK.BottomLarger
