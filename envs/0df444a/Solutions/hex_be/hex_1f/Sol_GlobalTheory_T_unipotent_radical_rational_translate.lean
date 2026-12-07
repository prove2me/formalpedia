-- Prove2me | solution 1 for GlobalTheory.T.unipotent_radical_rational_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:15:02.878352+00:00
-- url     : https://prove2.me/submissions/a57368b1-6cca-4f62-aa85-b0d7e4e5f4d8

import Mathlib
import Definitions.hex_14.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalRationalTranslate
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_af.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalRationalTranslateStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_1b.hex_8e.Thm_GlobalTheory_EisCT_unipotent_radical_compact_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E))
    (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ), HidaSetting σ J X Y L a h →
    ∃ C : Set (GAd σ J), IsCompact C ∧ ∀ u ∈ unipRad σ J (col0 X), ∃ ν ∈ ratPts σ J, ν ∈ unipRad σ J (col0 X) ∧ ν * u ∈ C := by
  first | exact @GlobalTheory.EisCT.unipotent_radical_compact_cover | exact GlobalTheory.EisCT.unipotent_radical_compact_cover | (intros; apply GlobalTheory.EisCT.unipotent_radical_compact_cover <;> assumption)
end _root_.GlobalTheory.T
