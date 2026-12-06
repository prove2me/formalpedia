-- Prove2me | solution 1 for GlobalTheory.T.generic_gl_local_component_exponent_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:29:42.889933+00:00
-- url     : https://prove2.me/submissions/585e063b-86a4-4f73-b3f6-aee6c2324e22

import Mathlib
import Definitions.hex_1c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericGlLocalComponentExponentLeOne
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_7e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericGlLocalComponentExponentLeOneStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b8.hex_23.Thm_GlobalTheory_ThK_DetProd_blocks_le_one_of_isLocComp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.DetProd
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ) (τ : GlobalTheory.CuspRep.CuspSub E n)
    (w : HeightOneSpectrum (𝓞 E)) (ρ : GlobalTheory.CuspRep.SmIrr (GL (Fin n) (w.adicCompletion E))) (x x' : ℕ)
    (χ₁ χ₂ : (w.adicCompletion E)ˣ →* ℂˣ), GlobalTheory.Published.GenericityGL → 1 ≤ n → τ.IsLocComp w ρ → IsUnramAt w χ₁ →
    IsUnramAt w χ₂ → IsDetProdConstAt w x x' χ₁ χ₂ ρ.ρ → x ≤ 1 ∧ x' ≤ 1 := by
  first | exact @GlobalTheory.ThK.DetProd.blocks_le_one_of_isLocComp | exact GlobalTheory.ThK.DetProd.blocks_le_one_of_isLocComp | (intros; apply GlobalTheory.ThK.DetProd.blocks_le_one_of_isLocComp <;> assumption)
end _root_.GlobalTheory.T
