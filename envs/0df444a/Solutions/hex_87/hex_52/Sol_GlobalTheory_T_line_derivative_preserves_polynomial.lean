-- Prove2me | solution 1 for GlobalTheory.T.line_derivative_preserves_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:05:08.546678+00:00
-- url     : https://prove2.me/submissions/8e857708-ad13-4388-9a95-bae88cf08c2f

import Mathlib
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativePreservesPolynomial
import Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
import Definitions.hex_33.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativePreservesPolynomialStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e5.hex_fb.Thm_GlobalTheory_ThK_ZFinDerPolL_derL_mem_polData


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.FiniteLevelDerivatives
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ Ψ ∈ GlobalTheory.ThK.PolData B G.M, ∀ γ ∈ Lines σ G.V,
      derL om (fun t => γ (Multiplicative.ofAdd t)) Ψ ∈ GlobalTheory.ThK.PolData B G.M := by
  first | exact @GlobalTheory.ThK.ZFinDerPolL.derL_mem_polData | exact GlobalTheory.ThK.ZFinDerPolL.derL_mem_polData | (intros; apply GlobalTheory.ThK.ZFinDerPolL.derL_mem_polData <;> assumption)
end _root_.GlobalTheory.T
