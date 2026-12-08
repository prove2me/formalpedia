-- Prove2me | solution 1 for GlobalTheory.HCParam.Transposable.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T17:07:20.711384+00:00
-- url     : https://prove2.me/submissions/24e9f859-ab72-4968-b8ce-74d5f423cd62

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_84.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionReproducingLaplacianPolySolutiStatement
import Definitions.hex_ec.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEllipticReproducingTestFunctionLaplacian
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HCParam
variable {E : Type} [Field E] [NumberField E] {a : ℕ} (ν : Measure (Lie E a)) [ν.IsAddHaarMeasure]
namespace GlobalTheory.HCParam
namespace Transposable
theorem _root_.solution {S T : (Lie E a → ℂ) → Lie E a → ℂ} (hS : Transposable ν S) (hT : Transposable ν T) :
    Transposable ν (S ∘ T) := by
  refine ⟨fun G hG => hS.1 _ (hT.1 G hG), fun β hβ => ?_⟩
  obtain ⟨γ₁, h₁, e₁⟩ := hS.2 β hβ
  obtain ⟨γ₂, h₂, e₂⟩ := hT.2 γ₁ h₁
  exact ⟨γ₂, h₂, fun G hG => (e₁ _ (hT.1 G hG)).trans (e₂ G hG)⟩
end Transposable
end GlobalTheory.HCParam
