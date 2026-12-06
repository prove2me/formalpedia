-- Prove2me | solution 2 for GlobalTheory.SgGlob.ModFam.Ktop_mixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:53:25.222411+00:00
-- url     : https://prove2.me/submissions/29185db8-7f4e-4398-9f83-a93c7caf2769

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6e.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FractionFieldToGenericStalkAlgebraMapEq
import Theorems.hex_69.hex_1b.Thm_GlobalTheory_SgGlob_KtopLoc_mixed
import Theorems.hex_e8.hex_f7.Thm_GlobalTheory_SgGlob_ModFam_lastOne_ptMod
import Theorems.hex_98.hex_6f.Thm_GlobalTheory_SgGlob_ModFam_nonempty_place

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
open GlobalTheory GlobalTheory.SgGlob
open GlobalTheory.SgGlob.ModFam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {g₁ g₂ : ℕ} (X : ModFam F E sig g₁ g₂)
namespace GlobalTheory.SgGlob.ModFam
theorem _root_.solution (r : ℕ) (T T' : F) {w w' : Pt E (r + 1)} (h : ¬ (LastOne w ↔ LastOne w')) :
    X.Ktop r T T' w w' = 0 := by
  obtain ⟨p⟩ := nonempty_place (F := F)
  exact if_pos ⟨p, KtopLoc_mixed _ _ (by rwa [lastOne_ptMod, lastOne_ptMod])⟩
end GlobalTheory.SgGlob.ModFam
