-- Prove2me | solution 1 for GlobalTheory.SgGlob.ModFam.Nt_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:21:57.284573+00:00
-- url     : https://prove2.me/submissions/1b14e328-a0b8-42e1-95d0-0ba1d631e839

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6e.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FractionFieldToGenericStalkAlgebraMapEq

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
theorem _root_.solution (ν : ℤ) (s : ℕ) {t : E} (ht : t ≠ 0) :
    X.Nt ν s t = ∏ᶠ p, ((X.M p).modK (X.tmod ν s p t))⁻¹ := if_neg ht
end GlobalTheory.SgGlob.ModFam
