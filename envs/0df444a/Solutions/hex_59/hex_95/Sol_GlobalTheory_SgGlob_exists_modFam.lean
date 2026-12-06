-- Prove2me | solution 1 for GlobalTheory.SgGlob.exists_modFam
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:54:37.385721+00:00
-- url     : https://prove2.me/submissions/6adc5ebc-c308-4563-a543-927bd24e5f03

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6e.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FractionFieldToGenericStalkAlgebraMapEq
import Theorems.hex_71.hex_6f.Thm_GlobalTheory_SgGlob_LocModel_exists_isUnitGen
import Theorems.hex_d3.hex_fc.Thm_GlobalTheory_SgGlob_LocModel_exists_model
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
theorem solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (hc : Formalism.BasicNotions.CMData F E) {g₁ g₂ : ℕ} (h₁ : g₁.Prime) (h₂ : g₂.Prime) (hne : g₁ ≠ g₂)
    (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E hc.sig p)
    (hA : ∀ p, (A p).split.isSome ↔ (resChar p = g₁ ∨ resChar p = g₂)) :
    ∃ X : ModFam F E hc.sig g₁ g₂, X.A = A := by
  choose θ t n h using fun p => LocModel.exists_isUnitGen hc (A p)
  choose M de h1 h2 h3 h4 h5 h6 h7 using fun p => LocModel.exists_model (A p) (h p)
  exact ⟨⟨hc.deg2, h₁, h₂, hne, A, M, h1, de, h2, h3, h4, h5, fun p => (h6 p).trans (hA p), h7⟩, rfl⟩
