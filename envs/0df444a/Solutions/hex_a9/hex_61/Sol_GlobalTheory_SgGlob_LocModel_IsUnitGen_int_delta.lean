-- Prove2me | solution 1 for GlobalTheory.SgGlob.LocModel.IsUnitGen.int_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:40:04.180351+00:00
-- url     : https://prove2.me/submissions/494ff2a1-0945-41b8-9145-7488f5fdbaeb

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Theorems.hex_17.hex_19.Thm_GlobalTheory_SgGlob_LocModel_int_cj
import Theorems.hex_e0.hex_f2.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_int_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
open GlobalTheory GlobalTheory.SgGlob GlobalTheory.SgGlob.LocModel
variable {K B : Type} [Field K] [ValuativeRel K] [CommRing B] [Algebra K B]
open GlobalTheory.SgGlob.LocModel.IsUnitGen
variable {cj : B ≃ₐ[K] B} {θ : B} {t n : K} (h : IsUnitGen cj θ t n)
include h
namespace GlobalTheory.SgGlob.LocModel.IsUnitGen
theorem _root_.solution : IsIntegral 𝒪[K] (θ - cj θ) := h.int_gen.sub (int_cj cj h.int_gen)
end GlobalTheory.SgGlob.LocModel.IsUnitGen
