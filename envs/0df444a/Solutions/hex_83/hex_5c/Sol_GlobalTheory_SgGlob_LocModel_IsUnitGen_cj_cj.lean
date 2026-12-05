-- Prove2me | solution 1 for GlobalTheory.SgGlob.LocModel.IsUnitGen.cj_cj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:22:17.366842+00:00
-- url     : https://prove2.me/submissions/a2de5ffa-e00a-4f36-80b8-05a3c9a0f8f2

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Theorems.hex_ce.hex_f6.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_cj_gen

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
theorem solution (x : B) : cj (cj x) = x := by
  obtain ⟨a, b, rfl⟩ := h.gen x
  simp only [map_add, map_mul, AlgEquiv.commutes]
  rw [h.cj_gen, map_sub, AlgEquiv.commutes, h.cj_gen]; ring
