-- Prove2me | solution 1 for GlobalTheory.SgGlob.LocModel.mem_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:43:50.153025+00:00
-- url     : https://prove2.me/submissions/3d6e246e-e3a1-430d-8e7d-3828c3d9990c

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit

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
namespace GlobalTheory.SgGlob.LocModel
theorem _root_.solution {a : K} (ha : IsIntegral 𝒪[K] a) : a ∈ 𝒪[K] := by
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := 𝒪[K]) (K := K)).1 ha
  rw [← hy]; exact y.2
end GlobalTheory.SgGlob.LocModel
