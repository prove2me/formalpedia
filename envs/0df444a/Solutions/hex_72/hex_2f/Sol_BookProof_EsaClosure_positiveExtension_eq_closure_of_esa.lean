-- Prove2me | solution 1 for BookProof.EsaClosure.positiveExtension_eq_closure_of_esa
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-13T11:11:15.19936+00:00
-- url     : https://prove2.me/submissions/53b06d7a-e23d-4b23-af7b-17e68051884f

-- Generated from ChapterEsaClosure.lean — solution of BookProof.EsaClosure.positiveExtension_eq_closure_of_esa
import Mathlib
import Definitions.hex_75.hex_1a.Def_ChapterEsaClosure
import Theorems.hex_a1.hex_c8.Thm_BookProof_EsaClosure_isSelfAdjointExtension_of_positive
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_09.hex_60.Def_ChapterBandEnclosure
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
open BookProof.EsaClosure




open Filter Topology


open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.HashimotoShiftInvert
open BookProof.HermiteGalerkin
open BookProof.YangMillsFriedrichs

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {D : Submodule ℂ F}




variable [CompleteSpace F]

set_option maxHeartbeats 1000000 in
theorem solution {Dom : Submodule ℂ F} {T : D →ₗ[ℂ] F}
    {A : Dom →ₗ[ℂ] F} (hdense : Dense (D : Set F)) (hsym : SymmetricOn D T)
    (hesa : EssentiallySelfAdjointOn D T) (hA : IsPositiveSelfAdjointExtension T A) :
    Dom = clDom T ∧ ∀ (x : F) (h : x ∈ Dom) (h' : x ∈ clDom T),
      A ⟨x, h⟩ = clExt T hdense hsym ⟨x, h'⟩ :=
  isSelfAdjointExtension_unique_of_esa hesa (isSelfAdjointExtension_of_positive hA)
      ⟨fun v => ⟨coe_mem_clDom T v, clExt_extends T hdense hsym v⟩,
        clExt_symmetricOn T hdense hsym, clExt_selfAdjointCriterion T hdense hsym hesa⟩
