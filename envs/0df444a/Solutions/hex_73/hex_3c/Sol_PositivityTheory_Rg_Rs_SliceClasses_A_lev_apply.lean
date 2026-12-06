-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.SliceClasses.A_lev_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:47:47.653055+00:00
-- url     : https://prove2.me/submissions/d103f0f3-e237-4b24-af7a-896fbef912f3

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliConstantTermVanishing
import Definitions.hex_93.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceA
import Theorems.hex_f8.hex_61.Thm_GlobalTheory_CompanionTheory_CTFin_CapStable_val_lev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin Matrix
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.Reduction
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
set_option linter.unusedSectionVars false
namespace PositivityTheory.Rg.Rs.SliceClasses
theorem _root_.solution {R : Type} [CommRing R] {r s : ℕ} (m : GL (Fin r) R × GL (Fin s) R) (p q : Fin r ⊕ Fin s) :
    (lev R r s m : Matrix (Fin (r + s)) (Fin (r + s)) R) (GlobalTheory.SmGL.stdSum rfl p) (GlobalTheory.SmGL.stdSum rfl q) =
      fromBlocks (m.1 : Matrix (Fin r) (Fin r) R) 0 0 (m.2 : Matrix (Fin s) (Fin s) R) p q := by
  rw [CapStable.val_lev, CapStable.blockM, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
end PositivityTheory.Rg.Rs.SliceClasses
