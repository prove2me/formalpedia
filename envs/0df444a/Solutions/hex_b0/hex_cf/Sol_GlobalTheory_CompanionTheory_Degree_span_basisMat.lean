-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Degree.span_basisMat
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:13:24.131977+00:00
-- url     : https://prove2.me/submissions/dd422f8c-569b-4237-b3a1-c914ec5414e3

import Definitions.hex_22.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeRationalSubspace
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Mathlib
import Mathlib.Tactic
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Degree

theorem aux_tr {E : Type} [Field E] [NumberField E] {n : ℕ} (W : Submodule E (Fin n → E)) :
    ((basisMat W)ᵀ : Fin (Module.finrank E W) → Fin n → E) = W.subtype ∘ (Module.finBasis E W) := by
  funext j i
  rfl
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Degree
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
theorem _root_.solution (W : Submodule E (Fin n → E)) :
    Submodule.span E (Set.range (basisMat W)ᵀ) = W  := by
  show Submodule.span E (Set.range ((basisMat W)ᵀ : Fin (Module.finrank E W) → Fin n → E)) = W
  rw [aux_tr, Set.range_comp, Submodule.span_image, (Module.finBasis E W).span_eq, Submodule.map_top,
    Submodule.range_subtype]

