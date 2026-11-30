-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Degree.basisMat_linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:13:23.608155+00:00
-- url     : https://prove2.me/submissions/445c77f7-887f-42a7-83a1-7d9e35250a72

import Definitions.hex_22.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeRationalSubspace
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Mathlib
import Mathlib.Tactic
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
    LinearIndependent E (basisMat W)ᵀ  := by
  show LinearIndependent E ((basisMat W)ᵀ : Fin (Module.finrank E W) → Fin n → E)
  rw [aux_tr]
  exact (Module.finBasis E W).linearIndependent.map' W.subtype (Submodule.ker_subtype W)

