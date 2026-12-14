-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ar.Flat.ExG.mem_kerFil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:43:34.575654+00:00
-- url     : https://prove2.me/submissions/dcd28675-5ca5-41fc-9c45-57b10022374f

import Mathlib
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG
theorem solution {C : Type} [Field C] {w : Valuation C ℝ≥0} {S W : Type} [AddCommGroup W] [Module C W]
    {a : S → w.valuationSubring} {r : ℕ} {g : S → (Fin r → C) →ₗ[C] W} {f : S → Fin r → C} :
    f ∈ kerFil a r g ↔ f ∈ freeLattice a r ∧ ∀ s, g s (f s) = 0 := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
