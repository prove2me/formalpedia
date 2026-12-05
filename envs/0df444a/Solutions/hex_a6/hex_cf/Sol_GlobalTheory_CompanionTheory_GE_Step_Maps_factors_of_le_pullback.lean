-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Step.Maps.factors_of_le_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:12:07.705933+00:00
-- url     : https://prove2.me/submissions/38781d2e-e663-41d1-971e-0b9b8f008141

import Mathlib
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_2e.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealElementMapsClosedSystemDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
  GlobalTheory.CompanionTheory.GE.Step
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step GlobalTheory.CompanionTheory.GE.Step.Maps
variable {X : Scheme.{0}} {P : X.Modules}
theorem solution {Y T : Subobject P} (φ : P ⟶ P)
    (h : Y ≤ (Subobject.pullback φ).obj T) : T.Factors (Y.arrow ≫ φ) := by
  rw [Subobject.pullback_obj] at h
  have e : Y.arrow ≫ φ = (Y.ofLE _ h ≫ (Subobject.underlyingIso (pullback.snd T.arrow φ)).hom ≫
      pullback.fst T.arrow φ) ≫ T.arrow := by
    rw [← Subobject.ofLE_arrow h, ← Subobject.underlyingIso_hom_comp_eq_mk]
    simp only [Category.assoc, pullback.condition]
  rw [e]
  exact Subobject.factors_comp_arrow _
