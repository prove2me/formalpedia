-- Prove2me | solution 1 for GlobalTheory.GenFiniteComp.finrank_comp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:08:52.533329+00:00
-- url     : https://prove2.me/submissions/647ba478-4b01-496c-b25d-94c4592a2e28

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFiniteCompDegreeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenFiniteComp
theorem solution {A B C : CommRingCat.{0}} (f : A ⟶ B) (g : B ⟶ C) (hA : IsField A)
    (hB : IsField B) :
    (letI := (f ≫ g).hom.toAlgebra; Module.finrank A C) =
      (letI := f.hom.toAlgebra; Module.finrank A B) * (letI := g.hom.toAlgebra; Module.finrank B C) := by
  letI := hA.toField
  letI := hB.toField
  letI := f.hom.toAlgebra
  letI := g.hom.toAlgebra
  letI := (f ≫ g).hom.toAlgebra
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (Module.finrank_mul_finrank A B C).symm
