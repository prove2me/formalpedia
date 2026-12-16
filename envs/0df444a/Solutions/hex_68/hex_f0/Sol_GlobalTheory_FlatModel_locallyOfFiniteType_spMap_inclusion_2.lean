-- Prove2me | solution 2 for GlobalTheory.FlatModel.locallyOfFiniteType_spMap_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T20:37:01.57656+00:00
-- url     : https://prove2.me/submissions/addd0a13-ec87-4a99-8299-7199ec0ba1b8

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_17.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelChangeLocallyFiniteType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompHt GlobalTheory.AllWt
open GlobalTheory GlobalTheory.FlatModel
theorem _root_.solution {F F' : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F']
    (hle : F ≤ F') : LocallyOfFiniteType (spMap (IntermediateField.inclusion hle).toRingHom) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  simp only [CommRingCat.hom_ofHom]
  apply RingHom.Finite.finiteType
  letI := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ F F' := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [RingHom.algebraMap_toAlgebra]
    apply Subtype.ext
    simp)
  exact Module.Finite.of_restrictScalars_finite ℚ F F'
