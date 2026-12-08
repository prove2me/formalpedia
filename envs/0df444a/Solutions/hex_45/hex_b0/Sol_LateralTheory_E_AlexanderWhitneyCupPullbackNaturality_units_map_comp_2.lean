-- Prove2me | solution 2 for LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.units_map_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:03:19.983303+00:00
-- url     : https://prove2.me/submissions/273086ef-1810-485f-9ba6-77240ff5fff9

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
theorem solution {Y X U : Scheme.{0}} (x : U ⟶ Y) (f : Y ⟶ X) (u : (Γ(X, ⊤))ˣ) :
    Units.map (x ≫ f).appTop.hom.toMonoidHom u = Units.map x.appTop.hom.toMonoidHom (Units.map f.appTop.hom.toMonoidHom u) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
