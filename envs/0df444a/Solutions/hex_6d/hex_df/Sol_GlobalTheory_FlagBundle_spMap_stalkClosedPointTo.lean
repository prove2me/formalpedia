-- Prove2me | solution 1 for GlobalTheory.FlagBundle.spMap_stalkClosedPointTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:14:29.35769+00:00
-- url     : https://prove2.me/submissions/531be4f9-c6af-4892-9b82-d634ff197824

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
variable {ι : Type} {m : ι → ℕ}
variable {F : Type} [Field F] {Ω Ω' : Type} [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
variable (Y : GlobalTheory.ProjVar.Var F)
variable {Y}
namespace GlobalTheory.FlagBundle
theorem _root_.solution {X : Scheme.{0}} {K : Type} [CommRing K] [IsLocalRing K] (p : Sp K ⟶ X) :
    spMap (Scheme.stalkClosedPointTo (R := .of K) p).hom ≫ X.fromSpecStalk (p (IsLocalRing.closedPoint K)) = p :=
  Scheme.Spec_stalkClosedPointTo_fromSpecStalk (R := .of K) p
end GlobalTheory.FlagBundle
