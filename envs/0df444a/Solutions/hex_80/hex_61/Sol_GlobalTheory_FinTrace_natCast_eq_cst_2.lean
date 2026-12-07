-- Prove2me | solution 2 for GlobalTheory.FinTrace.natCast_eq_cst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:06.772032+00:00
-- url     : https://prove2.me/submissions/7ebd8225-3f88-4c26-8684-9f2195012d53

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Definitions.hex_6f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteProjectiveRankAtStalk
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinFreeAwayOfFinitePresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.FinTrace
open GlobalTheory.FiniteAmple GlobalTheory.LB GlobalTheory.AbLaw
variable {X Y : Scheme.{0}} (f : X ⟶ Y) {R : Type} [CommRing R] (q : Y ⟶ Spec (CommRingCat.of R))
theorem solution (V : Y.Opens) (r : ℕ) : cst q V (r : R) = (r : Γ(Y, V)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
