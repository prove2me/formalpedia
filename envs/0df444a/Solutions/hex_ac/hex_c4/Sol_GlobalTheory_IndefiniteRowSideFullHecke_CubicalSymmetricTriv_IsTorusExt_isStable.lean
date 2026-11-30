-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv.IsTorusExt.isStable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:27:46.595314+00:00
-- url     : https://prove2.me/submissions/f0b10132-b115-464f-bc4e-df6f79b1498a

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CubicalSymmetricTriv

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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G]
variable {B : Over S} [GrpObj B]
namespace GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
namespace IsTorusExt
theorem _root_.solution {i : splitTorus S X ⟶ G} {q : G ⟶ B} (h : IsTorusExt i q)
    (V : B.left.Opens) : IsStable i (q.left ⁻¹ᵁ V) := by
  intro T z t x hx
  have := h.q_hom
  have e : ((t ≫ i) * x) ≫ q = x ≫ q := by
    rw [MonObj.mul_comp, Category.assoc, h.isKernel.w, ← Category.assoc, comp_toUnit,
      ← Hom.one_def, _root_.one_mul]
  have e' : (((t ≫ i) * x) ≫ q).left z ∈ V := by rw [e]; exact hx
  exact e'
end IsTorusExt
end GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
