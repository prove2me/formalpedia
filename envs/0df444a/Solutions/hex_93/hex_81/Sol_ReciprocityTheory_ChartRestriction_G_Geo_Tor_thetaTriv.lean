-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.thetaTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:58:46.642394+00:00
-- url     : https://prove2.me/submissions/b24c18cc-dc77-4c44-81a6-42fe7b992b68

import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_38.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfTrivial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {c : Coeff l}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (h1 : ThetaFixMbSt) (h2 : ThetaWeilSt) (h3 : SerreAllSt) : ThetaTrivSt := by
  intro E _ _ _ H D l c k _ bF a t P hP φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ hR
  have hR0 := hR
  obtain ⟨hw₁, hw₂, -⟩ := hR0

  have hMb := h1 E H D l c k bF a t P hP φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ hR
  refine h3 E H D l c k bF a P.D P.oD φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ e₁ hw₁ hw₂ ?_
  intro F _ _ _ x hx
  exact h2 E H D l c k bF a P.D P.oD φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ e₁ hw₁ hw₂ F (hMb F) x hx
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
