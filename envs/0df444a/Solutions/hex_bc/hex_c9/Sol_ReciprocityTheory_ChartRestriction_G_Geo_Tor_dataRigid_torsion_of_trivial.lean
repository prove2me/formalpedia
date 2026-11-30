-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.dataRigid_torsion_of_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:03:21.693007+00:00
-- url     : https://prove2.me/submissions/48b10452-329b-4a97-bfd8-20350c4acbdf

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
theorem _root_.solution (hΓ : GammaTrivSt) (hΘ : ThetaTrivSt) (hW : WTrivSt) : DataRigidTorsion := by
  intro E _ _ _ H D l c k _ bF a t P hP φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ e₂ hw₁ hw₂ hq
  have hR : RigidIn a P φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ e₂ := And.intro hw₁ (And.intro hw₂ hq)

  have he : e₁ = e₂ := hΓ E H D l c k bF a t P hP φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ e₂ hR
  subst he

  have hφ : φ₁ = φ₂ := hΘ E H D l c k bF a t P hP φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ hR
  subst hφ

  exact ⟨rfl, rfl, heq_of_eq (hW E H D l c k bF a P.D P.oD φ₁ he₁ w₁ w₂ e₁ hw₁ hw₂)⟩
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
