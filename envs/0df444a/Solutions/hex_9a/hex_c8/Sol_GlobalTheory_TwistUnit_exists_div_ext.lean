-- Prove2me | solution 1 for GlobalTheory.TwistUnit.exists_div_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:09:18.855804+00:00
-- url     : https://prove2.me/submissions/b52935a8-a699-4375-9db7-dce40c4c232e

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_e7.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LiftOUnique
import Definitions.hex_bd.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SquareUnits
import Definitions.hex_af.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralSectionUnitAt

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.TwistUnit
open ReciprocityTheory.ChartRestriction.G.H1.SquareUnits TopologicalSpace
namespace GlobalTheory.TwistUnit
theorem _root_.solution (hmul : MulNSt) {S : Scheme.{0}} [IsLocallyNoetherian S] (P : PolAV S) (n : ℕ) (hn : 1 ≤ n)
    {κ : Type} [Field κ] (t : Spec (CommRingCat.of κ) ⟶ S) (c : Over.mk t ⟶ P.A) :
    ∃ (K : Type) (_ : Field K) (g : κ →+* K) (b : Spec (CommRingCat.of K) ⟶ P.A.left),
      b ≫ (mulA P.A n).left = Spec.map (CommRingCat.ofHom g) ≫ c.left := by
  obtain ⟨-, -, hsurj, -, -⟩ := hmul S P n hn
  let W := pullback (mulA P.A n).left c.left
  obtain ⟨w, -⟩ := Surjective.surj (f := pullback.snd (mulA P.A n).left c.left) (IsLocalRing.closedPoint κ)
  obtain ⟨g, hg⟩ := Spec.map_surjective (R := CommRingCat.of κ) (S := W.residueField w)
    (W.fromSpecResidueField w ≫ pullback.snd (mulA P.A n).left c.left)
  refine ⟨W.residueField w, inferInstance, g.hom, W.fromSpecResidueField w ≫ pullback.fst (mulA P.A n).left c.left, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, ← hg]
  rfl
end GlobalTheory.TwistUnit
