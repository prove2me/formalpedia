-- Prove2me | solution 1 for GlobalTheory.ThetaUnit.existsUnique_pullTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:40:00.81187+00:00
-- url     : https://prove2.me/submissions/0c346f7b-d689-45e0-8deb-1bf9717699fb

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Theorems.hex_23.hex_a2.Thm_GlobalTheory_ThetaUnit_exists_isPullTerm
import Theorems.hex_2d.hex_5a.Thm_GlobalTheory_ThetaUnit_IsPullTerm_unique
import Theorems.hex_bd.hex_27.Thm_GlobalTheory_ThetaUnit_IsPullTerm_mem_nonzeroLocus
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_03.hex_91.Thm_GlobalTheory_SectionBaseChange_mem_nonzeroLocus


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.ThetaUnit
theorem _root_.solution {Y : Model Xo c β} {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'}
    {a : ArcIn D l β O' b} {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {f : O' →+* R} {u : R}
    {χ : Sp R ⟶ Y.X} (W : ArcWit Y a I f u χ) (th₀ : a.D₀.P.L.Sec) :
    (∃! th, IsPullTerm W.P.D.toPre W.φ W.w th₀ th) ∧
      ∀ th, IsPullTerm W.P.D.toPre W.φ W.w th₀ th → (∀ y, ∃ x, a.D₀.P.A.hom x = y ∧ x ∈ nonzeroLocus th₀) →
        ∀ y, ∃ x, W.P.D.toPre.P.A.hom x = y ∧ x ∈ nonzeroLocus th := by
  obtain ⟨t, ht⟩ := exists_isPullTerm W.spec.2.1 a.D₀.P.isLB th₀
  refine ⟨⟨t, ht, fun t' h => h.unique a.D₀.P.isLB ht⟩, fun th h hn y => ?_⟩
  obtain ⟨x₀, hx₀, hn₀⟩ := hn (spMap f y)
  obtain ⟨x, rfl, hx⟩ := Scheme.exists_preimage_of_isPullback W.spec.1.1 x₀ y hx₀
  exact ⟨x, hx, h.mem_nonzeroLocus hn₀⟩
end GlobalTheory.ThetaUnit
