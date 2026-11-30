-- Prove2me | solution 1 for GlobalTheory.ThetaValueIdentityCompare.isBaseChange_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:28:23.513403+00:00
-- url     : https://prove2.me/submissions/18a9e322-e151-4d2e-a3ef-abe811083af2

import Mathlib
import Definitions.hex_e3.hex_83.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HarmonicValueSplitOfExtension
import Definitions.hex_bb.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ThetaValueRamifiedExtension
import Definitions.hex_28.hex_35.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FirstFormIffSecondForm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open GlobalTheory GlobalTheory.ThetaValueIdentityCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaValueRamifiedExtension
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.ThetaValueIdentityCompare
theorem _root_.solution {V V' : CDVR} {io : c.F →+* V.Fr} (i : V.Fr →+* V'.Fr) (y : IntFr Xo c V io)
    (y' : IntFr Xo c V' (i.comp io)) :
    IsBaseChange i y y' ↔
      letI := io.toAlgebra
      letI := (i.comp io).toAlgebra
      ∃ φ : V.Fr →ₐ[c.F] V'.Fr, φ.toRingHom = i ∧ FrMap φ y.1 y'.1 := by
  letI := io.toAlgebra
  letI := (i.comp io).toAlgebra
  refine ⟨fun h => ⟨extAlg io i, rfl, h⟩, ?_⟩
  rintro ⟨φ, hφ, h⟩
  have : φ = extAlg io i := AlgHom.ext fun a => RingHom.congr_fun hφ a
  rw [this] at h
  exact h
end GlobalTheory.ThetaValueIdentityCompare
