-- Prove2me | solution 1 for GlobalTheory.ZH.TorusVal.normIs_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:43:39.69351+00:00
-- url     : https://prove2.me/submissions/1ee7f999-c694-4786-bda4-2d9a942b62e9

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_2b.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsLevelPoint
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuationsTorusExtensionPoints
import Theorems.hex_fc.hex_05.Thm_GlobalTheory_ZH_TorusVal_normIs_val
import Theorems.hex_43.hex_14.Thm_GlobalTheory_ZH_GeoModel_norm_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TorusVal
open GlobalTheory.ZH.GeoModel ReciprocityTheory.ChartRestriction.G.DVR
variable {p : ℕ} [Fact p.Prime]
variable {z : Sp (PadicAlgCl p)}
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
  {ρ : S.Real} {y₀ : S.R →+* PadicAlgCl p} {u : ρ.UTest p y₀}
namespace GlobalTheory.ZH.TorusVal
theorem _root_.solution {Y : Scheme.{0}} {K : Type} [Fintype K] {φ : K → (Y ⟶ u.D.toPre.P.A.left)} {ε : K → ℤ}
    (t : LB.Gen (LB.LinComb u.D.toPre.P.L φ ε)) (r₀ : Sp (OO p) ⟶ Y)
    (h₀ : ∀ k, r₀ ≫ φ k ≫ u.D.toPre.P.A.hom = spMap u.j) {r : Sp (PadicAlgCl p) ⟶ Y} (hr : gPt p ≫ r₀ = r)
    {J} (hJ : u.IntGood J) : NormIs z (val t r z J) 1 := by
  subst hr
  have h : ⊤ ≤ r₀ ⁻¹ᵁ LB.wchart u.D.toPre.P.L φ (fun k => J (gPt p ≫ r₀ ≫ φ k)) := fun w _ =>
    Set.mem_iInter.2 fun k => hJ (r₀ ≫ φ k) (by rw [Category.assoc, h₀]) (x := w) trivial
  have e := normIs_val (z := z) t (gPt p ≫ r₀) J (fun k => J (gPt p ≫ r₀ ≫ φ k)) (fun k => rfl)
    (h (x := gPt p z) trivial)
  exact (norm_unit r₀ _ h _) ▸ e
end GlobalTheory.ZH.TorusVal
