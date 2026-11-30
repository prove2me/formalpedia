-- Prove2me | solution 1 for GlobalTheory.mem_vanishingForms_of_ratios
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:15:16.085118+00:00
-- url     : https://prove2.me/submissions/73376ff3-9cbd-4851-9989-e8072e14cdb6

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
import Theorems.hex_24.hex_b2.Thm_GlobalTheory_IsRatioFamily_gs_form
import Theorems.hex_45.hex_10.Thm_GlobalTheory_LBGerm_gs_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open MvPolynomial
variable {X : Scheme.{0}} {R : Type} [CommRing R] {H : LB X} {m : ℕ}
variable {s : Fin (m + 1) → H.Sec} {i : Fin (m + 1)} {r : Fin (m + 1) → Γ(X, Out.nonzeroLocus (s i))}
namespace GlobalTheory
theorem _root_.solution (f : X ⟶ Sp R) (hc : ⨆ i, Out.nonzeroLocus (s i) = ⊤)
    (r : ∀ i, Fin (m + 1) → Γ(X, Out.nonzeroLocus (s i))) (hr : ∀ i, IsRatioFamily s i (r i))
    {F : MvPolynomial (Fin (m + 1)) R} {d : ℕ} (hF : F.IsHomogeneous d)
    (h : ∀ i, eval₂Hom (AbLaw.cst f _) (r i) F = 0) : F ∈ vanishingForms f s d :=
  ⟨hF, fun k => fn_ext fun y hk => by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hc.ge (Set.mem_univ y))
    rw [(hr i).gs_form f hi hk hF, h i, LBGerm.gs_zero _ y _ hi, LBGerm.gs_zero _ y _ hk, mul_zero]⟩
end GlobalTheory
