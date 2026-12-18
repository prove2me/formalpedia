-- Prove2me | solution 1 for GlobalTheory.T.thetaNZ_e8LB_powObj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:21:39.682278+00:00
-- url     : https://prove2.me/submissions/8da15fba-04fb-4580-b67d-4b8e9170738f

import Mathlib
import Definitions.hex_8d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8MumfordBundlePowerSectionNonvanishingClosedFib
import Mathlib
import Definitions.hex_bc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8LB
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ToATotal
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_a3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8MumfordBundlePowerSectionNonvanishingClosedFibStatement
import Theorems.hex_0e.hex_8b.Thm_GlobalTheory_PowE8_thetaNZ_e8LB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Laws → Laws2 → GlobalTheory.LN.Ega → ∀ (V₁ : Type) [CommRing V₁] [IsDomain V₁] [IsLocalRing V₁], IsCN V₁ → ∀ (D₀ : DegData V₁ (maximalIdeal V₁)) (G₀ : Over (Sp V₁)) [GrpObj G₀] [IsCommMonObj G₀] (A₀ : PolAV (Sp (FractionRing V₁))) (U₀ : Unif (maximalIdeal V₁) D₀ A₀ G₀), IsSemiAbelian G₀ → ∀ W : Matrix (Fin 8) (Fin 8) ℤ, IsE8 W → GlobalTheory.LN.ThetaNZ (powObj G₀ 8) (GlobalTheory.PowE8.e8LB G₀ U₀.LG.L W) := by
  first | exact @GlobalTheory.PowE8.thetaNZ_e8LB | exact GlobalTheory.PowE8.thetaNZ_e8LB | (intros; apply GlobalTheory.PowE8.thetaNZ_e8LB <;> assumption)
end _root_.GlobalTheory.T
