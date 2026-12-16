-- Prove2me | solution 1 for GlobalTheory.Poinc.TauNorm.norm_psiCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:15:34.831333+00:00
-- url     : https://prove2.me/submissions/c4afeeb5-0f9d-4cc0-b2da-a27587cbf77c

import Mathlib
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorPartTorusExtension
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackGenMap
import Definitions.hex_62.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftValuationSubring
import Definitions.hex_74.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AssociatedPsiCoordinatesOfTauUnits
import Definitions.hex_2f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TauCoordinateEqUnitMulPsiQuotient
import Definitions.hex_2a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormTauLineBundleCoordinateEqExp
import Theorems.hex_d1.hex_56.Thm_GlobalTheory_Poinc_TauNorm_valF_id
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dd.hex_4f.Thm_GlobalTheory_ArcOrder_q_eq
import Theorems.hex_88.hex_36.Thm_ReciprocityTheory_L2DbarEstimates_Y_LeviFormQuadraticSums_q_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.TorusPart
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Poinc.FibLat GlobalTheory.Poinc.Eq8
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.TauNorm
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real}
  {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p}
namespace GlobalTheory.Poinc.TauNorm
theorem _root_.solution (u : ρ.UTest p y₀) (l : u.Lab) (χ : u.D.toPre.X)
    (x : (FractionRing u.V)ˣ) (hx : GlobalTheory.IndefiniteRowSideFullHecke.GeneratorValues.IsPsiCoord u.D.toPre χ x) :
    ‖algebraMap (FractionRing u.V) (PadicAlgCl p) (x : FractionRing u.V)‖ =
      Real.exp (-l.q χ) := by
  obtain ⟨j, h, hj, rfl⟩ := hx
  have := l.q_eq χ j hj
  rw [valF_id _ h] at this
  exact this
end GlobalTheory.Poinc.TauNorm
