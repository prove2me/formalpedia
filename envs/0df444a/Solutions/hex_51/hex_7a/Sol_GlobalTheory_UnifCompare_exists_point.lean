-- Prove2me | solution 1 for GlobalTheory.UnifCompare.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:24:41.448395+00:00
-- url     : https://prove2.me/submissions/2dbe9481-cf32-48d9-8441-e1e50fe87eaa

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_48.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_SymplecticBasisLevel
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_e2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsPreconnectedBlockUnits
import Definitions.hex_c4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnLeftInverse
import Definitions.hex_ba.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TateIsoExistsLiftOfTwoData
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_6c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPointOfIsPeriod
import Definitions.hex_2b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaUniformisationComplexAbelianVarieties
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FamilyUnifOfParts
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModNOfDvdModulus
import Definitions.hex_40.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimTrivialOfMult
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TypeFnPeriodExistModuliNonempty
import Definitions.hex_8a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyFamilyUnifIffUnifAt
import Theorems.hex_99.hex_43.Thm_GlobalTheory_Moduli_exists_point_of_isPeriod
import Theorems.hex_48.hex_ab.Thm_GlobalTheory_PeriodExists_typeFn_period_exist
import Theorems.hex_07.hex_c1.Thm_GlobalTheory_SimAlg_sim_group
import Theorems.hex_8b.hex_f9.Thm_GlobalTheory_SimMult_exists_sim_trivial_of_mult
import Theorems.hex_60.hex_f8.Thm_GlobalTheory_UnifParts_exists_inGenus
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_ed.hex_66.Thm_GlobalTheory_exists_sim_lift
import Theorems.hex_22.hex_00.Thm_GlobalTheory_thetaUnifAV_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnifCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding IsTypeFn IsThetaFrame
open GlobalTheory.IndefiniteRowSideFullHecke.PeriodMapPresentation hiding IsTypeFn IsThetaFrame
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticBasisLevel GlobalTheory.PeriodCompare
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {σ : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
namespace GlobalTheory.UnifCompare
theorem _root_.solution (Xo : Moduli D l) (σ : KA l →+* ℂ) (hD : 1 ≤ D.p + D.q) (hσ : σ (baseKA l).ρ = H.rt0) :
    ∃ y : Sp ℂ ⟶ Xo.X, y ≫ Xo.s = spMap σ := by
  obtain ⟨⟨g, ty, hty⟩, hper, -⟩ := GlobalTheory.PeriodExists.typeFn_period_exist E H D
  obtain ⟨-, P, hP⟩ := hper g ty hty
  obtain ⟨t, ht⟩ := GlobalTheory.UnifParts.exists_inGenus D l σ fun l' N ν a b c =>
    (GlobalTheory.SimMult.exists_sim_trivial_of_mult GlobalTheory.SimAlg.sim_group GlobalTheory.exists_sim_lift E H D l' N ν a b c).imp
      fun _ h => h.1
  obtain ⟨y, e, hy, -⟩ := GlobalTheory.Moduli.exists_point_of_isPeriod GlobalTheory.thetaUnifAV_closed GlobalTheory.abelianSchemeLaws_all.1
    E H D l Xo σ g ty hD hσ hty D t P ht hP
  exact ⟨y, hy⟩
end GlobalTheory.UnifCompare
