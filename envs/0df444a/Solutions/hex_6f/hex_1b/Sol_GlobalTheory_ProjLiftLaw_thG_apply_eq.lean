-- Prove2me | solution 1 for GlobalTheory.ProjLiftLaw.thG_apply_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:19:16.073245+00:00
-- url     : https://prove2.me/submissions/3ffa3f7b-b709-414c-a141-06085af84d0a

import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLevelActionEqInvSmulTranslate
import Definitions.hex_9e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaProjectionIntertwinesLevelLifts
import Definitions.hex_96.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseOfOfPin
import Definitions.hex_7f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorThetaLiftOfBaseLevelLaw
import Theorems.hex_23.hex_f0.Thm_GlobalTheory_ProjLiftLaw_thF_alg_core
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_29.hex_2c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CommutingRationalGroups_algW_eC
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.CommutingRationalGroups GlobalTheory.ThetaProjEquiv GlobalTheory.ThetaCommutation Formalism.IndefR.Lev Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.ProjLiftLaw
open Formalism.IndefR.Links GlobalTheory.IndefiniteRowSideFullHecke.CommutingRationalGroups
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.ProjLiftLaw
theorem _root_.solution (hC : GlobalTheory.Hk3.Core R F) (i : Fin D.R.m) (t : T) (κ : G → (levV R i t).Q)
    (hκ : ∀ g, IsLiftV R i t g (κ g)) (y y' : (R.HV i t).H) (hy' : IsAlgV R i t (RealDat.eC (A := A) (sg0 D A)) κ y y')
    (v : (R.MW i (sg0 D A)).Vec) : (R.HW i (sg0 D A)).e (R.thG i t y) v = R.thF i t y' v := by
  have h1 : R.thF i t y' = postOn _ (R.eWf i (sg0 D A)) (R.thF i t y) :=
    (thF_alg_core hC i t _ κ hκ y y' hy').trans (algW_eC R i ▸ rfl)
  rw [hC.thP.thG i t y, h1]
end GlobalTheory.ProjLiftLaw
