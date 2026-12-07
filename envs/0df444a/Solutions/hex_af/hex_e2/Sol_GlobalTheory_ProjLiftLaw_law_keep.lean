-- Prove2me | solution 1 for GlobalTheory.ProjLiftLaw.law_keep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:19:34.127778+00:00
-- url     : https://prove2.me/submissions/e6bfcd97-4e87-4e92-8b2d-bdd707dcc31c

import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLevelActionEqInvSmulTranslate
import Definitions.hex_9e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaProjectionIntertwinesLevelLifts
import Definitions.hex_96.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseOfOfPin
import Definitions.hex_7f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorThetaLiftOfBaseLevelLaw
import Theorems.hex_af.hex_74.Thm_GlobalTheory_ProjLiftLaw_law_of_comb
import Theorems.hex_b9.hex_32.Thm_GlobalTheory_ProjLiftLaw_eC_conj
import Theorems.hex_65.hex_1f.Thm_GlobalTheory_ProjLiftLaw_twistedTranslation_fixes_formV_of_reduction_one
import Theorems.hex_ca.hex_b6.Thm_GlobalTheory_ProjLiftLaw_red_of_lift
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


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
theorem _root_.solution (hC : GlobalTheory.Hk3.Core R F) (i : Fin D.R.m) (t : T) (κ : G → (levV R i t).Q) (hκ : ∀ g, IsLiftV R i t g (κ g))
    (y y' : (R.HV i t).H) (hy' : IsAlgV R i t (RealDat.eC (A := A) (sg0 D A)) κ y y') (k : Bridge.Gf (Vc D i))
    (hkQ : k ∈ (levV R i t).Q) (lam : ℂ) (hlaw : ∀ h, (R.HV i t).e y (h * k) = lam • (R.HV i t).e y h)
    (h : Bridge.Gf (Vc D i)) : (R.HV i t).e y' (h * k) = lam • (R.HV i t).e y' h :=
  law_of_comb (levV R i t).ch (R.B.L i t).act_tie.red ((R.HV i t).e y) ((R.HV i t).e y') (twistedTranslation_fixes_formV_of_reduction_one hC i t y) _
    (eC_conj hC) κ (fun g => red_of_lift hC i t g (κ g) (hκ g)) hy' k hkQ lam hlaw h
end GlobalTheory.ProjLiftLaw
