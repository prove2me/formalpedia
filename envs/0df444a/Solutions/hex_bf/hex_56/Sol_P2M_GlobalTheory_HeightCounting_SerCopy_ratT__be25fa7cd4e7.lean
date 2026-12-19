-- Prove2me | solution 1 for P2M_GlobalTheory_HeightCounting_SerCopy_ratT__be25fa7cd4e7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:02:54.448062+00:00
-- url     : https://prove2.me/submissions/e9b14554-a78f-4d32-bb78-8d87b63bbe17

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_96.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OmPinsTr
import Definitions.hex_2d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideTw
import Definitions.hex_94.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTwistOfTwistingCharacter
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KeepSideBMtVPlaces
import Definitions.hex_0a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideBTies
import Definitions.hex_7e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsOfFi
import Definitions.hex_d6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumEq
import Theorems.hex_8c.hex_a1.Thm_GlobalTheory_HeightCounting_SerCopy_ratT
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.StandardLattice Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
open Formalism.MainNotions.IntegralHeckeForms (TwOK HkIdx)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem GlobalTheory.Mem.R3.Tr Formalism.IndefR.Datum
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerCopy
variable {B : GlobalTheory.Mem.Base} {C : Cols B} {a : Late B C} (b : Late B C)
variable {S T : HSp a.D}
variable {B : GlobalTheory.Mem.Base} {C : Cols B} {W : RowsRest B C}
variable {o : Oth W} (o' : Oth W) {N : NData o.L.D.R o.L.D.host o.L.D.what₂} {X : NTw o.L.D.R o.L.D.host o.L.D.what₂ o.L.D.LL0 N}
variable {ρ : Setup X}
variable (ρ) (i : X.Tw) (j : Fin o.L.D.R.m) (b : Bool)
variable {ρ i j b}
variable {Y : NExp o.L.D.R o.L.D.host o.L.D.what₂ o.L.D.LL0 N X}
variable {rd : Rd ρ Y i j b}
variable {hρ : ρ.Good}
namespace GlobalTheory.HeightCounting.SerCopy
theorem _root_.solution (h : SeriesTie.Rat (@seGood B C W o o' N X ρ hρ) (@rdT B C W o o' N X ρ i j b Y rd)) : SeriesTie.Rat hρ rd := (by with_unfolding_all exact ((ratT (o := o') o h) :))
end GlobalTheory.HeightCounting.SerCopy
