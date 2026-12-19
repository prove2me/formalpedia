-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Tr.keep_back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T23:39:27.156513+00:00
-- url     : https://prove2.me/submissions/dbde0350-25e7-4720-b94d-66f195996f7e

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_96.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OmPinsTr
import Definitions.hex_25.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeakCharInertPartRealAdelicDataTransport
import Theorems.hex_ea.hex_fc.Thm_GlobalTheory_Mem_R3_Tr_grpCl_tr
import Theorems.hex_c2.hex_99.Thm_GlobalTheory_Mem_R3_Tr_psiPPTie_transport
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.L2.Pj Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Tr
variable {B : Base} {C : Cols B}
open GlobalTheory.Mem.R3.Tr
variable {a : Late B C} (b : Late B C) {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable {Ks : Type} [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL]
variable {A : FamIn3 a.D.what₂.LL G Pl0 I0 (List ℕ) T a.D.R.m}
variable {R : RealDat a.D A.A Ks} {F : Face a.D A.A}
namespace GlobalTheory.Mem.R3.Tr
theorem _root_.solution (s : SameGrp b a) {cG : G0 (levCh b R.toLevCh).Pg b.D.R.r ≃* G0g b.D.nd}
    (h : @Keep b.D G _ _ Pl0 I0 T (famInThreeCoefficientChange b A) Ks _ _ (alg b iK) ((by with_unfolding_all exact ((real b R) :))) ((by with_unfolding_all exact ((face b F) :))) ((by with_unfolding_all exact (cG :)))) :
    Keep (A3 := A) R F ((by with_unfolding_all exact ((cG.trans s.iso) :))) := by
  let := alg b iK
  apply (config := { synthAssignedInstances := false }) Keep.mk
  case grp => exact (by with_unfolding_all exact ((grpCl_tr a s (Pg := (real b R).Pg) (c := fun g => a.D.what₂.embLL ((idemOf A.A.X).coeff g))
    (Dv := (real b R).C.P.Div) (eG := (real b R).eG) (eR := (real b R).eG.trans ((cG))) ((h.grp))) : _))
  case psi => exact (by with_unfolding_all exact ((psiPPTie_transport a s h.psi) :))
  case std => exact (by with_unfolding_all exact (h.std :))
  case signs => exact (by with_unfolding_all exact (h.signs :))
  case frames => (set_option smartUnfolding false in with_unfolding_all exact (h.frames :))
  case beta => exact (by with_unfolding_all exact (h.beta :))
  case prX => exact (by with_unfolding_all exact (h.prX :))
  case guard => exact (by with_unfolding_all exact (h.guard :))
  case valKs => exact (by with_unfolding_all exact (h.valKs :))
  case frameKs => exact (by with_unfolding_all exact (h.frameKs :))
  case levKs => exact (by with_unfolding_all exact (h.levKs :))
end GlobalTheory.Mem.R3.Tr
