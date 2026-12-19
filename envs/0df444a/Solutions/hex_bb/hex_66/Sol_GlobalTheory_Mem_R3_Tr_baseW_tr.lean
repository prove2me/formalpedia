-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Tr.baseW_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T13:15:28.158111+00:00
-- url     : https://prove2.me/submissions/76eec955-54d1-4f13-9fea-4aa20d01db67

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_96.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OmPinsTr
import Definitions.hex_25.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeakCharInertPartRealAdelicDataTransport
import Theorems.hex_71.hex_c5.Thm_GlobalTheory_Mem_R3_Tr_isGrp_tr
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_3d.hex_00.Thm_GlobalTheory_Mem_R3_Tr_isChainW_tr
import Theorems.hex_8f.hex_d8.Thm_GlobalTheory_Mem_R3_Tr_isFam_tr
import Theorems.hex_9e.hex_ce.Thm_GlobalTheory_Mem_R3_Tr_isModels_tr
import Theorems.hex_ae.hex_c6.Thm_GlobalTheory_Mem_R3_Tr_isThPW_tr
import Theorems.hex_c3.hex_a0.Thm_GlobalTheory_Mem_R3_Tr_levIs_tr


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
variable {A : FamIn a.D.what₂.LL G Pl0 T a.D.R.m} {R : RealDat a.D A Ks} {F : Face a.D A}
namespace GlobalTheory.Mem.R3.Tr
theorem _root_.solution (s : SameGrp a b) (h : R.BaseW F) : letI := alg b iK; (real b R).BaseW (face b F) := by
  letI := alg b iK
  constructor
  case lev => exact (by with_unfolding_all exact ((levIs_tr b h.lev) :))
  case grp => exact (by with_unfolding_all exact ((isGrp_tr b s h.grp) :))
  case fam => exact (by with_unfolding_all exact ((isFam_tr b h.fam) :))
  case models => exact (by with_unfolding_all exact ((isModels_tr b h.models) :))
  case chain => exact (by with_unfolding_all exact ((isChainW_tr b h.chain) :))
  case thP => exact (by with_unfolding_all exact ((isThPW_tr b h.thP) :))
end GlobalTheory.Mem.R3.Tr
