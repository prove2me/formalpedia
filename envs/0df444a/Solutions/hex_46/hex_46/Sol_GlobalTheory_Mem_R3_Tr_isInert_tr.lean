-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Tr.isInert_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T12:15:30.332492+00:00
-- url     : https://prove2.me/submissions/93abbec6-d5f3-4719-a8a7-94c856a72791

import Mathlib
import Definitions.hex_c9.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartEq
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_1b.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Wp3ApplyEqSqMulSubSqMul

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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {C : Cols B} {a : Late B C} (b : Late B C) {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable {Ks : Type} [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL]
variable {A : FamIn3 a.D.what₂.LL G Pl0 I0 (List ℕ) T a.D.R.m} (R : RealDat3 a.D A Ks) (F : Face3 a.D A)
variable {R F}
namespace GlobalTheory.Mem.R3.Tr
theorem _root_.solution (h : R.IsInert) : letI := alg b iK; (real3 b R).IsInert := by
  letI := alg b iK
  constructor
  case tie => (((try
    delta
      RealDat.chain_vY RealDat.models_HE RealDat.thP_vP RealDat.cw_ItX RealDat.cw_ItY RealDat.chain_vX IsStepVecOf
      RealDat.models_HW RealDat.EEat RealDat.ex_ItX RealDat.ex_ItY RealDat3.full_P RealDat3.full_X
      WeilFull.RealAtO WeilFull.SphInertAtO RealDat3.full_Y RealDat3.in_tie RealDat.thP_pt_theta IsThPVecOf
      RealDat.thP_ωP RealDat.PItX RealDat.PItY RealDat.chain_ptX RealDat.chain_ptY IsThetaAt IsVacO
      RealDat.chain_ωX RealDat.chain_ωY RealDat.Wall Mult.goodPart RealDat.fam_tie); ((
      (try rewrite [mult_eq a b])
      (try rewrite [thetaFun_eq a b])
      (try rewrite [vacuum_eq a b])
      (try rewrite [placeModel_eq a b])
      (try rewrite [itW_eq a b])
      (try rewrite [pairSetup_eq a b])
      (try rewrite [inertTie_eq a b])
      (try rewrite [famTie_eq a b])
      (try rewrite [weilDatum_eq a b])
      (try rewrite [weilFull_eq a b]))); (exact (h.tie))))
  case onto => exact (by with_unfolding_all exact (h.onto :))
  case hR => exact (by with_unfolding_all exact (h.hR :))
  case hL => exact (by with_unfolding_all exact (h.hL :))
  case SF => exact (by with_unfolding_all exact (h.SF :))
end GlobalTheory.Mem.R3.Tr
