-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Tr.isModels_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T12:15:35.864988+00:00
-- url     : https://prove2.me/submissions/5f000f13-8ebb-4106-b3ad-ba3f9809f248

import Mathlib
import Definitions.hex_0b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealIoX
import Definitions.hex_c9.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartEq
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real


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
set_option linter.style.haveILetI false
variable {A : FamIn a.D.what₂.LL G Pl0 T a.D.R.m} {R : RealDat a.D A Ks} {F : Face a.D A}
namespace GlobalTheory.Mem.R3.Tr
set_option maxHeartbeats 4000000 in
theorem _root_.solution (h : R.IsModels) : letI := alg b iK; (real b R).IsModels := by
  set_option backward.isDefEq.lazyProjDelta false in
  letI := alg b iK
  constructor
  case inf => exact (by with_unfolding_all exact (h.inf :))
  case vpos => exact (by with_unfolding_all exact (h.vpos :))
  case cX => exact (by with_unfolding_all exact (h.cX :))
  case cV => exact (by with_unfolding_all exact (h.cV :))
  case prX => exact (by with_unfolding_all exact (h.prX :))
  case HX => exact (by with_unfolding_all exact (h.HX :))
  case HV => exact (by with_unfolding_all exact (h.HV :))
  case HE => (((try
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
      (try rewrite [weilFull_eq a b]))); (exact (h.HE))))
  case HW => (((try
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
      (try rewrite [weilFull_eq a b]))); (exact (h.HW))))
  case gE => exact (by with_unfolding_all exact (h.gE :))
  case gW => exact (by with_unfolding_all exact (h.gW :))
  case jX => exact (by with_unfolding_all exact (h.jX :))
  case jV => exact (by with_unfolding_all exact (h.jV :))
  case νY => exact (by with_unfolding_all exact (h.νY :))
  case νY' => exact (by with_unfolding_all exact (h.νY' :))
  case ν0 => exact (by with_unfolding_all exact (h.ν0 :))
  case νX => exact (by with_unfolding_all exact (h.νX :))
  case νV => exact (by with_unfolding_all exact (h.νV :))
  case νW => exact (by with_unfolding_all exact (h.νW :))
  case BV => exact (by with_unfolding_all exact (h.BV :))
  case order => exact (by with_unfolding_all exact (h.order :))
end GlobalTheory.Mem.R3.Tr
