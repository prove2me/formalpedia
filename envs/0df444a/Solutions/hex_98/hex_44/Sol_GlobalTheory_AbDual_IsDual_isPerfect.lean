-- Prove2me | solution 1 for GlobalTheory.AbDual.IsDual.isPerfect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:47:54.537724+00:00
-- url     : https://prove2.me/submissions/6dc77244-dfb5-49fa-9fd3-3c27051dbc79

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Theorems.hex_ba.hex_42.Thm_GlobalTheory_AbDual_pull_evc
import Theorems.hex_ca.hex_00.Thm_GlobalTheory_AbDual_triv_ev_iff
import Theorems.hex_2c.hex_05.Thm_GlobalTheory_AbDual_evc_swap
import Theorems.hex_7c.hex_e3.Thm_GlobalTheory_AbDual_IsAdditive_evc_one
import Theorems.hex_1f.hex_de.Thm_GlobalTheory_AbDual_IsDual_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDual
variable {S : Scheme.{0}} {A B T Y Z : Over S}
variable [GrpObj A] [GrpObj B]
namespace GlobalTheory.AbDual
namespace IsDual
theorem _root_.solution {P : LB (A ⊗ B).left} (h : IsDual A B P) (h' : IsDual B A (swap P)) :
    IsPerfect A B P where
  isLB := h.isLB
  zero_left := (triv_ev_iff h.isLB _ _).2 (h.additive.evc_one h.isLB _)
  zero_right := h.zero
  ker_left T x hx := h'.eq_one x <| (triv_ev_iff h'.isLB _ _).2 <| by
    have e := congrArg (CechPic.pull (lift (snd B T) (fst B T)).left) ((triv_ev_iff h.isLB _ _).1 hx)
    rwa [pull_evc, map_zero, lift_fst_assoc, lift_snd, ← evc_swap h.isLB h'.isLB] at e
  ker_right _ := h.eq_one
end IsDual
end GlobalTheory.AbDual
