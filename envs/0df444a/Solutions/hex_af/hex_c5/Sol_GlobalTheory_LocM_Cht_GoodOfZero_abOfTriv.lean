-- Prove2me | solution 1 for GlobalTheory.LocM.Cht.GoodOfZero.abOfTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T21:02:01.922488+00:00
-- url     : https://prove2.me/submissions/ed259a2f-fac3-4bb1-9c98-289f72227a9e

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointMemAbLocus
import Theorems.hex_85.hex_e0.Thm_GlobalTheory_LocM_Cht_GoodOfZero_isProper_thick
import Theorems.hex_6a.hex_71.Thm_GlobalTheory_LocM_Cht_GoodOfZero_closedPoint_mem_abLocus
import Theorems.hex_47.hex_ac.Thm_GlobalTheory_OneBasis_ModelBasis_mem_maximalIdeal
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_ca.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocus_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.GoodOfZero
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
namespace GlobalTheory.LocM.Cht.GoodOfZero
theorem _root_.solution : GlobalTheory.LocM.Cht.AbOfTrivSt := by
  intro E _ _ _ H Dw l Xo c O _ β Y p C P A _ hs
  have hloc : IsLocalHom A.f := ⟨fun a ha => by
    by_contra h
    exact (mem_maximalIdeal _).1 ((mem_maximalIdeal_ball (A.f a)).2 (A.f_loc a ((mem_maximalIdeal _).2 h))) ha⟩
  have e1 : spMap A.f (closedPoint _) = closedPoint A.R := comap_closedPoint A.f
  have e2 : P.yt (closedPoint ↥(intO ↥C.S)) = A.ι (closedPoint A.R) := by
    rw [← A.fac]
    exact congrArg A.ι e1
  rw [e2]
  exact (abLocus_pullback abLocusOne Y.t.semi A.m.cart.1 _).2
    (closedPoint_mem_abLocus (isProper_thick (A.U.U.toUnifPre.gt 0)))
end GlobalTheory.LocM.Cht.GoodOfZero
