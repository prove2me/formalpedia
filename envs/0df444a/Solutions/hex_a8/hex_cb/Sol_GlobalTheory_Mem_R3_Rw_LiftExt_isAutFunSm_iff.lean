-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.LiftExt.isAutFunSm_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T23:45:49.217012+00:00
-- url     : https://prove2.me/submissions/e162d5ea-9d17-43ca-848b-9b849c7a2489

import Mathlib
import Definitions.hex_c3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqCjOneSmul
import Definitions.hex_cf.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaLiftAtReferenceTupleOverEnlargedBase
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
open GlobalTheory.Mem.KeepRef GlobalTheory.Mem.R3.Rw.WeilExt
open Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.LiftExt
variable {B B' : Base} {C : Cols B} {C' : Cols B'} {a : Late B C} {a' : Late B' C'}
  {V W : HSp a.D} {V' W' : HSp a'.D} {S : a.D.what₂.Tau → SPar} {S' : a'.D.what₂.Tau → SPar} {M : DSModel W S} {M' : DSModel W' S'}
namespace GlobalTheory.Mem.R3.Rw.LiftExt




theorem _root_.solution (hP : B'.toPre = B.toPre) (hW : HEq W' W) {θ : InfFam a.D} {θ' : InfFam a'.D} (hθ : HEq θ' θ)
    {φ : GA a.D W → ℂ} {φ' : GA a'.D W' → ℂ} (hφ : HEq φ' φ) : IsAutFunSm θ' W' φ' ↔ IsAutFunSm θ W φ := by
  set_option backward.isDefEq.lazyProjDelta false in
  rcases B' with ⟨P'⟩
  change P' = B.toPre at hP
  subst hP
  ((
  have e : @Eq (type_of% W') (by (exact ((W) :))) W' := by (exact ((@eq_of_heq (type_of% W') W' (by (exact ((W) :))) (by (exact (hW :)))).symm :))
  clear hW
  subst e))
  ((
  have e : @Eq (type_of% θ') (by (exact ((θ) :))) θ' := by (exact ((@eq_of_heq (type_of% θ') θ' (by (exact ((θ) :))) (by (exact (hθ :)))).symm :))
  clear hθ
  subst e))
  ((
  have e : @Eq (type_of% φ') (by (exact ((φ) :))) φ' := by (exact ((@eq_of_heq (type_of% φ') φ' (by (exact ((φ) :))) (by (exact (hφ :)))).symm :))
  clear hφ
  subst e))
  refine ⟨fun h => ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, fun h => ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · exact (by with_unfolding_all exact (h.1.1 :))
  · exact (by with_unfolding_all exact (h.1.2 :))
  · exact (by with_unfolding_all exact (h.1.3 :))
  · exact (by with_unfolding_all exact (h.2 :))
  · exact (by with_unfolding_all exact (h.3 :))
  · exact (by with_unfolding_all exact (h.4 :))
  · exact (by with_unfolding_all exact (h.1.1 :))
  · exact (by with_unfolding_all exact (h.1.2 :))
  · exact (by with_unfolding_all exact (h.1.3 :))
  · exact (by with_unfolding_all exact (h.2 :))
  · exact (by with_unfolding_all exact (h.3 :))
  · exact (by with_unfolding_all exact (h.4 :))
end GlobalTheory.Mem.R3.Rw.LiftExt
