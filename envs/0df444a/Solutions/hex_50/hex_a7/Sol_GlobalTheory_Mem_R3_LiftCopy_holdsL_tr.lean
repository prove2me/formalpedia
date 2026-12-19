-- Prove2me | solution 1 for GlobalTheory.Mem.R3.LiftCopy.holdsL_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:55:58.154811+00:00
-- url     : https://prove2.me/submissions/9feb2b69-cdbd-4ee9-85c8-071040dcf9d1

import Mathlib
import Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
import Definitions.hex_2a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CopyLIntegral
import Definitions.hex_c4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HoldsLOfCopy
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_64.hex_0d.Thm_GlobalTheory_DatumLaw_Pat_block
import Theorems.hex_81.hex_93.Thm_GlobalTheory_MemLoc_CrisUnique_sep
import Theorems.hex_18.hex_22.Thm_GlobalTheory_Mem_R3_Tr_parts_eq
import Theorems.hex_b5.hex_28.Thm_GlobalTheory_Mem_R3_Tr_realAdelicInertTransport_furtherRows
import Theorems.hex_8b.hex_0d.Thm_GlobalTheory_Mem_R3_Tr_toCx3_eq
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Mem_R3_Tr_wp3_apply_eq_sq_mul_sub_sq_mul
import Theorems.hex_4b.hex_55.Thm_GlobalTheory_SymLevelInv_block
import Theorems.hex_b3.hex_0b.Thm_GlobalTheory_SymLevelMul_block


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
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Tr GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.DatCopy
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.LiftCopy
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {C : Cols B} {a : Late B C} (b : Late B C) {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable {Ks : Type} [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL]
variable {A : FamIn3 a.D.what₂.LL G Pl0 I0 (List ℕ) T a.D.R.m} {R : RealDat3 a.D A Ks} {F : Face3 a.D A}
namespace GlobalTheory.Mem.R3.LiftCopy
theorem _root_.solution (h : HoldsL R F) : letI := alg b iK; HoldsL (real3 b R) (face3 b F) := by
  letI := alg b iK
  constructor
  case heckeR => exact (by with_unfolding_all exact (h.heckeR :))
  case heckeL => exact (by with_unfolding_all exact (h.heckeL :))
  case hecke => ((with_unfolding_all exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => (∃ hE, Cx.HeckeIntertwiningDefinite A X hE) ∧ ∃ hW, Cx.HeckeIntertwiningLifts A X hW) (toCx3_eq b R F)) (((by (with_unfolding_all exact (h.hecke :)))))) :)))
  case gUnit => exact (by with_unfolding_all exact (h.gUnit :))
  case gEquiv => ((with_unfolding_all exact ((cast (congrArg (fun u : Parts R => Cx.GEquiv3 A (cxW R F u) ((by with_unfolding_all exact ((R.gEx F) :))) ∧ Cx.LiftGroupEquivariance A (cxW R F u) ((by with_unfolding_all exact ((R.gWx F) :)))) (parts_eq b R F)) (((by (with_unfolding_all exact (h.gEquiv :)))))) :)))
  case block => ((with_unfolding_all exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => X.zs.InBlock) (toCx3_eq b R F)) (((by (with_unfolding_all exact (h.block :)))))) :)))
  case liftTest => ((with_unfolding_all exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => Rat.LiftTest X) (toCx3_eq b R F)) (((by (with_unfolding_all exact (h.liftTest :)))))) :)))
  case liftTestB => ((with_unfolding_all exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => Rat.LiftTestB X false) (toCx3_eq b R F)) (((by (with_unfolding_all exact (h.liftTestB :)))))) :)))
  case liftOnto => ((with_unfolding_all exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => ∀ hW, Cx.HeckeIntertwiningLifts A X hW →
      U2.OntoC A X F.P0 F.ψ0 F.P1 F.ψ1 hW) (toCx3_eq b R F)) (((by (with_unfolding_all exact (h.liftOnto :)))))) :)))
  case unif => exact (by with_unfolding_all exact (h.unif :))
  case mLat => ((with_unfolding_all exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => X.MLat false) (toCx3_eq b R F)) (((by (with_unfolding_all exact (h.mLat :)))))) :)))
  case levW => ((with_unfolding_all exact ((cast (congrArg (fun u : Parts R =>
      Cx.LevelTypeOfLifts A (cxW R F u) (P1 := F.P1) (ψ1 := F.ψ1) (Dc := F.Dc) (Sp := F.Sp) (Zsc := F.Zsc) ((by with_unfolding_all exact ((R.gWx F) :))) false F.P0 F.ψ0) (parts_eq b R F)) (((by (with_unfolding_all exact (h.levW :)))))) :)))
  case thmA => ((with_unfolding_all exact ((cast (congrArg (fun W : type_of% R.Wp3 => ∀ i t,
      Lift.IsLamP (R.thG i t) (LinearMap.adjoint (R.thG i t)) (W i) fun p => R.lam3 i t p A.A.v0) (wp3_apply_eq_sq_mul_sub_sq_mul b R)) (((by (with_unfolding_all exact (h.thmA :)))))) :)))
  case sumW => ((with_unfolding_all exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => X.PartsW false) (toCx3_eq b R F)) (((by (with_unfolding_all exact (h.sumW :)))))) :)))
  case aux => exact (by with_unfolding_all exact ((realAdelicInertTransport_furtherRows b h.aux) :))
  case ok => exact (by with_unfolding_all exact (h.ok :))
  case sep => exact (by with_unfolding_all exact (h.sep :))
end GlobalTheory.Mem.R3.LiftCopy
