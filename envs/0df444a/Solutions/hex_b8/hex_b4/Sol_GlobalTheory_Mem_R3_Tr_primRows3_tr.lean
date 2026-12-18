-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Tr.primRows3_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T12:15:40.126183+00:00
-- url     : https://prove2.me/submissions/33e86688-c969-4c48-96ef-41e300cc2b1d

import Mathlib
import Definitions.hex_c9.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartEq
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_1b.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Wp3ApplyEqSqMulSubSqMul
import Theorems.hex_74.hex_97.Thm_GlobalTheory_Mem_R3_Tr_realAdelicInertTransport_typeRows_eq
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Mem_R3_Tr_wp3_apply_eq_sq_mul_sub_sq_mul
import Theorems.hex_18.hex_22.Thm_GlobalTheory_Mem_R3_Tr_parts_eq
import Theorems.hex_8b.hex_0d.Thm_GlobalTheory_Mem_R3_Tr_toCx3_eq
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos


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
theorem _root_.solution (h : PrimRows3 R F) : letI := alg b iK; PrimRows3 (real3 b R) (face3 b F) := by
  letI := alg b iK
  constructor
  case heckeR => exact (by with_unfolding_all exact (h.heckeR :))
  case heckeL => exact (by with_unfolding_all exact (h.heckeL :))
  case hecke => ((exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => (∃ hE, Cx.HeckeIntertwiningDefinite A X hE) ∧ ∃ hW, Cx.HeckeIntertwiningLifts A X hW) (toCx3_eq b R F)) (((by (exact (h.hecke :)))))) :)))
  case gUnit => exact (by with_unfolding_all exact (h.gUnit :))
  case gEquiv => ((exact ((cast (congrArg (fun u : Parts R => Cx.GEquiv3 A (cxW R F u) ((by with_unfolding_all exact ((R.gEx F) :))) ∧ Cx.LiftGroupEquivariance A (cxW R F u) ((by with_unfolding_all exact ((R.gWx F) :)))) (parts_eq b R F)) (((by (exact (h.gEquiv :)))))) :)))
  case block => ((exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => X.zs.InBlock) (toCx3_eq b R F)) (((by (exact (h.block :)))))) :)))
  case rowTest => ((exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => Rat.RowTest X) (toCx3_eq b R F)) (((by (exact (h.rowTest :)))))) :)))
  case liftTest => ((exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => Rat.LiftTest X) (toCx3_eq b R F)) (((by (exact (h.liftTest :)))))) :)))
  case liftTestB => ((exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => Rat.LiftTestB X false) (toCx3_eq b R F)) (((by (exact (h.liftTestB :)))))) :)))
  case liftOnto => ((exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => ∀ hW, Cx.HeckeIntertwiningLifts A X hW →
      U2.OntoC A X F.P0 F.ψ0 F.P1 F.ψ1 hW) (toCx3_eq b R F)) (((by (exact (h.liftOnto :)))))) :)))
  case pos => ((exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => ∀ c, (Cx.lv (F.fc X.zs) c).Pos) (toCx3_eq b R F)) (((by (exact (h.pos :)))))) :)))
  case posScal => exact (by with_unfolding_all exact (h.posScal :))
  case levE => ((exact ((cast (congrArg (fun u : Parts R =>
      Cx.LevType3 A (cxW R F u) (P1 := F.P1) (ψ1 := F.ψ1) (Dc := F.Dc) (Sp := F.Sp) (Zsc := F.Zsc) ((by with_unfolding_all exact ((R.gEx F) :))) false F.P0 F.ψ0 ∧
      Cx.LevType3 A (cxW R F u) (P1 := F.P1) (ψ1 := F.ψ1) (Dc := F.Dc) (Sp := F.Sp) (Zsc := F.Zsc) ((by with_unfolding_all exact ((R.gEx F) :))) true F.P1 F.ψ1) (parts_eq b R F)) (((by (exact (h.levE :)))))) :)))
  case h2P => ((exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 =>
      Cx.PrincipalLevelBijectivity A X (P1 := F.P1) (ψ1 := F.ψ1) (Dc := F.Dc) (Sp := F.Sp) (Zsc := F.Zsc)) (toCx3_eq b R F)) (((by (exact (h.h2P :)))))) :)))
  case thmB => ((exact ((cast (congrArg (fun E : type_of% R.EEp3 =>
      Lift.IsKap a.D.R.m (fun t => R.Th t ∘ₗ LinearMap.adjoint (R.Th t)) E R.lamN R.kap) (realAdelicInertTransport_typeRows_eq b R)) (((by (exact (h.thmB :)))))) :)))
  case sumE => ((exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => ∀ c, X.PartsE c) (toCx3_eq b R F)) (((by (exact (h.sumE :)))))) :)))
  case unif => exact (by with_unfolding_all exact (h.unif :))
  case mLat => ((exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => X.MLat false) (toCx3_eq b R F)) (((by (exact (h.mLat :)))))) :)))
  case levW => ((exact ((cast (congrArg (fun u : Parts R =>
      Cx.LevelTypeOfLifts A (cxW R F u) (P1 := F.P1) (ψ1 := F.ψ1) (Dc := F.Dc) (Sp := F.Sp) (Zsc := F.Zsc) ((by with_unfolding_all exact ((R.gWx F) :))) false F.P0 F.ψ0) (parts_eq b R F)) (((by (exact (h.levW :)))))) :)))
  case thmA => ((exact ((cast (congrArg (fun W : type_of% R.Wp3 => ∀ i t,
      Lift.IsLamP (R.thG i t) (LinearMap.adjoint (R.thG i t)) (W i) fun p => R.lam3 i t p A.A.v0) (wp3_apply_eq_sq_mul_sub_sq_mul b R)) (((by (exact (h.thmA :)))))) :)))
  case sumW => ((exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => X.PartsW false) (toCx3_eq b R F)) (((by (exact (h.sumW :)))))) :)))
  case scalConj => ((exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => X.GalD F.cr false) (toCx3_eq b R F)) (((by (exact (h.scalConj :)))))) :)))
  case dimParts => ((exact ((cast (congrArg (fun X : Cx.CxData A.fam3.amb3 => X.DimParts false) (toCx3_eq b R F)) (((by (exact (h.dimParts :)))))) :)))
end GlobalTheory.Mem.R3.Tr
