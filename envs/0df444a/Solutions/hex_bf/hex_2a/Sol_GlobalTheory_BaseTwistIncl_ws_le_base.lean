-- Prove2me | solution 1 for GlobalTheory.BaseTwistIncl.ws_le_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:14:13.962893+00:00
-- url     : https://prove2.me/submissions/9ac796bb-0ae7-4157-b7bb-dbd94a644da9

import Mathlib
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ea.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceLatticeLeThetaLatticeAtPlace
import Definitions.hex_27.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodLiftOnto
import Definitions.hex_3c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRangeSrcForm
import Definitions.hex_c8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodFormsCoordinateMapMemOfLiftsMem
import Definitions.hex_cc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionLiftPairStepVectorInvLevelCharStatement
import Definitions.hex_bd.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodLiftOntoOfBase
import Theorems.hex_62.hex_a9.Thm_Formalism_FG_InjVAux_HasOrd_sub
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_ca.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_NumCmp_k5
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_a3.hex_1d.Thm_GlobalTheory_AffineThickening_Lifts_sub
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_KS_IsCob_sub
import Theorems.hex_7d.hex_8f.Thm_GlobalTheory_KS_Sym_Der_sub
import Theorems.hex_89.hex_1d.Thm_GlobalTheory_TraceIncl_exists_srcForm_eq
import Theorems.hex_8f.hex_b1.Thm_GlobalTheory_TraceIncl_exists_w0C_eq
import Theorems.hex_c8.hex_b1.Thm_GlobalTheory_TraceIncl_goodFormsCoordinateMap_mem_of_lifts_mem
import Theorems.hex_43.hex_46.Thm_GlobalTheory_TraceIncl_out_lift_toL
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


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
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Cx Formalism.IndefR.FWT Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.FormTies GlobalTheory.BigOn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.TraceIncl
open GlobalTheory GlobalTheory.BaseTwistIncl
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
namespace GlobalTheory.BaseTwistIncl
theorem _root_.solution (hX : ∀ χ ∈ A.X, IsAbsIrrChar χ) (h5 : (R.toCx F).H5 F.cr false) (i : Fin D.R.m) (t : T0)
    (N : Submodule ℂ (R.HW i (sg0 D A)).H) (hN : ∀ x, R.thG i t (jVx R i t (OnTies.srcForm A i t F.P0 F.ψ0⁻¹ x)) ∈ N) :
    R.WS F false i (sg0 D A) ≤ N := by
  intro w h1
  obtain ⟨c, hc⟩ := exists_w0C_eq R F i h1
  have h0 : ∀ y, (R.toCx F).θ' i t ((R.toCx F).jL i t (F.cr.toL (R.toCx F).zs false i t y)) ∈
      Tw.sub (twAt D.what₂.embLL A.v0) N := by
    intro y
    obtain ⟨x, hx⟩ := exists_srcForm_eq F hX i t ((R.toCx F).zs.Zl i t) y
    have k5 : ∀ u u' : A.fam.amb.FL i t, u = u' → R.thG i t (jVx R i t u) ∈ N → R.thG i t (jVx R i t u') ∈ N :=
      fun u u' h hu => h ▸ hu
    have k4 := k5 _ _ hx (hN x)
    have k3 := out_lift_toL R F i t y
    exact (congrArg (fun u : (R.HW i (sg0 D A)).H => u ∈ N) k3).mpr k4
  have h2 := goodFormsCoordinateMap_mem_of_lifts_mem (R.toCx F) F.cr false h5 i t _ h0 c
  exact (congrArg (· ∈ N) hc).mp h2
end GlobalTheory.BaseTwistIncl
