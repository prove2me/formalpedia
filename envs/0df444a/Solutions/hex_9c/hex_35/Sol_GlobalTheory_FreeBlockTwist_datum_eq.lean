-- Prove2me | solution 1 for GlobalTheory.FreeBlockTwist.datum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:48.942374+00:00
-- url     : https://prove2.me/submissions/e241792a-6147-4c96-bfe9-432b69b0da7e

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_a7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelVectorMovedByRootsOfUnity
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_a3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitEmbeddingValuedEqIntValuationInteger
import Definitions.hex_c7.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualWeylLatticeExistsNatPowSmulMem
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemHatSwap
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_2b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowLocKMulInf
import Definitions.hex_d3.hex_84.Def_Formalism_LocalToGlobal_UnitaryNorms_CharProd
import Definitions.hex_b5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeLowerBlockVectorMultipleKernelTranslate
import Theorems.hex_e9.hex_00.Thm_GlobalTheory_FreeBlockTwist_nu_mem
import Theorems.hex_13.hex_db.Thm_GlobalTheory_FreeBlockTwist_res_nu_mul_zero
import Theorems.hex_f1.hex_a7.Thm_GlobalTheory_FreeBlockTwist_res_nu_mul_off
import Theorems.hex_f6.hex_ca.Thm_GlobalTheory_FreeBlockTwist_mem_of_nu_mul
import Theorems.hex_01.hex_65.Thm_GlobalTheory_FreeBlockTwist_redM_apply
import Theorems.hex_ff.hex_30.Thm_GlobalTheory_FreeBlockTwist_eq_std_iff
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_d9.hex_7c.Thm_GlobalTheory_AdjDatumMove_topL_eq
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_a1.hex_f4.Thm_GlobalTheory_NabScale_IntAt_det
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_86.hex_d3.Thm_GlobalTheory_SW_HAct_mul_mem
import Theorems.hex_2a.hex_40.Thm_GlobalTheory_SplitLinear_Law_congr
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
open GlobalTheory GlobalTheory.FreeBlockTwist
open GlobalTheory.StdFrames (cpt OA)
variable {D : D7}
variable {Q : Finset (Pl D.host.E)} {ν : Datum.EAf D}
  (h1 : ∀ PP ∈ Q, Valued.v (cpt PP ν) = WithZero.exp (-1 : ℤ)) (h2 : ∀ PP, PP ∉ Q → cpt PP ν = 1)
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
open Classical
include h1 h2
namespace GlobalTheory.FreeBlockTwist
theorem _root_.solution (R : RealDat D A Ks) (i : Fin D.R.m) (hr : (Wc D i).rank ≤ (Vc D i).rank) (hd : Disjoint R.Pg Q)
    (ξR : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) {u u' : Matrix (Fin (Vc D i).rank) (Fin (Wc D i).rank) (Datum.EAf D)}
    (hu : ∀ a b, u' a b = (if a.val < (Wc D i).rank then 1 else ν) * u a b) :
    (if IsIntM u' then omegaK R.Pg (fun PP => redM PP u') * omegaQ Q (Wc D i).rank ξR (-1) (fun PP => redM PP u') else 0) =
      if IsIntM u then omegaFree R i Q ξR (fun PP : Pl D.host.E => Matrix.of
        fun (a : Fin (Vc D i).rank) (b : Fin (Wc D i).rank) => if (a : ℕ) = (b : ℕ) then (1 : kP PP) else 0)
        (fun PP => redM PP u) else 0 := by
  have top : ∀ a b, a.val < (Wc D i).rank → u' a b = u a b := fun a b h => by rw [hu, if_pos h, one_mul]
  have low : ∀ a b, ¬ a.val < (Wc D i).rank → u' a b = ν * u a b := fun a b h => by rw [hu, if_neg h]
  by_cases hI : IsIntM u
  · have hν : ∀ a b, ν * u a b ∈ OA D := fun a b => mul_mem (nu_mem h1 h2) (hI a b)
    have hI' : IsIntM u' := fun a b => by
      by_cases h : a.val < (Wc D i).rank
      · rw [top a b h]; exact hI a b
      · rw [low a b h]; exact hν a b
    have rtop : ∀ PP a b, a.val < (Wc D i).rank → redM PP u' a b = redM PP u a b := fun PP a b h => by
      rw [redM_apply PP a b (top a b h) (hI a b), redM_apply PP a b rfl (hI a b)]
    have roff : ∀ PP, PP ∉ Q → redM PP u' = redM PP u := fun PP hPP => Matrix.ext fun a b => by
      by_cases h : a.val < (Wc D i).rank
      · exact rtop PP a b h
      · rw [redM_apply PP a b (low a b h) (hν a b), redM_apply PP a b rfl (hI a b), res_nu_mul_off h2 (hI a b) _ hPP]
    have rlow : ∀ PP ∈ Q, LowZero (Wc D i).rank (redM PP u') := fun PP hPP a b h _ => by
      rw [redM_apply PP a b (low a b (not_lt.2 h)) (hν a b), res_nu_mul_zero h1 (hI a b) _ hPP]
    have rL : ∀ PP, topL (Wc D i).rank (redM PP u') = topL (Wc D i).rank (redM PP u) := fun PP => by
      rw [GlobalTheory.AdjDatumMove.topL_eq hr, GlobalTheory.AdjDatumMove.topL_eq hr]
      exact Matrix.ext fun a b => rtop PP _ _ a.2
    rw [if_pos hI, if_pos hI']
    unfold omegaK omegaQ omegaFree
    refine congrArg₂ (· * ·) (if_congr (forall₂_congr fun PP hPP => ?_) rfl rfl) ?_
    · beta_reduce
      rw [roff PP (Finset.disjoint_left.1 hd hPP)]
      exact eq_std_iff hr _
    · by_cases h : ∀ PP ∈ Q, IsUnit (topL (Wc D i).rank (redM PP u)).det
      · rw [dif_pos h, dif_pos fun PP hPP => ⟨rlow PP hPP, by rw [rL]; exact h PP hPP⟩]
        refine Finset.prod_congr rfl fun PP _ => ?_
        rw [zpow_neg_one, Units.val_inv_eq_inv_val]
        congr 3
        exact Units.ext (congrArg Matrix.det (rL PP.1))
      · rw [dif_neg h, dif_neg fun h' => h fun PP hPP => by rw [← rL]; exact (h' PP hPP).2]
  · rw [if_neg hI]
    split_ifs with hI'
    · unfold omegaQ
      rw [dif_neg, mul_zero]
      intro h
      refine hI fun a b => ?_
      by_cases ha : a.val < (Wc D i).rank
      · rw [← top a b ha]; exact hI' a b
      · have hν : ν * u a b ∈ OA D := by rw [← low a b ha]; exact hI' a b
        refine mem_of_nu_mul h1 h2 hν fun PP hPP => ?_
        rw [← redM_apply PP a b (low a b ha) hν]
        exact (h PP hPP).1 a b (not_lt.1 ha) b.2
    · rfl
end GlobalTheory.FreeBlockTwist
