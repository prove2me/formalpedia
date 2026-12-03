-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mu_functor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:00:16.531966+00:00
-- url     : https://prove2.me/submissions/df8b3f0f-f7c1-43a4-ac43-3aff99029888

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_f8.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMuFrames
import Theorems.hex_5b.hex_53.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mu_of_frames
import Theorems.hex_d6.hex_18.Thm_P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_vAdd_pow__a4df51162b41
import Theorems.hex_03.hex_db.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_vAdd_prod_zpow
import Theorems.hex_ab.hex_98.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_log_prod_zpow
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
variable {K : Type} [Field K] [NumberField K]
variable [StarRing K] [IsTotallyComplex K]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (A : HLat K) (hA : A.Good) {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (F : FrameData A J)
    {S : Type} [Fintype S] (Q : S → HLat K) (hQ : ∀ s, (Q s).Good) (k : ℕ) (hk : 0 < k)
    (hcard : ∀ s, Fintype.card (Q s).ι = k) (FQ : ∀ s, FrameData (Q s) (Q s).ι) (a : S → ℤ) (g0 : ℝ) (hg0 : 0 < g0)
    (hfin : ∀ p, (F.Γ p).det ^ k = ∏ s, ((FQ s).Γ p).det ^ a s)
    (hinf : ∀ v, (gramJ A F.e v).det.re ^ k = g0 ^ k * ∏ s, (gramJ (Q s) (FQ s).e v).det.re ^ a s) :
    (Fintype.card J : ℝ) * A.mu = -Real.log g0 + ∑ s, (a s : ℝ) * (Q s).mu := by
  haveI : ∀ s, Nonempty (Q s).ι := fun s => Fintype.card_pos_iff.1 (by rw [hcard s]; exact hk)
  obtain ⟨-, hAf, hAmu⟩ := mu_of_frames A hA F
  have hQm : ∀ s, (k : ℝ) * (Q s).mu = -(infPart (fun v => (gramJ (Q s) (FQ s).e v).det.re) +
      finPart fun p => ((FQ s).Γ p).det) := by
    intro s
    have h1 := (mu_of_frames (Q s) (hQ s) (FQ s)).2.2
    rwa [hcard s] at h1
  have hQp : ∀ s v, 0 < (gramJ (Q s) (FQ s).e v).det.re := fun s => (mu_of_frames (Q s) (hQ s) (FQ s)).1
  have hQf : ∀ s, (Function.support fun p => vAdd (toH p) ((FQ s).Γ p).det).Finite :=
    fun s => (mu_of_frames (Q s) (hQ s) (FQ s)).2.1
  have hn : (nPl K : ℝ) ≠ 0 := by
    have h1 : 0 < nPl K := Fintype.card_pos
    exact_mod_cast h1.ne'
  have hnpl : (nPl K : ℝ) = (Fintype.card (InfinitePlace K) : ℝ) := rfl

  have hv : ∀ v, (k : ℝ) * Real.log (gramJ A F.e v).det.re =
      (k : ℝ) * Real.log g0 + ∑ s, (a s : ℝ) * Real.log (gramJ (Q s) (FQ s).e v).det.re := by
    intro v
    rw [← Real.log_pow, hinf v, Real.log_mul (pow_pos hg0 k).ne'
      (Finset.prod_ne_zero_iff.2 fun s _ => (zpow_pos (hQp s v) _).ne'), Real.log_pow,
      log_prod_zpow _ _ (fun s => hQp s v)]
  have hsum : ∑ v, (k : ℝ) * Real.log (gramJ A F.e v).det.re =
      (Fintype.card (InfinitePlace K) : ℝ) * ((k : ℝ) * Real.log g0) +
        ∑ s, (a s : ℝ) * ∑ v, Real.log (gramJ (Q s) (FQ s).e v).det.re := by
    rw [Finset.sum_congr rfl (fun v _ => hv v), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hinfk : (k : ℝ) * infPart (fun v => (gramJ A F.e v).det.re) =
      (k : ℝ) * Real.log g0 + ∑ s, (a s : ℝ) * infPart (fun v => (gramJ (Q s) (FQ s).e v).det.re) := by
    simp only [infPart]
    rw [mul_left_comm, Finset.mul_sum, hsum, ← hnpl, mul_add, ← mul_assoc, one_div_mul_cancel hn, one_mul,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

  have hd0 : ∀ s p, ((FQ s).Γ p).det ≠ 0 := fun s p => (FQ s).det_ne p
  have hpv : ∀ p, (k : ℤ) * vAdd (toH p) (F.Γ p).det = ∑ s, a s * vAdd (toH p) ((FQ s).Γ p).det := by
    intro p
    rw [← vAdd_pow', hfin p, vAdd_prod_zpow _ _ _ (fun s => hd0 s p) _]
  have h1 : ∀ p, (k : ℝ) * (ellP p * (vAdd (toH p) (F.Γ p).det : ℝ)) =
      ∑ s, (a s : ℝ) * (ellP p * (vAdd (toH p) ((FQ s).Γ p).det : ℝ)) := by
    intro p
    have h2 := congrArg (Int.cast : ℤ → ℝ) (hpv p)
    push_cast at h2
    calc (k : ℝ) * (ellP p * (vAdd (toH p) (F.Γ p).det : ℝ))
        = ellP p * ((k : ℝ) * (vAdd (toH p) (F.Γ p).det : ℝ)) := by ring
      _ = ellP p * ∑ s, (a s : ℝ) * (vAdd (toH p) ((FQ s).Γ p).det : ℝ) := by rw [h2]
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
  have finA : (Function.support fun p => ellP p * (vAdd (toH p) (F.Γ p).det : ℝ)).Finite :=
    hAf.subset fun p hp h => hp (by simp [h])
  have finQ : ∀ s, (Function.support fun p => ellP p * (vAdd (toH p) ((FQ s).Γ p).det : ℝ)).Finite :=
    fun s => (hQf s).subset fun p hp h => hp (by simp [h])
  have hfink : (k : ℝ) * finPart (fun p => (F.Γ p).det) =
      ∑ s, (a s : ℝ) * finPart (fun p => ((FQ s).Γ p).det) := by
    simp only [finPart]
    calc (k : ℝ) * (2 * ∑ᶠ p, ellP p * (vAdd (toH p) (F.Γ p).det : ℝ))
        = 2 * ∑ᶠ p, (k : ℝ) * (ellP p * (vAdd (toH p) (F.Γ p).det : ℝ)) := by
          rw [mul_left_comm, mul_finsum]
      _ = 2 * ∑ᶠ p, ∑ s, (a s : ℝ) * (ellP p * (vAdd (toH p) ((FQ s).Γ p).det : ℝ)) := by
          rw [finsum_congr h1]
      _ = 2 * ∑ s, ∑ᶠ p, (a s : ℝ) * (ellP p * (vAdd (toH p) ((FQ s).Γ p).det : ℝ)) := by
          rw [finsum_sum_comm _ _ (fun s _ => (finQ s).subset fun p hp h => hp (by simp [h]))]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← mul_finsum]
          ring
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  apply mul_left_cancel₀ hk'
  have h3 : (k : ℝ) * ∑ s, (a s : ℝ) * (Q s).mu = ∑ s, (a s : ℝ) * ((k : ℝ) * (Q s).mu) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hAmu, mul_add, h3]
  simp only [hQm]
  rw [mul_neg, mul_add, hinfk, hfink]
  simp only [mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  ring
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
