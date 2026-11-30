-- Prove2me | solution 1 for GlobalTheory.Cyc.TraceTilt.exists_tilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:09:41.867195+00:00
-- url     : https://prove2.me/submissions/f960ccbd-dfba-482d-b09c-a8994bc69c27

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_0a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplex
import Definitions.hex_1f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerTraceAlmostSurjectiveStatement
import Definitions.hex_4e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumTranslateEq
import Definitions.hex_e5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsLast
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Theorems.hex_c4.hex_2e.Thm_GlobalTheory_Cyc_TraceTilt_norm_pow_sub_pow_le
import Theorems.hex_8b.hex_73.Thm_GlobalTheory_Cyc_TraceTilt_mem_OC
import Theorems.hex_1e.hex_e1.Thm_GlobalTheory_Cyc_TraceTilt_mk_eq_zero_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ed.hex_7c.Thm_GlobalTheory_Cyc_DiffSmall_norm_pow_sub_pow_le
import Theorems.hex_41.hex_cd.Thm_GlobalTheory_PowerDifferenceNormInertiaEigenvalues_norm_pow_sub_pow_le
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
import Theorems.hex_c4.hex_e9.Thm_Reformulated_AutPerF_Bst_mk_eq_zero_iff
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.TraceTilt
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.TraceTilt
theorem _root_.solution {P : LocPrime l} (AI : LocAinf l P) (N : Subgroup (GQ l)) (S : Finset (GQ l))
    (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) (B : ℕ → OC l)
    (hB : ∀ j, ∀ n ∈ N, AI.actC n (B j) = B j)
    (hs : ∀ j, ‖(B (j + 1) : PadicComplex l) ^ l - B j‖ ≤ r)
    (htr : max r (l : ℝ)⁻¹ < ‖∑ s ∈ S, AI.actC s (B 0)‖) :
    ∃ x : OCb l, (∀ n ∈ N, AI.actT n x = x) ∧ ∑ s ∈ S, AI.actT s x ≠ 0 := by
  have hp : l.Prime := Fact.out
  have hl : (1 : ℝ) < l := by exact_mod_cast hp.one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (x := (l : ℝ)⁻¹) (by positivity) hr
  have hk' : r ^ l ^ k ≤ (l : ℝ)⁻¹ :=
    (pow_le_pow_of_le_one hr0 hr.le (Nat.lt_pow_self hp.one_lt).le).trans hk.le
  have hB1 : ∀ j, ‖(B j : PadicComplex l)‖ ≤ 1 := fun j => (mem_OC _).1 (B j).2
  have hcomp : ∀ n, (Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) (B (n + 1 + k) ^ l ^ k) :
      ModP (OC l) l) ^ l = Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) (B (n + k) ^ l ^ k) := by
    intro n
    have h0 : Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)})
        ((B (n + k + 1) ^ l - B (n + k)) ^ l ^ k) = 0 := by
      rw [mk_eq_zero_iff]
      push_cast
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hs _) _).trans hk'
    have h2 := sub_pow_char_pow (R := ModP (OC l) l) (p := l) (n := k)
      (Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) (B (n + k + 1) ^ l))
      (Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) (B (n + k)))
    rw [map_pow, map_sub] at h0
    have h3 := sub_eq_zero.mp (h2.symm.trans h0)
    rw [show n + 1 + k = n + k + 1 by omega, ← map_pow, ← pow_mul, mul_comm, pow_mul, map_pow,
      map_pow _ (B (n + k))]
    exact h3
  let x : OCb l := ⟨fun n => Ideal.Quotient.mk _ (B (n + k) ^ l ^ k), hcomp⟩
  have hx : ∀ n, PreTilt.coeff n x = Ideal.Quotient.mk _ (B (n + k) ^ l ^ k) := fun n => rfl
  refine ⟨x, fun g hg => Perfection.ext fun n => ?_, fun h0 => ?_⟩
  · change PreTilt.coeff n (AI.actT g x) = PreTilt.coeff n x
    obtain ⟨y', hy', hy⟩ := AI.actT_coeff g x n _ (hx n)
    rw [hy, hx]
    congr 1
    apply Subtype.ext
    rw [hy']
    push_cast
    rw [map_pow, hB _ g hg]
  · choose y hy hy' using fun s => AI.actT_coeff s x 0 _ (hx 0)
    have h1 := congrArg (PreTilt.coeff 0) h0
    rw [map_sum, map_zero, Finset.sum_congr rfl fun s _ => hy' s] at h1
    have h2 : Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) (∑ s ∈ S, y s) = 0 := by
      rw [map_sum]; exact h1
    rw [mk_eq_zero_iff] at h2
    have h3 : ((∑ s ∈ S, y s : OC l) : PadicComplex l) =
        ∑ s ∈ S, AI.actC s ((B k : PadicComplex l) ^ l ^ k) := by
      rw [show ((∑ s ∈ S, y s : OC l) : PadicComplex l) = ∑ s ∈ S, (y s : PadicComplex l) from
        map_sum (PadicComplexInt l).subtype _ _]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hy s, zero_add]
      rfl
    have h4 : ∀ j, ‖(B 0 : PadicComplex l) - (B j : PadicComplex l) ^ l ^ j‖ ≤ r := by
      intro j
      induction j with
      | zero => simpa using hr0
      | succ j ih =>
        rw [← sub_add_sub_cancel _ ((B j : PadicComplex l) ^ l ^ j)]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ?_)
        rw [pow_succ', pow_mul, norm_sub_rev]
        refine (norm_pow_sub_pow_le ?_ (hB1 j) _).trans (hs j)
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hB1 _)
    have h5 : ∑ s ∈ S, AI.actC s (B 0) =
        ∑ s ∈ S, AI.actC s ((B 0 : PadicComplex l) - (B k : PadicComplex l) ^ l ^ k) +
          ∑ s ∈ S, AI.actC s ((B k : PadicComplex l) ^ l ^ k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← map_add, sub_add_cancel]
    refine absurd htr (not_lt.2 ?_)
    rw [h5]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (h3 ▸ h2))
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr0 fun s _ => ?_
    rw [AI.actC_norm]
    exact h4 k
end GlobalTheory.Cyc.TraceTilt
