-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.th_mu_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:59:42.932487+00:00
-- url     : https://prove2.me/submissions/a33fd52d-8e79-42cf-a3ad-8a3513cbc04e

import Definitions.hex_04.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExistsAtPiG1EqCPowMulIntegralSeries
import Definitions.hex_30.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TwoSumsCondition
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_31.hex_5f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_lamF_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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


section
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser' AA leadT G1)
variable {p : ℕ} [hp : Fact p.Prime]
private theorem coeff_pow_mem_of_lower_coeff_mem {K : Type} [Field K] (R : Subring K) (μ : PowerSeries K)
    (h0 : PowerSeries.constantCoeff μ = 0) (n : ℕ) (ih : ∀ m < n, PowerSeries.coeff m μ ∈ R)
    (k : ℕ) (hk : 2 ≤ k) : PowerSeries.coeff n (μ ^ k) ∈ R := by
  rw [PowerSeries.coeff_pow]
  refine Subring.sum_mem _ fun l hl => ?_
  rw [Finset.mem_finsuppAntidiag] at hl
  obtain ⟨hsum, -⟩ := hl
  by_cases hz : ∃ i ∈ range k, l i = 0
  · obtain ⟨i, hi, hli⟩ := hz
    rw [Finset.prod_eq_zero hi (by rw [hli, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0])]
    exact Subring.zero_mem _
  · push_neg at hz
    refine Subring.prod_mem _ fun i hi => ih _ ?_
    have hik : i < k := Finset.mem_range.mp hi
    obtain ⟨j, hj, hji⟩ : ∃ j ∈ range k, j ≠ i := by
      by_cases h : i = 0
      · exact ⟨1, Finset.mem_range.mpr (by omega), by omega⟩
      · exact ⟨0, Finset.mem_range.mpr (by omega), by omega⟩
    have hsub : ({i, j} : Finset ℕ) ⊆ range k := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hi
      · exact hj
    have hle := Finset.sum_le_sum_of_subset (f := l) hsub
    rw [Finset.sum_pair hji.symm, hsum] at hle
    have := hz j hj
    omega
end Formalism.MainNotions.FormalGroupSystem.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser' AA leadT G1)
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (K' : Type) [Field K'] [Algebra (K0 p) K'] (vp : K') (hvp : vp ^ (p ^ 2 - 1) = (p : K'))
    (μ : PowerSeries K') (h0 : PowerSeries.constantCoeff μ = 0)
    (h1 : (PowerSeries.subst μ (lamF p vp) : PowerSeries K') = PowerSeries.X) (n : ℕ) :
    PowerSeries.coeff n μ ∈ Rp p K' vp := by
  have hp1 : (1 : ℕ) ≠ p ^ 2 := by
    have := hp.out.two_le
    intro h
    nlinarith
  have hl0 : PowerSeries.coeff 0 (lamF p vp) = 0 := by simp [lamF, lgF]
  have hl1 : PowerSeries.coeff 1 (lamF p vp) = 1 := by simp [lamF, lgF, Finset.sum_range_succ, hp1]
  have hlm := lamF_mem p K' vp hvp
  have hS := PowerSeries.HasSubst.of_constantCoeff_zero' h0
  refine Nat.strong_induction_on n ?_
  intro n ih
  have hX := congrArg (PowerSeries.coeff n) h1
  rw [PowerSeries.coeff_subst' hS] at hX
  have hfin := PowerSeries.coeff_subst_finite' hS (lamF p vp) n
  set f : ℕ → K' := fun d => PowerSeries.coeff d (lamF p vp) • PowerSeries.coeff n (μ ^ d) with hf
  have hfin' : (Function.support f).Finite := hfin
  have hsub : Function.support f ⊆ ↑(Set.Finite.toFinset hfin' ∪ {1}) := by
    intro d hd
    rw [Finset.coe_union, Set.Finite.coe_toFinset]
    exact Or.inl hd
  rw [finsum_eq_sum_of_support_subset f hsub,
    ← Finset.add_sum_erase _ _ (Finset.mem_union_right _ (Finset.mem_singleton_self 1))] at hX
  have hf1 : f 1 = PowerSeries.coeff n μ := by simp [hf, hl1]
  have hrest : ∑ d ∈ (Set.Finite.toFinset hfin' ∪ {1}).erase 1, f d ∈ Rp p K' vp := by
    refine Subring.sum_mem _ fun d hd => ?_
    have hd1 : d ≠ 1 := Finset.ne_of_mem_erase hd
    simp only [hf, smul_eq_mul]
    rcases Nat.lt_or_ge d 2 with h | h
    · have : d = 0 := by omega
      subst this
      rw [hl0, zero_mul]
      exact Subring.zero_mem _
    · exact Subring.mul_mem _ (hlm d) (coeff_pow_mem_of_lower_coeff_mem _ μ h0 n ih d h)
  have hXn : PowerSeries.coeff n (PowerSeries.X : PowerSeries K') ∈ Rp p K' vp := by
    rw [PowerSeries.coeff_X]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  rw [hf1] at hX
  have hμ : PowerSeries.coeff n μ = PowerSeries.coeff n (PowerSeries.X : PowerSeries K') -
      ∑ d ∈ (Set.Finite.toFinset hfin' ∪ {1}).erase 1, f d := by
    rw [← hX]
    ring
  rw [hμ]
  exact Subring.sub_mem _ hXn hrest
end Formalism.MainNotions.FormalGroupSystem.Pf
