-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.substPol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:35:27.519784+00:00
-- url     : https://prove2.me/submissions/43a976fd-a898-48ee-acd5-d9640e83f7fe

import Definitions.hex_0e.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstDtop
import Definitions.hex_0f.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstSPtrue
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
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
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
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
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders MvPolynomial
section Inj
variable {n' r : ℕ} [NeZero n']
end Inj
private theorem weight_single_eq_multideg {n' k : ℕ} (m : Fin n' × Fin k →₀ ℕ) :
    Finsupp.weight (fun v : Fin n' × Fin k => (Pi.single v.1 1 : Fin n' → ℕ)) m = fun i => multideg m i := by
  funext i
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [multideg, Finset.sum_apply, Pi.single_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp
private theorem mem_Pol_iff_isWeightedHomogeneous {R : Type} [CommRing R] {n' k : ℕ} (d : Fin n' → ℕ)
    (F : MvPolynomial (Fin n' × Fin k) R) :
    F ∈ Pol R k d ↔ IsWeightedHomogeneous (fun v : Fin n' × Fin k => (Pi.single v.1 1 : Fin n' → ℕ)) F d := by
  simp only [Pol, mem_restrictSupport_iff, IsWeightedHomogeneous, weight_single_eq_multideg]
  constructor
  · intro h m hm
    funext i
    exact h (mem_support_iff.mpr hm) i
  · intro h m hm i
    exact congrFun (h (mem_support_iff.mp hm)) i
private theorem isWeightedHomogeneous_aeval_of_homogeneous {σ K M : Type} [CommRing K] [AddCommMonoid M] (w : σ → M)
    (f : σ → MvPolynomial σ K) (hf : ∀ v, IsWeightedHomogeneous w (f v) (w v)) {P : MvPolynomial σ K} {e : M}
    (hP : IsWeightedHomogeneous w P e) : IsWeightedHomogeneous w (aeval f P) e := by
  classical
  rw [P.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro m hm
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  apply IsWeightedHomogeneous.C_mul
  have hme : Finsupp.weight w m = e := hP (mem_support_iff.mp hm)
  rw [← hme, Finsupp.weight_apply]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hf v).pow _
end Formalism.MainNotions.TestSideCounting
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders MvPolynomial
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution : SubstPol := by
  intro p n' _ W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w hS φ hφ k r d g hg F hF
  rw [mem_Pol_iff_isWeightedHomogeneous] at hF ⊢
  simp only [subst, liftSubst]
  refine isWeightedHomogeneous_aeval_of_homogeneous _ _ ?_ hF
  intro v
  have hX : ∀ b : Fin k, IsWeightedHomogeneous (fun v : Fin n' × Fin k => (Pi.single v.1 1 : Fin n' → ℕ))
      (X (v.1, b) : MvPolynomial (TV n' k) (KK O)) (Pi.single v.1 1) :=
    fun b => isWeightedHomogeneous_X (KK O) _ (v.1, b)
  have hmC : ∀ {P : MvPolynomial (TV n' k) (KK O)} (c : KK O),
      IsWeightedHomogeneous (fun v : Fin n' × Fin k => (Pi.single v.1 1 : Fin n' → ℕ)) P (Pi.single v.1 1) →
      IsWeightedHomogeneous (fun v : Fin n' × Fin k => (Pi.single v.1 1 : Fin n' → ℕ)) (P * C c)
        (Pi.single v.1 1) := by
    intro P c hP
    simpa using hP.mul (isWeightedHomogeneous_C _ c)
  split_ifs
  · apply IsWeightedHomogeneous.sum
    intro b _
    apply hmC
    split_ifs
    · exact (hX b).C_mul _
    · exact hX b
  · apply IsWeightedHomogeneous.sum
    intro b _
    apply hmC
    split_ifs
    · exact (hX b).C_mul _
    · exact hX b
end Formalism.MainNotions.TestSideCounting
