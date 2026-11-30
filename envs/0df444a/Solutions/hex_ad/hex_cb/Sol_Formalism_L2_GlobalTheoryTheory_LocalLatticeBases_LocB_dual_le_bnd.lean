-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.dual_le_bnd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:07:40.838638+00:00
-- url     : https://prove2.me/submissions/759c3923-c3f2-431b-b085-b5e85daecb9b

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_2a.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StandardLattice
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Theorems.hex_5d.hex_31.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_mem_bnd
import Theorems.hex_1b.hex_c0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_sig_int
import Theorems.hex_e4.hex_a5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_sig_ne_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e5.hex_e1.Thm_Formalism_L2_DIV_lc_col_mem_colLat
import Theorems.hex_f5.hex_20.Thm_Formalism_L2_DIV_lc_sandwich
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
open NumberField
open scoped Matrix
variable (l : ℕ) [hl : Fact l.Prime]
variable (K : Type) [Field K] [NumberField K]
variable {l K}
variable (l K)
open Formalism.L2.DIV Formalism.L2.Col
variable {K} {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
theorem _root_.solution (σ : K →+* K) (J : Matrix (Fin n) (Fin n) K) (hJ : IsUnit J.det)
    (L : Submodule (𝓞 K) (Fin n → K)) (hL : Submodule.IsLattice K L) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ Submodule.span (𝓞 K) (Formalism.BasicNotions.dualSet σ J L) ≤ bnd d := by
  classical
  obtain ⟨d0, hd0, -, h2⟩ := lc_sandwich L hL
  obtain ⟨d0', hd0'⟩ := sig_int σ d0
  obtain ⟨d1, hd1⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 K))
    (Finset.univ.image fun p : Fin n × Fin n => J⁻¹ p.1 p.2)
  have hd0'0 : d0' ≠ 0 := by
    intro h
    apply sig_ne_zero σ hd0
    rw [← hd0', h, map_zero]
  refine ⟨(d1 : 𝓞 K) * d0', mul_ne_zero (nonZeroDivisors.ne_zero d1.2) hd0'0, Submodule.span_le.2 fun y hy => ?_⟩
  have hJy : ∀ a, σ (algebraMap (𝓞 K) K d0) * (J *ᵥ y) a ∈ (algebraMap (𝓞 K) K).range := by
    intro a
    have hx : d0 • (fun b : Fin n => ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) b a) ∈ L :=
      h2 _ (lc_col_mem_colLat 1 a)
    have h3 := hy _ hx
    have e : Formalism.UG.hform σ J (d0 • (fun b : Fin n => ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) b a)) y =
        σ (algebraMap (𝓞 K) K d0) * (J *ᵥ y) a := by
      unfold Formalism.UG.hform
      rw [Finset.sum_eq_single a]
      · simp only [Pi.smul_apply, Units.val_one, Matrix.one_apply_eq, Algebra.smul_def, mul_one, Matrix.mulVec,
          dotProduct, Finset.mul_sum, mul_assoc]
      · intro b _ hb
        simp [Matrix.one_apply, hb]
      · simp
    rw [← e]
    exact h3
  rw [SetLike.mem_coe, mem_bnd]
  intro a
  have ey : y = J⁻¹ *ᵥ (J *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hJ, Matrix.one_mulVec]
  rw [ey, map_mul, hd0', Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Subring.sum_mem _ fun c _ => ?_
  obtain ⟨r, hr⟩ := hd1 (J⁻¹ a c) (Finset.mem_image.2 ⟨(a, c), Finset.mem_univ _, rfl⟩)
  obtain ⟨q, hq⟩ := hJy c
  refine ⟨r * q, ?_⟩
  rw [map_mul, hr, hq, Algebra.smul_def]
  ring
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB
