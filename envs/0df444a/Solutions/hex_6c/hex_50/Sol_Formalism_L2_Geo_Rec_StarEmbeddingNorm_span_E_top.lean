-- Prove2me | solution 1 for Formalism.L2.Geo.Rec.StarEmbeddingNorm.span_E_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:45:43.712549+00:00
-- url     : https://prove2.me/submissions/ace590e1-ffa9-45ed-8d67-88abf8ea2718

import Definitions.hex_7b.hex_0e.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_SumUliftFinsetFinTwoExpand
import Definitions.hex_b0.hex_9f.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_TransferenceGivesSecondBound
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Theorems.hex_68.hex_1a.Thm_Formalism_L2_Geo_Rec_StarEmbeddingNorm_norm_sq_yv_D
import Theorems.hex_b7.hex_b1.Thm_Formalism_L2_Geo_Rec_StarEmbeddingNorm_trF_pos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_28.hex_32.Thm_Formalism_L2_Geo_Rec_DualLatticeEmbeddings_inner_yv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open NumberField NumberField.InfinitePlace Module Matrix Formalism.BasicNotions
noncomputable section
open NumberField NumberField.InfinitePlace Module Matrix Formalism.BasicNotions
open scoped ComplexOrder
noncomputable section
open NumberField NumberField.InfinitePlace Module Matrix Formalism.BasicNotions
open scoped ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Rec Formalism.L2.Geo.Rec.StarEmbeddingNorm
attribute [local instance] starE
variable {D : D7} {n : ℕ}
namespace Formalism.L2.Geo.Rec.StarEmbeddingNorm
theorem _root_.solution (χ : Matrix (Fin n) (Fin n) D.host.E) (hP : Formalism.MainNotions.WeightFamilies.PosDefE D χ)
    (Xf : InfinitePlace D.host.E → Matrix (Fin n) (Fin n) ℂ)
    (hfr : ∀ v, Xf v * (Xf v)ᴴ = χ.map v.embedding) (hXf : ∀ v, IsUnit (Xf v).det)
    {m : ℕ} (x : Fin m → (Fin n → D.host.E))
    (hli : LinearIndependent ℝ fun j => Formalism.HermitianLatticesTheory.realize (Pi.basisFun D.host.E (Fin n)) Xf (x j))
    (hm : m = finrank ℝ (DualLatticeEmbeddings.Amb D.host.E n)) :
    Submodule.span D.host.E (Set.range x) = ⊤ := by
  classical
  by_contra hU
  obtain ⟨f, hf0, hfU⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hU) inferInstance
  set ξ : Fin n → D.host.E := fun i => f (Pi.single i 1) with hξdef
  have hf : ∀ u, f u = ∑ i, ξ i * u i := by
    intro u
    conv_lhs => rw [← Finset.univ_sum_single u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (u i) = u i • (Pi.single i (1 : D.host.E) : Fin n → D.host.E) by
      rw [← Pi.single_smul']; simp, map_smul, smul_eq_mul, mul_comm]
  have hξ0 : ξ ≠ 0 := by
    intro h0
    apply hf0
    refine LinearMap.ext fun u => ?_
    rw [hf u, h0]
    simp
  have horth : ∀ j, inner ℝ (Formalism.HermitianLatticesTheory.realize (Pi.basisFun D.host.E (Fin n)) Xf (x j)) (DualLatticeEmbeddings.yv Xf ξ) = 0 := by
    intro j
    rw [DualLatticeEmbeddings.inner_yv Xf hXf, ← hf]
    have : f (x j) = 0 := by
      have hmem : f (x j) ∈ (Submodule.span D.host.E (Set.range x)).map f :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩)
      rw [hfU] at hmem
      exact (Submodule.mem_bot _).1 hmem
    rw [this, map_zero]
    simp
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hm])
  have hz : ∀ z ∈ Submodule.span ℝ (Set.range fun j => Formalism.HermitianLatticesTheory.realize (Pi.basisFun D.host.E (Fin n)) Xf (x j)),
      inner ℝ z (DualLatticeEmbeddings.yv Xf ξ) = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨j, rfl⟩ := hz; exact horth j
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul r a _ ha => rw [real_inner_smul_left, ha, mul_zero]
  have h0 := hz (DualLatticeEmbeddings.yv Xf ξ) (by rw [hspan]; trivial)
  rw [real_inner_self_eq_norm_sq, norm_sq_yv_D χ Xf hfr] at h0
  have := trF_pos χ hP ξ hξ0
  linarith
end Formalism.L2.Geo.Rec.StarEmbeddingNorm
