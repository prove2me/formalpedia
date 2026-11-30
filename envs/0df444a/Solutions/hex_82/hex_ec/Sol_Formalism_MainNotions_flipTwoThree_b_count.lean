-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:33:41.316997+00:00
-- url     : https://prove2.me/submissions/461e0a39-f062-4aaa-b2dc-c8eb57f1bba1

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_ad.hex_fb.Thm_Formalism_MainNotions_flipTwoThree_b_host_v_pos
import Theorems.hex_00.hex_8a.Thm_Formalism_MainNotions_flipTwoThree_b_one_le_f
import Theorems.hex_57.hex_5c.Thm_Formalism_MainNotions_flipTwoThree_b_toEuc_sq
import Theorems.hex_e6.hex_e6.Thm_Formalism_MainNotions_flipTwoThree_b_toEuc_sub
import Theorems.hex_3e.hex_11.Thm_Formalism_MainNotions_flipTwoThree_b_finrank_Euc
import Theorems.hex_7c.hex_1b.Thm_Formalism_MainNotions_flipTwoThree_b_Hmin
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f0.hex_5c.Thm_Formalism_HermitianLattices_TraceIntegrality_first_zeta_count
import Theorems.hex_ef.hex_37.Thm_Formalism_HermitianLattices_TraceIntegrality_separated_set_packing_bound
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (hD : DiffNorm D) (i : ℕ) (s : D.what₂.LL →+* ℂ) (T : Torus D i s) (u : Gx D i → ℂ)
    (r : ℝ) (hr : 0 ≤ r) (S : Finset T.La) (hS : ∀ y ∈ S, Hq D i s (u + (y : Gx D i → ℂ)) ≤ r) :
    (S.card : ℝ) ≤ 2 ^ gDim D i * (1 + 4 * r * D.host.v) ^ gDim D i := by
  classical
  have hv := b_host_v_pos D
  have hf : (0 : ℝ) < D.R.f := by exact_mod_cast b_one_le_f D
  have hfv : 0 < (D.R.f : ℝ) / D.host.v := div_pos hf hv
  have hinj : Set.InjOn (fun y : T.La => toEuc D i s (u + (y : Gx D i → ℂ))) S := by
    intro y _ y' _ h
    by_contra hne
    have h1 : ((y : Gx D i → ℂ) - y') ≠ 0 := fun h => hne (Subtype.ext (sub_eq_zero.1 h))
    have h2 := b_Hmin D hD i s T _ (T.La.sub_mem y.2 y'.2) h1
    have h3 : toEuc D i s ((u + (y : Gx D i → ℂ)) - (u + (y' : Gx D i → ℂ))) = 0 := by
      rw [← b_toEuc_sub]; exact sub_eq_zero.2 h
    rw [add_sub_add_left_eq_sub] at h3
    rw [← b_toEuc_sq, h3] at h2
    simp at h2
    linarith
  have h := Formalism.HermitianLattices.TraceIntegrality.separated_set_packing_bound (EuclideanSpace ℂ (Gx D i))
    (S.image fun y : T.La => toEuc D i s (u + (y : Gx D i → ℂ))) (Real.sqrt r)
    (Real.sqrt ((D.R.f : ℝ) / D.host.v)) (Real.sqrt_pos.2 hfv) (Real.sqrt_nonneg _)
    (by
      intro c hc
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
      apply Real.le_sqrt_of_sq_le
      rw [b_toEuc_sq]; exact hS y hy)
    (by
      intro c hc d hd hcd
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hd
      have hne : y ≠ y' := fun h => hcd (by rw [h])
      have h1 : ((y : Gx D i → ℂ) - y') ≠ 0 := fun h => hne (Subtype.ext (sub_eq_zero.1 h))
      have h2 := b_Hmin D hD i s T _ (T.La.sub_mem y.2 y'.2) h1
      rw [b_toEuc_sub, add_sub_add_left_eq_sub]
      apply Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
      rw [b_toEuc_sq]; exact h2)
  rw [Finset.card_image_of_injOn hinj, b_finrank_Euc] at h
  exact le_trans h (Formalism.HermitianLattices.TraceIntegrality.first_zeta_count D.R.f (gDim D i) r D.host.v (b_one_le_f D) hv hr)
end Formalism.MainNotions.flipTwoThree
