-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.restTensor_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:46:35.662917+00:00
-- url     : https://prove2.me/submissions/94be5fa2-f737-4f09-bc41-1481a19db85c

import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Theorems.hex_9b.hex_62.Thm_Formalism_MainNotions_flipOneThree_Pf_tn_Hten
import Theorems.hex_96.hex_cd.Thm_Formalism_MainNotions_flipOneThree_Pf_tn_Hten_le
import Theorems.hex_73.hex_6d.Thm_Formalism_MainNotions_flipOneThree_Pf_tnMu_val
import Theorems.hex_70.hex_71.Thm_Formalism_MainNotions_flipOneThree_Pf_tn_toV
import Theorems.hex_6d.hex_89.Thm_Formalism_MainNotions_flipOneThree_Pf_tnDelta_left
import Theorems.hex_30.hex_59.Thm_Formalism_MainNotions_flipOneThree_Pf_tnDelta_right
import Theorems.hex_20.hex_a7.Thm_Formalism_MainNotions_flipOneThree_Pf_tnDelta_on
import Theorems.hex_a1.hex_46.Thm_Formalism_MainNotions_flipOneThree_Pf_tn_finrank_zero
import Theorems.hex_a8.hex_51.Thm_Formalism_MainNotions_flipOneThree_Pf_tn_dimV
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_61.hex_95.Thm_Formalism_MainNotions_G_LatticeSystems_la_extO
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hLat : RestLeLat) : RestTensor := by
  intro p n' R m TT lam0 hDom
  have hT : IsDominant (topW TT lam0) := by
    intro s
    unfold topW
    split_ifs
    · exact hDom s
    · exact antitone_const
  have hO : IsDominant (othW TT lam0) := by
    intro s
    unfold othW
    split_ifs
    · exact antitone_const
    · exact hDom s
  have dL : ∀ P ∈ Vsp R.Kf (topW TT lam0), tnDelta (Kf := R.Kf) (m := m) TT P =
      P ⊗ₜ[R.Kf] (1 : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) R.Kf) := by
    intro P hP
    rw [← Algebra.TensorProduct.includeLeft_apply (S := R.Kf)]
    refine tnDelta_on TT (topW TT lam0) hT _ ?_ P hP
    intro s
    by_cases hs : s ∈ TT
    · exact Or.inr fun f => tnDelta_left TT s hs f
    · exact Or.inl ((tn_top TT lam0 s).2 hs).1
  have dR : ∀ P ∈ Vsp R.Kf (othW TT lam0), tnDelta (Kf := R.Kf) (m := m) TT P =
      (1 : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) R.Kf) ⊗ₜ[R.Kf] P := by
    intro P hP
    rw [← Algebra.TensorProduct.includeRight_apply]
    refine tnDelta_on TT (othW TT lam0) hO _ ?_ P hP
    intro s
    by_cases hs : s ∈ TT
    · exact Or.inl ((tn_top TT lam0 s).1 hs).2
    · exact Or.inr fun f => tnDelta_right TT s hs f
  obtain ⟨π1, hπ1⟩ := (Vsp R.Kf (topW TT lam0)).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  obtain ⟨π2, hπ2⟩ := (Vsp R.Kf (othW TT lam0)).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  let D : Vsp R.Kf lam0 →ₗ[R.Kf] TensorProduct R.Kf (MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) R.Kf)
      (MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) R.Kf) :=
    (tnDelta (Kf := R.Kf) (m := m) TT).toLinearMap ∘ₗ (Vsp R.Kf lam0).subtype
  let Tm : ((TensorProduct R.Kf (MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) R.Kf) (MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) R.Kf)) →ₗ[R.Kf] TensorProduct R.Kf R.Kf R.Kf) →ₗ[R.Kf] Module.Dual R.Kf (Vsp R.Kf lam0) :=
    ((LinearMap.llcomp R.Kf (Vsp R.Kf lam0) (TensorProduct R.Kf (MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) R.Kf) (MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) R.Kf)) R.Kf).flip D) ∘ₗ
      (LinearMap.llcomp R.Kf (TensorProduct R.Kf (MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) R.Kf) (MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) R.Kf)) (TensorProduct R.Kf R.Kf R.Kf) R.Kf (TensorProduct.lid R.Kf R.Kf).toLinearMap)
  refine ⟨tnMu TT lam0,
    ((TensorProduct.mapBilinear (RingHom.id R.Kf) (MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) R.Kf) (MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) R.Kf) R.Kf R.Kf).compl₁₂ π1.dualMap π2.dualMap).compr₂ Tm,
    ?_, ?_, ?_, ?_⟩
  · intro G ρ F r
    have h1 : π1 F.1 = F := LinearMap.congr_fun hπ1 F
    have h2 : π2 r.1 = r := LinearMap.congr_fun hπ2 r
    simp [Tm, D, tnMu_val, dL F.1 F.2, dR r.1 r.2, Algebra.TensorProduct.tmul_mul_tmul, h1, h2]
  · intro L hL
    have hΛ : ∀ s : Fin n', IsLattice R.O (extO R.O R.ι R.σ (s : ℕ) L) := by
      intro s
      obtain ⟨g, hg, rfl⟩ := hL
      have hst := R.std.1
      refine ⟨Formalism.MainNotions.G.LatticeSystems.la_tw R.ι R.σ s g, Formalism.MainNotions.G.LatticeSystems.la_tw_det R.ι R.σ s g hg, ?_⟩
      refine Formalism.MainNotions.G.LatticeSystems.la_extO R.ι R.σ R.jO ?_ hst.ι_comp s g
      intro x
      obtain ⟨y, hy⟩ := hst.frob x
      exact ⟨_, hy⟩
    unfold HL
    exact tn_toV TT lam0 _ _ _ (tn_Hten TT lam0 _ hΛ) (fun P hP => tn_Hten_le _ hT _ hΛ P hP)
      (fun P hP => tn_Hten_le _ hO _ hΛ P hP)
  · intro e he
    have hΛ : ∀ s : Fin n', IsLattice R.O (LeAt p R.ι R.σ R.w (s : ℕ) e) := fun s => hLat p n' R m e he s
    unfold HLe
    exact tn_toV TT lam0 _ _ _ (tn_Hten TT lam0 _ hΛ) (fun P hP => tn_Hten_le _ hT _ hΛ P hP)
      (fun P hP => tn_Hten_le _ hO _ hΛ P hP)
  · rw [tn_dimV R.Kf lam0 hDom, tn_dimV R.Kf _ hT, tn_dimV R.Kf _ hO, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    by_cases hs : s ∈ TT
    · rw [((tn_top TT lam0 s).1 hs).1, ((tn_top TT lam0 s).1 hs).2, tn_nuOf_zero, tn_finrank_zero, mul_one]
    · rw [((tn_top TT lam0 s).2 hs).1, ((tn_top TT lam0 s).2 hs).2, tn_nuOf_zero, tn_finrank_zero, one_mul]
end Formalism.MainNotions.flipOneThree.Pf
