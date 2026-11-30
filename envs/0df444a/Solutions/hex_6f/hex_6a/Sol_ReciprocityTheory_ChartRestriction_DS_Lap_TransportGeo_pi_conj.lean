-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo.pi_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:34:15.89523+00:00
-- url     : https://prove2.me/submissions/64fea337-4e69-43b0-9760-ab93e1fe22ee

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_61.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueU
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Definitions.hex_57.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_IsCompactUnitaryMat
import Definitions.hex_2e.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportGeo
import Theorems.hex_af.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_det
import Theorems.hex_6c.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_mul
import Theorems.hex_22.hex_7b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_inv
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_inv_mulVec
import Theorems.hex_66.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_colStd_iff
import Theorems.hex_9a.hex_c0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_ColStd_inv
import Theorems.hex_98.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_ColStd_mul
import Theorems.hex_f8.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_MidM_mul
import Theorems.hex_1d.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_mem_UJ_allPos
import Theorems.hex_29.hex_0e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_frame_mulVec
import Theorems.hex_a3.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_exists_blockW
import Theorems.hex_60.hex_a3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uw_eq_frame
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul
import Theorems.hex_01.hex_90.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hcTypeU_unique
import Theorems.hex_03.hex_55.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_IsShear_inv
import Theorems.hex_20.hex_5c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_IsShear_left_inv
import Theorems.hex_7d.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_IsShear_right_inv
import Theorems.hex_4c.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_blockW_mul
import Theorems.hex_4c.hex_f4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_blockW_one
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
open Matrix Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
open Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
theorem _root_.solution {k r : ℕ} {u : Fin k → ℝ}
    {Vp Vp' : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [NormedAddCommGroup Vp']
    [InnerProductSpace ℂ Vp'] {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mat k r → (Vp →L[ℂ] Vp)}
    {π' : Mat k r → (Vp' →L[ℂ] Vp')} {a : Mat k r} (ha : IsUnit a.det)
    (hz : inWb k r z) (hT : 0 < Tz k r z) (hz' : inWb k r z') (hT' : 0 < Tz k r z')
    (hUW : ∀ h, h ∈ UWset k r z ↔ a * h * a⁻¹ ∈ UWset k r z')
    (hfr : ∀ g, Formalism.MainNotions.S.IsFrameW k r z g → ∃ g', Formalism.MainNotions.S.IsFrameW k r z' g' ∧
      ∀ h, a * (g * Formalism.MainNotions.S.blockW k r h * g⁻¹) * a⁻¹ = g' * Formalism.MainNotions.S.blockW k r h * g'⁻¹)
    (hπ : Formalism.MainNotions.S.IsHCTypeW k r z u π) (hπ' : Formalism.MainNotions.S.IsHCTypeW k r z' u π') :
    ∃ U : Vp ≃ₗᵢ[ℂ] Vp', ∀ h ∈ UWset k r z, ∀ ξ : Vp, π' (a * h * a⁻¹) (U ξ) = U (π h ξ) := by
  obtain ⟨g, hg, hρ⟩ := hπ
  obtain ⟨g2, hg2, hρ2⟩ := hπ'
  obtain ⟨g1, hg1, hconj⟩ := hfr g hg
  obtain ⟨U0, hU0⟩ := HW.hcTypeU_unique _ _ hρ hρ2
  have hd2 := uh_det hg2.1
  have hs : (((Real.sqrt (Tz k r z') : ℝ) : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hT').ne')
  obtain ⟨h0, hh0, e0⟩ := exists_blockW (uh_mul (uh_inv hg2.1) hg1.1)
    ((((colStd_iff g2).mpr hg2.2.1).inv hg2.1).mul ((colStd_iff g1).mpr hg1.2.1))
    (by rw [← Matrix.mulVec_mulVec, frame_mulVec hg1 hT', Matrix.mulVec_smul,
      inv_mulVec hd2 hs (frame_mulVec hg2 hT'), smul_smul, mul_inv_cancel₀ hs, one_smul])
  have u1 : h0ᴴ * h0 = 1 := mem_UJ_allPos.mp hh0
  have u2 : h0 * h0ᴴ = 1 := mul_eq_one_comm.mp u1
  have hh0' : h0ᴴ ∈ Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k) :=
    mem_UJ_allPos.mpr (by rw [conjTranspose_conjTranspose, u2])
  have hmul : ∀ x ∈ Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k), ∀ y ∈ Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k),
      x * y ∈ Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k) := fun x hx y hy => mem_UJ_allPos.mpr (by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc xᴴ, mem_UJ_allPos.mp hx,
      Matrix.one_mul, mem_UJ_allPos.mp hy])
  set ρ : Matrix (Fin k) (Fin k) ℂ → (Vp' →L[ℂ] Vp') :=
    fun h => π' (g2 * Formalism.MainNotions.S.blockW k r h * g2⁻¹) with hρd
  obtain ⟨-, -, ⟨⟨r1, rm⟩, riso, -⟩, -⟩ := hρ2
  have rm' : ∀ x ∈ Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k), ∀ y ∈ Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k),
      ∀ v, ρ x (ρ y v) = ρ (x * y) v := fun x hx y hy v => by rw [rm x hx y hy]; rfl
  let W : Vp' ≃ₗᵢ[ℂ] Vp' :=
    { toFun := ρ h0
      invFun := ρ h0ᴴ
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun v => by
        show ρ h0ᴴ (ρ h0 v) = v
        rw [rm' _ hh0' _ hh0, u1, r1]; rfl
      right_inv := fun v => by
        show ρ h0 (ρ h0ᴴ v) = v
        rw [rm' _ hh0 _ hh0', u2, r1]; rfl
      norm_map' := riso h0 hh0 }
  refine ⟨U0.trans W, fun h hh ξ => ?_⟩
  obtain ⟨h1, hh1, rfl⟩ := uw_eq_frame hT hg hh
  have eg1 : g1 = g2 * Formalism.MainNotions.S.blockW k r h0 := by
    rw [← e0, Matrix.mul_nonsing_inv_cancel_left _ _ hd2]
  have einv : (Formalism.MainNotions.S.blockW k r h0)⁻¹ = Formalism.MainNotions.S.blockW k r h0ᴴ :=
    Matrix.inv_eq_left_inv (by rw [← StandardBasisEmbedding.blockW_mul, u1, StandardBasisEmbedding.blockW_one])
  have e1 : g1 * Formalism.MainNotions.S.blockW k r h1 * g1⁻¹ =
      g2 * Formalism.MainNotions.S.blockW k r (h0 * h1 * h0ᴴ) * g2⁻¹ := by
    rw [eg1, Matrix.mul_inv_rev, einv, StandardBasisEmbedding.blockW_mul, StandardBasisEmbedding.blockW_mul]
    simp only [Matrix.mul_assoc]
  rw [hconj, e1]
  show ρ (h0 * h1 * h0ᴴ) (ρ h0 (U0 ξ)) = ρ h0 (U0 (π (g * Formalism.MainNotions.S.blockW k r h1 * g⁻¹) ξ))
  rw [← hU0 h1 hh1 ξ, rm' _ (hmul _ (hmul _ hh0 _ hh1) _ hh0') _ hh0, rm' _ hh0 _ hh1,
    Matrix.mul_assoc, u1, Matrix.mul_one]
end ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
