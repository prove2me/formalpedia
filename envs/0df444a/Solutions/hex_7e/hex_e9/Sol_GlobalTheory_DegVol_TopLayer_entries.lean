-- Prove2me | solution 1 for GlobalTheory.DegVol.TopLayer.entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:12:35.225486+00:00
-- url     : https://prove2.me/submissions/768b0980-14e7-4c8c-a6e2-720a9d08f838

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_8b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagLatticesNearUnderStabiliser
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsBlockOfFrame
import Theorems.hex_be.hex_44.Thm_GlobalTheory_DegVol_TopLayer_exists_isDual
import Theorems.hex_da.hex_5c.Thm_GlobalTheory_DegVol_TopLayer_e_mem_ref
import Theorems.hex_96.hex_96.Thm_GlobalTheory_DegVol_TopLayer_IsDual_ref
import Theorems.hex_a2.hex_90.Thm_GlobalTheory_DegVol_TopLayer_exists_coeff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_68.hex_57.Thm_GlobalTheory_DegCnt_PosJ_mem_ipow_of
import Theorems.hex_ed.hex_1b.Thm_GlobalTheory_UnipStab_inN_inv
import Theorems.hex_4c.hex_94.Thm_GlobalTheory_UnipStab_mem_R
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
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.TopLayer
open Formalism.HermitianLatticeCounting.P GlobalTheory.DegCnt.NFGeom GlobalTheory.DegCnt.PosJ
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
variable {N}
variable (N)
variable {N}
variable [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {L : Submodule (𝓞 K) V}
namespace GlobalTheory.DegVol.TopLayer
theorem _root_.solution {β : Fin r → ℕ} (hβ : IsBlock N β) {s : V ≃ₗ[K] V} (hs : s ∈ N.Gam (N.Ref L)) (b : Fin r) :
    ∃ u : Fin r → K, s (N.F.e b.castSucc) = N.F.e b.castSucc + ∑ c, u c • N.F.e c.castSucc ∧
      (∀ c, u c ∈ ipow N.𝔡 ((c.val : ℤ) - b.val)) ∧ ∀ c, (b ≤ c ∨ β c ≠ β b) → u c = 0 := by
  have hR : s ∈ N.R := (Subgroup.mem_inf.1 hs).1
  have hstab : s ∈ MulAction.stabilizer (V ≃ₗ[K] V) (N.Ref L) := (Subgroup.mem_inf.1 hs).2
  obtain ⟨hF, hF'⟩ := (GlobalTheory.UnipStab.mem_R N s).1 hR
  have hmaps : ∀ y ∈ N.Ref L, s y ∈ N.Ref L := by
    intro y hy
    have hm := Submodule.smul_mem_pointwise_smul y s (N.Ref L) hy
    rw [MulAction.mem_stabilizer_iff.1 hstab] at hm
    exact hm
  obtain ⟨u, hu, hu0⟩ := exists_coeff N.F (hF.2.2.1 b)
  have hcoef : ∀ (c : Fin r) (d : V), IsDual N c d →
      H.B ((s : V →ₗ[K] V) (N.F.e b.castSucc) - N.F.e b.castSucc) d = u c := by
    intro c d hd
    rw [hu, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, IsDual.e hβ hd, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hlow : ∀ c : Fin r, c < b → ∀ d, IsDual N c d →
      H.B ((s : V →ₗ[K] V) (N.F.e b.castSucc) - N.F.e b.castSucc) d = H.B (s (N.F.e b.castSucc)) d := by
    intro c hcb d hd
    rw [map_sub, LinearMap.sub_apply, IsDual.e hβ hd b, if_neg (ne_of_gt hcb), sub_zero]
    rfl
  refine ⟨u, eq_add_of_sub_eq' hu, ?_, ?_⟩
  · intro c
    by_cases hcb : b ≤ c
    · rw [hu0 c (Fin.le_iff_val_le_val.mp hcb)]
      exact zero_mem _
    · push Not at hcb
      obtain ⟨d, hd⟩ := exists_isDual N c
      rw [← hcoef c d hd, hlow c hcb d hd]
      apply mem_ipow_of N.𝔡_ne (m := -((r : ℤ) - b.val))
      intro t ht
      have h2 : s (t • N.F.e b.castSucc) ∈ N.Ref L := hmaps _ (e_mem_ref N L b ht)
      have h3 := IsDual.ref hβ hd h2
      rw [map_smul s, map_smul H.B, LinearMap.smul_apply, smul_eq_mul] at h3
      have e : -((r : ℤ) - b.val) + ((c.val : ℤ) - b.val) = -((r : ℤ) - c.val) := by ring
      rw [e]
      exact h3
  · intro c hc
    by_cases hcb : b ≤ c
    · exact hu0 c (Fin.le_iff_val_le_val.mp hcb)
    · push Not at hcb
      have hne : β c ≠ β b := hc.resolve_left (not_le.mpr hcb)
      obtain ⟨d, hd⟩ := exists_isDual N c
      rw [← hcoef c d hd, hlow c hcb d hd]
      rcases hd with ⟨hcj, rfl⟩ | ⟨p, hp, rfl⟩
      · exact absurd ((hβ.2.1 c b (le_trans hcj (le_of_lt (Fin.lt_def.mp hcb)))).2 hcj) hne
      · have hβcp : β c = β p := hβ.2.2.1 c p hp
        have hinv : N.F'.InN ((s⁻¹ : V ≃ₗ[K] V) : V →ₗ[K] V) := GlobalTheory.UnipStab.inN_inv hF'
        obtain ⟨v, hv, hv0⟩ := exists_coeff N.F' (hinv.2.2.1 p)
        have hsi : s ((s⁻¹ : V ≃ₗ[K] V) (N.F'.e p.castSucc)) = N.F'.e p.castSucc :=
          s.apply_symm_apply _
        have hmain : H.B (s (N.F.e b.castSucc)) (N.F'.e p.castSucc) = 0 := by
          have hiso : H.B (s (N.F.e b.castSucc)) (s ((s⁻¹ : V ≃ₗ[K] V) (N.F'.e p.castSucc))) =
              H.B (N.F.e b.castSucc) ((s⁻¹ : V ≃ₗ[K] V) (N.F'.e p.castSucc)) := hF.1 _ _
          rw [hsi] at hiso
          rw [hiso]
          have hexp : (s⁻¹ : V ≃ₗ[K] V) (N.F'.e p.castSucc) =
              N.F'.e p.castSucc + ∑ q, v q • N.F'.e q.castSucc := eq_add_of_sub_eq' hv
          rw [hexp, map_add, map_sum]
          have h0 : H.B (N.F.e b.castSucc) (N.F'.e p.castSucc) = 0 := by
            by_contra h'
            exact hne (hβcp.trans (hβ.2.2.1 b p h').symm)
          rw [h0, zero_add]
          apply Finset.sum_eq_zero
          intro q _
          rw [LinearMap.map_smulₛₗ]
          by_cases hqp : p.val ≤ q.val
          · rw [hv0 q hqp, map_zero, zero_smul]
          · push Not at hqp
            have hq0 : H.B (N.F.e b.castSucc) (N.F'.e q.castSucc) = 0 := by
              by_contra h'
              have e1 : β b = β q := hβ.2.2.1 b q h'
              have e2 : β q ≤ β p := hβ.1 (le_of_lt (Fin.lt_def.mpr hqp))
              have e3 : β c ≤ β b := hβ.1 (le_of_lt hcb)
              exact hne (le_antisymm e3 ((e1.le.trans e2).trans hβcp.ge))
            rw [hq0, smul_zero]
        rw [LinearMap.map_smulₛₗ, hmain, smul_zero]
end GlobalTheory.DegVol.TopLayer
