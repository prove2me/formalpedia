-- Prove2me | solution 1 for GlobalTheory.SUVol.DensOne.tangentHaar_riemLie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:26:43.692303+00:00
-- url     : https://prove2.me/submissions/fc6fd708-e7d9-4236-b679-4607b417c423

import Mathlib
import Definitions.hex_3a.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EmbGLMemRealSU_dd53fabb718cd1c0
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_17.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealIndependentSkewMatricesStatement
import Definitions.hex_6a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentComplexMapStatement
import Definitions.hex_0c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraSpannedStatement
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Theorems.hex_b4.hex_af.Thm_GlobalTheory_SUVol_DensOne_tangentHaar_realSU_of_map
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.DensOne
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped ENNReal NNReal
variable {E : Type} [Field E] {r : ℕ}
variable (Ψ : Finset (E →+* ℂ)) (G : Matrix (Fin r) (Fin r) E)
namespace GlobalTheory.SUVol.DensOne
theorem _root_.solution [NumberField E] [NumberField.IsCMField E] (hG : G.det ≠ 0) (x : Frame Ψ r)
    (hx : ∀ τ, (mat x τ).det ≠ 0) [MeasurableSpace (realSU Ψ G)] [BorelSpace (realSU Ψ G)] :
    (tangentHaar (realSU Ψ G) (riemLie Ψ G x)).IsHaarMeasure ∧
      HasDensityOne (realSU Ψ G) (tangentHaar (realSU Ψ G) (riemLie Ψ G x)) (riemLie Ψ G x) := by
  have key1 : ∀ τ (A : Matrix (Fin r) (Fin r) ℂ),
      (mat x τ)⁻¹ * (mat x τ * A * (mat x τ)⁻¹) * mat x τ = A := fun τ A => by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right _ _ (hx τ).isUnit,
      Matrix.nonsing_inv_mul_cancel_left _ _ (hx τ).isUnit]
  have key2 : ∀ τ (A : Matrix (Fin r) (Fin r) ℂ),
      mat x τ * ((mat x τ)⁻¹ * A * mat x τ) * (mat x τ)⁻¹ = A := fun τ A => by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ (hx τ).isUnit,
      Matrix.mul_nonsing_inv_cancel_left _ _ (hx τ).isUnit]
  have hinj : Function.Injective (fromFrame x) := by
    intro Y Z h
    have hτ : ∀ τ, Matrix.of (fun a b => Y (τ, a, b)) = Matrix.of (fun a b => Z (τ, a, b)) := by
      intro τ
      have h1 : mat x τ * Matrix.of (fun a b => Y (τ, a, b)) * (mat x τ)⁻¹ =
          mat x τ * Matrix.of (fun a b => Z (τ, a, b)) * (mat x τ)⁻¹ := congrFun h τ
      rw [← key1 τ (Matrix.of (fun a b => Y (τ, a, b))), h1, key1]
    refine PiLp.ext fun p => ?_
    obtain ⟨τ, a, b⟩ := p
    exact congrFun (congrFun (hτ τ) a) b
  have hsurj : ∀ X, ∃ Y, fromFrame x Y = X := by
    intro X
    refine ⟨WithLp.toLp 2 (fun p : Ψ × Fin r × Fin r =>
      ((mat x p.1)⁻¹ * Matrix.of (X p.1) * mat x p.1) p.2.1 p.2.2), funext fun τ => ?_⟩
    have e : Matrix.of (fun a b => (WithLp.toLp 2 (fun p : Ψ × Fin r × Fin r =>
        ((mat x p.1)⁻¹ * Matrix.of (X p.1) * mat x p.1) p.2.1 p.2.2) :
          EuclideanSpace ℂ (Ψ × Fin r × Fin r)) (τ, a, b)) =
        (mat x τ)⁻¹ * Matrix.of (X τ) * mat x τ := by
      ext a b; simp
    change (mat x τ * Matrix.of _ * (mat x τ)⁻¹ : Matrix (Fin r) (Fin r) ℂ) = X τ
    rw [e, key2]
    rfl
  unfold riemLie
  refine tangentHaar_realSU_of_map Ψ G hG
    (stdOrthonormalBasis ℝ ((realLie Ψ G).comap (fromFrame x))).toBasis.addHaar
    ((fromFrame x).comp ((realLie Ψ G).comap (fromFrame x)).subtype) (hinj.comp Subtype.val_injective)
    fun X => ⟨fun hX => ?_, fun ⟨v, hv⟩ => hv ▸ v.2⟩
  obtain ⟨Y, hY⟩ := hsurj X
  exact ⟨⟨Y, show fromFrame x Y ∈ realLie Ψ G by rw [hY]; exact hX⟩, hY⟩
end GlobalTheory.SUVol.DensOne
