-- Prove2me | solution 1 for GlobalTheory.CentralChar.central_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:16:23.411242+00:00
-- url     : https://prove2.me/submissions/699239fa-6d66-4555-9226-377e9d867de9

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_f7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmulOneMem
import Theorems.hex_4f.hex_60.Thm_GlobalTheory_CentralChar_smul_one_mem
import Theorems.hex_b8.hex_42.Thm_GlobalTheory_CentralChar_inv_facts
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d2.hex_f7.Thm_Formalism_MainNotions_BridgeCSchur_schur_bounded
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_2a.hex_50.Thm_GroundTheory_Global_existsUnique_circle_zpow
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
attribute [local simp] GroundTheory.Global.coe_circleToUnits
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CentralChar
variable {n : ℕ}
namespace GlobalTheory.CentralChar
theorem _root_.solution : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), CompleteSpace H →
    Nontrivial H → IsURepOn (UJset ε) σ → IsIrredOn (UJset ε) σ → ∃ m : ℤ, Ext ε m σ σ := by
  intro n _ ε H _ _ σ hc hnt hrep hirr
  obtain ⟨⟨h1, hmul⟩, hiso, hcont⟩ := hrep
  have hstar : ∀ g ∈ UJset ε, star (σ g) = σ (Jm ε * gᴴ * Jm ε) := by
    intro g hg
    obtain ⟨-, hr, hm⟩ := inv_facts ε hg
    rw [ContinuousLinearMap.star_eq_adjoint]
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    let L : H →ₗᵢ[ℂ] H := ⟨(σ g).toLinearMap, hiso g hg⟩
    have hx : σ g (σ (Jm ε * gᴴ * Jm ε) x) = x := by
      rw [← ContinuousLinearMap.comp_apply, ← hmul g hg _ hm, hr, h1]; rfl
    calc ⟪σ (Jm ε * gᴴ * Jm ε) x, y⟫_ℂ = ⟪L (σ (Jm ε * gᴴ * Jm ε) x), L y⟫_ℂ :=
          (L.inner_map_map _ _).symm
      _ = ⟪x, σ g y⟫_ℂ := by
          show ⟪σ g (σ (Jm ε * gᴴ * Jm ε) x), σ g y⟫_ℂ = _
          rw [hx]
  have hscal : ∀ z : ℂ, ‖z‖ = 1 → ∃ c : ℂ, σ (z • 1) = c • (1 : H →L[ℂ] H) := by
    intro z hz
    apply Formalism.MainNotions.BridgeCSchur.schur_bounded (σ '' UJset ε)
    · rintro _ ⟨g, hg, rfl⟩; exact ⟨_, (inv_facts ε hg).2.2, (hstar g hg).symm⟩
    · intro S hS hst; exact hirr S hS (fun g hg v hv => hst _ ⟨g, hg, rfl⟩ v hv)
    · rintro _ ⟨g, hg, rfl⟩
      have hz1 := smul_one_mem ε hz
      show σ (z • 1) * σ g = σ g * σ (z • 1)
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← hmul _ hz1 _ hg,
        ← hmul _ hg _ hz1, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one]
  obtain ⟨v0, hv0⟩ := exists_ne (0 : H)
  let χ : ℂ → ℂ := fun z => ⟪v0, σ (z • 1) v0⟫_ℂ / ⟪v0, v0⟫_ℂ
  have hvv : ⟪v0, v0⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv0
  have hχ : ∀ z : ℂ, ‖z‖ = 1 → σ (z • 1) = χ z • (1 : H →L[ℂ] H) := by
    intro z hz
    obtain ⟨c, hc'⟩ := hscal z hz
    have : χ z = c := by
      simp only [χ, hc', ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
        inner_smul_right]
      field_simp
    rw [this, hc']
  have hχv : ∀ z : ℂ, ‖z‖ = 1 → σ (z • 1) v0 = χ z • v0 := by
    intro z hz; rw [hχ z hz]; rfl
  have hnorm : ∀ z : ℂ, ‖z‖ = 1 → ‖χ z‖ = 1 := by
    intro z hz
    have h := hiso _ (smul_one_mem ε hz) v0
    rw [hχv z hz, norm_smul] at h
    have hp : 0 < ‖v0‖ := norm_pos_iff.mpr hv0
    nlinarith [h]
  have hne : ∀ w : Circle, χ w ≠ 0 := by
    intro w h0
    have := hnorm w (Circle.norm_coe _)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hcontχ : Continuous fun w : Circle => χ w := by
    have hc1 : Continuous fun w : Circle => σ ((w : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) v0 :=
      (hcont v0).comp_continuous (by fun_prop) (fun w => smul_one_mem ε (Circle.norm_coe _))
    exact (continuous_const.inner hc1).div_const _
  let χU : Circle →ₜ* ℂˣ :=
    { toFun := fun w => Units.mk0 (χ w) (hne w)
      map_one' := by
        apply Units.ext
        simp only [Units.val_mk0, Units.val_one, Circle.coe_one, χ, one_smul, h1,
          ContinuousLinearMap.one_apply]
        exact div_self hvv
      map_mul' := by
        intro a b
        apply Units.ext
        simp only [Units.val_mk0, Units.val_mul]
        have ha := smul_one_mem ε (z := (a : ℂ)) (Circle.norm_coe _)
        have hb := smul_one_mem ε (z := (b : ℂ)) (Circle.norm_coe _)
        have hab : σ (((a * b : Circle) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) v0
            = (χ a * χ b) • v0 := by
          rw [Circle.coe_mul, show ((a : ℂ) * b) • (1 : Matrix (Fin n) (Fin n) ℂ) =
            ((a : ℂ) • 1) * ((b : ℂ) • 1) by rw [smul_mul_smul_comm, Matrix.one_mul], hmul _ ha _ hb,
            ContinuousLinearMap.comp_apply, hχv _ (Circle.norm_coe b), map_smul, hχv _ (Circle.norm_coe a),
            smul_smul, mul_comm]
        rw [hχv _ (Circle.norm_coe (a * b))] at hab
        exact smul_left_injective ℂ hv0 hab
      continuous_toFun := by
        rw [Units.continuous_iff]
        refine ⟨hcontχ, ?_⟩
        simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
        exact hcontχ.inv₀ hne }
  obtain ⟨m, hm, -⟩ := GroundTheory.Global.existsUnique_circle_zpow χU
  refine ⟨m, fun z hz g hg => ?_⟩
  have hz1 := smul_one_mem ε hz
  have hw : ((Circle.exp (Complex.arg z) : Circle) : ℂ) = z := by
    rw [Circle.coe_exp]
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this; simpa using this
  have hχz : χ z = z ^ m := by
    have : χ ((Circle.exp (Complex.arg z) : Circle) : ℂ) = ((Circle.exp (Complex.arg z) : Circle) : ℂ) ^ m :=
      hm (Circle.exp (Complex.arg z))
    rwa [hw] at this
  rw [show z • g = (z • (1 : Matrix (Fin n) (Fin n) ℂ)) * g by rw [smul_mul_assoc, Matrix.one_mul],
    hmul _ hz1 _ hg.1, hχ z hz, hχz]
  ext v
  rfl
end GlobalTheory.CentralChar
