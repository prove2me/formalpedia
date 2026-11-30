-- Prove2me | solution 1 for GlobalTheory.LatticeIndex.detSet_La
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:40:54.781742+00:00
-- url     : https://prove2.me/submissions/a471c945-0965-4b45-8c5c-1a3595a4abc8

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
import Theorems.hex_14.hex_70.Thm_GlobalTheory_LatticeIndex_det_cols
import Theorems.hex_d0.hex_ce.Thm_GlobalTheory_LatticeIndex_det_std
import Theorems.hex_3d.hex_fb.Thm_GlobalTheory_LatticeIndex_single_std
import Theorems.hex_ff.hex_8e.Thm_GlobalTheory_LatticeIndex_det_single
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E] {Λ : GenLat E n} {N ℓ : ℕ} (A : Adapt Λ N ℓ)
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation E Γ) (hw : ∀ r : 𝓞 E, w (algebraMap (𝓞 E) E r) ≤ 1)
include hw
namespace GlobalTheory.LatticeIndex
theorem _root_.solution (h1 : w (A.k : E) = 1) :
    w A.ga.det ≠ 0 ∧ (∀ y ∈ detSet Λ.La, w y ≤ (w A.ga.det)⁻¹) ∧ ∃ y ∈ detSet Λ.La, w y = (w A.ga.det)⁻¹ := by
  have hD : A.ga.det ≠ 0 := by
    have h1 : (Matrix.of fun i b => IsCMField.complexConj E (A.ga b i)) * A.ga = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [A.unitary i j, Matrix.one_apply]
    intro h0
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  have hwD : w A.ga.det ≠ 0 := (Valuation.ne_zero_iff w).mpr hD
  refine ⟨hwD, ?_, ?_⟩
  · rintro y ⟨v, hv, rfl⟩
    have hu : ∀ i, A.ga.mulVec ((A.k : E) • v i) ∈ stdLat E n := fun i => by
      rw [Matrix.mulVec_smul]
      exact A.into (v i) (hv i)
    have hc := det_cols (m := A.ga) (a := (1 : E)) (v := fun i => A.ga.mulVec ((A.k : E) • v i))
      (u := fun i => (A.k : E) • v i) (fun i => one_smul _ _)
    obtain ⟨r, hr⟩ := det_std (E := E) hu
    have hsm : Matrix.det (Matrix.of fun i j => ((A.k : E) • v j) i) =
        (A.k : E) ^ n * Matrix.det (Matrix.of fun i j => v j i) := by
      have : (Matrix.of fun i j => ((A.k : E) • v j) i) = (A.k : E) • Matrix.of fun i j => v j i := by
        ext
        simp
      rw [this, Matrix.det_smul, Fintype.card_fin]
    rw [hsm, one_pow, one_mul, ← hr] at hc
    have key := congrArg w hc
    rw [map_mul, map_mul, map_pow, h1, one_pow, one_mul] at key
    have hb := hw r
    rw [key] at hb
    calc w _ = (w A.ga.det)⁻¹ * (w A.ga.det * w (Matrix.det (Matrix.of fun i j => v j i))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hwD, one_mul]
      _ ≤ (w A.ga.det)⁻¹ * 1 := mul_le_mul' le_rfl hb
      _ = _ := mul_one _
  · choose u hu hku using fun j => A.onto _ (single_std (E := E) (n := n) j)
    refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
    have hc := det_cols (m := A.ga) (a := (A.k : E)) (v := fun j => (Pi.single j 1 : Fin n → E)) (u := u) hku
    rw [det_single, mul_one] at hc
    have key := congrArg w hc
    rw [map_pow, h1, one_pow, map_mul] at key
    exact eq_inv_of_mul_eq_one_right key.symm
end GlobalTheory.LatticeIndex
