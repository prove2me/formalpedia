-- Prove2me | solution 1 for PI.OmLocU.Orb.extOrth_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:34:41.570654+00:00
-- url     : https://prove2.me/submissions/8ae0ca68-229c-49a3-8d4c-12ffe6dde502

import Mathlib
import Definitions.hex_8a.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ProdEta
import Definitions.hex_16.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OrbAllOfOrthoB
import Theorems.hex_17.hex_a1.Thm_PI_OmLocU_Orb_split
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
open PI PI.OmLocU PI.OmLocU.Orb
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU.Orb
theorem _root_.solution (a : ℕ) (Y : TupV (E := E) v n a) (hS : OSub (E := E) v) (hM : OSmul v Λ)
    (hO : OrthoB σ J ψ v Λ a Y) : ExtOrth σ J ψ v Λ a Y := by
  intro h hG X hX hXY
  obtain ⟨e, hePerp, heX, hee, hspan⟩ := hO h hG X hX hXY
  have hM' := hM hG.2.1
  have hsd : IsSDLoc σ J v Λ := hG.2.2.1
  obtain ⟨w, hw0, -, hw⟩ := hG.2.2.2.2.2.2
  rw [← hXY] at hw
  let Z : Fin n → Fin n → Fv F v ⊗[F] E := fun p => Sum.elim X e ((eSp h).symm p)
  have hsum : ∀ c : Fin n → Fv F v ⊗[F] E, ∑ p, c p • Z p =
      ∑ i, c (eSp h (Sum.inl i)) • X i + ∑ j, c (eSp h (Sum.inr j)) • e j := by
    intro c
    rw [← (eSp h).sum_comp, Fintype.sum_sum_type]
    simp [Z]
  refine ⟨Z, ?_, fun i => by simp [Z], ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨c, hcO, hperp⟩ := split σ J v Λ hS hM' hsd X hX w hw0 hw x hx
      obtain ⟨d, hdO, hd⟩ := hspan _ hperp
      refine ⟨fun p => Sum.elim c d ((eSp h).symm p), fun p => ?_, ?_⟩
      · show Sum.elim c d ((eSp h).symm p) ∈ OEv (E := E) v
        generalize (eSp h).symm p = s
        rcases s with i | j
        · exact hcO i
        · exact hdO j
      · rw [hsum]
        simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
        rw [← hd]
        abel
    · rintro ⟨c, hcO, rfl⟩
      refine Submodule.sum_mem _ fun p _ => hM' _ (hcO p) _ ?_
      show Sum.elim X e ((eSp h).symm p) ∈ latLoc (E := E) v Λ
      generalize (eSp h).symm p = s
      rcases s with i | j
      · exact hX i
      · exact (hePerp j).1
  · ext p q
    show hR (Fv F v) σ J (Sum.elim X e ((eSp h).symm p)) (Sum.elim X e ((eSp h).symm q)) =
      Matrix.fromBlocks (gramR (Fv F v) σ J Y) 0 0 1 ((eSp h).symm p) ((eSp h).symm q)
    generalize (eSp h).symm p = s
    generalize (eSp h).symm q = t
    rcases s with i | i <;> rcases t with j | j
    · simp only [Sum.elim_inl, fromBlocks_apply₁₁, ← hXY]
      rfl
    · simp only [Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₂]
      exact (hePerp j).2 i
    · simp only [Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₂₁]
      exact heX j i
    · simp only [Sum.elim_inr, fromBlocks_apply₂₂]
      exact congrFun (congrFun hee i) j
end PI.OmLocU.Orb
