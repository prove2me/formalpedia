-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgKeyTransfer.word_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:03:57.489082+00:00
-- url     : https://prove2.me/submissions/b7d77a9b-6e65-4568-a42f-0550463594d9

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_b5.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_Transfer
import Definitions.hex_a1.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferStatement
import Theorems.hex_8b.hex_db.Thm_GlobalTheory_CompanionTheory_RgKeyTransfer_lWord_clm
import Theorems.hex_98.hex_b2.Thm_GlobalTheory_CompanionTheory_RgKeyTransfer_eword_local
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e0.hex_69.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_S7_op_mul__7e3bdcacc26a
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_cc.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_S7_IdA_continuous_P
import Theorems.hex_c9.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InfKA_continuous_P
import Theorems.hex_44.hex_5f.Thm_ReciprocityTheory_ChartRestriction_DS_S7_Ps1_continuous_P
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
open Finset MeasureTheory Matrix Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgKeyTransfer
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.Lap.LemK PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}
namespace GlobalTheory.CompanionTheory.RgKeyTransfer
theorem _root_.solution [CompactSpace (KG ε)] (T : KType ε Λ) (μ : Fin n → ℤ)
    {U W : Set (Matrix (Fin n) (Fin n) ℂ)} {k₀ : KG ε} (hU : IsOpen U) (hW : IsOpen W)
    (hword : ∀ D : List (Matrix (Fin n) (Fin n) ℂ),
        DifferentiableOn ℂ (lWord D (psM T μ)) U ∧
        (∀ z ∈ U, Continuous fun k : KG ε => lWord (adW ε k D) (PhiM μ) (toMK k⁻¹ * z * toMK k)) ∧
        ∀ z ∈ U, lWord D (psM T μ) z =
          ((Module.finrank ℂ T.V : ℂ) / ((muK ε Set.univ).toReal : ℂ)) •
            ∫ k, lWord (adW ε k D) (PhiM μ) (toMK k⁻¹ * z * toMK k) • (T.op k * projW T * T.op k⁻¹) ∂(muK ε))
    (hWU : ∀ g ∈ W, IsUnit g ∧ g⁻¹ * toMK k₀ ∈ U)
    (hloc : ∀ g ∈ W, inUJ ε g → PsiM T μ g = T.op k₀ * psM T μ (g⁻¹ * toMK k₀))
    (v : T.V) (L : List (Fin n × Fin n)) {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ W) (hgu : inUJ ε g) :
    Formalism.REAL.Eword ε L (fun h => inner ℂ T.w (PsiM T μ h v)) g =
      ((Module.finrank ℂ T.V : ℂ) / ((muK ε Set.univ).toReal : ℂ)) *
        ∫ k, lWord (adW ε k ((L.map fun p => Matrix.single p.1 p.2 (1 : ℂ)).map Neg.neg)) (PhiM μ)
            (toMK k⁻¹ * (g⁻¹ * toMK k₀) * toMK k) *
          (inner ℂ T.w (T.op k⁻¹ v) * inner ℂ T.w (T.op (k₀ * k) T.w)) ∂(muK ε) := by
  have : IsFiniteMeasureOnCompacts (muK ε) := by unfold muK; infer_instance
  let ℓ : (T.V →L[ℂ] T.V) →L[ℂ] ℂ :=
    (innerSL ℂ T.w).comp ((T.op k₀).comp (ContinuousLinearMap.apply ℂ T.V v))
  have hEq := fun D => lWord_clm ℓ hU (fun D => (hword D).1) D
  have hdiff : ∀ D, DifferentiableOn ℂ (lWord D fun y => ℓ (psM T μ y)) U := fun D =>
    (ℓ.differentiable.comp_differentiableOn (hword D).1).congr (hEq D)
  have hz : g⁻¹ * toMK k₀ ∈ U := (hWU g hg).2
  have hf : ∀ h ∈ W, inUJ ε h → inner ℂ T.w (PsiM T μ h v) = ℓ (psM T μ (h⁻¹ * toMK k₀)) :=
    fun h hh hhu => by rw [hloc h hh hhu]; rfl
  set D := (L.map fun p => Matrix.single p.1 p.2 (1 : ℂ)).map Neg.neg with hDdef
  have hA : Continuous fun k : KG ε => T.op k * projW T * T.op k⁻¹ := Ps1.continuous_P T
  have hint : Integrable (fun k : KG ε => lWord (adW ε k D) (PhiM μ) (toMK k⁻¹ * (g⁻¹ * toMK k₀) * toMK k) •
      (T.op k * projW T * T.op k⁻¹)) (muK ε) :=
    integrableOn_univ.mp ((((hword D).2.1 _ hz).smul hA).continuousOn.integrableOn_compact isCompact_univ)
  rw [eword_local ε hU hW hdiff (fun h hh => (hWU h hh).2) hf L g hg hgu, hEq D hz]
  show ℓ (lWord D (psM T μ) (g⁻¹ * toMK k₀)) = _
  rw [(hword D).2.2 _ hz, map_smul, smul_eq_mul, ← ContinuousLinearMap.integral_comp_comm ℓ hint]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  show ℓ (_ • _) = _
  rw [map_smul, smul_eq_mul]
  congr 1
  show inner ℂ T.w (T.op k₀ ((T.op k * projW T * T.op k⁻¹) v)) = _
  have hAv : (T.op k * projW T * T.op k⁻¹) v = inner ℂ T.w (T.op k⁻¹ v) • T.op k T.w := by
    simp only [ContinuousLinearMap.mul_apply, projW, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, map_smul]
  rw [hAv, map_smul, inner_smul_right, op_mul']
  rfl
end GlobalTheory.CompanionTheory.RgKeyTransfer
