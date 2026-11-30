-- Prove2me | solution 1 for GlobalTheory.OmegaSplit.omega_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:35:06.703061+00:00
-- url     : https://prove2.me/submissions/641b4f57-742a-4c86-a053-d84e01929946

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_56.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryLieVolumeBallSplitBasisVector
import Theorems.hex_ea.hex_43.Thm_GlobalTheory_OmegaSplit_mp_interchange
import Theorems.hex_0d.hex_f3.Thm_GlobalTheory_OmegaSplit_mp_diag
import Theorems.hex_10.hex_f0.Thm_GlobalTheory_OmegaSplit_mp_colrow
import Theorems.hex_25.hex_97.Thm_GlobalTheory_OmegaSplit_exists_assemble
import Theorems.hex_7f.hex_d7.Thm_GlobalTheory_OmegaSplit_norm_sg
import Theorems.hex_1f.hex_43.Thm_GlobalTheory_OmegaSplit_diag_eq
import Theorems.hex_e4.hex_c6.Thm_GlobalTheory_OmegaSplit_row_eq
import Theorems.hex_70.hex_13.Thm_GlobalTheory_OmegaSplit_coord_injective
import Theorems.hex_00.hex_77.Thm_GlobalTheory_OmegaSplit_coord_surjective
import Theorems.hex_b1.hex_81.Thm_GlobalTheory_OmegaSplit_matrixEntryAbsSum_unitaryLie_coordinates_split
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_11.hex_70.Thm_GlobalTheory_CompactDualQuot_continuous_matrixEntryAbsSum
import Theorems.hex_99.hex_78.Thm_GlobalTheory_CompactDualUnique_isOmegaLeb_unique
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.OmegaSplit
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.OmegaSplit
theorem _root_.solution : ∀ (P Q P' Q' : ℕ) (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q)), SignCompat e → ∀ (lam : Measure (lieU P Q)) (lam' : Measure (lieU P' Q')), IsOmegaLeb lam → IsOmegaLeb lam' → ∀ r : ℝ, lam (ballU P Q r) = (2 : ℝ≥0∞) ^ (P' + Q') * ((volume : Measure (ℝ × Sp P' Q')).prod lam') {p | tanGauge p.1 + l1 (p.2 : Matrix (Fin P' ⊕ Fin Q') (Fin P' ⊕ Fin Q') ℂ) < r} := by
  intro P Q P' Q' e he lam lam' hl hl' r
  have : BorelSpace (lieU P Q) := ⟨rfl⟩
  have : BorelSpace (lieU P' Q') := ⟨rfl⟩
  have : SecondCountableTopology (Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ) :=
    inferInstanceAs (SecondCountableTopology ((Fin P ⊕ Fin Q) → (Fin P ⊕ Fin Q) → ℂ))
  have : SecondCountableTopology (Matrix (Fin P' ⊕ Fin Q') (Fin P' ⊕ Fin Q') ℂ) :=
    inferInstanceAs (SecondCountableTopology ((Fin P' ⊕ Fin Q') → (Fin P' ⊕ Fin Q') → ℂ))
  have : SecondCountableTopology (lieU P Q) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology (lieU P' Q') := TopologicalSpace.Subtype.secondCountableTopology _
  have : LocallyCompactSpace (lieU P Q) := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ _
  have : LocallyCompactSpace (lieU P' Q') := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ _
  obtain ⟨h1, h2⟩ := hl'
  let D : lieU P Q ≃L[ℝ] (ℝ × Sp P' Q') × lieU P' Q' :=
    (LinearEquiv.ofBijective (coord e he)
      ⟨coord_injective e he, coord_surjective e he⟩).toContinuousLinearEquiv
  have hD : ∀ X, D X = coord e he X := fun _ => rfl
  have hn : Fintype.card (Fin P' ⊕ Fin Q') = P' + Q' := by simp
  let μ : Measure (Sp P' Q') := (2 : ℝ≥0∞) ^ Fintype.card (Fin P' ⊕ Fin Q') • volume
  have : μ.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul _ (by simp) (by finiteness)
  let ν : Measure ((ℝ × Sp P' Q') × lieU P' Q') := ((volume : Measure ℝ).prod μ).prod lam'
  have : ((volume : Measure ℝ).prod μ).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : ν.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hc : ∀ A B : ℕ, Continuous (fun ab : lieU A B × lieU A B =>
      entries ((ab.1 : Matrix (Fin A ⊕ Fin B) (Fin A ⊕ Fin B) ℂ) +
        Complex.I • (ab.2 : Matrix (Fin A ⊕ Fin B) (Fin A ⊕ Fin B) ℂ))) := by
    intro A B
    refine continuous_pi fun ij => ?_
    exact ((continuous_subtype_val.comp continuous_fst).add
      ((continuous_subtype_val.comp continuous_snd).const_smul Complex.I)).matrix_elem ij.1 ij.2
  have hm : Measurable D.symm := D.symm.continuous.measurable
  have hω : IsOmegaLeb (ν.map D.symm) := by
    refine ⟨D.symm.isAddHaarMeasure_map ν, ?_⟩
    obtain ⟨f, hf, hf'⟩ := exists_assemble e
    have m1 := mp_interchange ((volume : Measure ℝ).prod μ) lam' ((volume : Measure ℝ).prod μ) lam'
    have m2 := mp_interchange (volume : Measure ℝ) μ (volume : Measure ℝ) μ
    have m3 := mp_colrow (fun b => -((sg (e none) : ℂ) * sg (e (some b))))
      (fun b => by rw [norm_neg, norm_mul, norm_sg, norm_sg, mul_one])
    have m4 : MeasurePreserving _ (lam'.prod lam') volume := ⟨(hc P' Q').measurable, h2⟩
    have m5 := hf.comp ((((mp_diag.prod m3).comp m2).prod m4).comp m1)
    rw [Measure.map_prod_map _ _ hm hm, Measure.map_map (hc P Q).measurable (hm.prodMap hm),
      ← m5.map_eq]
    congr 1
    funext ⟨x, y⟩ ⟨i, j⟩
    obtain ⟨X, rfl⟩ := D.surjective x
    obtain ⟨Y, rfl⟩ := D.surjective y
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    simp only [Function.comp_apply, Prod.map_apply, ContinuousLinearEquiv.symm_apply_apply]
    change X.val (e i) (e j) + Complex.I * Y.val (e i) (e j) = _
    rcases i with _ | i <;> rcases j with _ | j
    · rw [(hf' _).1, diag_eq X, diag_eq Y]; rfl
    · rw [(hf' _).2.2.1, row_eq e X, row_eq e Y]; rfl
    · rw [(hf' _).2.1]; rfl
    · rw [(hf' _).2.2.2]; rfl
  have hopen : IsOpen (ballU P Q r) :=
    isOpen_lt (continuous_matrixEntryAbsSum.comp continuous_subtype_val) continuous_const
  rw [GlobalTheory.CompactDualUnique.isOmegaLeb_unique hl hω, Measure.map_apply hm hopen.measurableSet]
  have hset : D.symm ⁻¹' ballU P Q r = {p | tanGauge p.1 +
      l1 (p.2 : Matrix (Fin P' ⊕ Fin Q') (Fin P' ⊕ Fin Q') ℂ) < r} := by
    ext p
    obtain ⟨X, rfl⟩ := D.surjective p
    rw [Set.mem_preimage, D.symm_apply_apply]
    change l1 X.val < r ↔ _
    rw [matrixEntryAbsSum_unitaryLie_coordinates_split e he]
    rfl
  rw [hset]
  simp only [ν, μ, hn]
  rw [Measure.prod_smul_right, Measure.prod_smul_left, Measure.smul_apply, smul_eq_mul]
  rfl
end GlobalTheory.OmegaSplit
