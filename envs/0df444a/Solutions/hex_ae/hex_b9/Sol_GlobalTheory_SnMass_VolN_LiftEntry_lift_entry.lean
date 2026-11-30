-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.LiftEntry.lift_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:26:32.226515+00:00
-- url     : https://prove2.me/submissions/aa9375c9-6dfd-45a3-b97a-4e5ad44bc314

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ac.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowEmbeddingMemIntegralOrthogonalGroupStatement
import Definitions.hex_09.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowIsometryEntriesInModelCoordinatesStatement
import Definitions.hex_7c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralUnipotentLiftEntry
import Theorems.hex_3f.hex_10.Thm_GlobalTheory_SnMass_VolN_LiftEntry_eI_inj
import Theorems.hex_1f.hex_60.Thm_GlobalTheory_SnMass_VolN_LiftEntry_eI_ne_esI
import Theorems.hex_27.hex_b9.Thm_GlobalTheory_SnMass_VolN_LiftEntry_eI_ne_wI
import Theorems.hex_03.hex_22.Thm_GlobalTheory_SnMass_VolN_LiftEntry_herm_single
import Theorems.hex_cb.hex_76.Thm_GlobalTheory_SnMass_VolN_LiftEntry_wI_ne_eI
import Theorems.hex_b8.hex_98.Thm_GlobalTheory_SnMass_VolN_LiftEntry_esI_ne_eI
import Theorems.hex_17.hex_cf.Thm_GlobalTheory_SnMass_VolN_LiftEntry_form_smul_left
import Theorems.hex_77.hex_d5.Thm_GlobalTheory_SnMass_VolN_LiftEntry_form_smul_right
import Theorems.hex_f7.hex_8f.Thm_GlobalTheory_SnMass_VolN_LiftEntry_form_col
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d4.hex_ec.Thm_GlobalTheory_SnMass_FrameDual_Stab_inv
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_SnMass_FrameDual_Stab_mul
import Theorems.hex_30.hex_8e.Thm_GlobalTheory_SnMass_FrameDual_dInv_ne_zero
import Theorems.hex_37.hex_a1.Thm_GlobalTheory_SnMass_FrameDual_frameDualTupleIdeals_natAdd
import Theorems.hex_40.hex_f5.Thm_GlobalTheory_SnMass_FrameDual_stab_dInv
import Theorems.hex_55.hex_83.Thm_GlobalTheory_SnMass_VolN_RowIso_form_smul_left
import Theorems.hex_c0.hex_52.Thm_GlobalTheory_SnMass_VolN_RowIso_form_smul_right
import Theorems.hex_cf.hex_9e.Thm_GlobalTheory_T_rowE_mem_GN_of_form_add_trace_eq_zero
import Theorems.hex_17.hex_5f.Thm_GlobalTheory_T_rowIsometry_entries_in_modelCoordinates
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.LiftEntry
namespace GlobalTheory.SnMass.VolN.LiftEntry
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (k r : ℕ) (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E) (Λ : Submodule (𝓞 E) (Fin (2 * r + k + 1) → E)) (P : Matrix (Fin (2 * r + k + 1)) (Fin (r + 1)) E) (f : Matrix (Fin (2 * r + k + 1)) (Fin r) E) (T : F) (A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (s : Fin r → ℝ), IsVolData σ J Λ P f T A s → ∀ (p : UTr r) (l : InfinitePlace E → ℂ), l ∈ ideLat (dInv E (r - p.1.1.val) * (dInv E (r - p.1.2.val))⁻¹) (s p.1.1 / s p.1.2) → ∃ γ ∈ GN (σ : E →+* E) J Λ P, (∀ w, cM k r (.inl p) (Matrix.of.symm (gM A γ w)) = l w) ∧ ∀ β : Bk r, β ≠ (.inl p) → degB r β ≤ degB r (.inl p) → ∀ w, cM k r β (Matrix.of.symm (gM A γ w)) = 0 := by
  intro F E _ _ _ _ _ σ k r J Λ P f T A s hV p l hl
  have hV' := hV
  obtain ⟨hcm, -, -, -, -, hdu, htup, -, hs, had⟩ := hV'
  have hi : ∀ x, (σ : E →+* E) ((σ : E →+* E) x) = x := fun x => by
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    apply τ.injective
    change τ (σ (σ x)) = _
    rw [hcm.2.2.2, hcm.2.2.2, star_star]
  obtain ⟨u, hu, hlu⟩ := hl
  obtain ⟨⟨a, b⟩, hab⟩ := p
  simp only at hu hlu hab ⊢
  set y : Fin (2 * r + k + 1) → E := (-(σ u)) • fun i => f i b with hy
  refine ⟨rowE (σ : E →+* E) J (fun i => P i a.castSucc) y 0, ?_, ?_⟩
  · refine GlobalTheory.T.rowE_mem_GN_of_form_add_trace_eq_zero F E σ k r J Λ P f T A s hV a y 0 (fun c hc => ?_) ?_ (fun c hc => ?_)
      (FractionalIdeal.zero_mem _)
    · rw [hy, form_smul_left, form_col, hdu.1]
      have : c.castSucc ≠ b.castSucc := fun h => absurd (Fin.castSucc_injective _ h ▸ hc) (not_le.2 hab)
      simp [this]
    · rw [hy, form_smul_left, form_smul_right, form_col, hdu.2]
      simp
    · have hsu : (σ : E →+* E) u ∈ dInv E (r - a.val) * (dInv E (r - b.val))⁻¹ :=
        (GlobalTheory.SnMass.FrameDual.Stab.mul (GlobalTheory.SnMass.FrameDual.stab_dInv hi _)
          ((GlobalTheory.SnMass.FrameDual.stab_dInv hi _).inv hi (GlobalTheory.SnMass.FrameDual.dInv_ne_zero _))) u hu
      have hm : c * σ u ∈ (dInv E (r - b.val))⁻¹ := by
        have := FractionalIdeal.mul_mem_mul hc hsu
        rwa [← mul_assoc, inv_mul_cancel₀ (GlobalTheory.SnMass.FrameDual.dInv_ne_zero _), one_mul] at this
      have e : c • y = (-(c * σ u)) • fun i => sideM P f i (Fin.natAdd (r + 1) b) := by
        ext i; simp [hy, sideM, mul_comm, mul_left_comm]
      rw [e]
      refine htup (Submodule.subset_span ⟨Fin.natAdd (r + 1) b, -(c * σ u), ?_, rfl⟩)
      rw [GlobalTheory.SnMass.FrameDual.frameDualTupleIdeals_natAdd]
      exact Submodule.neg_mem _ hm
  · have hv : ∀ w : InfinitePlace E, (A w).mulVec (fun l => w.embedding (y l)) =
        (-(star (w.embedding u)) * ((s b)⁻¹ : ℂ)) • bvec (esI k r b) := by
      intro w
      have e : (fun l => w.embedding (y l)) = (-(w.embedding (σ u))) • fun l => w.embedding (f l b) := by
        ext l; simp [hy]
      rw [e, mulVec_smul, (had w b).2, smul_smul, hcm.2.2.2]
    have key : ∀ (w : InfinitePlace E) (a' : Fin r) (j : Fin (2 * r + k + 1)),
        gM A (rowE (σ : E →+* E) J (fun i => P i a.castSucc) y 0) w (eI k r a') j =
          (if eI k r a' = j then 1 else 0) - (if a' = a ∧ j = eI k r b then
            (s a : ℂ) * star (-(star (w.embedding u)) * ((s b)⁻¹ : ℂ)) else 0) := by
      intro w a' j
      rw [GlobalTheory.T.rowIsometry_entries_in_modelCoordinates F E σ k r J Λ P f T A s hV a y 0 w, hv w, herm_single]
      simp [bvec, Pi.single_apply, eI_ne_esI, eI_inj, ite_and]
    refine ⟨fun w => ?_, fun β hβ _ w => ?_⟩
    · change gM A _ w (eI k r a) (eI k r b) = l w
      rw [key, hlu]
      simp only [eI_inj, hab.ne, if_false, true_and, if_true, zero_sub]
      push_cast
      simp only [star_mul', star_neg, star_star, Complex.star_def, Complex.conj_ofReal, map_inv₀, Complex.conj_conj]
      ring
    · rcases β with ⟨⟨a', b'⟩, hab'⟩ | a' | ⟨⟨a', b'⟩, hab'⟩ | a'
      · change gM A _ w (eI k r a') (eI k r b') = 0
        rw [key]
        have hne : ¬ (a' = a ∧ eI k r b' = eI k r b) := by
          rintro ⟨rfl, h⟩
          obtain rfl := eI_inj.1 h
          exact hβ rfl
        have hne' : a' ≠ b' := ne_of_lt hab'
        rw [if_neg hne, if_neg (fun h => hne' (eI_inj.1 h)), sub_zero]
      · change (fun j => gM A _ w (eI k r a') (wI k r j)) = (0 : Fin (k + 1) → ℂ)
        funext j
        rw [key]
        simp [eI_ne_wI, wI_ne_eI]
      · change gM A _ w (eI k r a') (esI k r b') = 0
        rw [key]
        simp [eI_ne_esI, esI_ne_eI]
      · change (gM A _ w (eI k r a') (esI k r a')).im = 0
        rw [key]
        simp [eI_ne_esI, esI_ne_eI]
end GlobalTheory.SnMass.VolN.LiftEntry
