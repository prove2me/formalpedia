-- Prove2me | solution 1 for GlobalTheory.FockAlg.MinFirst.hw_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:42:01.543956+00:00
-- url     : https://prove2.me/submissions/25cabb17-e3ac-4be1-ba0e-826e4fe8d301

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_4a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDegreeLeOfHomogeneousFockWeightVector
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
import Definitions.hex_57.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStableStatement
import Definitions.hex_b8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructureStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_43.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmEFormAndDegree
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_FockAlg_MinFirst_hw_map
import Theorems.hex_00.hex_02.Thm_GlobalTheory_FockAlg_MinFirst_kStable_inf
import Theorems.hex_7c.hex_dc.Thm_GlobalTheory_FockAlg_MinFirst_hw_lift
import Theorems.hex_96.hex_3f.Thm_GlobalTheory_FockAlg_MinFirst_hw_sup
import Theorems.hex_d9.hex_58.Thm_GlobalTheory_FockAlg_MinFirst_hw_span
import Theorems.hex_8e.hex_8c.Thm_GlobalTheory_FockAlg_MinFirst_homog_fd
import Theorems.hex_4e.hex_5d.Thm_GlobalTheory_FockAlg_MinFirst_kStable_homog
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FockAlg_MinFirst_comp_omAct
import Theorems.hex_77.hex_87.Thm_GlobalTheory_FockAlg_MinFirst_mem_of_comp
import Theorems.hex_43.hex_6d.Thm_GlobalTheory_FockAlg_MinFirst_top_mem
import Theorems.hex_3d.hex_65.Thm_GlobalTheory_FockAlg_MinFirst_comp_comm
import Theorems.hex_68.hex_c5.Thm_GlobalTheory_FockAlg_MinFirst_plusPart_homog
import Theorems.hex_bc.hex_5d.Thm_GlobalTheory_FockAlg_MinFirst_minusPart_low
import Theorems.hex_9d.hex_80.Thm_GlobalTheory_FockAlg_MinFirst_kLie1
import Theorems.hex_c9.hex_9a.Thm_GlobalTheory_FockAlg_MinFirst_wts1
import Theorems.hex_f9.hex_09.Thm_GlobalTheory_FockAlg_MinFirst_fockAct1_fockAct2_commute
import Theorems.hex_c3.hex_56.Thm_GlobalTheory_FockAlg_MinFirst_ofType_of_hw
import Theorems.hex_c7.hex_81.Thm_GlobalTheory_FockAlg_MinFirst_ker_stable1
import Theorems.hex_88.hex_f7.Thm_GlobalTheory_FockAlg_MinFirst_ker_stable2
import Theorems.hex_54.hex_e7.Thm_GlobalTheory_FockAlg_MinFirst_low_vanish
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_7f.hex_6a.Thm_GlobalTheory_FischerParts_fischer_parts
import Theorems.hex_7d.hex_b0.Thm_GlobalTheory_FockAlg_harmonic_homog_of_type
import Theorems.hex_ec.hex_f6.Thm_GlobalTheory_FockSeq_diag_apply
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_f8.hex_ef.Thm_GlobalTheory_JointHarm_length_negList
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_JointHarm_length_posList
import Theorems.hex_d2.hex_b4.Thm_GlobalTheory_T_fockHarmonics_graded_compactStable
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
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.FockSeq.diag_apply
attribute [local simp] GlobalTheory.JointHarm.length_negList
attribute [local simp] GlobalTheory.JointHarm.length_posList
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.MinFirst
variable {p q r s : ℕ} {M1 : GKMod p q} {M2 : GKMod r s}
  {f : Pol p q r s →ₗ[ℂ] TensorProduct ℂ M1.V M2.V}
namespace GlobalTheory.FockAlg.MinFirst
theorem _root_.solution (hI : Intw M1 M2 f) {μ : Ix p q → ℚ}
    (hmin : ∀ ν w, IsHW M1.act ν w → degW (cPair r s) μ ≤ degW (cPair r s) ν)
    (T : Submodule ℂ (Pol p q r s)) (hker : LinearMap.ker f ≤ T)
    (hst : ∀ Z, ∀ P ∈ T, fockAct2 p q r s Z P ∈ T)
    (hJ : ∀ P ∈ jointHarm p q r s, P ∈ hwSub (fockAct1 p q r s) μ → P ∈ T)
    {P : Pol p q r s} (hP : P ∈ hwSub (fockAct1 p q r s) μ) : P ∈ T := by
  have hcomp : ∀ e, ∀ P ∈ hwSub (fockAct1 p q r s) μ,
      homogeneousComponent e P ∈ hwSub (fockAct1 p q r s) μ := fun e P hP =>
    hw_map (homogeneousComponent e) (fun Z hZ v => comp_comm Z hZ e v) hP
  suffices H : ∀ d, ∀ P ∈ homog (Ix p q × Ix r s) d, P ∈ hwSub (fockAct1 p q r s) μ → P ∈ T from
    mem_of_comp T P fun e => H e _ (homogeneousComponent_mem e P) (hcomp e P hP)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro P hPd hP
  rcases lt_or_ge d 2 with h2 | h2
  · exact hJ P ⟨fun Z _ => minusPart_low _ h2 hPd, fun Z _ => minusPart_low _ h2 hPd⟩ hP
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h2
  rcases lt_trichotomy ((d + 2 : ℕ) : ℚ) (degW (cPair r s) μ) with h | h | h
  · exact hker (low_vanish hI hmin h hPd)
  ·
    obtain ⟨e1, s1, -, -⟩ := GlobalTheory.T.fockHarmonics_graded_compactStable p q r s _ (Or.inr (Or.inr rfl))
    have hlow : ∀ e, e < d + 2 → homog (Ix p q × Ix r s) e ≤ LinearMap.ker f := fun e he =>
      low_vanish hI hmin (h ▸ (by exact_mod_cast he))
    rw [(GlobalTheory.FischerParts.fischer_parts p q r s d).2.2] at hPd
    have hR : P ∈ LinearMap.ker f ⊔
        (homog (Ix p q × Ix r s) (d + 2) ⊓ Submodule.span ℂ (jointHarm p q r s)) := by
      rw [sup_comm]
      refine SetLike.le_def.1 (sup_le_sup_left (Submodule.span_le.2 ?_) _) hPd
      rintro R ⟨Q, hQ, ⟨Z, -, rfl⟩ | ⟨Z, -, rfl⟩⟩
      · rw [plusPart_homog _ hQ]
        exact top_mem _ _ _ (ker_stable1 hI Z (hlow d (by omega) hQ))
          (fun e he => hlow e he (homogeneousComponent_mem e _)) fun e he => comp_omAct _ he hQ
      · rw [plusPart_homog _ hQ]
        exact top_mem _ _ _ (ker_stable2 hI Z (hlow d (by omega) hQ))
          (fun e he => hlow e he (homogeneousComponent_mem e _)) fun e he => comp_omAct _ he hQ
    haveI := homog_fd (p := p) (q := q) (r := r) (s := s) (d + 2)
    obtain ⟨y, hy, z, hz, -, h1, rfl⟩ := hw_sup kLie1 wts1 inferInstance
      (fun Z _ P hP => ker_stable1 hI Z hP) (kStable_inf (kStable_homog (d + 2)) s1) hR hP
    exact T.add_mem (hker hy) (hJ z (e1 ▸ hz.2) h1)
  ·
    obtain ⟨e1, s1, -, -⟩ := GlobalTheory.T.fockHarmonics_graded_compactStable p q r s _ (Or.inl rfl)
    haveI := homog_fd (p := p) (q := q) (r := r) (s := s) (d + 2)
    haveI := homog_fd (p := p) (q := q) (r := r) (s := s) d
    rw [(GlobalTheory.FischerParts.fischer_parts p q r s d).2.1,
      ← Submodule.span_eq (homog (Ix p q × Ix r s) (d + 2) ⊓ Submodule.span ℂ (harm1 p q r s)),
      ← Submodule.span_union] at hPd
    refine hw_span kLie1 wts1 T _ ?_ hPd hP
    rintro x (hx | ⟨Q, hQ, Z, -, rfl⟩)
    · refine ⟨_, inferInstance, kStable_inf (kStable_homog (d + 2)) s1, fun y hy hh => ?_, hx⟩
      by_cases h0 : y = 0
      · rw [h0]; exact T.zero_mem
      obtain ⟨d', hd', hy'⟩ := (harmonic_homog_of_type p q r s).1 μ y h0 (ofType_of_hw hh)
        (e1 ▸ hy.2)
      have := IsHomogeneous.inj_right hy.1 hy' h0
      rw [← hd', this] at h
      exact absurd h (lt_irrefl _)
    · let g : Pol p q r s →ₗ[ℂ] Pol p q r s := homogeneousComponent (d + 2) ∘ₗ fockAct2 p q r s Z
      have hg : ∀ Y, IsKC Y → ∀ v, g (fockAct1 p q r s Y v) = fockAct1 p q r s Y (g v) := by
        intro Y hY v
        simp only [g, LinearMap.comp_apply]
        rw [fockAct1_fockAct2_commute, comp_comm Y hY]
      refine ⟨(homog (Ix p q × Ix r s) d).map g, inferInstance, ?_, ?_,
        ⟨Q, hQ, (plusPart_homog _ hQ).symm⟩⟩
      · rintro Y hY _ ⟨v, hv, rfl⟩
        exact ⟨_, kStable_homog d Y hY v hv, hg Y hY v⟩
      · rintro _ ⟨v, hv, rfl⟩ hh
        obtain ⟨u, hu, huh, e⟩ := hw_lift kLie1 wts1 g hg inferInstance (kStable_homog d) hv hh
        rw [← e]
        have hZu : fockAct2 p q r s Z u ∈ hwSub (fockAct1 p q r s) μ :=
          hw_map (fockAct2 p q r s Z) (fun Y _ v => fockAct1_fockAct2_commute Y Z v) huh
        exact top_mem T _ _ (hst Z u (ih d (by omega) u hu huh))
          (fun e he => ih e he _ (homogeneousComponent_mem e _) (hcomp e _ hZu))
          fun e he => comp_omAct _ he hu
end GlobalTheory.FockAlg.MinFirst
