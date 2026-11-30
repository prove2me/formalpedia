-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatEx.latExists_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:04:49.94925+00:00
-- url     : https://prove2.me/submissions/5571b417-11d0-46bf-9e80-a8c6cc51a2e2

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_6d.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExistsDefs
import Definitions.hex_8f.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExistsSat
import Definitions.hex_c3.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExistsDiff
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Definitions.hex_46.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_FrameReduction
import Definitions.hex_8b.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TameSurjectivity_RecUnram
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_fe.hex_20.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsVecOfHermRep
import Definitions.hex_24.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MassLand
import Definitions.hex_53.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExists
import Theorems.hex_12.hex_f0.Thm_Formalism_L2_SG_Pf_LatEx_hconj
import Theorems.hex_50.hex_b6.Thm_Formalism_L2_SG_Pf_LatEx_mem_latSpan
import Theorems.hex_bf.hex_06.Thm_Formalism_L2_SG_Pf_LatEx_latSpan_le
import Theorems.hex_0a.hex_b2.Thm_Formalism_L2_SG_Pf_LatEx_hfe_of
import Theorems.hex_7c.hex_78.Thm_Formalism_L2_SG_Pf_LatEx_decomp
import Theorems.hex_ac.hex_10.Thm_Formalism_L2_SG_Pf_LatEx_key_split
import Theorems.hex_fa.hex_31.Thm_Formalism_L2_SG_Pf_LatEx_orth_span_right
import Theorems.hex_d6.hex_74.Thm_Formalism_L2_SG_Pf_LatEx_iso_span
import Theorems.hex_d5.hex_fd.Thm_Formalism_L2_SG_Pf_LatEx_orth_pair
import Theorems.hex_ac.hex_2e.Thm_Formalism_L2_SG_Pf_LatEx_zero_of_dual
import Theorems.hex_b7.hex_e8.Thm_Formalism_L2_SG_Pf_LatEx_dualE
import Theorems.hex_57.hex_fc.Thm_Formalism_L2_SG_Pf_LatEx_dualF
import Theorems.hex_c5.hex_60.Thm_Formalism_L2_SG_Pf_LatEx_genFrame_holds
import Theorems.hex_bb.hex_99.Thm_Formalism_L2_SG_Pf_LatEx_hypRep_holds
import Theorems.hex_27.hex_79.Thm_Formalism_L2_SG_Pf_LatEx_locgen
import Theorems.hex_c7.hex_2a.Thm_Formalism_L2_SG_Pf_LatEx_exists_gen
import Theorems.hex_08.hex_cc.Thm_Formalism_L2_SG_Pf_LatEx_localization_latSpan
import Theorems.hex_72.hex_76.Thm_Formalism_L2_SG_Pf_LatEx_isoW_holds
import Theorems.hex_8b.hex_de.Thm_Formalism_L2_SG_Pf_LatEx_aa_gen_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_b2.hex_b2.Thm_PI_SRW_adjoint_action_reduction
import Theorems.hex_a9.hex_98.Thm_PI_SRW_mem_orth_iff
import Theorems.hex_22.hex_cc.Thm_PI_SRW_trace_reduction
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain Formalism.L2.SG.Saturated
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain Formalism.L2.SG.Saturated
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain Formalism.L2.SG.Saturated
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain Formalism.L2.SG.Saturated
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LatEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.SG.Pf.LatEx
theorem _root_.solution (hSB : SatBasis) (hPC : PrimesInClasses) (hDd : DdG D) :
    Formalism.L2.SG.SplitPrimeNormLemmas.LatExists D := by
  classical
  obtain ⟨w, hw0, hww, hwo⟩ := isoW_holds D
  let wf : Fin (D.R.rS + 1) → (VS D).V := Fin.snoc (α := fun _ => (VS D).V) D.sp.hypE w
  have hfe_hyp : ∀ j i, (VS D).hT (D.sp.hypF j) (D.sp.hypE i) = if j = i then 1 else 0 :=
    hfe_of D.sp.hyp_ef
  have hind : LinearIndependent D.host.E wf := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hc : ∀ j : Fin D.R.rS, g (Fin.castSucc j) = 0 := by
      intro j
      have h1 := congrArg ((VS D).hT (D.sp.hypF j)) hg
      rw [map_sum, map_zero, Fin.sum_univ_castSucc] at h1
      simp only [wf, map_smul, Fin.snoc_castSucc, Fin.snoc_last, (hwo j).2, hfe_hyp, smul_eq_mul, mul_zero,
        add_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
      exact h1
    have hl : g (Fin.last _) = 0 := by
      rw [Fin.sum_univ_castSucc] at hg
      simp only [wf, hc, zero_smul, Finset.sum_const_zero, zero_add, Fin.snoc_last] at hg
      exact (smul_eq_zero.1 hg).resolve_right hw0
    intro i
    exact Fin.lastCases hl (fun j => hc j) i
  have hsnoc_iso : ∀ i j, (VS D).hT (wf i) (wf j) = 0 := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp only [wf, Fin.snoc_last, Fin.snoc_castSucc]
    · exact hww
    · rw [← hconj, (hwo j).1, star_zero]
    · exact (hwo i).1
    · exact D.sp.hyp_ee i j
  have haa := PI.SRW.adjoint_action_reduction D
  obtain ⟨e', c, hind', hspan, hc0, hX⟩ :=
    hSB D.host.E (VS D) (VS D).L0 (VS D).standardTuple_isLattice D.R.rS wf hind (aaS D) (fun a => (haa a).1)
  have hmem : ∀ a, e' a ∈ Submodule.span D.host.E (Set.range wf) := fun a =>
    hspan ▸ Submodule.subset_span ⟨a, rfl⟩
  have he'iso : ∀ a b, (VS D).hT (e' a) (e' b) = 0 := fun a b => iso_span hsnoc_iso (hmem a) (hmem b)
  let cc : Fin (D.R.rS + 1) → FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E :=
    Fin.snoc (α := fun _ => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) (aaS D) c
  have hcc0 : ∀ a, cc a ≠ 0 := fun a =>
    Fin.lastCases (by simpa [cc] using hc0) (fun a => by simpa [cc] using (haa a).1) a
  have hX' : (VS D).L0 ⊓ (Submodule.span D.host.E (Set.range e')).restrictScalars (𝓞 D.host.E) =
      latSpan cc e' := by rw [hspan]; exact hX
  obtain ⟨f', hf'iso, he'f', hf'Λ⟩ := genFrame_holds D.host.E (VS D) (VS D).L0 (VS D).standardTuple_isLattice
    (VS D).baseLattice_isUnimodular (PI.SRW.trace_reduction D) _ e' cc hind' he'iso hcc0 hX'
  have hccΛ : ∀ a, ∀ x ∈ cc a, x • e' a ∈ (VS D).L0 := fun a x hx => by
    have h1 : x • e' a ∈ latSpan cc e' := Submodule.subset_span ⟨a, x, hx, rfl⟩
    rw [← hX'] at h1
    exact h1.1
  let eX : Fin D.R.rS → (VS D).V := fun a => e' (Fin.castSucc a)
  let fY : Fin D.R.rS → (VS D).V := fun a => f' (Fin.castSucc a)
  let el : (VS D).V := e' (Fin.last _)
  let fl : (VS D).V := f' (Fin.last _)
  have hee : ∀ a b, (VS D).hT (eX a) (eX b) = 0 := fun a b => he'iso _ _
  have hff : ∀ a b, (VS D).hT (fY a) (fY b) = 0 := fun a b => hf'iso _ _
  have hef : ∀ a b, (VS D).hT (eX a) (fY b) = if a = b then 1 else 0 := fun a b => by
    simp only [eX, fY, he'f', Fin.castSucc_inj]
  have hPe : ∀ a, ∀ x ∈ aaS D a, x • eX a ∈ (VS D).L0 := fun a x hx =>
    hccΛ (Fin.castSucc a) x (by simpa [cc] using hx)
  have hfΛ : ∀ a, ∀ y ∈ (VS D).L0, (VS D).hT (fY a) y ∈ aaS D a := fun a y hy => by
    simpa [cc] using hf'Λ (Fin.castSucc a) y hy
  have heΛ : ∀ a, ∀ y ∈ (VS D).L0, (VS D).hT (eX a) y ∈ (aaS D a)⁻¹ := fun a y hy =>
    dualE (VS D).baseLattice_isUnimodular (haa a).1 (haa a).2 (hPe a) hy
  have hQf : ∀ a, ∀ x ∈ (aaS D a)⁻¹, x • fY a ∈ (VS D).L0 := fun a x hx =>
    dualF (VS D).baseLattice_isUnimodular (haa a).1 (haa a).2 (hfΛ a) hx
  have hsplit := key_split (VS D).L0 eX fY (aaS D) (fun a => (aaS D a)⁻¹) hee hff hef hPe hQf hfΛ heΛ

  have hel_el : (VS D).hT el el = 0 := he'iso _ _
  have hfl_fl : (VS D).hT fl fl = 0 := hf'iso _ _
  have hel_fl : (VS D).hT el fl = 1 := by simp [el, fl, he'f']
  have hcel : ∀ x ∈ c, x • el ∈ (VS D).L0 := fun x hx => hccΛ (Fin.last _) x (by simpa [cc] using hx)
  have hflc : ∀ y ∈ (VS D).L0, (VS D).hT fl y ∈ c := fun y hy => by simpa [cc] using hf'Λ (Fin.last _) y hy
  have hl1 : ∀ a, (VS D).hT (eX a) el = 0 := fun a => he'iso _ _
  have hl2 : ∀ a, (VS D).hT (eX a) fl = 0 := fun a => by
    simp only [eX, fl, he'f']; rw [if_neg (Fin.castSucc_ne_last a)]
  have hl3 : ∀ a, (VS D).hT (fY a) el = 0 := fun a => by
    rw [← hconj]; simp only [fY, el, he'f']; rw [if_neg (Fin.castSucc_ne_last a).symm, star_zero]
  have hl4 : ∀ a, (VS D).hT (fY a) fl = 0 := fun a => hf'iso _ _

  have hz : ∀ u : D.what₂.Word, ∃ z : (VS D).V, z ∈ Submodule.span D.host.E {el, fl} ∧ z ∈ (VS D).L0 ∧
      (VS D).hT z z = -(((D.mem u).A.T : ℕ) : D.host.E) ∧
      ∀ γ : D.host.E, γ • z ∈ (VS D).L0 → ∃ o : 𝓞 D.host.E, (o : D.host.E) = γ := by
    intro u
    have hT0 : (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (D.mem u).A.T_prime.ne_zero
    obtain ⟨P, hPm, hpr, hTP, hα⟩ := hPC D.host.E c hc0 _ hT0
    exact hypRep_holds D.host.E (VS D) (VS D).L0 D.sp.cm.cmUnram (VS D).baseLattice_isUnimodular (PI.SRW.trace_reduction D)
      el fl c hc0 hel_el hfl_fl hel_fl hcel hflc _ P hPm hpr hTP hα
  choose zu hzspan hzL hznorm hzprim using hz
  have hzo : ∀ u a, (VS D).hT (eX a) (zu u) = 0 ∧ (VS D).hT (fY a) (zu u) = 0 := fun u a =>
    ⟨orth_pair (hl1 a) (hl2 a) (hzspan u), orth_pair (hl3 a) (hl4 a) (hzspan u)⟩
  have heX_ind : LinearIndependent D.host.E eX := hind'.comp _ (Fin.castSucc_injective _)
  let Fu : ∀ u, FlagS D u := fun u =>
    { e := eX, z := zu u, e_indep := heX_ind, e_iso := hee, z_orth := fun a => (hzo u a).1,
      z_norm := hznorm u }

  have hXL : (VS D).L0 ⊓ (Submodule.span D.host.E (Set.range eX)).restrictScalars (𝓞 D.host.E) =
      latSpan (aaS D) eX := by
    apply le_antisymm
    · intro y hy
      obtain ⟨hyΛ, hyX⟩ := Submodule.mem_inf.1 hy
      rw [Submodule.restrictScalars_mem] at hyX
      have hβ : ∀ a, (VS D).hT (eX a) y = 0 := fun a => orth_span_right (fun b => hee a b) hyX
      have hwperp := decomp eX fY hee hff hef y
      have hw0 : y - ∑ a, (VS D).hT (fY a) y • eX a = 0 := by
        refine zero_of_dual (hfe_of hef) (Submodule.sub_mem _ hyX (Submodule.sum_mem _
          (fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)))) (fun b => ?_)
        have h1 := (hwperp b).2
        simpa [hβ] using h1
      rw [sub_eq_zero.1 hw0]
      exact (mem_latSpan (aaS D) eX _).2 ⟨_, fun a => hfΛ a y hyΛ, rfl⟩
    · refine le_inf (latSpan_le _ _ _ hPe) ?_
      exact Submodule.span_le.2 (by
        rintro _ ⟨a, x, hx, rfl⟩
        exact (Submodule.restrictScalars_mem _ _ _).2 (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)))

  have hloc : ∀ P : HeightOneSpectrum (𝓞 D.host.E), ∃ cl : Fin D.R.rS → D.host.E, (∀ a, cl a ≠ 0) ∧
      (((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal → ∀ a, cl a = 1) ∧
      Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (latSpan (aaS D) eX) =
        Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Submodule.span (𝓞 D.host.E) (Set.range fun a => cl a • eX a)) := by
    intro P
    have hPt : P.asIdeal ≠ ⊤ := P.isPrime.ne_top
    have hgen : ∀ a, ∃ c' ∈ aaS D a, c' ∉ aaS D a * (P.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) ∧
        (((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal → c' = 1) := by
      intro a
      by_cases hg : ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal
      · obtain ⟨h1, h2⟩ := aa_gen_one D hDd P hg a
        exact ⟨1, h1, h2, fun _ => rfl⟩
      · obtain ⟨c', hc', hc'n⟩ := exists_gen (haa a).1 hPt
        exact ⟨c', hc', hc'n, fun h => absurd h hg⟩
    choose cl hclI hclP hcl1 using hgen
    refine ⟨cl, fun a h0 => hclP a (by rw [h0]; exact FractionalIdeal.zero_mem _), fun hg a => hcl1 a hg, ?_⟩
    exact localization_latSpan P.asIdeal (aaS D) eX cl hclI (fun a => locgen (haa a).1 (hclI a) (hclP a))

  have hprim : ∀ u (γ : D.host.E), γ • zu u ∈ Lsub (VS D).L0 (⟨Fu u, zu u⟩ : LFlag (VS D) D.R.rS _) →
      ∃ o : 𝓞 D.host.E, (o : D.host.E) = γ := by
    intro u γ hγ
    obtain ⟨h1, -⟩ := Submodule.mem_inf.1 hγ
    obtain ⟨l, hl, x, hx, hlx⟩ := Submodule.mem_sup.1 h1
    obtain ⟨hlΛ, hlo⟩ := Submodule.mem_inf.1 hl
    have hx' : x ∈ Submodule.span D.host.E (Set.range eX) := hx
    have hlo' : l ∈ orth (VS D) (Submodule.span D.host.E (Set.range eX)) := hlo
    have hβ : ∀ a, (VS D).hT (eX a) l = 0 := fun a =>
      (PI.SRW.mem_orth_iff.1 hlo') (eX a) (Submodule.subset_span ⟨a, rfl⟩)
    have hwperp := decomp eX fY hee hff hef l
    have hp : ∑ a, (VS D).hT (fY a) l • eX a ∈ (VS D).L0 :=
      latSpan_le _ _ _ hPe ((mem_latSpan _ _ _).2 ⟨_, fun a => hfΛ a l hlΛ, rfl⟩)
    have hw : l - ∑ a, (VS D).hT (fY a) l • eX a ∈ (VS D).L0 := (VS D).L0.sub_mem hlΛ hp
    have hwf : ∀ b, (VS D).hT (fY b) (l - ∑ a, (VS D).hT (fY a) l • eX a) = 0 := fun b => by
      have h2 := (hwperp b).2
      simpa [hβ] using h2
    have hxp : x + ∑ a, (VS D).hT (fY a) l • eX a = γ • zu u - (l - ∑ a, (VS D).hT (fY a) l • eX a) := by
      rw [← hlx]; abel
    have hxpX : x + ∑ a, (VS D).hT (fY a) l • eX a ∈ Submodule.span D.host.E (Set.range eX) :=
      Submodule.add_mem _ hx' (Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)))
    have hxp0 : x + ∑ a, (VS D).hT (fY a) l • eX a = 0 := by
      refine zero_of_dual (hfe_of hef) hxpX (fun b => ?_)
      rw [hxp, map_sub, map_smul, (hzo u b).2, hwf b, smul_zero, sub_zero]
    have hγz : γ • zu u = l - ∑ a, (VS D).hT (fY a) l • eX a := sub_eq_zero.1 (hxp.symm.trans hxp0)
    exact hzprim u γ (hγz ▸ hw)
  refine ⟨{
      eX := eX
      fY := fY
      ee := hee
      ff := hff
      ef := hef
      Lb := perpL (VS D).L0 eX fY
      Lb_perp := fun x hx a => hx.2 a
      Lam_split := hsplit
      zu := zu
      zu_norm := hznorm
      zu_orth := hzo
      zu_Lb := fun u => ⟨hzL u, fun a => hzo u a⟩
      Fu := Fu
      Fu_e := fun u => rfl
      flagZVector := fun u => rfl
      Fu_fixed := fun u => ⟨(VS D).standardTuple_isLattice, (VS D).baseLattice_isUnimodular, ⟨hzL u, rfl⟩, ⟨fun P => ?_, hprim u⟩⟩ }⟩
  obtain ⟨cl, hcl0, hcl1, hcle⟩ := hloc P
  refine ⟨cl, hcl0, hcl1, ?_⟩
  show Formalism.HermitianLatticesTheory.localization₂ P.asIdeal ((VS D).L0 ⊓ (Submodule.span D.host.E (Set.range eX)).restrictScalars (𝓞 D.host.E)) = _
  rw [hXL]
  exact hcle
end Formalism.L2.SG.Pf.LatEx
