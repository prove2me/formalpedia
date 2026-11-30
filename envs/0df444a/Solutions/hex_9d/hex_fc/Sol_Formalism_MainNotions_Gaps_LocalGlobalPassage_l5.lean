-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.l5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:06:36.93593+00:00
-- url     : https://prove2.me/submissions/b1861143-94d7-47f4-8c11-55af08ec3f63

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_7a.hex_af.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_exists_vw_eq
import Theorems.hex_dc.hex_87.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_l3
import Theorems.hex_46.hex_f4.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_l3e
import Theorems.hex_8f.hex_24.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_l3a
import Theorems.hex_83.hex_fc.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_lidx_anti
import Theorems.hex_51.hex_ec.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_up_mono
import Theorems.hex_29.hex_d3.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_up_fg
import Theorems.hex_66.hex_0e.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_up_top
import Theorems.hex_78.hex_e6.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_isLatIn_cut
import Theorems.hex_fd.hex_f1.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_mem_sc_inv
import Theorems.hex_35.hex_06.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_qlen_anti_right
import Theorems.hex_60.hex_d4.Thm_Formalism_EigenvalueLevelCeiling_index_monotone
import Theorems.hex_cb.hex_77.Thm_Formalism_EigenvalueLevelCeiling_lattice_intersection
import Theorems.hex_fa.hex_8b.Thm_Formalism_EigenvalueLevelCeiling_three_forms
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_50.hex_30.Thm_PI_PrimeLogOverPWork_l3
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
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.HermitianLatticesTheory (lidx localization₂ locLen locS)
open Formalism.EigenvalueLevelCeiling Formalism.DivisionValues
open Formalism.EigenvalueLevelCeiling.ThreeFormsAlt (mem_sc_inv isLatIn_cut qlen_anti_right)
variable {K0 K : Type} [Field K0] [NumberField K0] [Field K] [NumberField K] [StarRing K] [Algebra K0 K]
  {Z0 : Type} [AddCommGroup Z0] [Module K0 Z0] [FiniteDimensional K0 Z0] [Module (𝓞 K0) Z0] [IsScalarTower (𝓞 K0) K0 Z0]
  {n : ℕ}
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution (ι : Z0 →ₗ[K0] (Fin n → K))
    (hind : ∀ (m : ℕ) (b : Fin m → Z0), LinearIndependent K0 b → LinearIndependent K fun a => ι (b a))
    (htop : Submodule.span K (Set.range ι) = ⊤) (M0 N0 : Submodule (𝓞 K0) Z0) (hMfg : M0.FG)
    (hM : Submodule.span K0 (M0 : Set Z0) = ⊤) (hN : Submodule.span K0 (N0 : Set Z0) = ⊤) (hNM : N0 ≤ M0)
    (v : HeightOneSpectrum (𝓞 K)) (e0 : ℤ) (ρ : ℝ) (E : ℕ)
    (hE : (E : ℤ) = (v.asIdeal.ramificationIdx (𝓞 K0) : ℤ) * e0)
    (h : ∀ W0 : Submodule K0 Z0,
      (lidx (v.under (𝓞 K0)).asIdeal (M0 ⊓ W0.restrictScalars (𝓞 K0)) (N0 ⊓ W0.restrictScalars (𝓞 K0)) : ℝ) ≤
        (e0 : ℝ) * (finrank K0 W0 : ℝ) + ρ)
    (Th : Submodule (𝓞 K) (Fin n → K)) (hTh : up ι N0 ≤ Th) :
    RemOK v (up ι M0) Th E ((v.asIdeal.ramificationIdx (𝓞 K0) : ℝ) * ρ) := by
  let _ : StarRing K0 := starRingOfComm
  set la := v.under (𝓞 K0) with hla
  set e := v.asIdeal.ramificationIdx (𝓞 K0) with he
  have he0 : e ≠ 0 := l3e v
  have hepos : (0 : ℤ) < (e : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero he0
  have he0nn : 0 ≤ e0 := by
    by_contra hc
    have : (e : ℤ) * e0 < 0 := mul_neg_of_pos_of_neg hepos (not_le.mp hc)
    have h2 : (0 : ℤ) ≤ (E : ℤ) := Int.natCast_nonneg _
    omega
  obtain ⟨E0, rfl⟩ := Int.eq_ofNat_of_zero_le he0nn
  obtain ⟨a0, ha0, hva0⟩ := exists_vw_eq la E0
  have hNfg : N0.FG := by
    have : IsNoetherian (𝓞 K0) M0 := isNoetherian_of_fg_of_noetherian M0 hMfg
    exact isNoetherian_submodule.mp this _ hNM
  have hML : IsLatIn ⊤ M0 := ⟨hMfg, hM⟩
  have hNL : IsLatIn ⊤ N0 := ⟨hNfg, hN⟩
  have h3f := (three_forms K0 Z0 la M0 N0 hML hNL hNM a0 E0 ρ ha0 hva0).mp (fun W0 => by
    have := h W0
    simp only [Int.cast_natCast] at this
    exact this)
  set C0 := M0 ⊓ sc a0⁻¹ N0 with hC0
  have hCL : IsLatIn ⊤ C0 := lattice_intersection K0 Z0 M0 N0 hML hNL a0⁻¹ (inv_ne_zero ha0)
  have hl3 := l3 l3a ι hind htop M0 C0 hMfg hM hCL.1 hCL.2 v
  set a : K := algebraMap K0 K a0 with ha
  have hane : a ≠ 0 := by
    rw [ha]; simpa using ha0
  have hva : vw v a = (E : ℤ) := by
    rw [hE]
    have := l3a v a0 ha0
    unfold vw at hva0 ⊢
    rw [this, hva0]
  have hMsL : IsLatIn ⊤ (up ι M0) := ⟨up_fg ι hMfg, up_top ι htop hM⟩
  have hNsL : IsLatIn ⊤ (up ι N0) := ⟨up_fg ι hNfg, up_top ι htop hN⟩
  have hCsL : IsLatIn ⊤ (up ι C0) := ⟨up_fg ι hCL.1, up_top ι htop hCL.2⟩
  have hIL : IsLatIn ⊤ (up ι M0 ⊓ sc a⁻¹ (up ι N0)) :=
    lattice_intersection K _ _ _ hMsL hNsL a⁻¹ (inv_ne_zero hane)
  have hCle : up ι C0 ≤ up ι M0 ⊓ sc a⁻¹ (up ι N0) := by
    refine le_inf (up_mono ι inf_le_left) (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, hx, rfl⟩
    have hx2 : a0 • x ∈ N0 := (mem_sc_inv ha0 N0 x).mp hx.2
    refine (mem_sc_inv hane _ _).mpr ?_
    rw [ha, algebraMap_smul, ← map_smul]
    exact Submodule.subset_span ⟨_, hx2, rfl⟩
  have hmono := index_monotone K _ v ⊤ (up ι M0) (up ι C0) (up ι M0 ⊓ sc a⁻¹ (up ι N0)) hMsL hCsL hIL hCle
  have hd : (lix v (up ι M0) (up ι M0 ⊓ sc a⁻¹ (up ι N0)) : ℝ) ≤ (e : ℝ) * ρ := by
    have h1 : (lix v (up ι M0) (up ι M0 ⊓ sc a⁻¹ (up ι N0)) : ℝ) ≤ (lix v (up ι M0) (up ι C0) : ℝ) := by
      exact_mod_cast hmono
    have h2 : (lix v (up ι M0) (up ι C0) : ℝ) = (e : ℝ) * (lix la M0 C0 : ℝ) := by
      unfold lix
      rw [hl3]
      push_cast
      rfl
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h3f (Nat.cast_nonneg _))
  have hall := (three_forms K _ v (up ι M0) (up ι N0) hMsL hNsL (up_mono ι hNM) a E _ hane hva).mpr hd
  intro W
  refine le_trans ?_ (hall W)
  have hcA := isLatIn_cut W (up ι M0) hMsL
  have hcN := isLatIn_cut W (up ι N0) hNsL
  have := lidx_anti (K := K) v.asIdeal W (A := cut W (up ι M0)) (B' := cut W (up ι N0)) (B := cut W Th) hcA.1 hcA.2 hcN.2
    (inf_le_inf_right _ (up_mono ι hNM)) (inf_le_inf_right _ hTh)
  exact_mod_cast this
end Formalism.MainNotions.Gaps.LocalGlobalPassage
