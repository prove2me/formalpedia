-- Prove2me | solution 1 for GlobalTheory.Cyc.TwistLift.kill_of_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:22:09.10356+00:00
-- url     : https://prove2.me/submissions/b7be4c7f-87be-478e-93ec-b42914c21837

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_e4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GalExtCContinuous
import Definitions.hex_0c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCycCycChar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_f0.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicNormZpowSubOnePadicValInt
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Theorems.hex_3a.hex_24.Thm_GlobalTheory_Cyc_TwistLift_continuous_iff_coe
import Theorems.hex_ca.hex_03.Thm_GlobalTheory_Cyc_TwistLift_contAction_charRep
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f8.hex_8f.Thm_GlobalTheory_Cyc_IsCyc_norm_le_one
import Theorems.hex_99.hex_2a.Thm_GlobalTheory_UnramValue_norm_le_one
import Theorems.hex_39.hex_6d.Thm_ReciprocityTheory_Gal_coboundaries2_le_cocycles2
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open ReciprocityTheory.Gal Filter Topology
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
namespace GlobalTheory.Cyc.TwistLift
theorem _root_.solution (ψ : G →* ℤ_[l]ˣ) (hψ : Continuous fun g => (ψ g : ℤ_[l])) (N : ℕ)
    (H : ∀ d ∈ Z2 (charRep ψ), ∃ b : G → ℤ_[l], Continuous b ∧
      ∀ p, (l : ℤ_[l]) ^ (N + 1) ∣ (l : ℤ_[l]) ^ N * d p - d1 (charRep ψ) b p) :
    ∀ d ∈ Z2 (charRep ψ), ∃ b : G → ℤ_[l], Continuous b ∧
      ∀ p, d1 (charRep ψ) b p = (l : ℤ_[l]) ^ N * d p := by
  have hl : l.Prime := Fact.out
  have hl0 : (l : ℤ_[l]) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hl0' : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast hl.ne_zero
  have step : ∀ d : Z2 (charRep ψ), ∃ (b : G → ℤ_[l]) (d' : Z2 (charRep ψ)), Continuous b ∧
      ∀ p, (l : ℤ_[l]) ^ N * d.1 p - d1 (charRep ψ) b p = (l : ℤ_[l]) ^ (N + 1) * d'.1 p := by
    intro d
    obtain ⟨b, hb, hd⟩ := H d.1 d.2
    choose d' hd' using hd
    have hz : ((l : ℤ_[l]) ^ N • d.1 - d1 (charRep ψ) b) ∈ Z2 (charRep ψ) :=
      sub_mem (Submodule.smul_mem _ _ d.2)
        (coboundaries2_le_cocycles2 _ (contAction_charRep ψ hψ) ⟨b, hb, rfl⟩)
    have he : ((l : ℤ_[l]) ^ N • d.1 - d1 (charRep ψ) b) = fun p => (l : ℤ_[l]) ^ (N + 1) * d' p :=
      funext hd'
    rw [he] at hz
    refine ⟨b, ⟨d', ?_, fun g h k => ?_⟩, hb, hd'⟩
    · rw [continuous_iff_coe]
      have h1 := ((continuous_iff_coe _).1 hz.1).div_const
        ((l : ℚ_[l]) ^ (N + 1))
      refine h1.congr fun p => ?_
      push_cast
      field_simp
    · have h2 := hz.2 g h k
      simp only [charRep_apply] at h2 ⊢
      apply mul_left_cancel₀ (pow_ne_zero (N + 1) hl0)
      linear_combination h2
  choose B T hB hT using step
  intro d hd
  let D : ℕ → Z2 (charRep ψ) := fun n => T^[n] ⟨d, hd⟩
  have hD : ∀ n, D (n + 1) = T (D n) := fun n => Function.iterate_succ_apply' _ _ _
  have hlt : ‖(l : ℤ_[l])‖ < 1 := by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.one_lt)
  have hbd : ∀ (n : ℕ) (x : ℤ_[l]), ‖(l : ℤ_[l]) ^ n * x‖ ≤ ‖(l : ℤ_[l])‖ ^ n := fun n x => by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) x.norm_le_one
  have hsum : Summable fun n : ℕ => ‖(l : ℤ_[l])‖ ^ n :=
    summable_geometric_of_lt_one (norm_nonneg _) hlt
  refine ⟨fun g => ∑' n : ℕ, (l : ℤ_[l]) ^ n * B (D n) g,
    continuous_tsum (fun n => continuous_const.mul (hB _)) hsum (fun n g => hbd n _), ?_⟩
  rintro ⟨g, h⟩
  have hS : ∀ x, Tendsto (fun n => ∑ k ∈ Finset.range n, (l : ℤ_[l]) ^ k * B (D k) x) atTop
      (𝓝 (∑' n : ℕ, (l : ℤ_[l]) ^ n * B (D n) x)) := fun x =>
    (Summable.of_norm_bounded hsum (fun n => hbd n _)).hasSum.tendsto_sum_nat
  have h1 := (((hS h).const_mul (ψ g : ℤ_[l])).sub (hS (g * h))).add (hS g)
  have h2 : ∀ n, (ψ g : ℤ_[l]) * (∑ k ∈ Finset.range n, (l : ℤ_[l]) ^ k * B (D k) h) -
      (∑ k ∈ Finset.range n, (l : ℤ_[l]) ^ k * B (D k) (g * h)) +
      (∑ k ∈ Finset.range n, (l : ℤ_[l]) ^ k * B (D k) g) =
      (l : ℤ_[l]) ^ N * d (g, h) - (l : ℤ_[l]) ^ n * ((l : ℤ_[l]) ^ N * (D n).1 (g, h)) := by
    intro n
    induction n with
    | zero => simp [D]
    | succ n ih =>
      have h3 := hT (D n) (g, h)
      rw [← hD, d1_apply, charRep_apply] at h3
      simp only [Finset.sum_range_succ]
      linear_combination ih - (l : ℤ_[l]) ^ n * h3
  have h4 : Tendsto (fun n : ℕ => (l : ℤ_[l]) ^ n * ((l : ℤ_[l]) ^ N * (D n).1 (g, h))) atTop
      (𝓝 0) :=
    squeeze_zero_norm (fun n => hbd n _) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt)
  have h5 := h4.const_sub ((l : ℤ_[l]) ^ N * d (g, h))
  rw [sub_zero] at h5
  simp only [h2] at h1
  rw [d1_apply, charRep_apply]
  exact tendsto_nhds_unique h1 h5
end GlobalTheory.Cyc.TwistLift
