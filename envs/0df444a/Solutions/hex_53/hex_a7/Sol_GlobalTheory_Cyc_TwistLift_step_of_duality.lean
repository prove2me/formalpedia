-- Prove2me | solution 1 for GlobalTheory.Cyc.TwistLift.step_of_duality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:22:13.73588+00:00
-- url     : https://prove2.me/submissions/8e28c74a-7799-4a19-b9d1-02146ecc1d6b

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
import Theorems.hex_5c.hex_5e.Thm_GlobalTheory_Cyc_TwistLift_continuous_toZModPow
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open ReciprocityTheory.Gal Filter Topology
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
namespace GlobalTheory.Cyc.TwistLift
theorem _root_.solution (χ ψ : G →* ℤ_[l]ˣ) (N : ℕ)
    (hinj : Function.Injective
      (cup20 (redChar χ (N + 1)) (charRep (redChar ψ (N + 1))) (MonoidHom.id G)))
    (g₀ : G) (hg : ‖(χ g₀ : ℤ_[l]) * (ψ g₀⁻¹ : ℤ_[l]) - 1‖ = (l : ℝ) ^ (-(N : ℤ))) :
    ∀ d ∈ Z2 (charRep ψ), ∃ b : G → ℤ_[l], Continuous b ∧
      ∀ p, (l : ℤ_[l]) ^ (N + 1) ∣ (l : ℤ_[l]) ^ N * d p - d1 (charRep ψ) b p := by
  have hl : l.Prime := Fact.out
  haveI : NeZero (l ^ (N + 1)) := ⟨pow_ne_zero _ hl.ne_zero⟩
  intro d hd
  set π : ℤ_[l] →+* ZMod (l ^ (N + 1)) := PadicInt.toZModPow (N + 1) with hπ
  obtain ⟨w, hw⟩ : (χ g₀ : ℤ_[l]) * (ψ g₀⁻¹ : ℤ_[l]) - 1 ∣ (l : ℤ_[l]) ^ N := by
    set a := (χ g₀ : ℤ_[l]) * (ψ g₀⁻¹ : ℤ_[l]) - 1
    have hpos : 0 < ‖(a : ℚ_[l])‖ := by
      rw [← PadicInt.norm_def, hg]; exact zpow_pos (by exact_mod_cast hl.pos) _
    have ha : (a : ℚ_[l]) ≠ 0 := norm_pos_iff.1 hpos
    refine ⟨⟨(l : ℚ_[l]) ^ N / a, ?_⟩, Subtype.ext ?_⟩
    · rw [norm_div, div_le_one hpos, ← PadicInt.norm_def, hg, Padic.norm_p_pow]
    · change (((l : ℤ_[l]) ^ N : ℤ_[l]) : ℚ_[l]) = (a : ℚ_[l]) * ((l : ℚ_[l]) ^ N / a)
      push_cast
      field_simp
  have hkill : ∀ φ : H0 ((twDual (redChar χ (N + 1)) (charRep (redChar ψ (N + 1)))).comp
      (MonoidHom.id G)), (π ((l : ℤ_[l]) ^ N)) • φ = 0 := by
    intro φ
    apply Subtype.ext
    apply TDual.ext
    intro m
    have h1 := congrArg (fun f : TDual (ZMod (l ^ (N + 1))) (ZMod (l ^ (N + 1))) => f m) (φ.2 g₀)
    have h2 : ∀ a : ZMod (l ^ (N + 1)), φ.1 (a * m) = a * φ.1 m := fun a =>
      LinearMap.map_smul (show ZMod (l ^ (N + 1)) →ₗ[ZMod (l ^ (N + 1))] ZMod (l ^ (N + 1))
        from φ.1) a m
    change π (χ g₀ : ℤ_[l]) * φ.1 (π (ψ g₀⁻¹ : ℤ_[l]) * m) = φ.1 m at h1
    rw [h2] at h1
    change π ((l : ℤ_[l]) ^ N) * φ.1 m = 0
    rw [hw, map_mul, map_sub, map_mul, map_one]
    linear_combination π w * h1
  have hz : (fun p => π (d p)) ∈ Z2 ((charRep (redChar ψ (N + 1))).comp (MonoidHom.id G)) := by
    refine ⟨(continuous_toZModPow _).comp hd.1, fun g h k => ?_⟩
    have h1 := congrArg π (hd.2 g h k)
    simp only [charRep_apply, map_sub, map_add, map_mul, map_zero] at h1
    exact h1
  have hx : (π ((l : ℤ_[l]) ^ N)) • (Submodule.Quotient.mk ⟨_, hz⟩ :
      H2 ((charRep (redChar ψ (N + 1))).comp (MonoidHom.id G))) = 0 := by
    apply hinj
    ext φ
    rw [map_smul, LinearMap.smul_apply, ← map_smul, hkill, map_zero, map_zero,
      LinearMap.zero_apply]
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨c, hc, hcd⟩ := (separated_dvr_second_cohomology_mem _ _).1 hx
  have hc' : Continuous c := hc
  refine ⟨fun g => (((c g).val : ℕ) : ℤ_[l]),
    (continuous_of_discreteTopology (f := fun a : ZMod (l ^ (N + 1)) =>
      ((a.val : ℕ) : ℤ_[l]))).comp hc', ?_⟩
  rintro ⟨g, h⟩
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, ← hπ]
  have h1 := congrFun hcd (g, h)
  change π (ψ g : ℤ_[l]) * c h - c (g * h) + c g = π ((l : ℤ_[l]) ^ N) * π (d (g, h)) at h1
  simp only [d1_apply, charRep_apply, map_sub, map_add, map_mul π, map_natCast,
    ZMod.natCast_zmod_val]
  rw [h1, sub_self]
end GlobalTheory.Cyc.TwistLift
