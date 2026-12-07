-- Prove2me | solution 1 for GlobalTheory.KummerMove.fixed_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:29:27.740974+00:00
-- url     : https://prove2.me/submissions/ab440e7b-e535-4d5b-b5ce-1f50ffcc1253

import Mathlib
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_60.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowRamifiedUniformizerFieldZpow
import Definitions.hex_8c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisElementMovingTiltedUniformizer
import Theorems.hex_b6.hex_d8.Thm_GlobalTheory_KummerMove_seq_add_pow
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_19.hex_4f.Thm_GlobalTheory_MemLoc_IsTiltOf_pow_eq_one
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
import Theorems.hex_1c.hex_41.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_exists_primitiveRoot
import Theorems.hex_14.hex_02.Thm_ReciprocityTheory_PGsh_exists_primitiveRoot
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.KummerMove
variable {l : ℕ} [hl : Fact l.Prime]
variable {e : ℕ} [NeZero e]
namespace GlobalTheory.KummerMove
theorem _root_.solution (ϖ : PiSys l e) (H : Subgroup (GQ l))
    (h0 : ∀ σ ∈ H, σ (ϖ.seq 0) = ϖ.seq 0)
    (hcomm : ∀ σ ∈ H, ∀ τ ∈ H, ∀ n : ℕ, σ (τ (ϖ.seq n)) = τ (σ (ϖ.seq n)))
    (hfix : ∀ σ ∈ H, (∀ (n : ℕ) (y : Om l), y ^ l ^ n = 1 → σ y = y) → ∀ n : ℕ, σ (ϖ.seq n) = ϖ.seq n) :
    ∃ (z : Om l) (n : ℕ), z ^ l ^ n = 1 ∧ ∀ σ ∈ H, σ (ϖ.seq 1 * z) = ϖ.seq 1 * z := by
  classical
  by_cases hA : ∀ σ ∈ H, ∀ (n : ℕ) (y : Om l), y ^ l ^ n = 1 → σ y = y
  · exact ⟨1, 0, by simp, fun σ hσ => by rw [mul_one]; exact hfix σ hσ (hA σ hσ) 1⟩
  have hex : ∃ N : ℕ, ∃ σ ∈ H, ∃ y : Om l, y ^ l ^ N = 1 ∧ σ y ≠ y := by
    push_neg at hA
    obtain ⟨σ, hσ, n, y, hy, hne⟩ := hA
    exact ⟨n, σ, hσ, y, hy, hne⟩
  set N := Nat.find hex with hN
  obtain ⟨τ₀, hτ₀, y₀, hy₀, hne₀⟩ : ∃ σ ∈ H, ∃ y : Om l, y ^ l ^ N = 1 ∧ σ y ≠ y := Nat.find_spec hex
  have hN0 : N ≠ 0 := by
    intro h
    rw [h, pow_zero, pow_one] at hy₀
    rw [hy₀, map_one] at hne₀
    exact hne₀ rfl
  obtain ⟨s, hs⟩ : ∃ s, N = s + 1 := ⟨N - 1, by omega⟩
  have hP : ∀ σ ∈ H, ∀ y : Om l, y ^ l ^ s = 1 → σ y = y := by
    intro σ hσ y hy
    by_contra h
    exact Nat.find_min hex (show s < N by omega) ⟨σ, hσ, y, hy, h⟩
  have hlN : 0 < l ^ N := pow_pos hl.out.pos N
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Om l) (l ^ N)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hlN.ne'
  have hpowζ : ∀ y : Om l, y ^ l ^ N = 1 → ∃ i : ℕ, ζ ^ i = y := fun y hy =>
    (hζ.eq_pow_of_pow_eq_one hy).imp fun _ h => h.2
  have heq : ∀ a b : ℤ, ζ ^ a = ζ ^ b ↔ ((l : ℤ) ^ N) ∣ a - b := by
    intro a b
    constructor
    · intro h
      have := (hζ.zpow_eq_one_iff_dvd (a - b)).1 (by rw [zpow_sub₀ hζ0, h, div_self (zpow_ne_zero _ hζ0)])
      simpa using this
    · intro h
      have := (hζ.zpow_eq_one_iff_dvd (a - b)).2 (by simpa using h)
      rwa [zpow_sub₀ hζ0, div_eq_one_iff_eq (zpow_ne_zero _ hζ0)] at this
  have hχ : ∀ σ : GQ l, ∃ c : ℕ, σ ζ = ζ ^ c := fun σ => by
    obtain ⟨i, hi⟩ := hpowζ (σ ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
    exact ⟨i, hi.symm⟩
  choose χ hχ using hχ
  have hα : ∀ σ : GQ l, σ ∈ H → ∃ c : ℕ, σ (ϖ.seq N) = ζ ^ c * ϖ.seq N := fun σ hσ => by
    obtain ⟨i, hi⟩ := hpowζ (σ (ϖ.seq N) / ϖ.seq N) (by
      rw [div_pow, ← map_pow, ϖ.seq_pow, h0 σ hσ, div_self (ϖ.seq_ne_zero 0)])
    exact ⟨i, by rw [hi, div_mul_cancel₀ _ (ϖ.seq_ne_zero N)]⟩
  choose α hα using hα
  have hσn : ∀ σ : GQ l, ∀ n : ℕ, σ (ζ ^ n) = ζ ^ (χ σ * n) := fun σ n => by
    rw [map_pow, hχ, ← pow_mul]
  have hσz : ∀ σ : GQ l, ∀ c : ℤ, σ (ζ ^ c) = ζ ^ ((χ σ : ℤ) * c) := fun σ c => by
    rw [map_zpow₀, hχ, _root_.zpow_mul, zpow_natCast]
  have hrel : ∀ σ (hσ : σ ∈ H) τ (hτ : τ ∈ H),
      ((l : ℤ) ^ N) ∣ ((χ σ : ℤ) * α τ hτ + α σ hσ) - ((χ τ : ℤ) * α σ hσ + α τ hτ) := by
    intro σ hσ τ hτ
    have h := hcomm σ hσ τ hτ N
    simp only [hα _ hσ, hα _ hτ, map_mul, hσn] at h
    have h' : ζ ^ (χ σ * α τ hτ + α σ hσ) = ζ ^ (χ τ * α σ hσ + α τ hτ) := by
      rw [pow_add, pow_add]
      apply mul_right_cancel₀ (ϖ.seq_ne_zero N)
      rw [mul_assoc, h, mul_assoc]
    have := (heq ((χ σ * α τ hτ + α σ hσ : ℕ) : ℤ) ((χ τ * α σ hσ + α τ hτ : ℕ) : ℤ)).1
      (by rw [zpow_natCast, zpow_natCast]; exact h')
    push_cast at this
    exact this
  have hl0 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.out.ne_zero
  have hχs : ∀ σ ∈ H, ((l : ℤ) ^ s) ∣ (χ σ : ℤ) - 1 := by
    intro σ hσ
    have h1 : σ (ζ ^ l) = ζ ^ l := hP σ hσ _ (by rw [← pow_mul, ← pow_succ', ← hs, hζ.pow_eq_one])
    rw [hσn] at h1
    have h2 := (heq ((χ σ * l : ℕ) : ℤ) ((l : ℕ) : ℤ)).1 (by rw [zpow_natCast, zpow_natCast]; exact h1)
    rw [hs, pow_succ'] at h2
    push_cast at h2
    have h3 : (l : ℤ) * (l : ℤ) ^ s ∣ (l : ℤ) * ((χ σ : ℤ) - 1) := by
      convert h2 using 1
      ring
    exact (mul_dvd_mul_iff_left hl0).1 h3
  have hτζ : ¬ ((l : ℤ) ^ N) ∣ (χ τ₀ : ℤ) - 1 := by
    intro h
    have h1 : τ₀ ζ = ζ := by
      rw [hχ]
      have := (heq (χ τ₀ : ℤ) 1).2 h
      rwa [zpow_natCast, zpow_one] at this
    obtain ⟨i, rfl⟩ := hpowζ y₀ hy₀
    exact hne₀ (by rw [map_pow, h1])
  obtain ⟨u, hu⟩ := hχs τ₀ hτ₀
  have hlu : ¬ (l : ℤ) ∣ u := by
    rintro ⟨v, rfl⟩
    exact hτζ ⟨v, by rw [hu, hs, pow_succ]; ring⟩
  have hpz : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 hl.out
  obtain ⟨a', b', hab⟩ := (Irreducible.coprime_iff_not_dvd hpz.irreducible).2 hlu
  set A₀ : ℤ := (α τ₀ hτ₀ : ℤ) with hA₀
  refine ⟨ζ ^ (-(b' * A₀)), N, ?_, fun σ hσ => ?_⟩
  · rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]
  · obtain ⟨w, hw⟩ := hχs σ hσ
    have hr := hrel σ hσ τ₀ hτ₀
    have h1 : (l : ℤ) ∣ w * A₀ - u * α σ hσ := by
      have h3 : (l : ℤ) ^ s * (l : ℤ) ∣ (l : ℤ) ^ s * (w * A₀ - u * α σ hσ) := by
        rw [← pow_succ, ← hs]
        convert hr using 1
        linear_combination (-A₀) * hw + ((α σ hσ : ℕ) : ℤ) * hu
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hl0)).1 h3
    obtain ⟨q, hq⟩ := h1
    have hseq : ϖ.seq N ^ l ^ s = ϖ.seq 1 := by rw [hs, add_comm]; exact seq_add_pow ϖ 1 s
    have hσ1 : σ (ϖ.seq 1) = ζ ^ ((α σ hσ : ℤ) * (l : ℤ) ^ s) * ϖ.seq 1 := by
      have hc : ((α σ hσ * l ^ s : ℕ) : ℤ) = (α σ hσ : ℤ) * (l : ℤ) ^ s := by push_cast; ring
      rw [← hseq, map_pow, hα σ hσ, mul_pow, ← pow_mul, ← hc, zpow_natCast]
    have h2 : ζ ^ ((α σ hσ : ℤ) * (l : ℤ) ^ s + (χ σ : ℤ) * (-(b' * A₀))) = ζ ^ (-(b' * A₀)) := by
      rw [heq, hs, pow_succ]
      exact ⟨a' * α σ hσ - b' * q, by
        linear_combination (-b' * A₀) * hw + (-((l : ℤ) ^ s) * α σ hσ) * hab + (-((l : ℤ) ^ s) * b') * hq⟩
    rw [map_mul, hσ1, hσz, ← h2, zpow_add₀ hζ0]
    ring
end GlobalTheory.KummerMove
