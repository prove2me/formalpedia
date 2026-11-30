-- Prove2me | solution 1 for GlobalTheory.HostZeroFree.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:07:43.918153+00:00
-- url     : https://prove2.me/submissions/5d9967d4-6a27-4024-9b3d-7a209d6b73f5

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_d5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannZetaNeZeroOfMemIoo
import Definitions.hex_5a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetry
import Definitions.hex_d3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoprimeFourMulTwoPow
import Theorems.hex_04.hex_89.Thm_GlobalTheory_HostZeroFree_isCharE_inv
import Theorems.hex_71.hex_bd.Thm_GlobalTheory_HostZeroFree_level_dvd_of_isCharE
import Theorems.hex_b7.hex_30.Thm_GlobalTheory_HostZeroFree_real_zero_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_18.hex_76.Thm_GlobalTheory_Mem_An_zeros_symm_one_sub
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
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.HostZeroFree
namespace GlobalTheory.HostZeroFree
theorem _root_.solution : Formalism.ZeroFreeDirichlet.ZFRDirichlet → ∃ c : ℝ, 0 < c ∧ ∀ (x eps : ℝ) (e q d : ℕ), Rowq x eps (2 ^ e) q d → Boxq x eps q d → ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), GlobalTheoryTheory.IsCharE (2 ^ e) q d χ → N ∣ 4 * 2 ^ e * q * d ∧ ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction χ ρ = 0 → c / Real.log (4 * 2 ^ e * q * d * (|ρ.im| + 3)) ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log (4 * 2 ^ e * q * d * (|ρ.im| + 3)) := by
  rintro ⟨c₀, hc₀, hZ⟩
  refine ⟨min c₀ (1 / 400), lt_min hc₀ (by norm_num), ?_⟩
  intro x eps e q d hrow hbox N _ χ hχ
  obtain ⟨hq, hq8, -, -, hd, hd16, -⟩ := hrow
  have hdvd : ∀ χ : DirichletCharacter ℂ N, GlobalTheoryTheory.IsCharE (2 ^ e) q d χ →
      N ∣ 4 * 2 ^ e * q * d := fun χ hχ =>
    level_dvd_of_isCharE (by positivity) hq hd (by omega) (by omega) hχ
  have hMpos : 0 < 4 * 2 ^ e * q * d := by
    have := hq.pos; have := hd.pos; positivity
  have hNM : (N : ℝ) ≤ 4 * 2 ^ e * q * d := by
    exact_mod_cast Nat.le_of_dvd hMpos (hdvd χ hχ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have upper : ∀ χ : DirichletCharacter ℂ N, GlobalTheoryTheory.IsCharE (2 ^ e) q d χ → ∀ ρ : ℂ,
      0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction χ ρ = 0 →
      ρ.re ≤ 1 - min c₀ (1 / 400) / Real.log (4 * 2 ^ e * q * d * (|ρ.im| + 3)) := by
    intro χ hχ ρ h0 h1 hz
    set M : ℝ := 4 * 2 ^ e * q * d with hM
    have ht := abs_nonneg ρ.im
    have hmin : 0 < min c₀ (1 / 400 : ℝ) := lt_min hc₀ (by norm_num)
    have hlog1 : 1 ≤ Real.log (M * (|ρ.im| + 3)) := by
      rw [Real.le_log_iff_exp_le (by nlinarith)]
      have := Real.exp_one_lt_d9
      nlinarith
    by_cases hreg : Formalism.ZeroFreeDirichlet.InRegion c₀ N ρ
    · obtain ⟨h2, hne, him, -⟩ := hZ N χ ρ hreg
        ⟨Or.inr (fun h => by rw [h] at h1; simp at h1), hz⟩
      have := real_zero_le hq.ne_zero hd.ne_zero hbox hχ (hdvd χ hχ) h2 hne h0 him hz
      have h3 : min c₀ (1 / 400) / Real.log (M * (|ρ.im| + 3)) ≤ 1 / 400 :=
        (div_le_self hmin.le hlog1).trans (min_le_right _ _)
      linarith
    · unfold Formalism.ZeroFreeDirichlet.InRegion at hreg
      have hpos : 0 < Real.log ((N : ℝ) * (|ρ.im| + 2)) := Real.log_pos (by nlinarith)
      have hle : Real.log ((N : ℝ) * (|ρ.im| + 2)) ≤ Real.log (M * (|ρ.im| + 3)) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have h3 : min c₀ (1 / 400) / Real.log (M * (|ρ.im| + 3)) ≤
          c₀ / Real.log ((N : ℝ) * (|ρ.im| + 2)) :=
        div_le_div₀ hc₀.le (min_le_left _ _) hpos hle
      linarith [not_le.mp hreg]
  refine ⟨hdvd χ hχ, fun ρ h0 h1 hz => ⟨?_, upper χ hχ ρ h0 h1 hz⟩⟩
  have hz' := ((GlobalTheory.Mem.An.zeros_symm_one_sub N χ hχ.1 ρ h0 h1).1).mp hz
  have := upper χ⁻¹ (isCharE_inv hχ) (1 - ρ) (by simp [h1]) (by simp [h0]) hz'
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
    abs_neg] at this
  linarith
end GlobalTheory.HostZeroFree
