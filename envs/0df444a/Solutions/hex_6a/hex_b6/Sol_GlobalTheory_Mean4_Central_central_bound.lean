-- Prove2me | solution 1 for GlobalTheory.Mean4.Central.central_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:02:05.550586+00:00
-- url     : https://prove2.me/submissions/5384daa0-b5c4-4c1f-9777-adf0009bc319

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_6c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalPowerSum
import Definitions.hex_57.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatValueCoefficientBound
import Theorems.hex_4b.hex_c9.Thm_GlobalTheory_Mean4_Central_exists_point
import Theorems.hex_a8.hex_41.Thm_GlobalTheory_Mean4_Central_degFl_C_mul
import Theorems.hex_41.hex_97.Thm_GlobalTheory_Mean4_Central_pLow_zero
import Theorems.hex_8d.hex_5a.Thm_Formalism_DegreeFormula_PPowSum_degFl_C_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_89.hex_81.Thm_GlobalTheory_FlagPoly_shF_totF_pSum_mul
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.Central
namespace GlobalTheory.Mean4.Central
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (A : SlopeTestRemainingChoices Y), ∀ (Φ : ℝ → Fn Y) (hh : Fn Y), ∀ Cf B₀ a b : ℝ, 48 ≤ B₀ → Degrees A → FlagHt D.what₂.Tau Y.N hh → FlatVal A Φ → FlatBd Y Cf → ExactAt Φ hh B₀ a b → |(Y.j : ℝ) * a + Y.N * b| ≤ Cf * Y.N * lg D B₀ := by
  intro D Y A Φ hh Cf B₀ a b hB hdeg hH hV hBd hE
  obtain ⟨τ⟩ : Nonempty D.what₂.Tau := ⟨D.eTau.symm 1⟩
  obtain ⟨Q₀, hQ, hQ1⟩ := exists_point D.what₂.Tau Y.N
  have hN : 1 ≤ Y.N := by have := Y.j_lt; omega
  let Q : D.what₂.Tau → ℕ → Pol D.what₂.Tau Y.N := fun σ k => if σ = τ ∧ k = 1 then Q₀ else 0
  have hCof : Cof Y Q := by
    intro σ k _ _
    by_cases h : σ = τ ∧ k = 1
    · simp only [Q, if_pos h]
      rw [h.2]
      simpa using hQ
    · simp only [Q, if_neg h]
      exact isHomogeneous_zero _ _ _
  have hcomb : comb Y Q = pSum τ 1 * Q₀ := by
    unfold comb
    rw [Finset.sum_eq_single τ, Finset.sum_eq_single 1]
    · simp [Q]
    · intro k _ hk; simp [Q, hk]
    · intro h; exact absurd (Finset.mem_Icc.2 ⟨le_rfl, hN⟩) h
    · intro σ _ hσ; simp [Q, hσ]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrest : ∀ p, restTerm Y p Q = 0 := by
    intro p
    unfold restTerm
    rw [Finset.sum_eq_zero, mul_zero]
    intro σ _
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : k ≠ 1 := by have := (Finset.mem_Icc.1 hk).1; omega
    simp [Q, hk1]
  have hsh : shAll Y (pSum τ 1 * Q₀) = Y.j := by
    unfold shAll
    rw [Finset.sum_congr rfl fun σ _ => (GlobalTheory.FlagPoly.shF_totF_pSum_mul D.what₂.Tau Y.N Y.j 1 Q₀ σ τ le_rfl).1]
    simp only [Nat.sub_self, pLow_zero _ _ _ Y.j_lt, degFl_C_mul, hQ1]
    simp
  have htot : totAll Y (pSum τ 1 * Q₀) = Y.N := by
    unfold totAll
    rw [Finset.sum_congr rfl fun σ _ => (GlobalTheory.FlagPoly.shF_totF_pSum_mul D.what₂.Tau Y.N Y.j 1 Q₀ σ τ le_rfl).2]
    simp [hQ1]
  have h1 := hE Q hCof
  simp only [hrest, Finset.sum_const_zero] at h1
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [hcomb, hsh, htot, hH.2.2.1 τ Q₀ hQ, hV B₀ (by linarith) τ Q₀ hQ, hQ1, hdeg.2.1] at h2
  have hw := hdeg.1
  have hvol : 0 < ∑ c, A.w c := Finset.sum_pos (fun c _ => hw c) Finset.univ_nonempty
  have h3 : (∑ c, A.w c) * ((Y.j : ℝ) * a + Y.N * b) = -∑ c, A.w c * Y.htDetT B₀ c τ := by linarith
  have h4 : |∑ c, A.w c * Y.htDetT B₀ c τ| ≤ (∑ c, A.w c) * (Cf * Y.N * lg D B₀) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [abs_mul, abs_of_pos (hw c)]
    exact mul_le_mul_of_nonneg_left (hBd B₀ hB c τ) (hw c).le
  refine le_of_mul_le_mul_left ?_ hvol
  rw [← abs_of_pos hvol, ← abs_mul, h3, abs_neg, abs_of_pos hvol]
  exact h4
end GlobalTheory.Mean4.Central
