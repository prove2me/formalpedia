-- Prove2me | solution 1 for GlobalTheory.Lin.PsiRel.psiAP_relative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:18:29.279933+00:00
-- url     : https://prove2.me/submissions/b0a1e719-89c7-4a9d-842c-3be3f55a294b

import Mathlib
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ZerosDisc
import Definitions.hex_a4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumRpowZerosLeStatement
import Definitions.hex_58.hex_94.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RepulsionStatement
import Definitions.hex_d2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitFormulaDirichletZerosRightHalfStatement
import Definitions.hex_67.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExceptionalDirichletZeroUniqueZeroFreeRegionStatement
import Definitions.hex_3a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChebyshevPsiProgressionRelativeError
import Theorems.hex_51.hex_8d.Thm_GlobalTheory_Lin_PsiRel_struct
import Theorems.hex_46.hex_9c.Thm_GlobalTheory_Lin_PsiRel_mainLower
import Theorems.hex_14.hex_9d.Thm_GlobalTheory_Lin_PsiRel_realEnd
import Theorems.hex_89.hex_be.Thm_GlobalTheory_Lin_PsiRel_etaChoice
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_22.hex_a4.Thm_GlobalTheory_PowerSumSecond_core
import Theorems.hex_db.hex_ea.Thm_GlobalTheory_T_exceptionalDirichletZero_unique_zeroFreeRegion
import Theorems.hex_ec.hex_da.Thm_GlobalTheory_T_exists_sum_characters_finsum_zeros_rpow_re_sub_one_le
import Theorems.hex_d8.hex_63.Thm_GlobalTheory_T_explicit_formula_dirichlet_zeros_right_half
import Theorems.hex_61.hex_9b.Thm_GlobalTheory_T_one_sub_re_ge_of_exceptional_zero_repulsion
import Theorems.hex_9e.hex_50.Thm_GlobalTheory_ZeroGapNearOne_log_pos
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
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology GlobalTheory.Lin
open scoped Classical
open GlobalTheory GlobalTheory.Lin GlobalTheory.Lin.PsiRel
set_option maxHeartbeats 1000000
namespace GlobalTheory.Lin.PsiRel
theorem _root_.solution : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₀ → ∃ c₂ c₃ C : ℝ, 0 < c₂ ∧ 0 < c₃ ∧ 0 < C ∧ ∀ (M : ℕ) [NeZero M] (b : ℕ) (θ : ℤ) (β u : ℝ), 3 ≤ M → Nat.Coprime b M → ExcData c₁ M b θ β → (M : ℝ) ^ c₂ ≤ u → |(M.totient : ℝ) * psiAP M b u - (u - θ * (u ^ β / β))| ≤ C * (Real.exp (-c₃ * Real.log u / Real.log M) + Real.exp (-Real.sqrt (c₃ * Real.log u))) * (u - θ * (u ^ β / β)) := by
  obtain ⟨c₀, hc₀, hX⟩ := GlobalTheory.T.exceptionalDirichletZero_unique_zeroFreeRegion
  refine ⟨c₀, hc₀, fun c₁ hc₁ hc₁' => ?_⟩
  obtain ⟨c, hc, hX⟩ := hX c₁ hc₁ hc₁'
  obtain ⟨d, hd, hD⟩ := GlobalTheory.T.one_sub_re_ge_of_exceptional_zero_repulsion
  obtain ⟨Ce, hCe, hE⟩ := GlobalTheory.T.explicit_formula_dirichlet_zeros_right_half
  obtain ⟨A, Ca, η₀, hA, hCa, hη₀, hZ⟩ := GlobalTheory.T.exists_sum_characters_finsum_zeros_rpow_re_sub_one_le
  obtain ⟨c', K, R₁, hc', hc'', hK, hη⟩ := etaChoice c d hc hd
  obtain ⟨c₂, c₃, C, hc₂, hc₃, hC, hR⟩ := realEnd Ce Ca η₀ c' K (min 1 c) (max (max R₁ A) 8) hCe hCa hη₀ hc'
    (by linarith) (by positivity)
  refine ⟨c₂, c₃, C, hc₂, hc₃, hC, fun M _ b θ β u hM hb hexc hu => ?_⟩
  obtain ⟨hX1, hX2, hX3⟩ := hX M hM
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le (Real.rpow_pos_of_pos hM0 _) hu
  obtain ⟨V, rfl⟩ : ∃ V, u = Real.exp V := ⟨Real.log u, (Real.exp_log hu0).symm⟩
  rw [Real.log_exp]
  set m := Real.log M with hm
  have hMm : (M : ℝ) = Real.exp m := (Real.exp_log hM0).symm
  have hm1 : 1 ≤ m := by
    rw [hm, Real.le_log_iff_exp_le hM0]; linarith [Real.exp_one_lt_d9]
  have hV : c₂ * m ≤ V := by
    rw [hMm, ← Real.exp_mul, Real.exp_le_exp] at hu; linarith
  have hs0 : 0 ≤ √V := Real.sqrt_nonneg V
  have hL : max (max R₁ A) 8 * (10 * m + √V) ≤ V := (hR m V 1 hm1 hV).2.1
  have hV0 : 0 < V := (hR m V 1 hm1 hV).1
  have hfin := fun w => (hR m V w hm1 hV).2.2
  clear hR
  set L := 10 * m + √V with hLd
  have hL1 : 10 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hL8 : 8 * L ≤ V := le_trans (by gcongr; exact le_max_right _ _) hL
  have hLA : A * L ≤ V := le_trans (by gcongr; exact (le_max_right _ _).trans (le_max_left _ _)) hL
  have hLR : R₁ ≤ V / L := by
    rw [le_div_iff₀ hL0]
    exact le_trans (by gcongr; exact (le_max_left _ _).trans (le_max_left _ _)) hL
  set T := Real.exp (8 * m + √V) with hT
  have hT2 : 2 ≤ T := by linarith [Real.add_one_le_exp (8 * m + √V)]
  have hTu : T ≤ Real.exp V := Real.exp_le_exp.2 (by linarith)
  have hTA : ((M : ℝ) * T) ^ A ≤ Real.exp V := by
    rw [hMm, hT, ← Real.exp_add, ← Real.exp_mul, Real.exp_le_exp]; nlinarith
  have hlog : ∀ ρ : ℂ, |ρ.im| ≤ T → 0 < Real.log (M * (|ρ.im| + 2)) ∧ Real.log (M * (|ρ.im| + 2)) ≤ L := by
    intro ρ hρ
    have h0 := abs_nonneg ρ.im
    refine ⟨Real.log_pos (by nlinarith), ?_⟩
    rw [Real.log_le_iff_le_exp (by positivity)]
    have : Real.exp L = M * (M * T) := by
      rw [hMm, hT, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hLd]; ring
    rw [this]; gcongr; nlinarith
  have hzf : ∀ (χ : DirichletCharacter ℂ M), ∀ ρ ∈ zerosBox χ (1 / 2) T,
      (ρ.im = 0 ∧ IsExc c₁ χ ρ.re) ∨ ρ.re ≤ 1 - c / L := by
    intro χ ρ hρ
    refine (hX3 χ ρ hρ.2.1 hρ.2.2.2).imp_right fun h => h.trans ?_
    obtain ⟨h1, h2⟩ := hlog ρ hρ.2.2.1
    gcongr
  have core : ∀ a w : ℝ, 0 ≤ a → min 1 c * Real.exp (-(3 * m)) ≤ w →
      Real.exp (-(a * (V / L) / 2)) ≤ K * w * Real.exp (-(c' * (V / L))) →
      Real.exp V * w / 4 ≤ Real.exp V - θ * (Real.exp V ^ β / β) →
      ((θ = 0 ∧ ∀ (χ : DirichletCharacter ℂ M), ∀ ρ ∈ zerosBox χ (1 / 2) T, ρ.re ≤ 1 - a / L) ∨
      ∃ χ₁ : DirichletCharacter ℂ M, χ₁ ^ 2 = 1 ∧ χ₁ (b : ZMod M) = θ ∧ (β : ℂ) ∈ zerosBox χ₁ (1 / 2) T ∧
        ord χ₁ β = 1 ∧ ∀ (χ : DirichletCharacter ℂ M), ∀ ρ ∈ zerosBox χ (1 / 2) T,
          (χ = χ₁ ∧ ρ = β) ∨ ρ.re ≤ 1 - a / L) →
      |(M.totient : ℝ) * psiAP M b (Real.exp V) - (Real.exp V - θ * (Real.exp V ^ β / β))| ≤
        C * (Real.exp (-c₃ * V / m) + Real.exp (-√(c₃ * V))) * (Real.exp V - θ * (Real.exp V ^ β / β)) := by
    intro a w ha hw h1 h2 h3
    have s1 := struct M b hb θ β (Real.exp V) T (a / L) _ hu0 (by positivity)
      (fun χ => hE M χ (Real.exp V) T hT2 hTu) h3
    have s2 := hZ M T (Real.exp V) (a / L) hT2 hTA (by positivity)
    have s3 := hfin w hw
    have e1 : Real.log (M * Real.exp V * T) = m + V + (8 * m + √V) := by
      rw [hMm, hT, ← Real.exp_add, ← Real.exp_add, Real.log_exp]
    have e2 : Real.exp V / T = Real.exp V * Real.exp (-(8 * m + √V)) := by
      rw [Real.exp_neg, div_eq_mul_inv]
    have e3 : √(Real.exp V) * (M : ℝ) ^ 3 = Real.exp V * (Real.exp (-(V / 2)) * Real.exp (3 * m)) := by
      rw [← Real.exp_half, hMm, ← Real.exp_nat_mul]
      simp only [← Real.exp_add]; congr 1; push_cast; ring
    have e4 : Real.exp V ^ (-(a / L) / 2) = Real.exp (-(a * (V / L) / 2)) := by
      rw [← Real.exp_mul]; congr 1; ring
    have e5 : Real.exp V ^ (-η₀) = Real.exp (-(η₀ * V)) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [e1, e2, e3] at s1
    rw [e4, e5] at s2
    have s4 := s2.trans (mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) hCa.le)
    have s5 := mul_le_mul_of_nonneg_left s4 (show 0 ≤ 2 * Real.exp V by positivity)
    have s6 := mul_le_mul_of_nonneg_left s3 hu0.le
    have s7 := mul_le_mul_of_nonneg_left h2
      (show 0 ≤ C * (Real.exp (-c₃ * V / m) + Real.exp (-√(c₃ * V))) by positivity)
    rw [← hMm] at s6
    linarith
  have hx3 : Real.exp (-(3 * m)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hmin1 : min 1 c * Real.exp (-(3 * m)) ≤ 1 :=
    mul_le_one₀ (min_le_left _ _) (Real.exp_pos _).le hx3
  have hVL : 0 ≤ V / L := by positivity
  rcases hexc with ⟨h0, hno⟩ | ⟨χ₁, hχ₁, hθ⟩
  · refine core c 1 hc.le hmin1 ?_ ?_ (Or.inl ⟨h0, fun χ ρ hρ => (hzf χ ρ hρ).resolve_left fun h => hno _ _ h.2⟩)
    · rw [mul_one]
      refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le hK)
      apply Real.exp_le_exp.2; nlinarith
    · rw [h0]; simp only [Int.cast_zero, zero_mul]; linarith
  · obtain ⟨hne, hβ1, hz, ho, hlow⟩ := hX2 χ₁ β hχ₁
    have hβ2 : β < 1 := hχ₁.2.2.1
    obtain ⟨a, ha, hor, hexp⟩ := hη ((1 - β) * L) (V / L) (mul_pos (by linarith) hL0) hVL hLR
    have hθ1 : (θ : ℝ) ≤ 1 := by
      have := χ₁.norm_le_one (b : ZMod M)
      rw [hθ, Complex.norm_intCast] at this
      exact (le_abs_self _).trans this
    refine core a _ ha (le_min hmin1 ?_) hexp ?_ (Or.inr ⟨χ₁, hχ₁.1, hθ, ⟨?_, ?_, ?_, hz⟩, ho, ?_⟩)
    · have h1 : Real.exp (-(3 * m)) = 1 / (M : ℝ) ^ 3 := by
        rw [hMm, ← Real.exp_nat_mul, Real.exp_neg, one_div]; norm_num
      have h2 : m ≤ M := by rw [hMm]; linarith [Real.add_one_le_exp m]
      have h3 : c / (M : ℝ) ^ 3 ≤ c / ((M : ℝ) ^ 2 * m) := by
        rw [pow_succ (M : ℝ) 2]; gcongr
      have h4 : min 1 c * (1 / (M : ℝ) ^ 3) ≤ c / (M : ℝ) ^ 3 := by
        rw [mul_one_div]; gcongr; exact min_le_right _ _
      rw [h1]; nlinarith
    · refine le_trans ?_ (mainLower θ β V hθ1 hβ1 hβ2 (by linarith))
      gcongr; linarith
    · simp only [Complex.ofReal_re]; linarith
    · simpa using hβ2
    · simp only [Complex.ofReal_im, abs_zero]; linarith
    · intro χ ρ hρ
      rcases hor with rfl | rfl
      · refine (hzf χ ρ hρ).imp_left fun h => ?_
        obtain ⟨h1, h2⟩ := hX1 χ χ₁ _ _ h.2 hχ₁
        exact ⟨h1, Complex.ext (by simpa using h2) (by simpa using h.1)⟩
      · by_cases h : χ = χ₁ ∧ ρ = β
        · exact Or.inl h
        · right
          have := hD M χ₁ χ β L ρ hne hχ₁.1 hβ2 (by linarith) hz hρ.2.2.2 hρ.1 hρ.2.1
            (by tauto) (hlog ρ hρ.2.2.1).2
          linarith
end GlobalTheory.Lin.PsiRel
