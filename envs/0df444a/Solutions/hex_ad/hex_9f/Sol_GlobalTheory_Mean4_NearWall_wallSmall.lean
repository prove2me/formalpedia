-- Prove2me | solution 1 for GlobalTheory.Mean4.NearWall.wallSmall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:13.873767+00:00
-- url     : https://prove2.me/submissions/1dd00c0b-a810-40d5-b4fd-b47db61f4bfe

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_27.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqDiscriminantMultipleStatement
import Definitions.hex_3b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSmallnessOfDegrees
import Theorems.hex_25.hex_98.Thm_GlobalTheory_Mean4_NearWall_abs_ev_delPol_le
import Theorems.hex_7b.hex_df.Thm_GlobalTheory_Mean4_NearWall_anti_of_adj
import Theorems.hex_b2.hex_6c.Thm_GlobalTheory_Mean4_NearWall_abs_le_sup
import Theorems.hex_4c.hex_71.Thm_GlobalTheory_Mean4_NearWall_sup_le
import Theorems.hex_14.hex_ea.Thm_GlobalTheory_Mean4_NearWall_offWall_gap
import Theorems.hex_51.hex_15.Thm_GlobalTheory_Mean4_NearWall_offWall_abs
import Theorems.hex_e8.hex_0f.Thm_GlobalTheory_Mean4_NearWall_offWall_rat
import Theorems.hex_09.hex_51.Thm_GlobalTheory_Mean4_NearWall_squeeze_abs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_49.hex_c8.Thm_GlobalTheory_T_flag_degree_eq_discriminant_multiple
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.NearWall
variable {D : D7} (Y : ShimX D.what₂.Tau)
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mean4.NearWall
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (A : SlopeTestRemainingChoices Y), 2 < D.R.f * (Y.N - 1) → Positive A → Squeeze A →
    Heights A → Degrees A → WallSmall A := by
  intro D Y A hf hP hS hH hD
  have hf1 : 1 ≤ D.R.f := by
    rcases Nat.eq_zero_or_pos D.R.f with h | h
    · rw [h] at hf; simp at hf
    · exact h
  have hf1' : (1 : ℝ) ≤ D.R.f := by exact_mod_cast hf1
  have hj := Y.j_lt
  have hj0 := Y.j_pos
  have hN : (0 : ℝ) < Y.N := by exact_mod_cast (by omega : 0 < Y.N)
  have hN1 : (1 : ℝ) ≤ Y.N := by exact_mod_cast (by omega : 1 ≤ Y.N)
  set c₀ : ℝ := 1 / (4 * (Y.N : ℝ)) with hc₀
  have hc0 : 0 < c₀ := by positivity
  have hc4 : c₀ ≤ 1 / 4 := by
    rw [hc₀]; apply one_div_le_one_div_of_le <;> linarith
  obtain ⟨s₁, hs₁, hP⟩ := hP 1
  obtain ⟨t₀, ht₀, C, hH⟩ := hH c₀ hc0
  obtain ⟨hw, -, hD, -⟩ := hD
  obtain ⟨s₂, hs₂, hD⟩ := hD 1
  obtain ⟨cf, hcf, hfl⟩ := GlobalTheory.T.flag_degree_eq_discriminant_multiple D.what₂.Tau Y.N
  set K : ℝ := supAbs Y A.dir + 1 with hK
  have hK0 : 0 < K := by
    have : 0 ≤ supAbs Y A.dir := Real.iSup_nonneg fun _ => abs_nonneg _
    linarith
  have hKd : ∀ τ i, |A.dir τ i| ≤ K := fun τ i => by linarith [abs_le_sup Y A.dir τ i]
  set δ : ℝ := min (min (min s₁ s₂) t₀) (min (c₀ / 2) (1 / (2 * K))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ s₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : δ ≤ s₂ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ3 : δ ≤ t₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ4 : δ ≤ c₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ5 : δ ≤ 1 / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
  set M : ℝ := 2 ^ Fintype.card (D.what₂.Tau × Fin Y.N × Fin Y.N) with hM
  refine ⟨∑ c, ((dimY Y : ℝ) + 1) * (3 * |C|) * (A.w c * (cf * (10 * D.R.f * M))),
    ⌈5 * (D.R.f : ℝ) / δ⌉₊ + 10, ?_⟩
  intro B hB τ₀ u hu hur t ht
  have hB10 : (10 : ℝ) ≤ B := by exact_mod_cast (by omega : 10 ≤ B)
  have hB0 : (0 : ℝ) < B := by linarith
  have hB2 : (2 : ℝ) ≤ B := by linarith
  have htR : (t : ℝ) = 5 * (D.R.f : ℝ) / B := by rw [ht]; push_cast; ring
  have htB : (t : ℝ) * B = 5 * D.R.f := by rw [htR]; field_simp
  have ht0 : (0 : ℝ) < t := by rw [htR]; positivity
  have htδ : (t : ℝ) ≤ δ := by
    have h1 : 5 * (D.R.f : ℝ) / δ ≤ B := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (by omega : ⌈5 * (D.R.f : ℝ) / δ⌉₊ ≤ B)
    rw [div_le_iff₀ hδ0] at h1
    rw [htR, div_le_iff₀ hB0]; linarith
  have ht8 : (t : ℝ) ≤ 1 / 8 := by linarith
  have htK : (t : ℝ) * K ≤ 1 / 2 := by
    have := htδ.trans hδ5
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have ht2 : (t : ℝ) ^ 2 ≤ t := by nlinarith
  have ht2K : (t : ℝ) ^ 2 * K ≤ t / 2 := by nlinarith
  set v := offWall Y τ₀ t u with hv
  have hvr : IsRat Y v := offWall_rat Y τ₀ t u hur
  have hva : ∀ τ i, |v τ i| ≤ 3 / 4 := fun τ i => by
    have := offWall_abs Y τ₀ t c₀ ht0.le u hu τ i
    linarith
  have hvs : supAbs Y v ≤ 1 := sup_le Y v 1 zero_le_one fun τ i => by linarith [hva τ i]
  have hadj : ∀ τ (a b : Fin Y.N), (b : ℕ) = a + 1 → 2 * (t : ℝ) ≤ v τ a - v τ b := by
    intro τ a b hab
    have := offWall_gap Y τ₀ t c₀ u hu τ a b hab
    by_cases h : τ = τ₀ ∧ (b : ℕ) = Y.j
    · exact (this.1 h).ge
    · linarith [this.2 h]
  have hdirt : ∀ τ i, |(t : ℝ) ^ 2 * A.dir τ i| ≤ t / 2 := fun τ i => by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ) ^ 2)]
    exact (mul_le_mul_of_nonneg_left (hKd τ i) (by positivity)).trans ht2K
  have hadj' : ∀ τ (a b : Fin Y.N), (b : ℕ) = a + 1 →
      (t : ℝ) ≤ A.sh v ((t : ℝ) ^ 2) τ a - A.sh v ((t : ℝ) ^ 2) τ b := by
    intro τ a b hab
    have h1 := hadj τ a b hab
    have h2 := abs_le.mp (hdirt τ a)
    have h3 := abs_le.mp (hdirt τ b)
    simp only [SlopeTestRemainingChoices.sh]
    linarith [h2.1, h2.2, h3.1, h3.2]
  have hdomv : Dominant Y v := fun τ a b hab =>
    anti_of_adj (v τ) (fun a b h => by linarith [hadj τ a b h]) a b hab
  have hdom : Dominant Y (A.sh v ((t : ℝ) ^ 2)) := fun τ a b hab =>
    anti_of_adj (A.sh v ((t : ℝ) ^ 2) τ) (fun a b h => by linarith [hadj' τ a b h]) a b hab
  have hjj : Y.j = Y.j - 1 + 1 := by omega
  have hgap : ∀ τ, (t : ℝ) ≤ gap Y v τ := fun τ => by
    have := hadj τ ⟨Y.j - 1, by omega⟩ ⟨Y.j, hj⟩ hjj
    simp only [gap]; linarith
  have hcpt : CptGaps Y c₀ v := fun τ a b hab hb =>
    (offWall_gap Y τ₀ t c₀ u hu τ a b hab).2 fun h => hb h.2
  have hnef : NefCond Y B (A.sh v ((t : ℝ) ^ 2)) := by
    intro τ
    have h1 : supAbs Y (A.sh v ((t : ℝ) ^ 2)) ≤ 1 := sup_le Y _ 1 zero_le_one fun τ i => by
      have h2 := abs_le.mp (hdirt τ i)
      have h3 := abs_le.mp (hva τ i)
      simp only [SlopeTestRemainingChoices.sh]
      rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    have h2 : (t : ℝ) ≤ gap Y (A.sh v ((t : ℝ) ^ 2)) τ := hadj' τ ⟨Y.j - 1, by omega⟩ ⟨Y.j, hj⟩ hjj
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ B - 2)
    have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 4 * D.R.f)
    nlinarith
  refine ⟨hdom, ?_⟩
  have hs0 : (0 : ℚ) < t ^ 2 := by
    have : (0 : ℚ) < t := by exact_mod_cast ht0
    positivity
  have hcast : ((t ^ 2 : ℚ) : ℝ) = (t : ℝ) ^ 2 := by push_cast; ring
  obtain ⟨hsp, hnf⟩ := hP B hB2 v (t ^ 2) hvr hvs hs0 (by rw [hcast]; linarith) (by rw [hcast]; exact hdom)
    (by rw [hcast]; exact hnef)
  obtain ⟨hlo, hup⟩ := hH B hB2 v t hvr hvs (by exact_mod_cast ht0) (by linarith) hgap hcpt hnef
  have hdeg := hD B hB2 v (t ^ 2) hvr hvs hs0 (by rw [hcast]; linarith) hdomv (by rw [hcast]; exact hdom)
  have hL : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hL' : 0 ≤ Real.log (B / (t : ℝ) ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]; linarith
  have hLL : Real.log (B / (t : ℝ) ^ 2) ≤ 3 * Real.log B := by
    have : (3 : ℝ) * Real.log B = Real.log ((B : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
    rw [this]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have : (B : ℝ) ^ 3 * (t : ℝ) ^ 2 = B * ((t : ℝ) * B) ^ 2 := by ring
    rw [this, htB]
    have : (1 : ℝ) ≤ (5 * (D.R.f : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hflag : flagDeg D.what₂.Tau Y.N v ≤ cf * (10 * D.R.f * M) / B := by
    rw [hfl]
    have h1 := abs_ev_delPol_le v (fun τ i => by linarith [hva τ i]) τ₀ ⟨Y.j - 1, by omega⟩ ⟨Y.j, hj⟩
      (by rw [Fin.lt_def]; simp only; omega)
    rw [(offWall_gap Y τ₀ t c₀ u hu τ₀ ⟨Y.j - 1, by omega⟩ ⟨Y.j, hj⟩ hjj).1 ⟨rfl, rfl⟩,
      abs_of_pos (by linarith : (0 : ℝ) < 2 * (t : ℝ))] at h1
    have h2 : cf * (10 * D.R.f * M) / B = cf * (2 * t * M) := by rw [htR]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) hcf.le
  rw [Y.arSelf_sum, Finset.sum_mul, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  have h1 := (hS _ hsp hnf c _).1 fun y _ => hlo y
  have h2 := (hS _ hsp hnf c _).2 (hup c)
  have h3 := squeeze_abs _ C _ _ _ (A.w c * (cf * (10 * D.R.f * M) / B)) _ (by positivity) hL hL' hLL (hdeg c).1
    ((hdeg c).2.trans (mul_le_mul_of_nonneg_left hflag (hw c).le)) h1 h2
  refine h3.trans (le_of_eq ?_)
  ring
end GlobalTheory.Mean4.NearWall
