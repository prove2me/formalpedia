-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.matrixCoeffBounds_imply_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:24:14.864131+00:00
-- url     : https://prove2.me/submissions/74daa67d-2ba7-4a03-9b83-46c6ece3ed65

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_54.hex_e6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_OneParam
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
import Definitions.hex_30.hex_d8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_MatrixCoeffBoundsImplyBound
import Theorems.hex_f5.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_trace_dMat
import Theorems.hex_fe.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_stJ_apply
import Theorems.hex_bb.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_norm_stJ_apply
import Theorems.hex_31.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_l1_le_card_mul_norm
import Theorems.hex_61.hex_fb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_norm_mul_le_n
import Theorems.hex_87.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_act_bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_23.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_one_param
import Theorems.hex_fa.hex_ae.Thm_ReciprocityTheory_ChartRestriction_DS_exp_smul_mem_UJset
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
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
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
theorem _root_.solution : MatrixCoeffBoundsImplyBound := by
  classical
  intro h2 h3a h3b h3c hinf n ε d Λ₀ R
  obtain ⟨C, hC, hB⟩ := h2 n ε d Λ₀
  obtain ⟨K, hK, hT⟩ := h3c n |R|
  set C' : ℝ := C * (n : ℝ) ^ 2 * (1 + |R|) with hC'
  set Cd : ℝ := ∑ a, |d a| with hCd
  set ρb : ℝ := 2 * (n * (|R| * |R|)) with hρb
  have hC'0 : 0 ≤ C' := by positivity
  have hCd0 : 0 ≤ Cd := sum_nonneg fun a _ => abs_nonneg _
  refine ⟨(3 * C' + C' * 1 * ρb + Cd * K + C' * 1 * K) * Real.exp (Cd * ρb), ?_⟩
  intro t ht H _ _ σ lam w ⟨hσ, hw, hw1, hhw, hcas⟩ hlam Y hY hYR
  obtain ⟨bp, bl, ball⟩ := hB t ht (smD ε σ) (smE ε σ) lam ⟨w, hw⟩
    ⟨(isDerivedOn_smE hσ).glRep, hinf n ε H σ hσ, hw1, hhw, hcas⟩ hlam
  let φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] H :=
    { toFun := fun X => ((actM (smE ε σ) X ⟨w, hw⟩ : smD ε σ) : H)
      map_add' := fun X X' => by simp [actM, add_smul, sum_add_distrib]
      map_smul' := fun c X => by simp [actM, smul_sum, smul_smul] }
  have hφ : ∀ X, phiW ε σ w X = φ X := fun X => by rw [phiW, dif_pos hw]; rfl
  let dl : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => trace (dMat d * X)
      map_add' := fun X X' => by rw [Matrix.mul_add, trace_add]
      map_smul' := fun c X => by simp }
  have hsub : ∀ X (c : ℂ), ‖φ X - c • w‖ =
      ‖actM (smE ε σ) X ⟨w, hw⟩ - c • (⟨w, hw⟩ : smD ε σ)‖ := fun X c => rfl
  have hYn : ‖Y‖ ≤ |R| := by
    rw [Matrix.norm_le_iff (abs_nonneg R)]
    intro a b
    refine (le_abs_self _).trans (sq_le_sq.mp ?_)
    refine le_trans ?_ hYR
    calc ‖Y a b‖ ^ 2 ≤ ∑ j, ‖Y a j‖ ^ 2 :=
          single_le_sum (f := fun j => ‖Y a j‖ ^ 2) (fun j _ => by positivity) (mem_univ b)
      _ ≤ S7.hs Y := single_le_sum (f := fun i => ∑ j, ‖Y i j‖ ^ 2)
          (fun i _ => by positivity) (mem_univ a)
  let Yl : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => if InLL ε d a b then Y a b else 0
  let Yp : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => if InNP ε d a b then Y a b else 0
  set Ym := partNM ε d Y with hYm
  have hpart : ∀ (p : Fin n → Fin n → Prop) [∀ a b, Decidable (p a b)],
      ‖(Matrix.of fun a b => if p a b then Y a b else 0 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ |R| := by
    intro p _
    rw [Matrix.norm_le_iff (abs_nonneg R)]
    intro a b
    rw [Matrix.of_apply]
    split_ifs
    · exact (Matrix.norm_entry_le_entrywise_sup_norm Y).trans hYn
    · simp
  have hYmn : ‖Ym‖ ≤ |R| := hpart _
  have hsum : Yl + Yp + Ym = Y := by
    ext a b
    simp only [Yl, Yp, hYm, partNM, Matrix.add_apply, Matrix.of_apply, InLL, InNP, InNM]
    rcases lt_trichotomy a b with h | h | h
    · by_cases he : ε a = ε b <;> by_cases hd : d a = d b <;> simp [h, he, hd, lt_asymm h, eq_comm]
    · subst h; simp
    · by_cases he : ε a = ε b <;> by_cases hd : d a = d b <;> simp [h, he, hd, lt_asymm h, eq_comm]
  have hne : ∀ a b, InNP ε d a b → a ≠ b := by
    rintro a b (h | h) rfl <;> exact lt_irrefl _ h.1
  have hbd : ∀ X : Matrix (Fin n) (Fin n) ℂ, ‖X‖ ≤ |R| → C * l1 X ≤ C' := fun X hX => by
    have := (l1_le_card_mul_norm X).trans (mul_le_mul_of_nonneg_left hX (by positivity))
    calc C * l1 X ≤ C * ((n : ℝ) ^ 2 * |R|) := mul_le_mul_of_nonneg_left this hC
      _ ≤ C' := by rw [hC']; nlinarith [mul_nonneg hC (sq_nonneg (n : ℝ))]
  have hNP : ∀ X : Matrix (Fin n) (Fin n) ℂ, ‖X‖ ≤ |R| → (∀ a b, X a b ≠ 0 → InNP ε d a b) →
      ‖φ X‖ ≤ C' := by
    intro X hX hs
    have h0 : trace (dMat d * X) = 0 := by
      rw [trace_dMat]
      refine sum_eq_zero fun a _ => ?_
      by_contra h
      exact hne a a (hs a a (right_ne_zero_of_mul h)) rfl
    have := act_bound (smE ε σ) ⟨w, hw⟩ d t C X fun a b h => by
      rw [if_neg (hne a b (hs a b h)), zero_smul, sub_zero]; exact bp a b (hs a b h)
    rw [h0, mul_zero, zero_smul, sub_zero] at this
    exact this.trans (hbd X hX)
  have hstn : ∀ X : Matrix (Fin n) (Fin n) ℂ, ‖stJ ε X‖ ≤ 1 * ‖X‖ := fun X => by
    rw [one_mul, Matrix.norm_le_iff (norm_nonneg _)]
    intro a b
    rw [norm_stJ_apply]; exact Matrix.norm_entry_le_entrywise_sup_norm X
  have hdn : ∀ X, ‖dl X‖ ≤ Cd * ‖X‖ := fun X => by
    show ‖trace (dMat d * X)‖ ≤ _
    rw [trace_dMat, hCd, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Matrix.norm_entry_le_entrywise_sup_norm X) (abs_nonneg _)
  have hdl : dl Yl = trace (dMat d * Y) := by
    show trace (dMat d * Yl) = _
    rw [trace_dMat, trace_dMat]
    exact sum_congr rfl fun a _ => by simp [Yl, InLL]
  have hdiag : ∀ a, (Y a a).re = 0 := fun a => by
    have := congrArg Complex.re (congrFun (congrFun hY a) a)
    simp only [Jm, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, conjTranspose_apply,
      Matrix.zero_apply] at this
    split_ifs at this <;> simp at this <;> linarith
  set Z : Matrix (Fin n) (Fin n) ℂ := (((Real.sqrt t)⁻¹ : ℝ) : ℂ) • Y with hZ
  have hZG : inG ε Z := by
    have hY' : Yᴴ * Jm ε + Jm ε * Y = 0 := hY
    show Zᴴ * Jm ε + Jm ε * Z = 0
    rw [hZ, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, ← smul_add, hY', smul_zero]
  have key := N.one_param w hw1 φ dl (stJ ε) hC'0 hCd0 zero_le_one hK ht hdn hstn
    (fun X X' => by simp [stJ, Matrix.mul_add, Matrix.add_mul])
    (fun X => by
      show trace (dMat d * stJ ε X) = starRingEnd ℂ (trace (dMat d * X))
      rw [trace_dMat, trace_dMat, map_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [stJ_apply]; split_ifs <;> simp)
    Yl Yp Ym (Y * Ym - Ym * Y)
    (fun τ => NormedSpace.exp ((τ : ℂ) • Y) * Ym * NormedSpace.exp (-((τ : ℂ) • Y)))
    (by rw [hdl, trace_dMat, Complex.re_sum]; exact sum_eq_zero fun a _ => by simp [hdiag])
    (fun τ hτ => hT Y Ym hYn hYmn τ hτ.1 hτ.2)
    (hNP Yp (hpart _) fun a b h => by
      by_contra h'; exact h (by simp [Yp, h']))
    (hNP _ ((hstn Ym).trans (by simpa using hYmn)) fun a b h => by
      by_contra h'
      apply h
      rw [← norm_eq_zero, norm_stJ_apply, norm_eq_zero]
      simp [hYm, partNM, InNM, h'])
    (by
      rw [hsub]
      refine (act_bound (smE ε σ) ⟨w, hw⟩ d t C Yl fun a b h => bl a b ?_).trans (hbd Yl (hpart _))
      by_contra h'; exact h (by simp [Yl, h']))
    (fun X => by
      rw [hsub]
      refine (ball X).trans ?_
      have h1 := l1_le_card_mul_norm X
      have h0 : 0 ≤ C * Real.sqrt t := by positivity
      calc C * Real.sqrt t * l1 X ≤ C * Real.sqrt t * ((n : ℝ) ^ 2 * ‖X‖) :=
            mul_le_mul_of_nonneg_left h1 h0
        _ ≤ C' * Real.sqrt t * ‖X‖ := by
            rw [hC']
            have : 0 ≤ C * Real.sqrt t * ((n : ℝ) ^ 2 * ‖X‖) * |R| := by positivity
            nlinarith)
    (fun s => σ (NormedSpace.exp ((s : ℂ) • Z)))
    (fun s v => hσ.2.1 _ (exp_smul_mem_UJset hZG s) v)
    (by simp [hσ.1.1])
    (fun s _ => by rw [hsum, ← hφ]; exact h3b n ε H σ w hσ hw Z hZG s)
    (fun s _ => by
      have := h3a n ε H σ w hσ hw _ (exp_smul_mem_UJset hZG s) Ym
      rw [hφ, hφ, ← Matrix.exp_neg] at this
      have e : (s : ℂ) • Z = ((s / Real.sqrt t : ℝ) : ℂ) • Y := by
        rw [hZ, smul_smul]; push_cast; rw [div_eq_mul_inv]
      rw [this, e])
  have hρ : ‖Y * Ym - Ym * Y‖ ≤ ρb := by
    have a1 := (norm_mul_le_n Y Ym).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hYn hYmn (norm_nonneg _) (abs_nonneg _)) (Nat.cast_nonneg n))
    have a2 := (norm_mul_le_n Ym Y).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hYmn hYn (norm_nonneg _) (abs_nonneg _)) (Nat.cast_nonneg n))
    have := norm_sub_le (Y * Ym) (Ym * Y)
    rw [hρb]; linarith
  have hq : -(qForm ε d Y) = dl (Y * Ym - Ym * Y) := by rw [qForm, neg_neg]; rfl
  rw [hq, ← hdl]
  simp only [Complex.ofReal_one, one_smul] at key
  refine key.trans ?_
  rw [div_mul_eq_mul_div]
  have hd2 : ‖dl (Y * Ym - Ym * Y)‖ ≤ Cd * ρb :=
    (hdn _).trans (mul_le_mul_of_nonneg_left hρ hCd0)
  have hρ0 : 0 ≤ ρb := by positivity
  gcongr
end ReciprocityTheory.ChartRestriction.DS.Lap.Base
