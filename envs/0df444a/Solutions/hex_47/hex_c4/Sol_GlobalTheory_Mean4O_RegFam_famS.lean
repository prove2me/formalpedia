-- Prove2me | solution 1 for GlobalTheory.Mean4O.RegFam.famS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:35:34.803291+00:00
-- url     : https://prove2.me/submissions/52c5a91c-af63-483b-a714-fc41544c2758

import Mathlib
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_41.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulLogInvSqDivLeSmall
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpAndLogPowerLeLinear
import Definitions.hex_a6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtSubConst
import Theorems.hex_2a.hex_27.Thm_GlobalTheory_Mean4O_RegFam_levi_nonneg
import Theorems.hex_55.hex_cd.Thm_GlobalTheory_Mean4O_RegFam_psh_of_levi
import Theorems.hex_14.hex_bf.Thm_GlobalTheory_Mean4O_RegFam_leviAt_sub_const
import Theorems.hex_c1.hex_e2.Thm_GlobalTheory_Mean4O_RegFam_abs_levi_le
import Theorems.hex_64.hex_90.Thm_GlobalTheory_Mean4O_RegFam_abs_levi_lin_le
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5a.hex_f1.Thm_GlobalTheory_Mean4O_Deg_leviAt_add
import Theorems.hex_62.hex_15.Thm_GlobalTheory_Mean4O_Deg_leviAt_const
import Theorems.hex_5d.hex_43.Thm_GlobalTheory_Mean4O_Deg_leviAt_rsmul
import Theorems.hex_40.hex_b0.Thm_GlobalTheory_Mean4O_Deg_smooth_const
import Theorems.hex_01.hex_eb.Thm_GlobalTheory_exp_neg_and_log_pow_div_le_mul
import Theorems.hex_5f.hex_ff.Thm_GlobalTheory_mul_log_inv_sq_div_le_small
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_f3.hex_9d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_of_isPosPot
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.RegFam
open GlobalTheory.Mean4O.Deg (leviAt_add leviAt_rsmul leviAt_const smooth_const)
variable {e : ℕ} {M : Man e} {ι : Type} [Fintype ι] {N : ℕ} {F : An M ι N}
namespace GlobalTheory.Mean4O.RegFam
theorem _root_.solution (hth : ∀ u σ, IsPotential (M.A σ) (F.th u σ)) (ha : ∀ σ, IsPotential (M.A σ) (F.a σ))
    (hlin : ∀ σ j, ∀ y ∈ ((M.A σ).chart j).target, ∀ w, IsLinearMap ℝ fun u => leviAt (M.A σ) (F.th u σ) j y w)
    (h : F.InS) {d : ι → Fin N → ℝ} (hQ : F.QPolBd d) (hS : F.Size) : F.FamS := by
  obtain ⟨s₀, hs₀, C, h⟩ := h
  obtain ⟨-, -, -, Cs, hCs⟩ := hS
  choose c hc hca using fun σ => (hQ σ).2.1
  obtain ⟨σ₀, hσ₀⟩ := Finite.exists_min c
  choose Ct hCt ht using fun σ => abs_levi_lin_le (M.bd σ).2.2.1 (M.bd σ).2.2.2.1 (fun u => F.th u σ)
    (fun u => hth u σ) (hlin σ)
  choose Ca hCa hab using fun σ => abs_levi_le (M.bd σ).2.2.1 (M.bd σ).2.2.2.1 (ha σ)
  obtain ⟨C₃, hC₃⟩ := GlobalTheory.exp_neg_and_log_pow_div_le_mul 1
  intro Λ
  set B : ℝ := |C| * |Λ| with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨s₁, hs₁, hs₁', h₁⟩ := GlobalTheory.mul_log_inv_sq_div_le_small B 1 (c σ₀) (hc σ₀)
  have hSt : 0 ≤ (∑ σ, Ct σ) * |Λ| := mul_nonneg (Finset.sum_nonneg fun σ _ => hCt σ) (abs_nonneg _)
  have hSa : 0 ≤ ∑ σ, Ca σ := Finset.sum_nonneg fun σ _ => hCa σ
  have hSs : 0 ≤ |Cs| * |Λ| := by positivity
  have hS3 : 0 ≤ B * |C₃| := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (∑ σ, Ct σ) * |Λ| + ∑ σ, Ca σ + |Cs| * |Λ| + 2 * B + 2 * (B * |C₃|) + 1 := ⟨_, rfl⟩
  refine ⟨min s₀ s₁, lt_min hs₀ hs₁, K, fun u hu huΛ s hs hss σ => ?_⟩
  have hs1 : s ≤ s₁ := hss.trans (min_le_right _ _)
  have hsle : s ≤ 1 := by linarith
  have huΛ' : ‖u‖ ≤ |Λ| := huΛ.trans (le_abs_self _)
  have hCB : C * ‖u‖ ≤ B := mul_le_mul (le_abs_self _) huΛ' (norm_nonneg _) (abs_nonneg _)
  obtain ⟨hg, hp, hb⟩ := h u hu s hs (hss.trans (min_le_left _ _)) _ rfl σ
  have hlog : Real.log ((s ^ 2)⁻¹) = 2 * Real.log (1 / s) := by
    rw [one_div, ← inv_pow, Real.log_pow]; norm_num
  have hl0 : 0 ≤ Real.log (1 / s) := Real.log_nonneg ((one_le_div hs).2 hsle)
  have hq0 : 0 ≤ Real.log ((s ^ 2)⁻¹) / (s ^ 2)⁻¹ := by rw [hlog]; positivity
  have hsmall : C * ‖u‖ * (Real.log ((s ^ 2)⁻¹) / (s ^ 2)⁻¹) ≤ s * c σ := by
    have a := h₁ s hs hs1
    have b := mul_le_mul_of_nonneg_right hCB hq0
    have c' : min (c σ₀ / 2) (1 / 4) ≤ c σ := (min_le_left _ _).trans (by linarith [hσ₀ σ, hc σ₀])
    have := mul_le_mul_of_nonneg_left c' hs.le
    linarith
  obtain ⟨-, -, hO, hOp, -, hr, -⟩ := M.bd σ
  have hO0 := levi_nonneg (ReciprocityTheory.AnForm.P.TailBoundAlt.isPsh_of_isPosPot _ _ hOp)
  have pF := isPotential_ofFun _ _ hg
  have pO := fun t => isPotentialRsmul _ t _ hO
  have pθ := isPotentialAdd _ _ _ (hth u σ) (isPotentialRsmul _ s _ (ha σ))
  have pP : IsPotential (M.A σ) (F.form u s (F.phS u s) σ) := isPotentialAdd _ _ _ pθ pF
  have hg' : (M.A σ).Smooth fun x => F.phS u s σ x - B := fun j => (hg j).sub contDiffOn_const
  have pF' := isPotential_ofFun _ _ hg'
  have hpsh : IsPsh (M.A σ) (F.form u s (F.phS u s) σ) := by
    refine psh_of_levi pP fun j y hy w => ?_
    have a := levi_nonneg hp j hy w
    have b := levi_nonneg (hca σ) j hy w
    rw [leviAt_add _ (isPotentialAdd _ _ _ (hth u σ) pF) (pO _) j hy, leviAt_add _ (hth u σ) pF j hy,
      leviAt_rsmul] at a
    rw [leviAt_add _ (ha σ) (pO _) j hy, leviAt_rsmul] at b
    rw [An.form, leviAt_add _ pθ pF j hy, leviAt_add _ (hth u σ) (isPotentialRsmul _ s _ (ha σ)) j hy, leviAt_rsmul]
    have c₁ := mul_le_mul_of_nonneg_right hsmall (hO0 j hy w)
    have c₂ := mul_nonneg hs.le b
    linarith
  have hθ : ∀ j, ∀ y ∈ ((M.A σ).chart j).target, ∀ w,
      |leviAt (M.A σ) (F.th u σ + (F.a σ).rsmul s) j y w| ≤ K * leviAt (M.A σ) (M.Om σ) j y w := by
    intro j y hy w
    rw [leviAt_add _ (hth u σ) (isPotentialRsmul _ s _ (ha σ)) j hy, leviAt_rsmul]
    have a : Ct σ * ‖u‖ ≤ (∑ σ, Ct σ) * |Λ| :=
      mul_le_mul (Finset.single_le_sum (fun i _ => hCt i) (Finset.mem_univ σ)) huΛ' (norm_nonneg _)
        (Finset.sum_nonneg fun σ _ => hCt σ)
    have b : Ca σ ≤ ∑ σ, Ca σ := Finset.single_le_sum (fun i _ => hCa i) (Finset.mem_univ σ)
    have c₁ : |s * leviAt (M.A σ) (F.a σ) j y w| ≤ |leviAt (M.A σ) (F.a σ) j y w| := by
      rw [abs_mul, abs_of_pos hs]
      exact mul_le_of_le_one_left (abs_nonneg _) hsle
    have c₂ : Ct σ * ‖u‖ + Ca σ ≤ K := by linarith
    have c₃ := mul_le_mul_of_nonneg_right c₂ (hO0 j hy w)
    have := ht σ u j y hy w
    have := hab σ j y hy w
    refine (abs_add_le _ _).trans ?_
    linarith
  have hEq : ∀ j, ∀ y ∈ ((M.A σ).chart j).target, ∀ w, leviAt (M.A σ) (F.form u s (F.phS u s) σ) j y w =
      leviAt (M.A σ) (F.th u σ + (F.a σ).rsmul s + LocPot.ofFun fun x => F.phS u s σ x - B) j y w := by
    intro j y hy w
    rw [An.form, leviAt_add _ pθ pF j hy, leviAt_add _ pθ pF' j hy, leviAt_sub_const hg B j hy]
  refine ⟨hg, hpsh, ⟨pP, fun _ => F.th u σ + (F.a σ).rsmul s + LocPot.ofFun fun x => F.phS u s σ x - B,
    fun _ => 1 / 3, fun _ => ⟨⟨_, _, rfl, pθ, ?_, ?_, ?_, fun x hx => ⟨?_, ?_⟩, Or.inl hg', fun j y hy _ w => ?_⟩, ?_⟩,
    fun j y hy _ w => ?_⟩, fun x => ⟨⟨?_, ?_⟩, fun hx => ⟨((hb x).2 hx).1, fun hrx => ?_⟩⟩⟩
  · refine psh_of_levi (isPotentialAdd _ _ _ (pO _) pθ) fun j y hy w => ?_
    rw [leviAt_add _ (pO _) pθ j hy, leviAt_rsmul]
    linarith [(abs_le.1 (hθ j y hy w)).1]
  · refine psh_of_levi (isPotentialAdd _ _ _ (pO _) (isPotentialRsmul _ _ _ pθ)) fun j y hy w => ?_
    rw [leviAt_add _ (pO _) (isPotentialRsmul _ _ _ pθ) j hy, leviAt_rsmul, leviAt_rsmul]
    linarith [(abs_le.1 (hθ j y hy w)).2]
  · exact fun j => (hg' j).mono (Set.inter_subset_inter_right _ (Set.preimage_mono (Set.subset_univ _)))
  · have hlr : 1 ≤ Real.log (M.r σ x) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (hr x hx)
    have a := (abs_le.1 (hCs u σ x hx).1).1
    have b : Cs * ‖u‖ ≤ |Cs| * |Λ| := mul_le_mul (le_abs_self _) huΛ' (norm_nonneg _) (abs_nonneg _)
    have c₁ : Cs * ‖u‖ + B ≤ K := by linarith
    have c₂ := mul_le_mul_of_nonneg_right c₁ (zero_le_one.trans hlr)
    have c₃ := le_mul_of_one_le_right hB0 hlr
    have := ((hb x).2 hx).1
    linarith
  · linarith [(hb x).1.2]
  · rw [← hEq j y hy]
    exact levi_nonneg hpsh j hy w
  · rw [abs_of_pos (by norm_num)]
    linarith
  · rw [hEq j y hy, Fin.sum_univ_three]
    ring
  · have a := (hb x).1.1
    rw [hlog] at a
    have b : 2 * (C * ‖u‖) ≤ K := by linarith
    have c₁ := mul_le_mul_of_nonneg_right b hl0
    linarith
  · linarith [(hb x).1.2]
  · have a := ((hb x).2 hx).2.1 hrx
    obtain ⟨b₁, b₂⟩ := hC₃ s hs hsle
    rw [pow_one] at b₂
    have b₃ := mul_le_mul_of_nonneg_right (le_abs_self C₃) hs.le
    have c₁ := mul_le_mul hCB (b₁.trans b₃) (Real.exp_pos _).le hB0
    have c₂ := mul_le_mul hCB (b₂.trans b₃) hq0 hB0
    have c₃ : 2 * (B * |C₃|) ≤ K := by linarith
    have c₄ := mul_le_mul_of_nonneg_right c₃ hs.le
    linarith
end GlobalTheory.Mean4O.RegFam
