-- Prove2me | solution 1 for KallMayerSLP.ValueOfInfo.lpValue_jensen
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:43:44.726901+00:00
-- url     : https://prove2.me/submissions/174cb850-1d4b-4266-9607-e0799f096620

import Mathlib
import Definitions.hex_49.hex_99.Def_KallMayerSLP_ValueOfInfo_eExp
import Theorems.hex_f0.hex_19.Thm_LP_farkas
import Theorems.hex_8a.hex_2f.Thm_LP_strong_duality_matrix

open MeasureTheory Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace KMJ

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def lpV (M : Matrix ι κ ℝ) (d : κ → ℝ) (z : ι → ℝ) : EReal :=
  sInf ((fun y : κ → ℝ => ((d ⬝ᵥ y : ℝ) : EReal)) '' {y | 0 ≤ y ∧ M *ᵥ y = z})

lemma lpV_le (M : Matrix ι κ ℝ) (d : κ → ℝ) (z : ι → ℝ) (y : κ → ℝ) (hy : 0 ≤ y)
    (hyz : M *ᵥ y = z) : lpV M d z ≤ ((d ⬝ᵥ y : ℝ) : EReal) :=
  sInf_le ⟨y, ⟨hy, hyz⟩, rfl⟩

lemma lpV_ne_top_feasible (M : Matrix ι κ ℝ) (d : κ → ℝ) (z : ι → ℝ) (h : lpV M d z ≠ ⊤) :
    ∃ y, 0 ≤ y ∧ M *ᵥ y = z := by
  by_contra hne
  apply h
  unfold lpV
  rw [sInf_eq_top]
  rintro _ ⟨y, ⟨hy, hyz⟩, rfl⟩
  exact absurd ⟨y, hy, hyz⟩ hne

lemma dual_bound (M : Matrix ι κ ℝ) (d : κ → ℝ) (u : ι → ℝ) (hu : ∀ k, (Mᵀ *ᵥ u) k ≤ d k)
    (z : ι → ℝ) : ((u ⬝ᵥ z : ℝ) : EReal) ≤ lpV M d z := by
  unfold lpV
  apply le_sInf
  rintro _ ⟨y, ⟨hy, hyz⟩, rfl⟩
  apply EReal.coe_le_coe_iff.2
  rw [← hyz, dotProduct_mulVec, ← mulVec_transpose]
  unfold dotProduct
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_right (hu k) (hy k)

/-- Farkas for the primal system `y ≥ 0, M y = z`. -/
lemma primal_farkas (M : Matrix ι κ ℝ) (z : ι → ℝ) (h : ¬ ∃ y, 0 ≤ y ∧ M *ᵥ y = z) :
    ∃ p : ι → ℝ, (∀ y, 0 ≤ y → 0 ≤ p ⬝ᵥ (M *ᵥ y)) ∧ p ⬝ᵥ z < 0 := by
  have hF := (LP.farkas (E := κ → ℝ) (fun k => -(LinearMap.proj k : (κ → ℝ) →ₗ[ℝ] ℝ))
    (fun _ => (0 : ℝ)) (fun i => (LinearMap.proj i).comp (Matrix.mulVecLin M)) z).1 (by
      rintro ⟨y, hy1, hy2⟩
      apply h
      refine ⟨y, fun k => ?_, funext fun i => ?_⟩
      · have := hy1 k; simp at this; simpa using this
      · simpa using hy2 i)
  obtain ⟨w, v, hw, hsum, hlt⟩ := hF
  refine ⟨v, fun y hy => ?_, ?_⟩
  · have := congrArg (fun f : Module.Dual ℝ (κ → ℝ) => f y) hsum
    simp [LinearMap.sum_apply] at this
    have hs : 0 ≤ ∑ k, w k * y k := Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (hy k)
    unfold dotProduct
    linarith
  · simpa using hlt

/-- Farkas for the dual system `Mᵀ u ≤ d`. -/
lemma dual_farkas (M : Matrix ι κ ℝ) (d : κ → ℝ) (h : ¬ ∃ u : ι → ℝ, ∀ k, (Mᵀ *ᵥ u) k ≤ d k) :
    ∃ y : κ → ℝ, 0 ≤ y ∧ M *ᵥ y = 0 ∧ d ⬝ᵥ y < 0 := by
  have hF := (LP.farkas (E := ι → ℝ) (κ := Fin 0)
    (fun k => (LinearMap.proj k).comp (Matrix.mulVecLin Mᵀ)) d
    (fun _ => 0) (fun _ => 0)).1 (by
      rintro ⟨u, hu1, -⟩
      exact h ⟨u, fun k => by rw [mulVec_transpose]; simpa using hu1 k⟩)
  obtain ⟨y, z0, hy, hsum, hlt⟩ := hF
  have hz : ∑ j : Fin 0, z0 j • (0 : Module.Dual ℝ (ι → ℝ)) = 0 := by simp
  rw [hz, add_zero] at hsum
  have hz2 : z0 ⬝ᵥ (fun _ => (0:ℝ)) = 0 := by simp
  rw [hz2, add_zero] at hlt
  have key : ∀ u : ι → ℝ, y ⬝ᵥ (Mᵀ *ᵥ u) = 0 := by
    intro u
    have := congrArg (fun f : Module.Dual ℝ (ι → ℝ) => f u) hsum
    simp [LinearMap.sum_apply] at this
    rw [mulVec_transpose]; exact this
  have hMy : M *ᵥ y = 0 := by
    have := key (M *ᵥ y)
    rw [dotProduct_mulVec, vecMul_transpose] at this
    exact dotProduct_self_eq_zero.1 this
  exact ⟨y, hy, hMy, by rw [dotProduct_comm]; exact hlt⟩

lemma lpV_finite (M : Matrix ι κ ℝ) (d : κ → ℝ) (z : ι → ℝ) (htop : lpV M d z ≠ ⊤)
    (hbot : lpV M d z ≠ ⊥) :
    ∃ u : ι → ℝ, (∀ k, (Mᵀ *ᵥ u) k ≤ d k) ∧ lpV M d z = ((u ⬝ᵥ z : ℝ) : EReal) := by
  obtain ⟨y0, hy0, hy0z⟩ := lpV_ne_top_feasible M d z htop
  have hD : ∃ u : ι → ℝ, ∀ k, (Mᵀ *ᵥ u) k ≤ d k := by
    by_contra hD
    obtain ⟨y1, hy1, hMy1, hdy1⟩ := dual_farkas M d hD
    apply hbot
    rw [EReal.eq_bot_iff_forall_lt]
    intro B
    set t : ℝ := max 0 ((d ⬝ᵥ y0 - B + 1) / (-(d ⬝ᵥ y1)))
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : (d ⬝ᵥ y0 - B + 1) / (-(d ⬝ᵥ y1)) ≤ t := le_max_right _ _
    have hneg : 0 < -(d ⬝ᵥ y1) := by linarith
    have hval : d ⬝ᵥ (y0 + t • y1) < B := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      have : (d ⬝ᵥ y0 - B + 1) ≤ t * (-(d ⬝ᵥ y1)) := by
        rwa [div_le_iff₀ hneg] at ht1
      nlinarith
    refine lt_of_le_of_lt (lpV_le M d z (y0 + t • y1) ?_ ?_) (EReal.coe_lt_coe_iff.2 hval)
    · intro k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact add_nonneg (hy0 k) (mul_nonneg ht0 (hy1 k))
    · rw [mulVec_add, mulVec_smul, hMy1, smul_zero, add_zero, hy0z]
  obtain ⟨u, y, hu, hy, hMy, hval, -⟩ :=
    LP.strong_duality_matrix (A := Mᵀ) (b := d) (c := z)
      (by obtain ⟨u, hu⟩ := hD; exact ⟨u, fun k => hu k⟩)
      ⟨y0, hy0, by rw [transpose_transpose]; exact hy0z⟩
  rw [transpose_transpose] at hMy
  refine ⟨u, fun k => hu k, le_antisymm ?_ (dual_bound M d u (fun k => hu k) z)⟩
  calc lpV M d z ≤ ((d ⬝ᵥ y : ℝ) : EReal) := lpV_le M d z y hy hMy
    _ = ((u ⬝ᵥ z : ℝ) : EReal) := by rw [← hval, dotProduct_comm]

lemma lpV_top (M : Matrix ι κ ℝ) (d : κ → ℝ) (z : ι → ℝ) (htop : lpV M d z = ⊤) :
    ∃ p : ι → ℝ, (∀ z', lpV M d z' ≠ ⊤ → 0 ≤ p ⬝ᵥ z') ∧ p ⬝ᵥ z < 0 := by
  have hinf : ¬ ∃ y, 0 ≤ y ∧ M *ᵥ y = z := by
    rintro ⟨y, hy, hyz⟩
    have := lpV_le M d z y hy hyz
    rw [htop, top_le_iff] at this
    exact EReal.coe_ne_top _ this
  obtain ⟨p, hp, hpz⟩ := primal_farkas M z hinf
  refine ⟨p, fun z' hz' => ?_, hpz⟩
  obtain ⟨y, hy, hyz⟩ := lpV_ne_top_feasible M d z' hz'
  rw [← hyz]; exact hp y hy

variable {r : ℕ}

lemma toENNReal_coe_real (x : ℝ) : ((x : ℝ) : EReal).toENNReal = ENNReal.ofReal x := by
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top x), EReal.toReal_coe]

lemma eExp_ge_integral (μ : Measure (Fin r → ℝ)) (g : (Fin r → ℝ) → ℝ) (hg : Integrable g μ)
    (f : (Fin r → ℝ) → EReal) (hfg : ∀ ξ, ((g ξ : ℝ) : EReal) ≤ f ξ) :
    ((∫ ξ, g ξ ∂μ : ℝ) : EReal) ≤ KallMayerSLP.ValueOfInfo.eExp μ f := by
  unfold KallMayerSLP.ValueOfInfo.eExp
  split_ifs with h
  · exact le_top
  have hA : ∫⁻ ξ, ENNReal.ofReal (g ξ) ∂μ ≤ ∫⁻ ξ, (f ξ).toENNReal ∂μ := by
    apply lintegral_mono; intro ξ; dsimp only
    rw [← toENNReal_coe_real]; exact EReal.toENNReal_le_toENNReal (hfg ξ)
  have hB : ∫⁻ ξ, (-f ξ).toENNReal ∂μ ≤ ∫⁻ ξ, ENNReal.ofReal (-g ξ) ∂μ := by
    apply lintegral_mono; intro ξ; dsimp only
    rw [← toENNReal_coe_real]; apply EReal.toENNReal_le_toENNReal
    rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 (hfg ξ)
  have hG2 : ∫⁻ ξ, ENNReal.ofReal (-g ξ) ∂μ ≠ ⊤ := (hg.neg.lintegral_lt_top).ne
  have hBt : ∫⁻ ξ, (-f ξ).toENNReal ∂μ ≠ ⊤ := ne_top_of_le_ne_top hG2 hB
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg,
    ← EReal.coe_ennreal_toReal h, ← EReal.coe_ennreal_toReal hBt, ← EReal.coe_sub,
    EReal.coe_le_coe_iff]
  have h1 := ENNReal.toReal_mono h hA
  have h2 := ENNReal.toReal_mono hG2 hB
  linarith

lemma integral_dot (μ : Measure (Fin r → ℝ)) (z : (Fin r → ℝ) → ι → ℝ)
    (hz : ∀ i, Integrable (fun ξ => z ξ i) μ) (u : ι → ℝ) :
    Integrable (fun ξ => u ⬝ᵥ z ξ) μ ∧
      ∫ ξ, u ⬝ᵥ z ξ ∂μ = u ⬝ᵥ (fun i => ∫ ξ, z ξ i ∂μ) := by
  unfold dotProduct
  refine ⟨integrable_finsetSum _ fun i _ => (hz i).const_mul (u i), ?_⟩
  rw [integral_finsetSum _ fun i _ => (hz i).const_mul (u i)]
  congr 1; funext i
  exact integral_const_mul _ _

theorem jensen (M : Matrix ι κ ℝ) (d : κ → ℝ) (μ : Measure (Fin r → ℝ))
    (z : (Fin r → ℝ) → ι → ℝ) (hz : ∀ i, Integrable (fun ξ => z ξ i) μ) :
    lpV M d (fun i => ∫ ξ, z ξ i ∂μ) ≤
      KallMayerSLP.ValueOfInfo.eExp μ (fun ξ => lpV M d (z ξ)) := by
  set zbar : ι → ℝ := fun i => ∫ ξ, z ξ i ∂μ
  by_cases hbot : lpV M d zbar = ⊥
  · rw [hbot]; exact bot_le
  by_cases htop : lpV M d zbar = ⊤
  · obtain ⟨p, hp, hpz⟩ := lpV_top M d zbar htop
    obtain ⟨hgi, hgint⟩ := integral_dot μ z hz p
    rw [htop]
    unfold KallMayerSLP.ValueOfInfo.eExp
    rw [if_pos]
    have hle : ∀ ξ, ⊤ * ENNReal.ofReal (-(p ⬝ᵥ z ξ)) ≤ (lpV M d (z ξ)).toENNReal := by
      intro ξ
      by_cases hg : p ⬝ᵥ z ξ < 0
      · have : lpV M d (z ξ) = ⊤ := by
          by_contra hne; have := hp (z ξ) hne; linarith
        rw [this]; simp
      · rw [ENNReal.ofReal_of_nonpos (by linarith), mul_zero]; exact bot_le
    have hne : ∫⁻ ξ, ENNReal.ofReal (-(p ⬝ᵥ z ξ)) ∂μ ≠ 0 := by
      intro h0
      have := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hgi
      rw [h0, ENNReal.toReal_zero, sub_zero] at this
      have : 0 ≤ ∫ ξ, p ⬝ᵥ z ξ ∂μ := by rw [this]; exact ENNReal.toReal_nonneg
      rw [hgint] at this; linarith
    refine top_le_iff.1 (le_trans (le_of_eq ?_) (lintegral_mono hle))
    rw [lintegral_const_mul'' _ (f := fun ξ => ENNReal.ofReal (-(p ⬝ᵥ z ξ))) hgi.neg.aemeasurable.ennreal_ofReal, ENNReal.top_mul hne]
  · obtain ⟨u, hu, hval⟩ := lpV_finite M d zbar htop hbot
    obtain ⟨hgi, hgint⟩ := integral_dot μ z hz u
    rw [hval, ← hgint]
    exact eExp_ge_integral μ _ hgi _ fun ξ => dual_bound M d u hu (z ξ)

end KMJ

open KallMayerSLP.ValueOfInfo in
theorem solution {r : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (d : κ → ℝ) (μ : Measure (Fin r → ℝ))
    (z : (Fin r → ℝ) → ι → ℝ) (hz : ∀ i, Integrable (fun ξ => z ξ i) μ) :
    sInf ((fun y : κ → ℝ => ((d ⬝ᵥ y : ℝ) : EReal)) ''
        {y | 0 ≤ y ∧ M *ᵥ y = fun i => ∫ ξ, z ξ i ∂μ}) ≤
      eExp μ (fun ξ => sInf ((fun y : κ → ℝ => ((d ⬝ᵥ y : ℝ) : EReal)) ''
        {y | 0 ≤ y ∧ M *ᵥ y = z ξ})) :=
  KMJ.jensen M d μ z hz
