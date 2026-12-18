-- Prove2me | solution 1 for QVolTransducer.Supplement.theorem_2_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:17:15.181185+00:00
-- url     : https://prove2.me/submissions/957a4f4c-81d4-43f6-8dde-650e23f55932

import Mathlib
import Definitions.hex_eb.hex_ad.Def_QVolTransducer_Supplement_IsBiAdvSolution

set_option autoImplicit false

open QVolTransducer.Supplement
open scoped ENNReal

namespace T24Aux

variable {H W : Type} [Fintype H] [DecidableEq H] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- `c u ⊗ |k⟩`, the vector `u` scaled by `c` placed in the `k`-th summand of `W ⊗ ℂ²`. -/
noncomputable def emb (k : Fin 2) (c : ℂ) (u : TensorW H W) : TensorW H (TensorW (Fin 2) W) :=
  WithLp.toLp 2 (fun h => WithLp.toLp 2 (fun j => if j = k then c • u h else 0))

lemma advForm_emb (O O' : Matrix H H ℂ) (k l : Fin 2) (c d : ℂ) (u u' : TensorW H W) :
    advForm O O' (emb k c u) (emb l d u') =
      if k = l then (starRingEnd ℂ) c * d * advForm O O' u u' else 0 := by
  unfold advForm emb
  simp only [PiLp.toLp_apply, PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases k <;> fin_cases l <;>
    simp [inner_smul_left, inner_smul_right, Finset.mul_sum] <;>
    (apply Finset.sum_congr rfl; intro h _; apply Finset.sum_congr rfl; intro h' _; ring)

lemma norm_sq_emb (k : Fin 2) (c : ℂ) (u : TensorW H W) :
    ‖emb k c u‖ ^ 2 = ‖c‖ ^ 2 * ‖u‖ ^ 2 := by
  unfold emb
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2 _ u, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [PiLp.toLp_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  fin_cases k <;> simp [norm_smul, mul_pow]

lemma advForm_conj (O O' : Matrix H H ℂ) (v w : TensorW H W) :
    advForm O O' v w = (starRingEnd ℂ) (advForm O' O w v) := by
  unfold advForm
  simp only [map_sum, map_mul, inner_conj_symm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro h' _
  congr 1
  have : (1 - O.conjTranspose * O') = (1 - O'.conjTranspose * O).conjTranspose := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  rw [this, Matrix.conjTranspose_apply]
  rfl

lemma advForm_zero_left (O O' : Matrix H H ℂ) (w : TensorW H W) : advForm O O' 0 w = 0 := by
  simp [advForm]

lemma advForm_zero_right (O O' : Matrix H H ℂ) (v : TensorW H W) : advForm O O' v 0 = 0 := by
  simp [advForm]

end T24Aux

theorem solution {H V W Dp Dm : Type} [Fintype H] [DecidableEq H] [Fintype V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (ψp : Dp → EuclideanSpace ℂ V) (ψm : Dm → EuclideanSpace ℂ V)
    (Op : Dp → Matrix.unitaryGroup H ℂ) (Om : Dm → Matrix.unitaryGroup H ℂ)
    (wp : Dp → TensorW H W) (wm : Dm → TensorW H W)
    (hw : ∀ x y, advForm (Op x : Matrix H H ℂ) (Om y) (wp x) (wm y) =
      2 * inner ℂ (ψp x) (ψm y)) :
    ∃ vp vm : Dp ⊕ Dm → TensorW H (TensorW (Fin 2) W),
      IsBiAdvSolution (Sum.elim ψp ψm) (Sum.elim ψp (fun y => -ψm y))
        (fun z => ((Sum.elim Op Om z : Matrix.unitaryGroup H ℂ) : Matrix H H ℂ)) vp vm ∧
      biAdvCost vp vm ^ 2 ≤
        (⨆ x, ENNReal.ofReal (‖wp x‖ ^ 2)) * (⨆ y, ENNReal.ofReal (‖wm y‖ ^ 2)) := by

  classical
  set A := ⨆ x, ENNReal.ofReal (‖wp x‖ ^ 2) with hA
  set B := ⨆ y, ENNReal.ofReal (‖wm y‖ ^ 2) with hB
  have feas : ∀ α : ℝ, α ≠ 0 → IsBiAdvSolution (Sum.elim ψp ψm) (Sum.elim ψp (fun y => -ψm y))
      (fun z => ((Sum.elim Op Om z : Matrix.unitaryGroup H ℂ) : Matrix H H ℂ))
      (Sum.elim (fun x => T24Aux.emb 0 (α : ℂ) (wp x)) (fun y => T24Aux.emb 1 ((α : ℂ)⁻¹) (wm y)))
      (Sum.elim (fun x => T24Aux.emb 1 (α : ℂ) (wp x))
        (fun y => T24Aux.emb 0 ((α : ℂ)⁻¹) (wm y))) := by
    intro α hα z z'
    have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα
    rcases z with x | y <;> rcases z' with x' | y'
    · simp [T24Aux.advForm_emb]
    · simp only [Sum.elim_inl, Sum.elim_inr, T24Aux.advForm_emb, if_true, hw, Complex.conj_ofReal,
        inner_neg_right, sub_neg_eq_add]
      field_simp
      ring
    · simp only [Sum.elim_inl, Sum.elim_inr, T24Aux.advForm_emb, if_true]
      rw [T24Aux.advForm_conj, hw]
      simp only [map_mul, map_inv₀, Complex.conj_ofReal, map_ofNat, inner_conj_symm,
        inner_neg_left, sub_neg_eq_add]
      field_simp
      ring
    · simp [T24Aux.advForm_emb]
  by_cases h0 : A = 0 ∨ B = 0
  · have hperp : ∀ x y, inner ℂ (ψp x) (ψm y) = 0 := by
      intro x y
      have h2 := hw x y
      rcases h0 with h0 | h0
      · have hx : ENNReal.ofReal (‖wp x‖ ^ 2) = 0 :=
          le_antisymm (h0 ▸ le_iSup (fun x => ENNReal.ofReal (‖wp x‖ ^ 2)) x) zero_le
        rw [ENNReal.ofReal_eq_zero] at hx
        have : wp x = 0 := by
          have : ‖wp x‖ = 0 := by nlinarith [norm_nonneg (wp x)]
          exact norm_eq_zero.mp this
        rw [this, T24Aux.advForm_zero_left] at h2
        have : (2 : ℂ) * inner ℂ (ψp x) (ψm y) = 0 := h2.symm
        simpa using this
      · have hy : ENNReal.ofReal (‖wm y‖ ^ 2) = 0 :=
          le_antisymm (h0 ▸ le_iSup (fun y => ENNReal.ofReal (‖wm y‖ ^ 2)) y) zero_le
        rw [ENNReal.ofReal_eq_zero] at hy
        have : wm y = 0 := by
          have : ‖wm y‖ = 0 := by nlinarith [norm_nonneg (wm y)]
          exact norm_eq_zero.mp this
        rw [this, T24Aux.advForm_zero_right] at h2
        have : (2 : ℂ) * inner ℂ (ψp x) (ψm y) = 0 := h2.symm
        simpa using this
    refine ⟨0, 0, ?_, ?_⟩
    · intro z z'
      rcases z with x | y <;> rcases z' with x' | y'
      · simp [T24Aux.advForm_zero_left]
      · have := hperp x y'
        simp [T24Aux.advForm_zero_left, this]
      · have := hperp x' y
        have h' : inner ℂ (ψm y) (ψp x') = 0 := by
          rw [← inner_conj_symm, this, map_zero]
        simp [T24Aux.advForm_zero_left, h']
      · simp [T24Aux.advForm_zero_left]
    · simp [biAdvCost]
  · push Not at h0
    by_cases htop : A = ⊤ ∨ B = ⊤
    · refine ⟨_, _, feas 1 one_ne_zero, ?_⟩
      have : A * B = ⊤ := by
        rw [ENNReal.mul_eq_top]
        rcases htop with h | h
        · exact Or.inr ⟨h, h0.2⟩
        · exact Or.inl ⟨h0.1, h⟩
      rw [this]
      exact le_top
    · push Not at htop
      have ha : 0 < A.toReal := ENNReal.toReal_pos h0.1 htop.1
      have hb : 0 < B.toReal := ENNReal.toReal_pos h0.2 htop.2
      set a := A.toReal with ha_def
      set b := B.toReal with hb_def
      set t := Real.sqrt b / Real.sqrt a with ht_def
      have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
      have htpos : 0 < t := div_pos hsb hsa
      set α := Real.sqrt t with hα_def
      have hαpos : 0 < α := Real.sqrt_pos.mpr htpos
      have hα2 : α ^ 2 = t := Real.sq_sqrt htpos.le
      refine ⟨_, _, feas α hαpos.ne', ?_⟩
      have hcost : biAdvCost
          (Sum.elim (fun x => T24Aux.emb 0 (α : ℂ) (wp x)) (fun y => T24Aux.emb 1 ((α : ℂ)⁻¹) (wm y)))
          (Sum.elim (fun x => T24Aux.emb 1 (α : ℂ) (wp x))
            (fun y => T24Aux.emb 0 ((α : ℂ)⁻¹) (wm y))) ≤
          ENNReal.ofReal (Real.sqrt a * Real.sqrt b) := by
        apply iSup_le
        intro z
        rcases z with x | y
        · simp only [Sum.elim_inl, T24Aux.norm_sq_emb, max_self, Complex.norm_real,
            Real.norm_eq_abs, sq_abs]
          apply ENNReal.ofReal_le_ofReal
          have hx : ‖wp x‖ ^ 2 ≤ a := by
            rw [ha_def, ← ENNReal.ofReal_le_iff_le_toReal htop.1]
            exact le_iSup (fun x => ENNReal.ofReal (‖wp x‖ ^ 2)) x
          rw [hα2]
          calc t * ‖wp x‖ ^ 2 ≤ t * a := mul_le_mul_of_nonneg_left hx htpos.le
            _ = Real.sqrt a * Real.sqrt b := by
              rw [ht_def]
              have h := Real.mul_self_sqrt ha.le
              calc Real.sqrt b / Real.sqrt a * a =
                  Real.sqrt b / Real.sqrt a * (Real.sqrt a * Real.sqrt a) := by rw [h]
                _ = _ := by field_simp
        · simp only [Sum.elim_inr, T24Aux.norm_sq_emb, max_self, norm_inv, Complex.norm_real,
            Real.norm_eq_abs, inv_pow, sq_abs]
          apply ENNReal.ofReal_le_ofReal
          have hy : ‖wm y‖ ^ 2 ≤ b := by
            rw [hb_def, ← ENNReal.ofReal_le_iff_le_toReal htop.2]
            exact le_iSup (fun y => ENNReal.ofReal (‖wm y‖ ^ 2)) y
          rw [hα2]
          calc t⁻¹ * ‖wm y‖ ^ 2 ≤ t⁻¹ * b := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr htpos.le)
            _ = Real.sqrt a * Real.sqrt b := by
              rw [ht_def]
              have h := Real.mul_self_sqrt hb.le
              calc (Real.sqrt b / Real.sqrt a)⁻¹ * b =
                  (Real.sqrt b / Real.sqrt a)⁻¹ * (Real.sqrt b * Real.sqrt b) := by rw [h]
                _ = _ := by field_simp
      calc _ ≤ ENNReal.ofReal (Real.sqrt a * Real.sqrt b) ^ 2 := pow_le_pow_left₀ zero_le hcost 2
        _ = A * B := by
          rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le,
            ENNReal.ofReal_mul ha.le, ha_def, hb_def, ENNReal.ofReal_toReal htop.1,
            ENNReal.ofReal_toReal htop.2]
