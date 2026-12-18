-- Prove2me | solution 1 for RegChannelRenyi.lemma_3_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:51:50.535484+00:00
-- url     : https://prove2.me/submissions/df895a2f-5841-49dd-ba25-c2e69606c0c4

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology MeasureTheory

noncomputable section

open RegChannelRenyi

namespace L311

/-! ### Part 1: the scalar moment-generating-function bound -/

lemma g_anti {y₁ y₂ : ℝ} (h1 : 1 ≤ y₁) (h12 : y₁ ≤ y₂) :
    (1 + Real.log y₂) / y₂ ≤ (1 + Real.log y₁) / y₁ := by
  have hy1 : 0 < y₁ := by linarith
  have hy2 : 0 < y₂ := by linarith
  rw [div_le_div_iff₀ hy2 hy1]
  have hlog : Real.log y₂ ≤ Real.log y₁ + (y₂ / y₁ - 1) := by
    have := Real.log_le_sub_one_of_pos (div_pos hy2 hy1)
    rw [Real.log_div hy2.ne' hy1.ne'] at this
    linarith
  have hl1 : 0 ≤ Real.log y₁ := Real.log_nonneg h1
  have key : y₁ * Real.log y₂ ≤ y₁ * Real.log y₁ + (y₂ - y₁) := by
    have := mul_le_mul_of_nonneg_left hlog hy1.le
    rw [mul_add, mul_sub, mul_div_cancel₀ _ hy1.ne', mul_one] at this
    linarith
  nlinarith

lemma phi_hasDerivAt (y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => (1 + Real.log y) ^ 2) (2 * (1 + Real.log y) / y) y := by
  have h1 : HasDerivAt (fun y : ℝ => 1 + Real.log y) (y⁻¹) y := by
    simpa using (Real.hasDerivAt_log hy.ne').const_add 1
  have h2 := h1.pow 2
  exact h2.congr_deriv (by simp only [Nat.cast_ofNat]; ring)

lemma phi_concave : ConcaveOn ℝ (Set.Ici 1) (fun y : ℝ => (1 + Real.log y) ^ 2) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 1)
  · intro y hy
    have hy' : 0 < y := lt_of_lt_of_le one_pos hy
    exact (phi_hasDerivAt y hy').continuousAt.continuousWithinAt
  · rw [interior_Ici]
    intro y hy
    have hy' : 0 < y := lt_trans one_pos hy
    exact (phi_hasDerivAt y hy').differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro y₁ hy₁ y₂ hy₂ h12
    have hy₁' : (1 : ℝ) < y₁ := hy₁
    have hy₂' : (1 : ℝ) < y₂ := hy₂
    rw [(phi_hasDerivAt y₁ (by linarith)).deriv, (phi_hasDerivAt y₂ (by linarith)).deriv]
    have := g_anti (le_of_lt hy₁') h12
    rw [mul_div_assoc, mul_div_assoc]
    linarith

section MGF

variable {ι : Type} [Fintype ι]

/-- `Z(t) = Σ w_i e^{t x_i}` -/
def Zf (w x : ι → ℝ) (t : ℝ) : ℝ := ∑ i, w i * Real.exp (t * x i)
def Z1f (w x : ι → ℝ) (t : ℝ) : ℝ := ∑ i, w i * (x i * Real.exp (t * x i))
def Z2f (w x : ι → ℝ) (t : ℝ) : ℝ := ∑ i, w i * (x i * (x i * Real.exp (t * x i)))

lemma hasDerivAt_Z (w x : ι → ℝ) (t : ℝ) : HasDerivAt (Zf w x) (Z1f w x t) t := by
  unfold Zf Z1f
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((hasDerivAt_mul_const (x i) (x := t)).exp).const_mul (w i)
  exact h.congr_deriv (by ring)

lemma hasDerivAt_Z1 (w x : ι → ℝ) (t : ℝ) : HasDerivAt (Z1f w x) (Z2f w x t) t := by
  unfold Z1f Z2f
  apply HasDerivAt.fun_sum
  intro i _
  have h := (((hasDerivAt_mul_const (x i) (x := t)).exp).const_mul (x i)).const_mul (w i)
  exact h.congr_deriv (by ring)

lemma Z_ge_one (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ x i)
    (t : ℝ) (ht : 0 ≤ t) : 1 ≤ Zf w x t := by
  unfold Zf
  rw [← hw1]
  refine Finset.sum_le_sum fun i _ => ?_
  have : 1 ≤ Real.exp (t * x i) := Real.one_le_exp (mul_nonneg ht (hx i))
  nlinarith [hw i]

lemma Z_mono (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (t u : ℝ) (htu : t ≤ u) :
    Zf w x t ≤ Zf w x u := by
  unfold Zf
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right htu (hx i)))
    (hw i)

/-- the tilted second moment bound `Z₂/Z ≤ L²/(1-t)²` -/
lemma tilt_bound (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ x i)
    (L : ℝ) (hL : 1 ≤ L) (hZ1 : Zf w x 1 ≤ Real.exp (L - 1)) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    (1 - t) ^ 2 * Z2f w x t ≤ L ^ 2 * Zf w x t := by
  set Zt := Zf w x t with hZt
  have hZpos : 0 < Zt := lt_of_lt_of_le one_pos (Z_ge_one w x hw hw1 hx t ht0)
  set p : ι → ℝ := fun i => w i * Real.exp (t * x i) / Zt with hp
  have hp0 : ∀ i, 0 ≤ p i := fun i =>
    div_nonneg (mul_nonneg (hw i) (Real.exp_pos _).le) hZpos.le
  have hp1 : ∑ i, p i = 1 := by
    simp only [hp, ← Finset.sum_div]
    exact div_self hZpos.ne'
  set y : ι → ℝ := fun i => Real.exp ((1 - t) * x i) with hy
  have hy1 : ∀ i, y i ∈ Set.Ici (1 : ℝ) := fun i =>
    Real.one_le_exp (mul_nonneg (by linarith) (hx i))
  have hJ := phi_concave.le_map_sum (t := Finset.univ) (w := p) (p := y)
    (fun i _ => hp0 i) hp1 (fun i _ => hy1 i)
  simp only [smul_eq_mul] at hJ
  -- the mean of `y` under `p`
  have hmean : ∑ i, p i * y i = Zf w x 1 / Zt := by
    simp only [hp, hy, Zf, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]
    congr 2
    ring_nf
  rw [hmean] at hJ
  -- bounds on the mean
  have hm1 : 1 ≤ Zf w x 1 / Zt := by
    rw [le_div_iff₀ hZpos, one_mul]
    exact Z_mono w x hw hx t 1 ht1.le
  have hmL : 1 + Real.log (Zf w x 1 / Zt) ≤ L := by
    have h1 : Real.log (Zf w x 1 / Zt) ≤ Real.log (Zf w x 1) := by
      apply Real.log_le_log (lt_of_lt_of_le one_pos hm1)
      exact div_le_self (le_trans zero_le_one (le_trans hm1 (div_le_self
        (by linarith [Z_ge_one w x hw hw1 hx 1 zero_le_one]) (by linarith [Z_ge_one w x hw hw1 hx t ht0]))))
        (by linarith [Z_ge_one w x hw hw1 hx t ht0])
    have h2 : Real.log (Zf w x 1) ≤ L - 1 := by
      calc Real.log (Zf w x 1) ≤ Real.log (Real.exp (L - 1)) :=
            Real.log_le_log (lt_of_lt_of_le one_pos (Z_ge_one w x hw hw1 hx 1 zero_le_one)) hZ1
        _ = L - 1 := Real.log_exp _
    linarith
  have hm0 : 0 ≤ 1 + Real.log (Zf w x 1 / Zt) := by
    have := Real.log_nonneg hm1
    linarith
  have hphiL : (1 + Real.log (Zf w x 1 / Zt)) ^ 2 ≤ L ^ 2 := by
    exact pow_le_pow_left₀ hm0 hmL 2
  -- pointwise `(1-t)² x² ≤ (1 + log y)²`
  have hpt : ∀ i, (1 - t) ^ 2 * (x i * x i) ≤ (1 + Real.log (y i)) ^ 2 := by
    intro i
    simp only [hy, Real.log_exp]
    nlinarith [hx i, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - t) (hx i)]
  have hsum : (1 - t) ^ 2 * (Z2f w x t / Zt) ≤ ∑ i, p i * (1 + Real.log (y i)) ^ 2 := by
    have e : (1 - t) ^ 2 * (Z2f w x t / Zt) = ∑ i, p i * ((1 - t) ^ 2 * (x i * x i)) := by
      simp only [Z2f, hp, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [e]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hp0 i)
  have hfin : (1 - t) ^ 2 * (Z2f w x t / Zt) ≤ L ^ 2 := le_trans hsum (le_trans hJ hphiL)
  rw [mul_div_assoc', div_le_iff₀ hZpos] at hfin
  exact hfin

end MGF

section MGF2

variable {ι : Type} [Fintype ι]

lemma hasDerivAt_K (t : ℝ) (ht : t < 1) :
    HasDerivAt (fun t : ℝ => t ^ 2 / (2 * (1 - t))) (1 / (2 * (1 - t) ^ 2) - 1 / 2) t := by
  have hd : 2 * (1 - t) ≠ 0 := by
    have : 0 < 1 - t := by linarith
    positivity
  have h := (hasDerivAt_pow 2 t).div (((hasDerivAt_id' t).const_sub 1).const_mul 2) hd
  refine h.congr_deriv ?_
  have h1 : (1 - t) ≠ 0 := by linarith
  simp only [Nat.cast_ofNat]
  field_simp
  ring

lemma hasDerivAt_K' (t : ℝ) (ht : t < 1) :
    HasDerivAt (fun t : ℝ => 1 / (2 * (1 - t) ^ 2) - 1 / 2) (1 / (1 - t) ^ 3) t := by
  have hd : 2 * (1 - t) ^ 2 ≠ 0 := by
    have : 0 < 1 - t := by linarith
    positivity
  have h := ((hasDerivAt_const t (1 : ℝ)).div
    ((((hasDerivAt_id' t).const_sub 1).pow 2).const_mul 2) hd).sub_const (1 / 2)
  refine h.congr_deriv ?_
  have h1 : (1 - t) ≠ 0 := by linarith
  simp only [Nat.cast_ofNat, Pi.pow_apply]
  field_simp
  ring

lemma mgf_bound (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ x i)
    (L : ℝ) (hL : 1 ≤ L) (hZ1 : Zf w x 1 ≤ Real.exp (L - 1)) (s : ℝ) (hs0 : 0 < s)
    (hs1 : s < 1) :
    Real.log (Zf w x s) - s * Z1f w x 0 ≤ L ^ 2 * (s ^ 2 / (2 * (1 - s))) := by
  set m := Z1f w x 0 with hm
  have hZpos : ∀ t, 0 ≤ t → 0 < Zf w x t := fun t ht =>
    lt_of_lt_of_le one_pos (Z_ge_one w x hw hw1 hx t ht)
  have hZ0 : Zf w x 0 = 1 := by simp [Zf, hw1]
  -- `G'` and its derivative
  set G' : ℝ → ℝ := fun t => Z1f w x t / Zf w x t - m - L ^ 2 * (1 / (2 * (1 - t) ^ 2) - 1 / 2)
    with hG'
  set G'' : ℝ → ℝ := fun t => (Z2f w x t * Zf w x t - Z1f w x t * Z1f w x t) / Zf w x t ^ 2 -
    L ^ 2 * (1 / (1 - t) ^ 3) with hG''
  have hdG' : ∀ t, 0 ≤ t → t < 1 → HasDerivAt G' (G'' t) t := by
    intro t ht0 ht1
    have h1 := (hasDerivAt_Z1 w x t).div (hasDerivAt_Z w x t) (hZpos t ht0).ne'
    have h2 := ((h1.sub_const m).sub ((hasDerivAt_K' t ht1).const_mul (L ^ 2)))
    exact h2
  have hG''_nonpos : ∀ t, 0 ≤ t → t < 1 → G'' t ≤ 0 := by
    intro t ht0 ht1
    have hZt := hZpos t ht0
    have htb := tilt_bound w x hw hw1 hx L hL hZ1 t ht0 ht1
    have h1t : 0 < 1 - t := by linarith
    have hA : (Z2f w x t * Zf w x t - Z1f w x t * Z1f w x t) / Zf w x t ^ 2 ≤
        Z2f w x t / Zf w x t := by
      rw [div_le_div_iff₀ (by positivity) hZt]
      nlinarith [sq_nonneg (Z1f w x t)]
    have hB : Z2f w x t / Zf w x t ≤ L ^ 2 * (1 / (1 - t) ^ 2) := by
      rw [div_le_iff₀ hZt]
      have : (1 - t) ^ 2 * Z2f w x t ≤ L ^ 2 * Zf w x t := htb
      have h2 : 0 < (1 - t) ^ 2 := by positivity
      calc Z2f w x t = ((1 - t) ^ 2 * Z2f w x t) / (1 - t) ^ 2 := by field_simp
        _ ≤ (L ^ 2 * Zf w x t) / (1 - t) ^ 2 := by
            exact div_le_div_of_nonneg_right this h2.le
        _ = L ^ 2 * (1 / (1 - t) ^ 2) * Zf w x t := by field_simp
    have hC : L ^ 2 * (1 / (1 - t) ^ 2) ≤ L ^ 2 * (1 / (1 - t) ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply one_div_le_one_div_of_le (by positivity)
      have : (1 - t) ^ 3 = (1 - t) ^ 2 * (1 - t) := by ring
      rw [this]
      have h2 : 0 < (1 - t) ^ 2 := by positivity
      nlinarith
    simp only [hG'']
    linarith
  have hG'_anti : AntitoneOn G' (Set.Ico 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
    · intro t ht
      exact (hdG' t ht.1 ht.2).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      intro t ht
      exact (hdG' t ht.1.le ht.2).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro t ht
      rw [(hdG' t ht.1.le ht.2).deriv]
      exact hG''_nonpos t ht.1.le ht.2
  have hG'0 : G' 0 = 0 := by
    simp only [hG', hZ0, hm]
    norm_num
  have hG'_nonpos : ∀ t, 0 ≤ t → t < 1 → G' t ≤ 0 := by
    intro t ht0 ht1
    rw [← hG'0]
    exact hG'_anti ⟨le_refl 0, one_pos⟩ ⟨ht0, ht1⟩ ht0
  -- `G` and its derivative
  set G : ℝ → ℝ := fun t => Real.log (Zf w x t) - t * m - L ^ 2 * (t ^ 2 / (2 * (1 - t)))
    with hG
  have hdG : ∀ t, 0 ≤ t → t < 1 → HasDerivAt G (G' t) t := by
    intro t ht0 ht1
    have h1 := (hasDerivAt_Z w x t).log (hZpos t ht0).ne'
    have h2 := (h1.sub (hasDerivAt_mul_const m)).sub ((hasDerivAt_K t ht1).const_mul (L ^ 2))
    exact h2
  have hG_anti : AntitoneOn G (Set.Ico 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
    · intro t ht
      exact (hdG t ht.1 ht.2).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      intro t ht
      exact (hdG t ht.1.le ht.2).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro t ht
      rw [(hdG t ht.1.le ht.2).deriv]
      exact hG'_nonpos t ht.1.le ht.2
  have hG0 : G 0 = 0 := by
    simp only [hG, hZ0, Real.log_one]
    norm_num
  have hGs : G s ≤ 0 := by
    rw [← hG0]
    exact hG_anti ⟨le_refl 0, one_pos⟩ ⟨hs0.le, hs1⟩ hs0.le
  simp only [hG] at hGs
  linarith

end MGF2

/-! ### Part 2: matrix tools -/

section Tools

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

lemma psd_sum {κ : Type} [Fintype κ] (F : κ → Matrix n n ℂ) (hF : ∀ k, (F k).PosSemidef) :
    (∑ k, F k).PosSemidef := by
  classical
  refine Finset.sum_induction F (fun M => M.PosSemidef) (fun _ _ ha hb => ha.add hb)
    PosSemidef.zero (fun k _ => hF k)

lemma kraus_psd {κ : Type} [Fintype κ] (K : κ → Matrix m n ℂ) (Y : Matrix m m ℂ)
    (hY : Y.PosSemidef) : (∑ k, (K k)ᴴ * Y * K k).PosSemidef :=
  psd_sum _ fun k => hY.conjTranspose_mul_mul_same (K k)

/-- Kraus form of `I_R ⊗ E` and of its adjoint for a CPTP map `E` -/
lemma kraus_of_cptp {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (r : Type) [Fintype r] [DecidableEq r] (E : MatrixMap a b ℂ) (hE : IsCPTP E) :
    ∃ K : ((r × b) × (r × a)) → Matrix (r × b) (r × a) ℂ,
      (∀ X, idTensor r E X = ∑ k, K k * X * (K k)ᴴ) ∧
      (∀ Y, adjointMap (idTensor r E) Y = ∑ k, (K k)ᴴ * Y * K k) ∧ ∑ k, (K k)ᴴ * K k = 1 := by
  have hCP : (idTensor r E).IsCompletelyPositive :=
    MatrixMap.IsCompletelyPositive.kron MatrixMap.IsCompletelyPositive.id hE.1
  have hTP : (idTensor r E).IsTracePreserving :=
    MatrixMap.IsTracePreserving.kron MatrixMap.IsTracePreserving.id hE.2
  obtain ⟨K, hK⟩ := MatrixMap.IsCompletelyPositive.exists_kraus _ hCP
  have hap : ∀ X, idTensor r E X = ∑ k, K k * X * (K k)ᴴ := by
    intro X
    rw [hK]
    unfold MatrixMap.of_kraus
    rw [LinearMap.sum_apply]
    rfl
  refine ⟨K, hap, fun Y => ?_, ?_⟩
  · ext i j
    simp only [adjointMap, Matrix.of_apply, hap, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.single_apply]
    simp only [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ite_mul, zero_mul, Finset.sum_const_zero, star_sum, star_mul', star_star, Finset.sum_mul,
      apply_ite (star : ℂ → ℂ), star_one, star_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_irrel]
    conv_lhs => enter [2, x]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => enter [2, c]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => ?_
    ring
  · ext i j
    have h := hTP (Matrix.single j i (1 : ℂ))
    rw [hap] at h
    simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_mul, zero_mul, Finset.sum_const_zero,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, one_mul] at h
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    rw [← h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
    ring

/-- `tr[Φ(X) Y] = tr[X Φ*(Y)]` in Kraus form -/
lemma kraus_trace {κ : Type} [Fintype κ] (K : κ → Matrix m n ℂ) (X : Matrix n n ℂ)
    (Y : Matrix m m ℂ) :
    ((∑ k, K k * X * (K k)ᴴ) * Y).trace = (X * ∑ k, (K k)ᴴ * Y * K k).trace := by
  rw [Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show K k * X * (K k)ᴴ * Y = K k * (X * (K k)ᴴ * Y) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm, show X * (K k)ᴴ * Y * K k = X * ((K k)ᴴ * Y * K k) by
      simp only [Matrix.mul_assoc]]

lemma cfc_eigen (X : Matrix n n ℂ) (hX : X.IsHermitian) (g : ℝ → ℝ) :
    cfc g X = (hX.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((g (hX.eigenvalues i) : ℝ) : ℂ)) *
        star (hX.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hX.cfc_eq g, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- `tr[P f(X)]` in the eigenbasis of `X` -/
lemma trace_cfc (X : Matrix n n ℂ) (hX : X.IsHermitian) (g : ℝ → ℝ) (P : Matrix n n ℂ) :
    (P * cfc g X).trace.re = ∑ i, ((star (hX.eigenvectorUnitary : Matrix n n ℂ) * P *
      (hX.eigenvectorUnitary : Matrix n n ℂ)) i i).re * g (hX.eigenvalues i) := by
  rw [cfc_eigen X hX g, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, mul_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  simp only [Matrix.mul_assoc]

end Tools

/-! ### Part 3: the inequality in the eigenbases -/

section Core

variable {N P : Type} [Fintype N] [DecidableEq N] [Fintype P] [DecidableEq P]

lemma diag_re_nonneg (Q : Matrix N N ℂ) (hQ : Q.PosSemidef) (i : N) : 0 ≤ (Q i i).re := by
  have h := hQ.dotProduct_mulVec_nonneg (Pi.single i 1)
  have e : star (Pi.single i (1 : ℂ) : N → ℂ) ⬝ᵥ Q *ᵥ Pi.single i 1 = Q i i := by
    simp [dotProduct_single, Matrix.mulVec_single, Pi.star_apply]
  rw [e] at h
  exact (Complex.nonneg_iff.mp h).1

lemma conj_diag_sum (Q : Matrix N N ℂ) (W : Matrix N N ℂ) (hW : W * star W = 1) :
    ∑ i, ((star W * Q * W) i i).re = Q.trace.re := by
  rw [← Complex.re_sum]
  congr 1
  have : ∑ i, (star W * Q * W) i i = (star W * Q * W).trace := rfl
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]

lemma core_ineq (σ : Matrix N N ℂ) (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    (S : Matrix N N ℂ) (hS : S.IsHermitian) (hSev : ∀ i, 1 ≤ hS.eigenvalues i)
    (ρ : Matrix P P ℂ) (hρ : IsDensity ρ) (B : Matrix P P ℂ) (hB : B.IsHermitian)
    (hBev : ∀ j, 1 ≤ hB.eigenvalues j) (L : ℝ) (hL : 1 ≤ L)
    (hZ1 : (σ * S).trace.re ≤ Real.exp (L - 1)) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    (1 / s) * Real.log ((σ * mpow S s).trace.re / (ρ * mpow B s).trace.re) -
      ((σ * mlog S).trace.re - (ρ * mlog B).trace.re) ≤ s / (2 * (1 - s)) * L ^ 2 := by
  set W := (hS.eigenvectorUnitary : Matrix N N ℂ) with hW
  set lam := hS.eigenvalues with hlam
  set w : N → ℝ := fun i => ((star W * σ * W) i i).re with hwdef
  set x : N → ℝ := fun i => Real.log (lam i) with hxdef
  have hlampos : ∀ i, 0 < lam i := fun i => lt_of_lt_of_le one_pos (hSev i)
  have hw : ∀ i, 0 ≤ w i := fun i => by
    have := hσ.conjTranspose_mul_mul_same W
    rw [← star_eq_conjTranspose] at this
    exact diag_re_nonneg _ this i
  have hWW : W * star W = 1 := Unitary.coe_mul_star_self _
  have hw1 : ∑ i, w i = 1 := by
    rw [hwdef]; simp only; rw [conj_diag_sum σ W hWW, hσ1, Complex.one_re]
  have hx : ∀ i, 0 ≤ x i := fun i => Real.log_nonneg (hSev i)
  have hZ : ∀ t, (σ * mpow S t).trace.re = Zf w x t := by
    intro t
    unfold mpow
    rw [trace_cfc S hS]
    unfold Zf
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hwdef, hxdef]
    rw [Real.rpow_def_of_pos (hlampos i), mul_comm (Real.log (lam i))]
  have hZlog : (σ * mlog S).trace.re = Z1f w x 0 := by
    unfold mlog
    rw [trace_cfc S hS]
    unfold Z1f
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hwdef, hxdef, zero_mul, Real.exp_zero, mul_one]
    rfl
  have hZS : (σ * S).trace.re = Zf w x 1 := by
    have h1 : S = cfc (fun x : ℝ => x) S := (cfc_id' ℝ S (ha := show IsSelfAdjoint S from hS)).symm
    conv_lhs => rw [h1]
    rw [trace_cfc S hS]
    unfold Zf
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hwdef, hxdef, one_mul]
    rw [Real.exp_log (hlampos i)]
  -- the `B` side
  set V := (hB.eigenvectorUnitary : Matrix P P ℂ) with hV
  set β := hB.eigenvalues with hβ
  set pr : P → ℝ := fun j => ((star V * ρ * V) j j).re with hprdef
  have hβpos : ∀ j, 0 < β j := fun j => lt_of_lt_of_le one_pos (hBev j)
  have hpr : ∀ j, 0 ≤ pr j := fun j => by
    have := hρ.1.conjTranspose_mul_mul_same V
    rw [← star_eq_conjTranspose] at this
    exact diag_re_nonneg _ this j
  have hVV : V * star V = 1 := Unitary.coe_mul_star_self _
  have hpr1 : ∑ j, pr j = 1 := by
    rw [hprdef]; simp only; rw [conj_diag_sum ρ V hVV, hρ.2, Complex.one_re]
  have hY : (ρ * mpow B s).trace.re = ∑ j, pr j * β j ^ s := by
    unfold mpow
    rw [trace_cfc B hB]
  have hYlog : (ρ * mlog B).trace.re = ∑ j, pr j * Real.log (β j) := by
    unfold mlog
    rw [trace_cfc B hB]
  have hYge : 1 ≤ ∑ j, pr j * β j ^ s := by
    rw [← hpr1]
    refine Finset.sum_le_sum fun j _ => ?_
    have : 1 ≤ β j ^ s := Real.one_le_rpow (hBev j) hs0.le
    nlinarith [hpr j]
  -- Jensen for the logarithm
  have hJ : s * ∑ j, pr j * Real.log (β j) ≤ Real.log (∑ j, pr j * β j ^ s) := by
    have h := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := Finset.univ) (w := pr)
      (p := fun j => β j ^ s) (fun j _ => hpr j) hpr1
      (fun j _ => Real.rpow_pos_of_pos (hβpos j) s)
    simp only [smul_eq_mul] at h
    calc s * ∑ j, pr j * Real.log (β j) = ∑ j, pr j * Real.log (β j ^ s) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.log_rpow (hβpos j)]
          ring
      _ ≤ _ := h
  -- the scalar bound
  have hZs1 : 1 ≤ Zf w x s := Z_ge_one w x hw hw1 hx s hs0.le
  have hmgf := mgf_bound w x hw hw1 hx L hL (by rw [← hZS]; exact hZ1) s hs0 hs1
  rw [hZ s, hY, hZlog, hYlog, Real.log_div (by linarith) (by linarith)]
  have hsinv : 0 < 1 / s := by positivity
  have h1 : (1 / s) * (Real.log (Zf w x s) - s * Z1f w x 0) ≤
      (1 / s) * (L ^ 2 * (s ^ 2 / (2 * (1 - s)))) := mul_le_mul_of_nonneg_left hmgf hsinv.le
  have h2 : (1 / s) * (L ^ 2 * (s ^ 2 / (2 * (1 - s)))) = s / (2 * (1 - s)) * L ^ 2 := by
    field_simp
  have h3 : ∑ j, pr j * Real.log (β j) ≤ (1 / s) * Real.log (∑ j, pr j * β j ^ s) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hs0]
    linarith [hJ]
  have h4 : (1 / s) * (Real.log (Zf w x s) - s * Z1f w x 0) =
      (1 / s) * Real.log (Zf w x s) - Z1f w x 0 := by
    field_simp
  nlinarith [h1, h2, h3, h4]

end Core

/-! ### Part 4: the channel side -/

section Channel

variable {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype r] [DecidableEq r]

lemma ev_ge_one {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (hX : X.IsHermitian)
    (h1 : (X - 1).PosSemidef) (i : n) : 1 ≤ hX.eigenvalues i := by
  set W := (hX.eigenvectorUnitary : Matrix n n ℂ) with hW
  have hWW : star W * W = 1 := Unitary.coe_star_mul_self _
  have hX' : X = cfc (fun x : ℝ => x) X := (cfc_id' ℝ X (ha := show IsSelfAdjoint X from hX)).symm
  have hdiag : star W * X * W = diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) := by
    conv_lhs => rw [hX', cfc_eigen X hX]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star W) W, hWW, Matrix.one_mul, Matrix.mul_one]
  have hP := h1.conjTranspose_mul_mul_same W
  rw [← star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, hdiag, Matrix.mul_one, hWW] at hP
  have := diag_re_nonneg _ hP i
  simp [Matrix.sub_apply, diagonal_apply_eq, Matrix.one_apply_eq] at this
  linarith

lemma trace_psd_nonneg {n : Type} [Fintype n] [DecidableEq n] (P X : Matrix n n ℂ)
    (hP : P.PosSemidef) (hX : X.PosSemidef) : 0 ≤ (P * X).trace.re := by
  have hX' : X = cfc (fun x : ℝ => x) X :=
    (cfc_id' ℝ X (ha := show IsSelfAdjoint X from hX.1)).symm
  rw [hX', trace_cfc X hX.1]
  refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (hX.eigenvalues_nonneg i)
  have := hP.conjTranspose_mul_mul_same (hX.1.eigenvectorUnitary : Matrix n n ℂ)
  rw [← star_eq_conjTranspose] at this
  exact diag_re_nonneg _ this i

lemma idTensor_apply (G : MatrixMap a b ℂ) (X : Matrix (r × a) (r × a) ℂ) (r₁ r₂ : r)
    (b₁ b₂ : b) :
    idTensor r G X (r₁, b₁) (r₂, b₂) =
      ∑ c₁, ∑ c₂, G (Matrix.single c₁ c₂ 1) b₁ b₂ * X (r₁, c₁) (r₂, c₂) := by
  unfold idTensor
  rw [MatrixMap.kron_def]
  simp only [MatrixMap.id, LinearMap.id_apply, Matrix.single_apply, ite_and, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma idTensor_lin (F E : MatrixMap a b ℂ) (c : ℂ) (X : Matrix (r × a) (r × a) ℂ) :
    idTensor r (c • F - E) X = c • idTensor r F X - idTensor r E X := by
  ext ⟨r₁, b₁⟩ ⟨r₂, b₂⟩
  simp only [idTensor_apply, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

lemma choi_lin (F E : MatrixMap a b ℂ) (c : ℂ) :
    (c • F - E).choi_matrix = c • F.choi_matrix - E.choi_matrix := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  simp [MatrixMap.choi_matrix]

/-- the max-divergence bound `tr[E_R(ρ) S] ≤ e^d tr[ρ F*_R(S)]` -/
lemma dmax_bound (E F : MatrixMap a b ℂ) (hE : IsCPTP E) (hF : IsCPTP F)
    (ρ : Matrix (r × a) (r × a) ℂ) (hρ : IsDensity ρ) (S : Matrix (r × b) (r × b) ℂ)
    (hS : S.PosSemidef) (d : ℝ) (hd : channelDmax E F < (d : EReal)) :
    (idTensor r E ρ * S).trace.re ≤ Real.exp d * (ρ * adjointMap (idTensor r F) S).trace.re := by
  unfold channelDmax dmax at hd
  obtain ⟨l, hl⟩ := iInf_lt_iff.mp hd
  obtain ⟨hlpsd, hld⟩ := iInf_lt_iff.mp hl
  have hld' : l < d := by exact_mod_cast hld
  have hJF : (choi F).PosSemidef := (MatrixMap.choi_PSD_iff_CP_map F).mp hF.1
  have hJ : (((Real.exp d : ℝ) : ℂ) • F - E).choi_matrix.PosSemidef := by
    rw [choi_lin]
    have e : ((Real.exp d : ℝ) : ℂ) • F.choi_matrix - E.choi_matrix =
        (Real.exp d - Real.exp l) • choi F + (Real.exp l • choi F - choi E) := by
      unfold choi
      rw [sub_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      ring
    rw [e]
    exact (hJF.smul (by linarith [Real.exp_le_exp.mpr hld'.le])).add hlpsd
  have hCP := (MatrixMap.choi_PSD_iff_CP_map _).mpr hJ
  have hCPR : (idTensor r (((Real.exp d : ℝ) : ℂ) • F - E)).IsCompletelyPositive :=
    MatrixMap.IsCompletelyPositive.kron MatrixMap.IsCompletelyPositive.id hCP
  have hpos : (idTensor r (((Real.exp d : ℝ) : ℂ) • F - E) ρ).PosSemidef := by
    have := hCPR.IsPositive hρ.1
    exact this
  rw [idTensor_lin] at hpos
  have h0 := trace_psd_nonneg _ S hpos hS
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re,
    smul_eq_mul, Complex.re_ofReal_mul] at h0
  obtain ⟨KF, hKFf, hKFa, hKF1⟩ := kraus_of_cptp r F hF
  have htr : (idTensor r F ρ * S).trace = (ρ * adjointMap (idTensor r F) S).trace := by
    rw [hKFf, hKFa, kraus_trace]
  rw [htr] at h0
  linarith

end Channel

/-! ### Part 6: reindexing the reference system -/

section Reindex

lemma exists_interp (f : ℝ → ℝ) (S : Finset ℝ) :
    ∃ p : Polynomial ℝ, ∀ x ∈ S, p.eval x = f x := by
  refine ⟨Lagrange.interpolate S id f, fun x hx => ?_⟩
  have := Lagrange.eval_interpolate_at_node (r := f) (Set.injOn_id (S : Set ℝ)) hx
  simpa using this

lemma cfc_reindex {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : n ≃ m) (X : Matrix n n ℂ) (hX : X.IsHermitian) (g : ℝ → ℝ) :
    cfc g (reindex e e X) = reindex e e (cfc g X) := by
  classical
  have hX' : (reindex e e X).IsHermitian := by
    rw [reindex_apply]; exact hX.submatrix _
  obtain ⟨p, hp⟩ := exists_interp g
    (Finset.image hX.eigenvalues Finset.univ ∪ Finset.image hX'.eigenvalues Finset.univ)
  have h1 : cfc g X = Polynomial.aeval X p := by
    rw [← cfc_polynomial p X (show IsSelfAdjoint X from hX)]
    apply cfc_congr
    intro x hx
    rw [hX.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (hp _ (by simp)).symm
  have h2 : cfc g (reindex e e X) = Polynomial.aeval (reindex e e X) p := by
    rw [← cfc_polynomial p (reindex e e X) (show IsSelfAdjoint (reindex e e X) from hX')]
    apply cfc_congr
    intro x hx
    rw [hX'.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (hp _ (by simp)).symm
  rw [h1, h2, ← reindexAlgEquiv_apply ℝ ℂ e X, ← reindexAlgEquiv_apply ℝ ℂ e,
    Polynomial.aeval_algHom_apply]

lemma trace_reindex_mul {n m : Type} [Fintype n] [Fintype m] (e : n ≃ m)
    (X Y : Matrix n n ℂ) : (reindex e e X * reindex e e Y).trace = (X * Y).trace := by
  rw [reindex_apply, reindex_apply, submatrix_mul_equiv, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => (X * Y) i i)

lemma trace_reindex {n m : Type} [Fintype n] [Fintype m] (e : n ≃ m) (X : Matrix n n ℂ) :
    (reindex e e X).trace = X.trace := by
  rw [reindex_apply, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => X i i)

variable {a b r r' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']

lemma adjoint_apply (F : MatrixMap a b ℂ) (Y : Matrix (r × b) (r × b) ℂ) (r₁ r₂ : r)
    (c₁ c₂ : a) :
    adjointMap (idTensor r F) Y (r₁, c₁) (r₂, c₂) =
      ∑ b₁, ∑ b₂, star (F (Matrix.single c₁ c₂ 1) b₁ b₂) * Y (r₁, b₁) (r₂, b₂) := by
  simp only [adjointMap, Matrix.of_apply, Fintype.sum_prod_type, idTensor_apply,
    Matrix.single_apply, Prod.mk.injEq]
  simp only [ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, star_sum]
  simp only [apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma idTensor_reindex (e : r ≃ r') (G : MatrixMap a b ℂ) (X : Matrix (r × a) (r × a) ℂ) :
    idTensor r' G (reindex (Equiv.prodCongr e (Equiv.refl a)) (Equiv.prodCongr e (Equiv.refl a)) X)
      = reindex (Equiv.prodCongr e (Equiv.refl b)) (Equiv.prodCongr e (Equiv.refl b))
          (idTensor r G X) := by
  ext ⟨r₁, b₁⟩ ⟨r₂, b₂⟩
  simp only [reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_symm, Equiv.refl_apply, idTensor_apply]

lemma adjoint_reindex (e : r ≃ r') (F : MatrixMap a b ℂ) (Y : Matrix (r × b) (r × b) ℂ) :
    adjointMap (idTensor r' F)
        (reindex (Equiv.prodCongr e (Equiv.refl b)) (Equiv.prodCongr e (Equiv.refl b)) Y)
      = reindex (Equiv.prodCongr e (Equiv.refl a)) (Equiv.prodCongr e (Equiv.refl a))
          (adjointMap (idTensor r F) Y) := by
  ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
  simp only [reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_symm, Equiv.refl_apply, adjoint_apply]

lemma adjoint_herm (F : MatrixMap a b ℂ) (hF : IsCPTP F) (Y : Matrix (r × b) (r × b) ℂ)
    (hY : Y.IsHermitian) : (adjointMap (idTensor r F) Y).IsHermitian := by
  obtain ⟨K, _, hKa, _⟩ := kraus_of_cptp r F hF
  rw [hKa]
  unfold Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hY.eq,
    Matrix.mul_assoc]

/-- `q_0(S, ρ) ≤ C_0` for an arbitrary finite reference `r` -/
lemma q0_le_C0 (E F : MatrixMap a b ℂ) (hF : IsCPTP F) (ρ : Matrix (r × a) (r × a) ℂ)
    (hρ : IsDensity ρ) (S : Matrix (r × b) (r × b) ℂ) (hS : S.PosDef) :
    ((qfun E F 0 S ρ : ℝ) : EReal) ≤ Cvar E F 0 := by
  have hne : Nonempty r := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.2] at this
    exact one_ne_zero this
  have hn : 0 < Fintype.card r := Fintype.card_pos
  set k := Fintype.card r - 1 with hk
  have hk1 : Fintype.card r = k + 1 := by omega
  set e : r ≃ Fin (k + 1) := (Fintype.equivFin r).trans (finCongr hk1) with he
  set eA := Equiv.prodCongr e (Equiv.refl a) with heA
  set eB := Equiv.prodCongr e (Equiv.refl b) with heB
  have hT' : (reindex eB eB S).PosDef := by
    rw [reindex_apply]; exact hS.submatrix eB.symm.injective
  have hρ' : IsDensity (reindex eA eA ρ) := by
    refine ⟨?_, ?_⟩
    · rw [reindex_apply]; exact hρ.1.submatrix _
    · rw [trace_reindex, hρ.2]
  have hB : (adjointMap (idTensor r F) S).IsHermitian := adjoint_herm F hF S hS.1
  have key : qfun E F 0 (reindex eB eB S) (reindex eA eA ρ) = qfun E F 0 S ρ := by
    unfold qfun
    simp only [if_true]
    rw [idTensor_reindex, adjoint_reindex]
    unfold mlog
    rw [cfc_reindex eB S hS.1, cfc_reindex eA _ hB, trace_reindex_mul, trace_reindex_mul]
  rw [← key]
  exact le_iSup_of_le k (le_iSup_of_le (reindex eB eB S) (le_iSup_of_le hT'
    (le_iSup_of_le (reindex eA eA ρ) (le_iSup_of_le hρ' le_rfl))))

end Reindex

lemma ereal_cases (x : EReal) : x = ⊥ ∨ x = ⊤ ∨ ∃ D : ℝ, x = D := by
  induction x using EReal.rec with
  | bot => exact Or.inl rfl
  | coe D => exact Or.inr (Or.inr ⟨D, rfl⟩)
  | top => exact Or.inr (Or.inl rfl)

end L311

theorem solution {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype r] [DecidableEq r] (E F : MatrixMap a b ℂ) (hE : IsCPTP E) (hF : IsCPTP F)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (ρ : Matrix (r × a) (r × a) ℂ) (hρ : IsDensity ρ)
    (S : Matrix (r × b) (r × b) ℂ) (hS : (S - 1).PosSemidef) (M : ℝ)
    (hM : (ρ * adjointMap (idTensor r F) S).trace.re ≤ M) :
    let l : EReal := 1 + max (channelDmax E F + ((Real.log M : ℝ) : EReal)) 0
    ((qfun E F s S ρ : ℝ) : EReal) ≤ Cvar E F 0 + ((s / (2 * (1 - s)) : ℝ) : EReal) * (l * l) := by
  intro l
  obtain ⟨KE, hKEf, hKEa, hKE1⟩ := L311.kraus_of_cptp r E hE
  obtain ⟨KF, hKFf, hKFa, hKF1⟩ := L311.kraus_of_cptp r F hF
  -- facts about `S`
  have hSeq : S = (S - 1) + 1 := by abel
  have hSH : S.IsHermitian := by
    rw [hSeq]; exact hS.1.add isHermitian_one
  have hSev : ∀ i, 1 ≤ hSH.eigenvalues i := L311.ev_ge_one S hSH hS
  have hSpsd : S.PosSemidef := by
    rw [hSeq]; exact hS.add PosSemidef.one
  have hSpd : S.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hSH fun x hx => ?_
    have h1 := hS.dotProduct_mulVec_nonneg x
    have h2 := (PosDef.one (n := r × b) (R := ℂ)).dotProduct_mulVec_pos hx
    have e : star x ⬝ᵥ S *ᵥ x = star x ⬝ᵥ (S - 1) *ᵥ x + star x ⬝ᵥ (1 : Matrix (r × b) (r × b) ℂ) *ᵥ x := by
      rw [← dotProduct_add, ← add_mulVec, sub_add_cancel]
    rw [e]
    exact add_pos_of_nonneg_of_pos h1 h2
  -- facts about `σ = E_R(ρ)`
  set σ := idTensor r E ρ with hσdef
  have hσpsd : σ.PosSemidef := by
    rw [hσdef, hKEf]
    exact L311.psd_sum _ fun k => hρ.1.mul_mul_conjTranspose_same (KE k)
  have hσ1 : σ.trace = 1 := by
    have h := L311.kraus_trace KE ρ 1
    simp only [Matrix.mul_one] at h
    rw [hσdef, hKEf, h, hKE1, Matrix.mul_one, hρ.2]
  -- facts about `B = F*_R(S)`
  set B := adjointMap (idTensor r F) S with hBdef
  have hB1 : (B - 1).PosSemidef := by
    have e : B - 1 = ∑ k, (KF k)ᴴ * (S - 1) * KF k := by
      rw [hBdef, hKFa, ← hKF1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    rw [e]
    exact L311.kraus_psd KF _ hS
  have hBeq : B = (B - 1) + 1 := by abel
  have hBH : B.IsHermitian := by
    rw [hBeq]; exact hB1.1.add isHermitian_one
  have hBev : ∀ j, 1 ≤ hBH.eigenvalues j := L311.ev_ge_one B hBH hB1
  have htrB : 1 ≤ (ρ * B).trace.re := by
    have h := L311.trace_psd_nonneg ρ (B - 1) hρ.1 hB1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re, hρ.2,
      Complex.one_re] at h
    linarith
  have hM0 : 0 < M := by linarith
  -- `q_0 ≤ C_0`
  have hq0 := L311.q0_le_C0 E F hF ρ hρ S hSpd
  -- the core inequality
  have hcore : ∀ L : ℝ, 1 ≤ L → (σ * S).trace.re ≤ Real.exp (L - 1) →
      qfun E F s S ρ - qfun E F 0 S ρ ≤ s / (2 * (1 - s)) * L ^ 2 := by
    intro L hL hZ
    have h := L311.core_ineq σ hσpsd hσ1 S hSH hSev ρ hρ B hBH hBev L hL hZ s hs0 hs1
    unfold qfun
    simp only [if_neg hs0.ne', if_true]
    exact h
  have hdm : ∀ d : ℝ, channelDmax E F < (d : EReal) →
      qfun E F s S ρ - qfun E F 0 S ρ ≤
        s / (2 * (1 - s)) * (1 + max (d + Real.log M) 0) ^ 2 := by
    intro d hd
    refine hcore _ (by linarith [le_max_right (d + Real.log M) 0]) ?_
    have h1 := L311.dmax_bound E F hE hF ρ hρ S hSpsd d hd
    calc (σ * S).trace.re ≤ Real.exp d * (ρ * B).trace.re := h1
      _ ≤ Real.exp d * M := mul_le_mul_of_nonneg_left hM (Real.exp_pos d).le
      _ = Real.exp (d + Real.log M) := by rw [Real.exp_add, Real.exp_log hM0]
      _ ≤ Real.exp (1 + max (d + Real.log M) 0 - 1) :=
          Real.exp_le_exp.mpr (by linarith [le_max_left (d + Real.log M) 0])
  set q := qfun E F s S ρ with hq
  set q0 := qfun E F 0 S ρ with hq0def
  set c := s / (2 * (1 - s)) with hc
  have hcpos : 0 < c := by
    rw [hc]; apply div_pos hs0; linarith
  have hC0 : Cvar E F 0 ≠ ⊥ := by
    intro h; rw [h] at hq0; exact EReal.coe_ne_bot _ (le_bot_iff.mp hq0)
  rcases L311.ereal_cases (channelDmax E F) with hD | hD | ⟨D, hD⟩
  · -- `D_max = -∞`
    have hl : l = 1 := by
      show 1 + max (channelDmax E F + ((Real.log M : ℝ) : EReal)) 0 = 1
      rw [hD, EReal.bot_add, max_eq_right bot_le, add_zero]
    have h := hdm (-Real.log M - 1) (by rw [hD]; exact EReal.bot_lt_coe _)
    have e : (1 + max (-Real.log M - 1 + Real.log M) 0) ^ 2 = (1 : ℝ) := by
      rw [show -Real.log M - 1 + Real.log M = -1 by ring, max_eq_right (by norm_num)]
      norm_num
    rw [e, mul_one] at h
    rw [hl, mul_one, mul_one]
    calc ((q : ℝ) : EReal) ≤ ((q0 + c : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
      _ = (q0 : EReal) + (c : EReal) := EReal.coe_add _ _
      _ ≤ Cvar E F 0 + (c : EReal) := add_le_add_left hq0 _
  · -- `D_max = +∞`
    have hl : l = ⊤ := by
      show 1 + max (channelDmax E F + ((Real.log M : ℝ) : EReal)) 0 = ⊤
      rw [hD, EReal.top_add_coe, max_eq_left le_top]
      exact EReal.add_top_of_ne_bot (by exact_mod_cast EReal.coe_ne_bot 1)
    rw [hl, EReal.top_mul_top, EReal.coe_mul_top_of_pos hcpos, EReal.add_top_of_ne_bot hC0]
    exact le_top
  · -- finite `D_max`
    set L₀ := 1 + max (D + Real.log M) 0 with hL₀
    have hl : l = ((L₀ : ℝ) : EReal) := by
      show 1 + max (channelDmax E F + ((Real.log M : ℝ) : EReal)) 0 = ((L₀ : ℝ) : EReal)
      rw [hD, hL₀, EReal.coe_add, EReal.coe_one, EReal.coe_strictMono.monotone.map_max,
        EReal.coe_zero, EReal.coe_add]
    have hbound : q - q0 ≤ c * L₀ ^ 2 := by
      have hε : ∀ ε : ℝ, 0 < ε → q - q0 ≤ c * (L₀ + ε) ^ 2 := by
        intro ε hε
        have h := hdm (D + ε) (by rw [hD]; exact_mod_cast (by linarith : D < D + ε))
        have hmax : 1 + max (D + ε + Real.log M) 0 ≤ L₀ + ε := by
          rw [hL₀]
          have : max (D + ε + Real.log M) 0 ≤ max (D + Real.log M) 0 + ε := by
            rcases le_total (D + Real.log M) 0 with h1 | h1
            · rw [max_eq_right h1]
              exact max_le (by linarith) (by linarith)
            · rw [max_eq_left h1]
              exact max_le (by linarith) (by linarith)
          linarith
        have hpos : 0 ≤ 1 + max (D + ε + Real.log M) 0 := by
          linarith [le_max_right (D + ε + Real.log M) 0]
        calc q - q0 ≤ c * (1 + max (D + ε + Real.log M) 0) ^ 2 := h
          _ ≤ c * (L₀ + ε) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ hcpos.le
            exact pow_le_pow_left₀ hpos hmax 2
      have hlim : Tendsto (fun ε : ℝ => c * (L₀ + ε) ^ 2) (𝓝[>] 0) (𝓝 (c * (L₀ + 0) ^ 2)) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds
        exact ((continuous_const.add continuous_id).pow 2 |>.const_mul c).tendsto 0
      rw [add_zero] at hlim
      exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε0 => hε ε hε0)
    rw [hl]
    calc ((q : ℝ) : EReal) ≤ ((q0 + c * L₀ ^ 2 : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (by linarith)
      _ = (q0 : EReal) + ((c * L₀ ^ 2 : ℝ) : EReal) := EReal.coe_add _ _
      _ ≤ Cvar E F 0 + ((c * L₀ ^ 2 : ℝ) : EReal) := add_le_add_left hq0 _
      _ = Cvar E F 0 + (c : EReal) * ((L₀ : EReal) * (L₀ : EReal)) := by
          rw [← EReal.coe_mul, ← EReal.coe_mul, sq]
