-- Prove2me | solution 1 for QCatCVQC.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T10:18:49.421668+00:00
-- url     : https://prove2.me/submissions/cc060683-84ad-4824-a284-cd8a1072089c

import Mathlib
import Definitions.hex_1d.hex_ad.Def_QCatCVQC_RealEnc_Defs

open QCatCVQC
open scoped Matrix

lemma q7_sum_agree {m : ℕ} (i : Fin m) (y : Bits m) (g : Bits m → ℂ) :
    ∑ y', (if ∀ k, k ≠ i → y k = y' k then g y' else 0) = ∑ b : Bool, g (Function.update y i b) := by
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter (fun y' : Bits m => ∀ k, k ≠ i → y k = y' k) =
      Finset.univ.image (fun b => Function.update y i b) := by
    ext y'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨y' i, funext fun k => ?_⟩
      by_cases hk : k = i
      · subst hk; simp
      · rw [Function.update_of_ne hk]; exact h k hk
    · rintro ⟨b, rfl⟩ k hk
      rw [Function.update_of_ne hk]
  rw [hset, Finset.sum_image]
  intro b _ c _ hbc
  have := congrFun hbc i
  simpa using this

lemma q7_on1_mulVec {m : ℕ} (i : Fin m) (M : Matrix Bool Bool ℂ) (α : Bits m → ℂ) (y : Bits m) :
    (on1 i M *ᵥ α) y = ∑ b : Bool, M (y i) b * α (Function.update y i b) := by
  simp only [Matrix.mulVec, dotProduct, on1, Matrix.of_apply, ite_mul, zero_mul]
  rw [q7_sum_agree i y (fun y' => M (y i) (y' i) * α y')]
  simp

lemma q7_on1_withAnc {w : ℕ} (i : Fin w) (M : Matrix Bool Bool ℂ) (α : Bits w → ℂ) (a : Bool → ℂ) :
    on1 (Fin.castSucc i) M *ᵥ withAnc α a = withAnc (on1 i M *ᵥ α) a := by
  funext y
  rw [q7_on1_mulVec]
  simp only [withAnc]
  rw [q7_on1_mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : (fun t => Function.update y (Fin.castSucc i) b (Fin.castSucc t)) =
      Function.update (fun t => y (Fin.castSucc t)) i b :=
    Function.update_comp_eq_of_injective y (Fin.castSucc_injective w) i b
  have h2 : Function.update y (Fin.castSucc i) b (Fin.last w) = y (Fin.last w) :=
    Function.update_of_ne (Fin.castSucc_lt_last i).ne' _ _
  rw [h1, h2]
  ring

lemma q7_on1_anc {w : ℕ} (M : Matrix Bool Bool ℂ) (α : Bits w → ℂ) (a : Bool → ℂ) :
    on1 (Fin.last w) M *ᵥ withAnc α a = withAnc α (M *ᵥ a) := by
  funext y
  rw [q7_on1_mulVec]
  simp only [withAnc, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : (fun t => Function.update y (Fin.last w) b (Fin.castSucc t)) = fun t => y (Fin.castSucc t) :=
    funext fun t => Function.update_of_ne (Fin.castSucc_lt_last t).ne _ _
  rw [h1, Function.update_self]
  ring

lemma q7_on1_comp {m : ℕ} (i : Fin m) (A B : Matrix Bool Bool ℂ) (α : Bits m → ℂ) :
    on1 i A *ᵥ (on1 i B *ᵥ α) = on1 i (A * B) *ᵥ α := by
  funext y
  rw [q7_on1_mulVec, q7_on1_mulVec]
  simp only [q7_on1_mulVec, Function.update_self, Function.update_idem, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma q7_on1_zero {m : ℕ} (i : Fin m) (α : Bits m → ℂ) : on1 i 0 *ᵥ α = 0 := by
  funext y; simp [q7_on1_mulVec]

lemma q7_withAnc_zero {w : ℕ} (a : Bool → ℂ) : withAnc (0 : Bits w → ℂ) a = 0 := by
  funext y; simp [withAnc]

lemma q7_P0P0 : proj (ket false) * proj (ket false) = proj (ket false) := by
  ext a b; cases a <;> cases b <;> simp [proj, ket, Matrix.mul_apply, Matrix.vecMulVec_apply]
lemma q7_P1P1 : proj (ket true) * proj (ket true) = proj (ket true) := by
  ext a b; cases a <;> cases b <;> simp [proj, ket, Matrix.mul_apply, Matrix.vecMulVec_apply]
lemma q7_P1P0 : proj (ket true) * proj (ket false) = 0 := by
  ext a b; cases a <;> cases b <;> simp [proj, ket, Matrix.mul_apply, Matrix.vecMulVec_apply]
lemma q7_P0P1 : proj (ket false) * proj (ket true) = 0 := by
  ext a b; cases a <;> cases b <;> simp [proj, ket, Matrix.mul_apply, Matrix.vecMulVec_apply]

lemma q7_Z_minusY : matZ *ᵥ minusY = plusY := by
  funext a
  cases a
  · simp [matZ, minusY, plusY, Matrix.mulVec, dotProduct]
  · simp [matZ, minusY, plusY, Matrix.mulVec, dotProduct]
    ring

lemma q7_exp : Complex.exp (Real.pi / 4 * Complex.I) = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [show ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have h22 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
  field_simp
  push_cast
  linear_combination ((1 + Complex.I) / 2) * h22

lemma q7_H_plusY : matH *ᵥ plusY = Complex.exp (Real.pi / 4 * Complex.I) • minusY := by
  rw [q7_exp]
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have h22 : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
  funext a
  cases a <;> simp [matH, minusY, plusY, Matrix.mulVec, dotProduct] <;>
    field_simp <;>
    first | linear_combination Complex.I_sq | linear_combination (-1 : ℂ) * Complex.I_sq | ring

lemma q7_wireUp {w : ℕ} (h : w ≤ w + 1) (i : Fin w) : wireUp h i = Fin.castSucc i := Fin.ext rfl

lemma q7_wireUp_refl {w : ℕ} (i : Fin w) : wireUp (le_refl w) i = i := Fin.ext rfl

lemma q7_anc {w : ℕ} (h : w + 1 ≤ w + 1) : (⟨w, h⟩ : Fin (w + 1)) = Fin.last w := Fin.ext rfl

lemma q7_ctrl {w : ℕ} (c : Fin w) (t : Fin (w + 1)) (M : Matrix Bool Bool ℂ) (v : Bits (w + 1) → ℂ) :
    ctrl (Fin.castSucc c) t M *ᵥ v =
      on1 (Fin.castSucc c) (proj (ket false)) *ᵥ v +
        on1 (Fin.castSucc c) (proj (ket true)) *ᵥ (on1 t M *ᵥ v) := by
  rw [ctrl, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]

theorem solution {w : ℕ} (g : CGate w) (_hg : g.Valid) (α : Bits w → ℂ) :
    rcircMat (le_refl (w + 1)) (compileC [g]) *ᵥ withAnc α minusY =
      withAnc (g.mat (le_refl w) *ᵥ α) minusY := by
  cases g with
  | H i =>
    simp only [compileC, List.flatMap_cons, List.flatMap_nil, List.append_nil, rcircMat,
      List.foldl_cons, List.foldl_nil, RGate.mat, CGate.mat, Matrix.mul_one, q7_wireUp,
      q7_wireUp_refl, q7_on1_withAnc]
  | X i =>
    simp only [compileC, List.flatMap_cons, List.flatMap_nil, List.append_nil, rcircMat,
      List.foldl_cons, List.foldl_nil, RGate.mat, CGate.mat, Matrix.mul_one, q7_wireUp,
      q7_wireUp_refl, q7_on1_withAnc]
  | Z i =>
    simp only [compileC, List.flatMap_cons, List.flatMap_nil, List.append_nil, rcircMat,
      List.foldl_cons, List.foldl_nil, RGate.mat, CGate.mat, Matrix.mul_one, q7_wireUp,
      q7_wireUp_refl, q7_on1_withAnc]
  | CNOT c t =>
    simp only [compileC, List.flatMap_cons, List.flatMap_nil, List.append_nil, rcircMat,
      List.foldl_cons, List.foldl_nil, RGate.mat, CGate.mat, Matrix.mul_one, q7_wireUp,
      q7_wireUp_refl, q7_on1_withAnc, ctrl, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    funext y
    simp [withAnc, add_mul]
  | T i =>
    simp only [compileC, List.flatMap_cons, List.flatMap_nil, List.append_nil, rcircMat,
      List.foldl_cons, List.foldl_nil, RGate.mat, CGate.mat, Matrix.mul_one, q7_wireUp,
      q7_wireUp_refl, q7_anc, ← Matrix.mulVec_mulVec, q7_ctrl, Matrix.mulVec_add, q7_on1_anc,
      q7_on1_withAnc, q7_on1_comp, q7_P0P0, q7_P1P1, q7_P1P0, q7_P0P1, q7_on1_zero,
      q7_withAnc_zero, q7_Z_minusY, q7_H_plusY, zero_add, add_zero]
    funext y
    simp only [withAnc, q7_on1_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_bool,
      proj, ket, matT, Matrix.vecMulVec_apply, Matrix.diagonal_apply]
    cases y i.castSucc
    · simp [ket, Pi.star_apply]
    · simp [ket, Pi.star_apply]
      ring
