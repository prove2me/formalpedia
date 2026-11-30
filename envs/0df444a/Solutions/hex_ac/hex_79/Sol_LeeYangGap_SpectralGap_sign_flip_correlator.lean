-- Prove2me | solution 1 for LeeYangGap.SpectralGap.sign_flip_correlator
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:20:48.845792+00:00
-- url     : https://prove2.me/submissions/267de0d2-0ef9-48d2-a86f-eb34e9638999

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

theorem L45_Z_diag {n : ℕ} (i : Fin n) :
    (Z i : QOp n) = Matrix.diagonal (fun x => DrezetGHZ.pauliZ (x i) (x i)) := by
  ext x y
  simp only [Z, atSite, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra hc; push Not at hc; exact hxy (funext hc)
    by_cases hji : j = i
    · subst hji
      have : DrezetGHZ.pauliZ (x j) (y j) = 0 := by
        revert hj; generalize x j = a; generalize y j = b
        fin_cases a <;> fin_cases b <;> simp [DrezetGHZ.pauliZ]
      rw [this, zero_mul]
    · apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hji, hj]

theorem L45_fieldSum_diag (n : ℕ) :
    fieldSum n = Matrix.diagonal (fun x : Config n => ∑ i, DrezetGHZ.pauliZ (x i) (x i)) := by
  unfold fieldSum
  simp_rw [L45_Z_diag]
  ext x y
  rw [Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [Matrix.diagonal_apply, hxy]

theorem L45_mexp_field (n : ℕ) (c : ℂ) :
    mexp (c • fieldSum n) = Matrix.diagonal
      (fun x : Config n => Complex.exp (c * ∑ i, DrezetGHZ.pauliZ (x i) (x i))) := by
  unfold mexp
  rw [L45_fieldSum_diag, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext x
  rw [Pi.coe_exp]
  simp [Complex.exp_eq_exp_ℂ]

theorem L45_zProduct_comm_diag {n : ℕ} (S : Finset (Fin n)) (d : Config n → ℂ) :
    zProduct S * Matrix.diagonal d = Matrix.diagonal d * zProduct S := by
  unfold zProduct
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext x; ring

theorem L45_layerL_isUnit {n : ℕ} (B : System n) (ε : ℝ) : IsUnit (layerL B ε) := by
  unfold layerL
  induction B with
  | nil => simp
  | cons b B ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (Matrix.isUnit_exp _).mul ih

theorem L45_inserted_eq {n : ℕ} (B : System n) (h ε : ℝ) (S : Finset (Fin n)) :
    insertedStep B h ε S = conjugatedZ B ε S * trotterStep B h ε := by
  have hU := L45_layerL_isUnit B ε
  have hdet : IsUnit (layerL B ε).det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  unfold insertedStep conjugatedZ trotterStep
  simp only
  rw [L45_mexp_field]
  have hc := L45_zProduct_comm_diag S
    (fun x : Config n => Complex.exp ((ε * h : ℂ) * ∑ i, DrezetGHZ.pauliZ (x i) (x i)))
  calc layerL B ε * Matrix.diagonal _ * zProduct S * (layerL B ε)ᴴ
      = layerL B ε * zProduct S * ((layerL B ε)⁻¹ * layerL B ε) * Matrix.diagonal
          (fun x : Config n => Complex.exp ((ε * h : ℂ) * ∑ i, DrezetGHZ.pauliZ (x i) (x i))) *
          (layerL B ε)ᴴ := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.mul_assoc (layerL B ε) (zProduct S), hc]
        simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]


theorem L45_ofFn_prod_eq_range {α : Type*} [Monoid α] (g : ℕ → α) :
    ∀ M : ℕ, (List.ofFn (fun m : Fin M => g m.val)).prod = ((List.range M).map g).prod
  | 0 => by simp
  | M + 1 => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.range_succ,
      List.map_append, List.prod_append]
    simp only [Fin.coe_castSucc, Fin.val_last, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil]
    rw [L45_ofFn_prod_eq_range g M]

theorem L45_range_succ {α : Type*} [Monoid α] (g : ℕ → α) (N : ℕ) :
    ((List.range (N + 1)).map g).prod = ((List.range N).map g).prod * g N := by
  rw [List.range_succ, List.map_append, List.prod_append]; simp

theorem L45_range_const {α : Type*} [Monoid α] (g : ℕ → α) (P : α) (a : ℕ) :
    ∀ t : ℕ, (∀ m, a ≤ m → m < a + t → g m = P) →
      ((List.range (a + t)).map g).prod = ((List.range a).map g).prod * P ^ t
  | 0, _ => by simp
  | t + 1, hg => by
    rw [show a + (t + 1) = a + t + 1 by omega, L45_range_succ,
      L45_range_const g P a t (fun m h1 h2 => hg m h1 (by omega)), hg (a + t) (by omega) (by omega),
      pow_succ, mul_assoc]

/-- single insertion at layer `j`. -/
theorem L45_prod_single {α : Type*} [Monoid α] (P Q : α) (M j : ℕ) (hj : j < M) :
    ((List.range M).map (fun m => if m = j then Q else P)).prod = P ^ j * Q * P ^ (M - 1 - j) := by
  have h1 := L45_range_const (fun m => if m = j then Q else P) P 0 j
    (fun m _ h2 => if_neg (by omega))
  have h3 := L45_range_const (fun m => if m = j then Q else P) P (j + 1) (M - 1 - j)
    (fun m h1 _ => if_neg (by omega))
  rw [show j + 1 + (M - 1 - j) = M by omega] at h3
  rw [show (0:ℕ) + j = j by omega] at h1
  rw [h3, L45_range_succ, h1]; simp

/-- insertions at layers `0` and `k`. -/
theorem L45_prod_double {α : Type*} [Monoid α] (P Q : α) (M k : ℕ) (hk : 1 ≤ k) (hkM : k < M) :
    ((List.range M).map (fun m => if m = 0 ∨ m = k then Q else P)).prod =
      Q * P ^ (k - 1) * Q * P ^ (M - k - 1) := by
  have h0 : ((List.range 1).map (fun m => if m = 0 ∨ m = k then Q else P)).prod = Q := by simp
  have h1 := L45_range_const (fun m => if m = 0 ∨ m = k then Q else P) P 1 (k - 1)
    (fun m h1 h2 => if_neg (by omega))
  have h3 := L45_range_const (fun m => if m = 0 ∨ m = k then Q else P) P (k + 1) (M - k - 1)
    (fun m h1 _ => if_neg (by omega))
  rw [show 1 + (k - 1) = k by omega, h0] at h1
  rw [show k + 1 + (M - k - 1) = M by omega] at h3
  rw [h3, L45_range_succ, h1]; simp

theorem L45_layerD_reflect {n M : ℕ} (S : Finset (Fin n)) (j : ℕ) (w : LayerVariables n M)
    (m : Fin M) :
    layerD (reflectLayer S j w) m = if m.val = j then zProduct S * layerD w m else layerD w m := by
  unfold layerD reflectLayer zProduct
  split_ifs with hm
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext x
    have hS : (∏ i ∈ S, if x i = 0 then (1:ℂ) else -1) =
        ∏ i, if i ∈ S then (if x i = 0 then (1:ℂ) else -1) else 1 := by
      rw [Finset.prod_ite_mem]; simp
    rw [hS, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro i _
    by_cases hi : i ∈ S
    · simp only [hi, hm, and_self, if_true]
      generalize x i = a
      fin_cases a <;> simp
    · simp [hi]
  · congr 1; funext x
    apply Finset.prod_congr rfl; intro i _
    simp [hm]

theorem L45_pZ (a : Fin 2) : DrezetGHZ.pauliZ a a = 1 - 2 * (a.val : ℂ) := by
  fin_cases a <;> simp [DrezetGHZ.pauliZ] <;> norm_num

/-- `e^{εhF} = e^{nεh} D(e^{-2εh})`. -/
theorem L45_mexp_field_star (n : ℕ) (ε h : ℝ) :
    mexp ((ε * h : ℂ) • fieldSum n) = Complex.exp (n * ε * h) •
      Matrix.diagonal (fun x : Config n => ∏ i, ((Real.exp (-2 * ε * h) : ℝ) : ℂ) ^ (x i).val) := by
  rw [L45_mexp_field, ← Matrix.diagonal_smul]
  congr 1; funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum, Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp_rw [L45_pZ]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  ring

theorem L45_layerD_star {n M : ℕ} (h β : ℝ) (m : Fin M) :
    layerD (starPoint (n := n) (M := M) h β) m = Matrix.diagonal
      (fun x : Config n => ∏ i, ((Real.exp (-2 * stepSize β M * h) : ℝ) : ℂ) ^ (x i).val) := rfl

theorem L45_Z_range {n : ℕ} (B : System n) (β : ℝ) (M : ℕ) (w : LayerVariables n M)
    (g : ℕ → QOp n)
    (hg : ∀ m : Fin M, layerL B (stepSize β M) * layerD w m * (layerL B (stepSize β M))ᴴ = g m.val) :
    trotterPartition B β M w = Matrix.trace (((List.range M).map g).prod) := by
  unfold trotterPartition
  simp only
  rw [show (fun m : Fin M => layerL B (stepSize β M) * layerD w m * (layerL B (stepSize β M))ᴴ)
      = fun m : Fin M => g m.val from funext hg, L45_ofFn_prod_eq_range]

theorem L45_scal2 {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (P Q : Matrix ι ι ℂ) (a b : ℕ) :
    Matrix.trace (c • Q * (c • P) ^ a * (c • Q) * (c • P) ^ b) =
      c ^ (a + b + 2) * Matrix.trace (Q * P ^ a * Q * P ^ b) := by
  simp only [smul_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem L45_scal1 {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (P Q : Matrix ι ι ℂ) (a : ℕ) :
    Matrix.trace (c • Q * (c • P) ^ a) = c ^ (a + 1) * Matrix.trace (Q * P ^ a) := by
  simp only [smul_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem L45_scal0 {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (P : Matrix ι ι ℂ) (a : ℕ) :
    Matrix.trace ((c • P) ^ a) = c ^ a * Matrix.trace (P ^ a) := by
  simp only [smul_pow, Matrix.trace_smul, smul_eq_mul]

/-- The four Trotterized partition values at the reflected star points, and the step operators. -/
theorem L45_setup {n : ℕ} (B : System n) (h β : ℝ) (S : Finset (Fin n)) (M : ℕ) (k : ℕ)
    (hk : 1 ≤ k) (hkM : k < M) :
    let ε := stepSize β M
    let L := layerL B ε
    let D0 : QOp n := Matrix.diagonal
      (fun x : Config n => ∏ i, ((Real.exp (-2 * ε * h) : ℝ) : ℂ) ^ (x i).val)
    let P := L * D0 * Lᴴ
    let Q := L * (zProduct S * D0) * Lᴴ
    let c := Complex.exp (n * ε * h)
    let y : LayerVariables n M := starPoint h β
    trotterStep B h ε = c • P ∧ insertedStep B h ε S = c • Q ∧
    trotterPartition B β M y = Matrix.trace (P ^ M) ∧
    trotterPartition B β M (reflectLayer S 0 y) = Matrix.trace (Q * P ^ (M - 1)) ∧
    trotterPartition B β M (reflectLayer S k y) = Matrix.trace (Q * P ^ (M - 1)) ∧
    trotterPartition B β M (reflectLayer S 0 (reflectLayer S k y)) =
      Matrix.trace (Q * P ^ (k - 1) * Q * P ^ (M - k - 1)) := by
  intro ε L D0 P Q c y
  have hDy : ∀ m : Fin M, layerD y m = D0 := fun m => L45_layerD_star h β m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold trotterStep; simp only
    rw [L45_mexp_field_star]
    simp only [P, D0, L, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  · unfold insertedStep; simp only
    rw [L45_mexp_field_star]
    simp only [Q, D0, L, Matrix.mul_smul, Matrix.smul_mul]
    rw [L45_zProduct_comm_diag]
    simp only [Matrix.mul_assoc]
    rfl
  · rw [L45_Z_range B β M y (fun _ => P) (fun m => by simp only [hDy]; rfl)]
    rw [show (List.range M).map (fun _ => P) = List.replicate M P by simp, List.prod_replicate]
  · rw [L45_Z_range B β M _ (fun m => if m = 0 then Q else P)
      (fun m => by
        rw [L45_layerD_reflect, hDy]
        split_ifs <;> rfl)]
    rw [L45_prod_single P Q M 0 (by omega)]
    simp
  · rw [L45_Z_range B β M _ (fun m => if m = k then Q else P)
      (fun m => by
        rw [L45_layerD_reflect, hDy]
        split_ifs <;> rfl)]
    rw [L45_prod_single P Q M k hkM, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      ← pow_add, show M - 1 - k + k = M - 1 by omega]
  · rw [L45_Z_range B β M _ (fun m => if m = 0 ∨ m = k then Q else P)
      (fun m => by
        rw [L45_layerD_reflect, L45_layerD_reflect, hDy]
        show _ = if (m : ℕ) = 0 ∨ (m : ℕ) = k then Q else P
        by_cases h0 : (m : ℕ) = 0
        · rw [if_pos h0, if_neg (by omega : (m : ℕ) ≠ k), if_pos (Or.inl h0)]
        · by_cases hkk : (m : ℕ) = k
          · rw [if_neg h0, if_pos hkk, if_pos (Or.inr hkk)]
          · rw [if_neg h0, if_neg hkk, if_neg (by omega)])]
    rw [L45_prod_double P Q M k hk hkM]

theorem solution {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B)
    (h : ℝ) (hh : 0 < h) (β : ℝ) (hβ : 0 < β) (S : Finset (Fin n)) (hS : S.Nonempty) (M : ℕ) (hM : 2 ≤ M) (k : ℕ) (hk : 1 ≤ k) (hkM : k < M) :
    let y : LayerVariables n M := starPoint h β
    trotterConnected B h β M S k =
      trotterPartition B β M (reflectLayer S 0 (reflectLayer S k y)) / trotterPartition B β M y -
      (trotterPartition B β M (reflectLayer S 0 y) / trotterPartition B β M y) *
      (trotterPartition B β M (reflectLayer S k y) / trotterPartition B β M y) := by
  intro y
  obtain ⟨hR, hI, hZ, hZ0, hZk, hZ0k⟩ := L45_setup B h β S M k hk hkM
  unfold trotterConnected
  simp only
  rw [hR, hI, hZ, hZ0, hZk, hZ0k]
  set c := Complex.exp (n * (stepSize β M : ℂ) * h)
  have hc : c ^ M ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  rw [L45_scal2, L45_scal1, L45_scal0, show k - 1 + (M - k - 1) + 2 = M by omega,
    show M - 1 + 1 = M by omega, mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc, sq]
