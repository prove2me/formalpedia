-- Prove2me | solution 1 for LeeYangGap.SpectralGap.partition_size_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:26:40.195206+00:00
-- url     : https://prove2.me/submissions/77d4279e-8b4a-4709-ba0c-2d027c389514

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
import Theorems.hex_10.hex_1e.Thm_LeeYangGap_SpectralGap_bond_basic
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

theorem PE_ofFn_prod_apply {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (M : ℕ) (A : Fin (M+1) → Matrix ι ι ℂ) (i j : ι),
    (List.ofFn A).prod i j = ∑ x : Fin (M+1) → ι, (if x 0 = i then (1:ℂ) else 0) *
      ∏ m : Fin (M+1), A m (x m) (if h : m.val + 1 < M + 1 then x ⟨m.val+1, h⟩ else j) := by
  intro M
  induction M with
  | zero =>
    intro A i j
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp [Finset.sum_ite_eq']
  | succ M ih =>
    intro A i j
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih (fun m => A m.succ)]
    rw [← (Fin.consEquiv (fun _ : Fin (M+2) => ι)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ (n := M+1)]
    have h2 : ∀ (x : Fin (M+1) → ι) (m : Fin (M+1)), (if h : (m.succ : Fin (M+2)).val + 1 < M + 1 + 1 then
          (Fin.cons i x : Fin (M+2) → ι) ⟨(m.succ : Fin (M+2)).val + 1, h⟩ else j) =
          (if h : m.val + 1 < M + 1 then x ⟨m.val+1, h⟩ else j) := by
      intro x m
      by_cases hm : m.val + 1 < M + 1
      · rw [dif_pos (by simp; omega), dif_pos hm]
        have : (⟨(m.succ : Fin (M+2)).val + 1, by simp; omega⟩ : Fin (M+2)) =
          (⟨m.val+1, hm⟩ : Fin (M+1)).succ := by ext; simp
        rw [this, Fin.cons_succ]
      · rw [dif_neg (by simp; omega), dif_neg hm]
    have h1 : ∀ (x : Fin (M+1) → ι), (if h : (0 : Fin (M+2)).val + 1 < M + 1 + 1 then
          (Fin.cons i x : Fin (M+2) → ι) ⟨(0:Fin (M+2)).val + 1, h⟩ else j) = x 0 := by
      intro x
      rw [dif_pos (by simp)]
      exact Fin.cons_one _ _
    conv_rhs => rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true, one_mul, Fin.cons_succ, h1, h2]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single (x 0) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp

theorem PE_trace_ofFn {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ)
    (A : Fin (M+1) → Matrix ι ι ℂ) :
    Matrix.trace (List.ofFn A).prod =
      ∑ x : Fin (M+1) → ι, ∏ m : Fin (M+1), A m (x m) (x (nextLayer m)) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp_rw [PE_ofFn_prod_apply M A]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single (x 0) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [if_true, one_mul]
  refine Finset.prod_congr rfl (fun m _ => ?_)
  congr 1
  by_cases hm : m.val + 1 < M + 1
  · rw [dif_pos hm]; congr 1; ext; simp [nextLayer, Nat.mod_eq_of_lt hm]
  · rw [dif_neg hm]; congr 1; ext
    have : m.val + 1 = M + 1 := by omega
    simp [nextLayer, this]

theorem PE_list_cyc {X : Type*} {R : Type*} [Monoid R] (P : R) (f : X → R) :
    ∀ l : List X, (l.map (fun a => P * f a)).prod * P = P * (l.map (fun a => f a * P)).prod
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, PE_list_cyc P f l]
    simp only [mul_assoc]

theorem PE_trace_cyc {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*}
    (P : Matrix ι ι ℂ) (f : X → Matrix ι ι ℂ) (l : List X) :
    Matrix.trace (l.map (fun a => P * f a)).prod = Matrix.trace (l.map (fun a => f a * P)).prod := by
  cases l with
  | nil => simp
  | cons a l =>
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, PE_list_cyc P f l, ← mul_assoc]

theorem PE_eval {n : ℕ} (B : LeeYangGap.SpectralGap.System n) (β : ℝ) (M : ℕ) (hM : 1 ≤ M)
    (y : LayerVariables n M) :
    trotterPartition B β M y = MvPolynomial.eval y (partitionPolynomial B β M) := by
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  unfold trotterPartition partitionPolynomial
  simp only []
  set L := layerL B (stepSize β (M+1))
  have h1 : (List.ofFn (fun m : Fin (M+1) => L * layerD y m * Lᴴ)) =
      (List.finRange (M+1)).map (fun m => L * (layerD y m * Lᴴ)) := by
    rw [List.ofFn_eq_map]; simp [mul_assoc]
  rw [h1, PE_trace_cyc, ← List.ofFn_eq_map, PE_trace_ofFn]
  simp only [map_sum, map_prod, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun m _ => ?_))
  rw [mul_assoc, layerD, Matrix.diagonal_mul, mul_comm]


theorem PE_layerL_unit {n : ℕ} (B : System n) (ε : ℝ) : IsUnit (layerL B ε) := by
  unfold layerL
  apply List.prod_isUnit
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
  exact Matrix.isUnit_exp _

theorem PE_Z0 {n : ℕ} (B : System n) (β : ℝ) (M : ℕ) (hM : 1 ≤ M) :
    trotterPartition B β M 0 =
      ((∑ a : Config n, ‖layerL B (stepSize β M) a (fun _ => 0)‖ ^ 2 : ℝ) : ℂ) ^ M := by
  rw [PE_eval B β M hM]
  unfold partitionPolynomial
  simp only [map_sum, map_prod, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
    Pi.zero_apply]
  set L := layerL B (stepSize β M)
  rw [Finset.sum_eq_single (fun _ => fun _ => 0)]
  · simp only [Fin.val_zero, pow_zero, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Matrix.conjTranspose_apply, RCLike.star_def]
    exact Complex.conj_mul' _
  · intro x _ hx
    have : ∃ m i, x m i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx (funext fun m => funext fun i => hc m i)
    obtain ⟨m, i, hmi⟩ := this
    apply Finset.prod_eq_zero (Finset.mem_univ m)
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have : (x m i).val = 1 := by
      have := (x m i).isLt; have h2 : (x m i).val ≠ 0 := fun h => hmi (Fin.ext h); omega
    rw [this]; simp
  · simp

theorem PE_col_pos {n : ℕ} (B : System n) (ε : ℝ) :
    0 < ∑ a : Config n, ‖layerL B ε a (fun _ => 0)‖ ^ 2 := by
  set L := layerL B ε
  have hu := (Matrix.isUnit_iff_isUnit_det L).1 (PE_layerL_unit B ε)
  by_contra hc
  push Not at hc
  have hz : ∀ a, L a (fun _ => 0) = 0 := by
    intro a
    have h0 : ∑ a : Config n, ‖L a (fun _ => 0)‖ ^ 2 = 0 :=
      le_antisymm hc (Finset.sum_nonneg (fun _ _ => by positivity))
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).1 h0 a (Finset.mem_univ a)
    simpa using this
  have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul L hu) (fun _ => 0)) (fun _ => 0)
  rw [Matrix.mul_apply] at h1
  simp [hz] at h1

theorem PE_zero_pos {n : ℕ} (B : System n) (β : ℝ) (M : ℕ) :
    0 < (trotterPartition B β M 0).re ∧ (trotterPartition B β M 0).im = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · unfold trotterPartition
    simp only [List.ofFn_zero, List.prod_nil, Matrix.trace_one]
    have : ((Fintype.card (Config n) : ℕ) : ℂ) = ((Fintype.card (Config n) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by exact_mod_cast Fintype.card_pos, rfl⟩
  · rw [PE_Z0 B β M hM, ← Complex.ofReal_pow]
    simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
    exact pow_pos (PE_col_pos B _) M

theorem PE_norm_exp_le {n : ℕ} (A : QOp n) : ‖mexp A‖ ≤ Real.exp ‖A‖ := by
  unfold mexp
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (‖A‖)
  rw [← congrFun Real.exp_eq_exp_ℝ] at h2
  refine h1.norm_le_of_bounded h2 (fun k => ?_)
  rw [norm_smul, smul_eq_mul]
  have : ‖((k.factorial : ℂ))⁻¹‖ = ((k.factorial : ℝ))⁻¹ := by
    rw [norm_inv]; simp
  rw [this]
  gcongr
  exact norm_pow_le A k

theorem PE_list_norm {n : ℕ} {X : Type*} (f : X → QOp n) (g : X → ℝ) :
    ∀ l : List X, (∀ a ∈ l, ‖f a‖ ≤ Real.exp (g a)) →
      ‖(l.map f).prod‖ ≤ Real.exp ((l.map g).sum)
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add]
    calc ‖f a * (l.map f).prod‖ ≤ ‖f a‖ * ‖(l.map f).prod‖ := norm_mul_le _ _
      _ ≤ Real.exp (g a) * Real.exp ((l.map g).sum) := by
        gcongr
        · exact h a (by simp)
        · exact PE_list_norm f g l (fun b hb => h b (by simp [hb]))

theorem PE_bond_exp_norm {n : ℕ} (b : Bond n) (hb : b.Admissible) (c : ℂ) :
    ‖mexp (c • bondHamiltonian b)‖ ≤ Real.exp (‖c‖ * (3 * b.wz)) := by
  refine (PE_norm_exp_le _).trans (Real.exp_le_exp.2 ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((bond_basic b).2 hb).2 (norm_nonneg _)

theorem PE_layerL_norm {n : ℕ} (B : System n) (hLY : IsLeeYang B) (ε : ℝ) (hε : 0 ≤ ε) :
    ‖layerL B ε‖ ≤ Real.exp (3 * ε / 2 * weight B) := by
  unfold layerL
  have h := PE_list_norm (fun b => mexp ((-ε / 2 : ℂ) • bondHamiltonian b))
    (fun b => ε / 2 * (3 * b.wz)) B (fun b hb => by
      have := PE_bond_exp_norm b (hLY b hb) (-ε / 2 : ℂ)
      have hc : ‖(-ε / 2 : ℂ)‖ = ε / 2 := by
        rw [norm_div, norm_neg]; simp [abs_of_nonneg hε]
      rwa [hc] at this)
  refine h.trans (le_of_eq ?_)
  congr 1
  unfold weight
  rw [List.sum_map_mul_left, List.sum_map_mul_left]
  ring

theorem PE_layerL_inv_norm {n : ℕ} (B : System n) (hLY : IsLeeYang B) (ε : ℝ) (hε : 0 ≤ ε) :
    ‖(layerL B ε)⁻¹‖ ≤ Real.exp (3 * ε / 2 * weight B) := by
  unfold layerL
  rw [Matrix.list_prod_inv_reverse, ← List.map_reverse, List.map_map]
  have h := PE_list_norm (Inv.inv ∘ fun b => mexp ((-ε / 2 : ℂ) • bondHamiltonian b))
    (fun b => ε / 2 * (3 * b.wz)) B.reverse (fun b hb => by
      have hb' : b.Admissible := hLY b (List.mem_reverse.1 hb)
      simp only [Function.comp_apply]
      unfold mexp
      rw [← Matrix.exp_neg, ← neg_smul]
      have := PE_bond_exp_norm b hb' (-(-ε / 2 : ℂ))
      have hc : ‖-(-ε / 2 : ℂ)‖ = ε / 2 := by
        rw [norm_neg, norm_div, norm_neg]; simp [abs_of_nonneg hε]
      rw [hc] at this
      exact this)
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [List.map_reverse, List.sum_reverse]
  unfold weight
  rw [List.sum_map_mul_left, List.sum_map_mul_left]
  ring

theorem PE_mulVec_norm {n : ℕ} (K : QOp n) (u : Config n → ℂ) :
    ‖(WithLp.toLp 2 (K *ᵥ u) : EuclideanSpace ℂ (Config n))‖ ≤
      ‖K‖ * ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Config n))‖ := by
  simpa using K.l2_opNorm_mulVec (WithLp.toLp 2 u : EuclideanSpace ℂ (Config n))

theorem PE_entry_le {n : ℕ} (K : QOp n) (x y : Config n) : ‖K x y‖ ≤ ‖K‖ := by
  have h1 := PE_mulVec_norm K (fun z => if z = y then 1 else 0)
  have h2 : ‖(WithLp.toLp 2 (fun z : Config n => if z = y then (1:ℂ) else 0) :
      EuclideanSpace ℂ (Config n))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [apply_ite]
  rw [h2, mul_one] at h1
  have h3 := PiLp.norm_apply_le (WithLp.toLp 2 (K *ᵥ (fun z => if z = y then (1:ℂ) else 0)) :
      EuclideanSpace ℂ (Config n)) x
  have h4 : (K *ᵥ (fun z => if z = y then (1:ℂ) else 0)) x = K x y := by
    simp [Matrix.mulVec, dotProduct]
  simp only [h4] at h3
  exact h3.trans h1

theorem PE_diag_norm {n M : ℕ} (y : LayerVariables n M) (hy : ∀ l, ‖y l‖ ≤ 1) (m : Fin M) :
    ‖layerD y m‖ ≤ 1 := by
  unfold layerD
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun x => ?_)
  rw [norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hy _)

theorem PE_trace_le {n : ℕ} (K : QOp n) : ‖Matrix.trace K‖ ≤ 2 ^ n * ‖K‖ := by
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun x _ => PE_entry_le K x x)).trans (le_of_eq ?_)
  simp [Config]

theorem PE_size {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B)
    (β : ℝ) (hβ : 0 < β) (M : ℕ) (hM : 1 ≤ M) :
    trotterPartition B β M 0 =
      ((‖(WithLp.toLp 2 ((layerL B (stepSize β M)) *ᵥ
        (fun x : Config n => if x = (fun _ => 0) then 1 else 0)) :
          EuclideanSpace ℂ (Config n))‖ : ℝ) : ℂ)^(2*M) ∧
    |Real.log (trotterPartition B β M 0).re| ≤ 3 * β * weight B ∧
    ∀ y : LayerVariables n M, (∀ l, ‖y l‖ ≤ 1) →
      ‖trotterPartition B β M y‖ ≤ 2^n * Real.exp (3 * β * weight B) := by
  set ε := stepSize β M with hεdef
  have hM0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM
  have hε : 0 ≤ ε := div_nonneg hβ.le hM0
  have hMε : (M:ℝ) * ε = β := by rw [hεdef, stepSize]; field_simp
  set L := layerL B ε with hL
  set e0 : Config n → ℂ := fun x => if x = (fun _ => 0) then 1 else 0 with he0
  set v : EuclideanSpace ℂ (Config n) := WithLp.toLp 2 (L *ᵥ e0) with hv
  have hva : ∀ a, (L *ᵥ e0) a = L a (fun _ => 0) := by
    intro a; simp [he0, Matrix.mulVec, dotProduct]
  have hvs : ‖v‖ ^ 2 = ∑ a : Config n, ‖L a (fun _ => 0)‖ ^ 2 := by
    rw [hv, EuclideanSpace.norm_sq_eq]; simp [hva]
  have he0n : ‖(WithLp.toLp 2 e0 : EuclideanSpace ℂ (Config n))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [he0, apply_ite]
  have hvup : ‖v‖ ≤ Real.exp (3 * ε / 2 * weight B) := by
    have := PE_mulVec_norm L e0
    rw [he0n, mul_one] at this
    exact this.trans (PE_layerL_norm B hLY ε hε)
  have hvlo : 1 ≤ Real.exp (3 * ε / 2 * weight B) * ‖v‖ := by
    have h := PE_mulVec_norm L⁻¹ (L *ᵥ e0)
    have hinv : L⁻¹ *ᵥ (L *ᵥ e0) = e0 := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).1 (PE_layerL_unit B ε)), Matrix.one_mulVec]
    rw [hinv, he0n] at h
    exact h.trans (mul_le_mul_of_nonneg_right (PE_layerL_inv_norm B hLY ε hε) (norm_nonneg _))
  have hvpos : 0 < ‖v‖ := by
    by_contra h
    push Not at h
    have : ‖v‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [this, mul_zero] at hvlo
    linarith
  have hZ0 : trotterPartition B β M 0 = ((‖v‖ ^ 2 : ℝ) : ℂ) ^ M := by
    rw [hvs]; exact PE_Z0 B β M hM
  refine ⟨?_, ?_, ?_⟩
  · rw [hZ0]; push_cast; rw [pow_mul]
  · rw [hZ0, ← Complex.ofReal_pow, Complex.ofReal_re, Real.log_pow, Real.log_pow]
    have h1 : Real.log ‖v‖ ≤ 3 * ε / 2 * weight B := by
      rw [Real.log_le_iff_le_exp hvpos]; exact hvup
    have h2 : -(3 * ε / 2 * weight B) ≤ Real.log ‖v‖ := by
      rw [Real.le_log_iff_exp_le hvpos, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      rw [mul_comm]; exact hvlo
    have k1 := mul_le_mul_of_nonneg_left h1 hM0
    have k2 := mul_le_mul_of_nonneg_left h2 hM0
    rw [← hMε, abs_le]
    push_cast
    constructor <;> nlinarith [k1, k2]
  · intro y hy
    show ‖Matrix.trace ((List.ofFn (fun m : Fin M => L * layerD y m * Lᴴ)).prod)‖ ≤ _
    refine (PE_trace_le _).trans ?_
    gcongr
    rw [List.ofFn_eq_map]
    refine (PE_list_norm _ (fun _ => 3 * ε * weight B) _ (fun m _ => ?_)).trans (le_of_eq ?_)
    · calc ‖L * layerD y m * Lᴴ‖ ≤ ‖L‖ * ‖layerD y m‖ * ‖Lᴴ‖ := by
            refine (norm_mul_le _ _).trans ?_
            gcongr
            exact norm_mul_le _ _
        _ ≤ Real.exp (3*ε/2*weight B) * 1 * Real.exp (3*ε/2*weight B) := by
            rw [Matrix.l2_opNorm_conjTranspose]
            gcongr
            · exact PE_layerL_norm B hLY ε hε
            · exact PE_diag_norm y hy m
            · exact PE_layerL_norm B hLY ε hε
        _ = Real.exp (3*ε*weight B) := by rw [mul_one, ← Real.exp_add]; ring_nf
    · simp
      rw [← hMε]; ring

theorem solution {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B)
    (β : ℝ) (hβ : 0 < β) (M : ℕ) (hM : 1 ≤ M) :
    trotterPartition B β M 0 =
      ((‖(WithLp.toLp 2 ((layerL B (stepSize β M)) *ᵥ
        (fun x : Config n => if x = (fun _ => 0) then 1 else 0)) :
          EuclideanSpace ℂ (Config n))‖ : ℝ) : ℂ)^(2*M) ∧
    |Real.log (trotterPartition B β M 0).re| ≤ 3 * β * weight B ∧
    ∀ y : LayerVariables n M, (∀ l, ‖y l‖ ≤ 1) →
      ‖trotterPartition B β M y‖ ≤ 2^n * Real.exp (3 * β * weight B) :=
  PE_size hn B hLY β hβ M hM
