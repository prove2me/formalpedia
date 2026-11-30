-- Prove2me | solution 1 for CompressedOracleDuality.LabelSymmetric.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T06:59:32.07312+00:00
-- url     : https://prove2.me/submissions/83e5f17e-36b8-4f6f-85aa-1e8772896840

import Definitions.hex_44.hex_bf.Def_CompressedOracleDuality_LabelSymmetric_Progress
import Definitions.hex_18.hex_83.Def_CompressedOracleDuality_LabelSymmetric_Database
import Theorems.hex_8b.hex_bc.Thm_CompressedOracleDuality_LabelSymmetric_equation_24

-- ===== from Solutions/COD/C.lean =====

open QAlgorithms
open scoped BigOperators MatrixOrder ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace CODInfra

/-- the real scale 2^{-m/2} -/
def sc (m : ℕ) : ℝ := (Real.sqrt 2)⁻¹ ^ m

lemma sc_sq (m : ℕ) : sc m ^ 2 = ((2:ℝ) ^ m)⁻¹ := by
  rw [sc, ← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow]

lemma sc_pos (m : ℕ) : 0 < sc m := by unfold sc; positivity

lemma sc_sq_mul (m : ℕ) : sc m * sc m = ((2:ℝ) ^ m)⁻¹ := by rw [← sq, sc_sq]

lemma card_qubits (m : ℕ) : Fintype.card (Qubits m) = 2 ^ m := by
  simp [Qubits]

lemma C_none_none (m : ℕ) : compressionUnitary m none none = 0 := rfl
lemma C_none_some (m : ℕ) (w : Qubits m) : compressionUnitary m none (some w) = (sc m : ℂ) := rfl
lemma C_some_none (m : ℕ) (z : Qubits m) : compressionUnitary m (some z) none = (sc m : ℂ) := rfl
lemma C_some_some (m : ℕ) (z w : Qubits m) :
    compressionUnitary m (some z) (some w) = (if z = w then 1 else 0) - (((2:ℝ)^m)⁻¹ : ℂ) := by
  show (if z = w then 1 else 0) - (((sc m) ^ 2 : ℝ) : ℂ) = _
  rw [sc_sq]; push_cast; rfl

lemma C_symm (m : ℕ) (a b : Option (Qubits m)) :
    compressionUnitary m a b = compressionUnitary m b a := by
  cases a <;> cases b <;> simp only [C_none_none, C_none_some, C_some_none, C_some_some, eq_comm]

lemma C_star (m : ℕ) (a b : Option (Qubits m)) :
    star (compressionUnitary m a b) = compressionUnitary m a b := by
  cases a <;> cases b <;> simp only [C_none_none, C_none_some, C_some_none, C_some_some] <;>
    first | simp | (split_ifs <;> simp)

lemma two_pow_ne (m : ℕ) : ((2:ℂ)^m) ≠ 0 := by positivity

lemma sc_sq_C (m : ℕ) : (sc m : ℂ) * (sc m : ℂ) = (((2:ℝ)^m)⁻¹ : ℂ) := by
  rw [← Complex.ofReal_mul, sc_sq_mul]; push_cast; rfl

/-- Σ_y C(some y, e). -/
lemma sum_C_some_left (m : ℕ) (e : Option (Qubits m)) :
    ∑ y : Qubits m, compressionUnitary m (some y) e =
      if e = none then (((2:ℝ)^m * sc m : ℝ) : ℂ) else 0 := by
  cases e with
  | none => simp [C_some_none, card_qubits]
  | some w =>
    simp only [C_some_some, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, card_qubits, nsmul_eq_mul, reduceCtorEq, if_false]
    have := two_pow_ne m
    push_cast; field_simp; ring

lemma C_mul_C (m : ℕ) : compressionUnitary m * compressionUnitary m = 1 := by
  have hN := two_pow_ne m
  have hs := sc_sq_C m
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_option]
  cases a with
  | none =>
    cases b with
    | none =>
      simp only [C_none_none, C_none_some, C_some_none, mul_zero, zero_add, Finset.sum_const,
        Finset.card_univ, card_qubits, nsmul_eq_mul, Matrix.one_apply_eq, hs]
      push_cast; field_simp
    | some w =>
      simp only [C_none_none, C_none_some, C_some_some, zero_mul, zero_add, Matrix.one_apply,
        reduceCtorEq, if_false, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
        card_qubits, nsmul_eq_mul]
      push_cast; field_simp; ring
  | some z =>
    cases b with
    | none =>
      simp only [C_none_none, C_some_none, C_some_some, mul_zero, zero_add, Matrix.one_apply,
        reduceCtorEq, if_false, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
        card_qubits, nsmul_eq_mul]
      push_cast; field_simp; ring
    | some w =>
      simp only [C_some_none, C_none_some, C_some_some, Matrix.one_apply, Option.some.injEq, hs]
      simp only [sub_mul, mul_sub, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, card_qubits, nsmul_eq_mul, Finset.sum_ite_irrel]
      split_ifs with h <;> push_cast <;> field_simp <;> ring

end CODInfra


-- ===== from Solutions/COD/CA.lean =====

open QAlgorithms
open scoped BigOperators MatrixOrder ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace CODInfra

variable {n m : ℕ}

lemma compressAll_apply (D D' : Fin n → Option (Qubits m)) :
    compressAll n m D D' = ∏ i, compressionUnitary m (D i) (D' i) := rfl

/-- Product-of-sums for the cellwise products. -/
lemma sum_prod_cells (g : Fin n → Option (Qubits m) → ℂ) :
    ∑ E : Fin n → Option (Qubits m), ∏ i, g i (E i) = ∏ i, ∑ e, g i e := by
  rw [Fintype.prod_sum]

lemma compressAll_mul_self : compressAll n m * compressAll n m = 1 := by
  ext D D'
  rw [Matrix.mul_apply]
  simp only [compressAll_apply, ← Finset.prod_mul_distrib]
  rw [sum_prod_cells (fun i e => compressionUnitary m (D i) e * compressionUnitary m e (D' i))]
  have : ∀ i, ∑ e, compressionUnitary m (D i) e * compressionUnitary m e (D' i) =
      (1 : Matrix _ _ ℂ) (D i) (D' i) := fun i => by
    rw [← C_mul_C m, Matrix.mul_apply]
  simp only [this, Matrix.one_apply]
  by_cases h : D = D'
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, D i ≠ D' i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma compressAll_symm (D D' : Fin n → Option (Qubits m)) :
    compressAll n m D D' = compressAll n m D' D := by
  simp only [compressAll_apply, C_symm m (D _)]

lemma compressAll_star (D D' : Fin n → Option (Qubits m)) :
    star (compressAll n m D D') = compressAll n m D D' := by
  simp only [compressAll_apply, star_prod, C_star]

lemma compressAll_conjTranspose : (compressAll n m).conjTranspose = compressAll n m := by
  ext D D'
  rw [Matrix.conjTranspose_apply, compressAll_star, compressAll_symm]

/-- the local lookup indicator -/
def lam (y' y : Qubits m) (b : Option (Qubits m)) : ℂ :=
  if y' = (match b with | some v => y + v | none => y) then 1 else 0

/-- the single-cell compressed-oracle matrix -/
def localM (m : ℕ) (y' y : Qubits m) (a' a : Option (Qubits m)) : ℂ :=
  ∑ b, compressionUnitary m a' b * compressionUnitary m b a * lam y' y b

lemma lookup_apply {W : Type*} [DecidableEq W] (p q : ((Fin n × Qubits m) × W) × (Fin n → Option (Qubits m))) :
    lookupUnitary n m W p q = if p.1.1.1 = q.1.1.1 ∧ p.1.2 = q.1.2 ∧ p.2 = q.2 then
      lam p.1.1.2 q.1.1.2 (q.2 q.1.1.1) else 0 := by
  unfold lookupUnitary lam
  simp only [Matrix.of_apply]
  by_cases h : p.1.1.1 = q.1.1.1 ∧ p.1.2 = q.1.2 ∧ p.2 = q.2
  · rw [if_pos h]
    cases q.2 q.1.1.1 <;> simp [h]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩)]

lemma kron1_apply {X Y : Type*} [DecidableEq X] (M : Matrix Y Y ℂ) (p q : X × Y) :
    Matrix.kronecker (1 : Matrix X X ℂ) M p q = if p.1 = q.1 then M p.2 q.2 else 0 := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]; split_ifs <;> simp

lemma mul_kron1_apply {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (M : Matrix (X × Y) (X × Y) ℂ) (B : Matrix Y Y ℂ) (p q : X × Y) :
    (M * Matrix.kronecker (1 : Matrix X X ℂ) B) p q = ∑ E, M p (q.1, E) * B E q.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kron1_apply, mul_ite, mul_zero]
  rw [Finset.sum_eq_single q.1]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma kron1_mul_apply {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (M : Matrix (X × Y) (X × Y) ℂ) (B : Matrix Y Y ℂ) (p q : X × Y) :
    (Matrix.kronecker (1 : Matrix X X ℂ) B * M) p q = ∑ E, B p.2 E * M (p.1, E) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kron1_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem compressedOracle_apply {W : Type*} [Fintype W] [DecidableEq W]
    (x' x : Fin n) (y' y : Qubits m) (w' w : W) (D' D : Fin n → Option (Qubits m)) :
    compressedOracle n m W (((x', y'), w'), D') (((x, y), w), D) =
      if x' = x ∧ w' = w ∧ (∀ i, i ≠ x → D' i = D i) then localM m y' y (D' x) (D x) else 0 := by
  rw [compressedOracle, mul_kron1_apply]
  simp_rw [kron1_mul_apply, lookup_apply]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul]
  have key : ∑ E : Fin n → Option (Qubits m), compressAll n m D' E * lam y' y (E x) *
      compressAll n m E D = if (∀ i, i ≠ x → D' i = D i) then localM m y' y (D' x) (D x) else 0 := by
    simp only [compressAll_apply]
    have : ∀ E : Fin n → Option (Qubits m), (∏ i, compressionUnitary m (D' i) (E i)) * lam y' y (E x) *
        ∏ i, compressionUnitary m (E i) (D i) = ∏ i, (compressionUnitary m (D' i) (E i) *
          compressionUnitary m (E i) (D i) * (if i = x then lam y' y (E i) else 1)) := by
      intro E
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ x]
      simp; ring
    simp_rw [this]
    rw [sum_prod_cells (fun i e => compressionUnitary m (D' i) e * compressionUnitary m e (D i) *
      (if i = x then lam y' y e else 1))]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
    simp only [if_true]
    have hrest : ∀ i ∈ Finset.univ.erase x, (∑ e, compressionUnitary m (D' i) e *
        compressionUnitary m e (D i) * (if i = x then lam y' y e else 1)) =
        if D' i = D i then 1 else 0 := by
      intro i hi
      simp only [if_neg (Finset.ne_of_mem_erase hi), mul_one]
      have := congrFun (congrFun (C_mul_C m) (D' i)) (D i)
      simp only [Matrix.mul_apply, Matrix.one_apply] at this
      exact this
    rw [Finset.prod_congr rfl hrest, Finset.prod_boole]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, localM]
    split_ifs <;> simp
  by_cases hxw : x' = x ∧ w' = w
  · simp only [hxw, true_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [key]
  · have : ∀ a : Prop, ¬ (x' = x ∧ w' = w ∧ a) := fun a h => hxw ⟨h.1, h.2.1⟩
    simp only [this, if_false, Finset.sum_const_zero, zero_mul]

end CODInfra


-- ===== from Solutions/COD/Purify.lean =====

open QAlgorithms
open scoped BigOperators MatrixOrder ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace CODInfra

variable {n m : ℕ}

lemma act_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) (i : ι) :
    act A v i = ∑ j, A i j * v j := rfl

lemma act_act {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act A (act B v) = act (A * B) v := by
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

lemma act_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι) :
    act 1 v = v := by
  simp only [act, Matrix.one_mulVec, WithLp.toLp_ofLp]

lemma act_kron_one_apply {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (U : Matrix X X ℂ) (v : EuclideanSpace ℂ (X × Y)) (z : X) (E : Y) :
    act (Matrix.kronecker U (1 : Matrix Y Y ℂ)) v (z, E) = ∑ z', U z z' * v (z', E) := by
  rw [act_apply, Fintype.sum_prod_type]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma act_one_kron_apply {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    (B : Matrix Y Y ℂ) (v : EuclideanSpace ℂ (X × Y)) (z : X) (E : Y) :
    act (Matrix.kronecker (1 : Matrix X X ℂ) B) v (z, E) = ∑ E', B E E' * v (z, E') := by
  rw [act_apply, Fintype.sum_prod_type]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single z]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma kron_comm_one {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (U : Matrix X X ℂ) (B : Matrix Y Y ℂ) :
    Matrix.kronecker U (1 : Matrix Y Y ℂ) * Matrix.kronecker (1 : Matrix X X ℂ) B =
      Matrix.kronecker (1 : Matrix X X ℂ) B * Matrix.kronecker U (1 : Matrix Y Y ℂ) := by
  simp only [Matrix.kronecker]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

/-- the oracle-register-side compression `I ⊗ C^{⊗n}` -/
abbrev Kc (n m : ℕ) (W : Type*) [Fintype W] [DecidableEq W] :
    Matrix (((Fin n × Qubits m) × W) × (Fin n → Option (Qubits m)))
      (((Fin n × Qubits m) × W) × (Fin n → Option (Qubits m))) ℂ :=
  Matrix.kronecker (1 : Matrix ((Fin n × Qubits m) × W) ((Fin n × Qubits m) × W) ℂ)
    (compressAll n m)

lemma Kc_mul_Kc (W : Type*) [Fintype W] [DecidableEq W] : Kc n m W * Kc n m W = 1 := by
  simp only [Kc, Matrix.kronecker]
  rw [← Matrix.mul_kronecker_mul, compressAll_mul_self]; simp

/-- The purified standard-oracle state `Σ_f 2^{-mn/2} |ψ_t^f⟩|f⟩`. -/
def purified {W : Type*} [Fintype W] [DecidableEq W] {T : ℕ}
    (A : QueryAlg (Fin n) (Qubits m) W T) (t : Fin (T + 1)) :
    EuclideanSpace ℂ (((Fin n × Qubits m) × W) × (Fin n → Option (Qubits m))) :=
  WithLp.toLp 2 fun p => ∑ f : Fin n → Qubits m,
    if p.2 = (fun i => some (f i)) then ((sc m ^ n : ℝ) : ℂ) * A.stateAt (xorOracle f) t p.1 else 0

lemma purified_apply {W : Type*} [Fintype W] [DecidableEq W] {T : ℕ}
    (A : QueryAlg (Fin n) (Qubits m) W T) (t : Fin (T + 1)) (z) (E : Fin n → Option (Qubits m)) :
    purified A t (z, E) = ∑ f : Fin n → Qubits m,
      if E = (fun i => some (f i)) then ((sc m ^ n : ℝ) : ℂ) * A.stateAt (xorOracle f) t z else 0 :=
  rfl

lemma purified_some {W : Type*} [Fintype W] [DecidableEq W] {T : ℕ}
    (A : QueryAlg (Fin n) (Qubits m) W T) (t : Fin (T + 1)) (z) (f : Fin n → Qubits m) :
    purified A t (z, fun i => some (f i)) = ((sc m ^ n : ℝ) : ℂ) * A.stateAt (xorOracle f) t z := by
  rw [purified_apply, Finset.sum_eq_single f]
  · simp
  · intro g _ hg
    rw [if_neg]
    intro h; apply hg; funext i; have := congrFun h i; simpa using this.symm
  · simp

lemma purified_not_some {W : Type*} [Fintype W] [DecidableEq W] {T : ℕ}
    (A : QueryAlg (Fin n) (Qubits m) W T) (t : Fin (T + 1)) (z) (E : Fin n → Option (Qubits m))
    (hE : ∃ i, E i = none) : purified A t (z, E) = 0 := by
  rw [purified_apply]
  apply Finset.sum_eq_zero
  intro f _
  rw [if_neg]
  rintro rfl
  obtain ⟨i, hi⟩ := hE
  simp at hi

lemma sum_compressAll_some (D : Fin n → Option (Qubits m)) :
    ∑ f : Fin n → Qubits m, compressAll n m D (fun i => some (f i)) =
      if D = (fun _ => none) then ((((2:ℝ)^m * sc m) ^ n : ℝ) : ℂ) else 0 := by
  simp only [compressAll_apply]
  rw [← Fintype.prod_sum (fun i a => compressionUnitary m (D i) (some a))]
  have : ∀ i, ∑ a, compressionUnitary m (D i) (some a) =
      if D i = none then (((2:ℝ)^m * sc m : ℝ) : ℂ) else 0 := by
    intro i
    simp_rw [C_symm m (D i)]
    exact sum_C_some_left m (D i)
  simp_rw [this]
  rw [Finset.prod_ite_zero]
  by_cases h : D = fun _ => none
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'; apply h; funext i; simpa using h' i

lemma N_sc_sq (m : ℕ) : ((2:ℝ)^m * sc m) * sc m = 1 := by
  rw [mul_assoc, sc_sq_mul]; field_simp

/-- **Purification identity**: the compressed-oracle state is `(I ⊗ C^{⊗n})` applied to the
purified standard-oracle state. -/
theorem compressedStateAt_eq {W : Type*} [Fintype W] [DecidableEq W] {T : ℕ}
    (A : QueryAlg (Fin n) (Qubits m) W T) (t : Fin (T + 1)) :
    compressedStateAt A t = act (Kc n m W) (purified A t) := by
  induction t using Fin.induction with
  | zero =>
    ext ⟨z, D⟩
    simp only [compressedStateAt, Fin.induction_zero]
    rw [act_kron_one_apply, act_one_kron_apply]
    simp_rw [purified_apply]
    simp only [mul_ite, mul_zero, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h0 : ∀ f : Fin n → Qubits m, A.stateAt (xorOracle f) 0 = act (A.U 0 : Matrix _ _ ℂ) A.start :=
      fun f => by simp [QueryAlg.stateAt]
    simp_rw [h0]
    rw [← Finset.sum_mul, sum_compressAll_some]
    simp only [tensorVec, ket, WithLp.ofLp_toLp, PiLp.single_apply]
    by_cases hD : D = fun _ => none
    · subst hD
      simp only [if_true, mul_one]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_pow, N_sc_sq, one_pow]
      simp [act_apply]
    · simp [hD]
  | succ s ih =>
    have hstep : compressedStateAt A s.succ = act (Matrix.kronecker (A.U s.succ : Matrix _ _ ℂ)
        (1 : Matrix (Fin n → Option (Qubits m)) (Fin n → Option (Qubits m)) ℂ))
        (act (compressedOracle n m W) (compressedStateAt A s.castSucc)) := by
      simp [compressedStateAt, Fin.induction_succ]
    rw [hstep, ih]
    have hO : compressedOracle n m W = Kc n m W * lookupUnitary n m W * Kc n m W := rfl
    have hcomm : Matrix.kronecker (A.U s.succ : Matrix _ _ ℂ)
        (1 : Matrix (Fin n → Option (Qubits m)) (Fin n → Option (Qubits m)) ℂ) * Kc n m W =
        Kc n m W * Matrix.kronecker (A.U s.succ : Matrix _ _ ℂ)
        (1 : Matrix (Fin n → Option (Qubits m)) (Fin n → Option (Qubits m)) ℂ) :=
      kron_comm_one _ _
    have hM : Matrix.kronecker (A.U s.succ : Matrix _ _ ℂ)
        (1 : Matrix (Fin n → Option (Qubits m)) (Fin n → Option (Qubits m)) ℂ) *
        (Kc n m W * lookupUnitary n m W * Kc n m W) * Kc n m W =
        Kc n m W * (Matrix.kronecker (A.U s.succ : Matrix _ _ ℂ)
        (1 : Matrix (Fin n → Option (Qubits m)) (Fin n → Option (Qubits m)) ℂ) *
          lookupUnitary n m W) := by
      simp only [mul_assoc, Kc_mul_Kc, mul_one]
      rw [← mul_assoc, hcomm, mul_assoc]
    rw [hO, act_act, act_act, hM, ← act_act, ← act_act]
    congr 1
    ext ⟨z, E⟩
    rw [act_kron_one_apply, purified_apply]
    have hL : ∀ z', act (lookupUnitary n m W) (purified A s.castSucc) (z', E) =
        ∑ f : Fin n → Qubits m, if E = (fun i => some (f i)) then ((sc m ^ n : ℝ) : ℂ) *
          act (Matrix.kronecker (xorOracle f) (1 : Matrix W W ℂ))
            (A.stateAt (xorOracle f) s.castSucc) z' else 0 := by
      intro z'
      rw [act_apply, Fintype.sum_prod_type]
      simp_rw [lookup_apply]
      simp only [ite_mul, zero_mul]
      have hin : ∀ x : (Fin n × Qubits m) × W, (∑ x_1 : Fin n → Option (Qubits m),
          if z'.1.1 = x.1.1 ∧ z'.2 = x.2 ∧ E = x_1 then
            lam z'.1.2 x.1.2 (x_1 x.1.1) * purified A s.castSucc (x, x_1) else 0) =
          if z'.1.1 = x.1.1 ∧ z'.2 = x.2 then
            lam z'.1.2 x.1.2 (E x.1.1) * purified A s.castSucc (x, E) else 0 := by
        intro x
        rw [Finset.sum_eq_single E]
        · simp
        · intro b _ hb; rw [if_neg]; exact fun h => hb h.2.2.symm
        · simp
      simp_rw [hin]
      by_cases hE : ∃ f : Fin n → Qubits m, E = fun i => some (f i)
      · obtain ⟨f, rfl⟩ := hE
        rw [Finset.sum_eq_single f]
        · simp only [if_true, purified_some, act_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          obtain ⟨⟨x1, x2⟩, x3⟩ := x
          obtain ⟨⟨y1, y2⟩, y3⟩ := z'
          simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, xorOracle,
            Matrix.of_apply, lam]
          by_cases h1 : y1 = x1 <;> by_cases h3 : y3 = x3 <;> simp [h1, h3] <;> ring
        · intro g _ hg; rw [if_neg]; intro h; apply hg; funext i
          have := congrFun h i; simpa using this.symm
        · simp
      · push Not at hE
        rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
        · intro f _; rw [if_neg (hE f)]
        · intro x _
          have hn : ∃ i, E i = none := by
            by_contra hc; push Not at hc
            apply hE (fun i => (E i).get (Option.isSome_iff_ne_none.mpr (hc i)))
            funext i; simp
          rw [purified_not_some A _ _ E hn]; simp
    simp_rw [hL]
    have hS : ∀ f : Fin n → Qubits m, A.stateAt (xorOracle f) s.succ =
        act (A.U s.succ : Matrix _ _ ℂ) (act (Matrix.kronecker (xorOracle f) (1 : Matrix W W ℂ))
          (A.stateAt (xorOracle f) s.castSucc)) := fun f => by
      simp [QueryAlg.stateAt, Fin.induction_succ]
    simp_rw [hS, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    split_ifs
    · rw [act_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _; ring
    · simp

end CODInfra


-- ===== from Solutions/COD/Norm.lean =====

open QAlgorithms
open scoped BigOperators MatrixOrder ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace CODInfra

variable {n m : ℕ}

lemma inner_eq_sum {ι : Type*} [Fintype ι] (v w : EuclideanSpace ℂ ι) :
    inner ℂ v w = ∑ i, star (v i) * w i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

lemma inner_act_act {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (v w : EuclideanSpace ℂ ι) :
    inner ℂ (act M v) (act M w) = inner ℂ v (act (M.conjTranspose * M) w) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, act, WithLp.ofLp_toLp]
  rw [← Matrix.mulVec_mulVec, Matrix.star_mulVec, dotProduct_comm _ (star _),
    Matrix.dotProduct_mulVec, dotProduct_comm]

lemma norm_act_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hM : M.conjTranspose * M = 1) (v : EuclideanSpace ℂ ι) : ‖act M v‖ = ‖v‖ := by
  have h := inner_act_act M v v
  rw [hM, act_one, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have : ‖act M v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 this

lemma unitary_ct_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ) :
    (U : Matrix ι ι ℂ).conjTranspose * (U : Matrix ι ι ℂ) = 1 := by
  have := U.2
  rw [Matrix.mem_unitaryGroup_iff'] at this
  simpa [Matrix.star_eq_conjTranspose] using this

lemma kron_one_ct_mul {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (U : Matrix X X ℂ) (hU : U.conjTranspose * U = 1) :
    (Matrix.kronecker U (1 : Matrix Y Y ℂ)).conjTranspose * Matrix.kronecker U (1 : Matrix Y Y ℂ) = 1 := by
  simp only [Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU]; simp

lemma one_kron_ct_mul {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (U : Matrix Y Y ℂ) (hU : U.conjTranspose * U = 1) :
    (Matrix.kronecker (1 : Matrix X X ℂ) U).conjTranspose * Matrix.kronecker (1 : Matrix X X ℂ) U = 1 := by
  simp only [Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU]; simp

lemma xorOracle_ct_mul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [AddCommGroup κ] (f : ι → κ) : (xorOracle f).conjTranspose * xorOracle f = 1 := by
  have h1 : (xorOracle f).conjTranspose = xorOracle (-f) := by
    ext ⟨i, y⟩ ⟨j, z⟩
    simp only [Matrix.conjTranspose_apply, xorOracle, Matrix.of_apply, Pi.neg_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h : z = y + f i
      · simp [h]
      · have : ¬ y = z + -f i := by intro h'; apply h; rw [h']; abel
        simp [h, this]
    · simp [hij, Ne.symm hij]
  rw [h1]
  have := xorOracle_mul_neg (-f)
  simpa using this

lemma Kc_ct_mul (W : Type*) [Fintype W] [DecidableEq W] :
    (Kc n m W).conjTranspose * Kc n m W = 1 := by
  apply one_kron_ct_mul
  rw [compressAll_conjTranspose, compressAll_mul_self]

lemma norm_stateAt {ι κ W : Type*} [Fintype ι] [Fintype κ] [Fintype W] [DecidableEq ι]
    [DecidableEq κ] [DecidableEq W] [AddCommGroup κ] {T : ℕ} (A : QueryAlg ι κ W T)
    (f : ι → κ) (t : Fin (T + 1)) : ‖A.stateAt (xorOracle f) t‖ = 1 := by
  induction t using Fin.induction with
  | zero =>
    simp only [QueryAlg.stateAt, Fin.induction_zero]
    rw [norm_act_of_unitary _ (unitary_ct_mul _), A.start_unit]
  | succ s ih =>
    simp only [QueryAlg.stateAt, Fin.induction_succ] at ih ⊢
    rw [norm_act_of_unitary _ (unitary_ct_mul _),
      norm_act_of_unitary _ (kron_one_ct_mul _ (xorOracle_ct_mul f)), ih]

lemma sum_db_some {M : Type*} [AddCommMonoid M] (g : (Fin n → Option (Qubits m)) → M)
    (hg : ∀ E, (∃ i, E i = none) → g E = 0) :
    ∑ E, g E = ∑ f : Fin n → Qubits m, g (fun i => some (f i)) := by
  have hinj : Function.Injective (fun (f : Fin n → Qubits m) (i : Fin n) => some (f i)) := by
    intro f g h; funext i; have := congrFun h i; simpa using this
  rw [← Finset.sum_image (fun a _ b _ h => hinj h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro E _ hE
  apply hg
  by_contra hc; push Not at hc
  apply hE
  rw [Finset.mem_image]
  refine ⟨fun i => (E i).get (Option.isSome_iff_ne_none.mpr (hc i)), Finset.mem_univ _, ?_⟩
  funext i; simp

lemma norm_sq_eq_sum {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]

lemma norm_purified {W : Type*} [Fintype W] [DecidableEq W] {T : ℕ}
    (A : QueryAlg (Fin n) (Qubits m) W T) (t : Fin (T + 1)) : ‖purified A t‖ = 1 := by
  have h2 : ‖purified A t‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
    rw [sum_db_some (fun E => ∑ z, ‖purified A t (z, E)‖ ^ 2)]
    · simp only [purified_some, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        ← Finset.mul_sum]
      have : ∀ f : Fin n → Qubits m, ∑ z, ‖(A.stateAt (xorOracle f) t) z‖ ^ 2 = 1 := by
        intro f; rw [← norm_sq_eq_sum, norm_stateAt]; simp
      simp only [this, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, card_qubits, nsmul_eq_mul]
      rw [sq_abs, ← pow_mul, mul_comm n 2, pow_mul, sc_sq]
      push_cast; rw [← pow_mul, inv_pow, ← pow_mul]; field_simp; simp
    · intro E hE
      apply Finset.sum_eq_zero; intro z _
      rw [purified_not_some A t z E hE]; simp
  have := norm_nonneg (purified A t)
  nlinarith [sq_nonneg (‖purified A t‖ - 1), sq_nonneg (‖purified A t‖ + 1)]

theorem norm_compressedStateAt {W : Type*} [Fintype W] [DecidableEq W] {T : ℕ}
    (A : QueryAlg (Fin n) (Qubits m) W T) (t : Fin (T + 1)) : ‖compressedStateAt A t‖ = 1 := by
  rw [compressedStateAt_eq, norm_act_of_unitary _ (Kc_ct_mul W), norm_purified]

end CODInfra


-- ===== from Solutions/COD/Gram.lean =====

open QAlgorithms
open scoped BigOperators MatrixOrder ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace CODInfra
open CompressedOracleDuality.LabelSymmetric

variable {n : ℕ}

lemma dbSize_le_of_agree (D' D : Database n) (x : Input n) (h : ∀ i, i ≠ x → D' i = D i) :
    dbSize D' ≤ dbSize D + 1 := by
  classical
  unfold dbSize dbSupport
  calc (Finset.univ.filter (fun i => D' i ≠ none)).card
      ≤ (insert x (Finset.univ.filter (fun i => D i ≠ none))).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_cases hix : i = x
        · simp [hix]
        · simp [Finset.mem_insert, hix, ← h i hix, hi]
    _ ≤ _ := Finset.card_insert_le _ _

/-- the compressed database after `t` queries has at most `t` entries -/
theorem compressedStateAt_support {W : Type} [Fintype W] [DecidableEq W] {T : ℕ}
    (A : QueryAlg (Input n) (Label n) W T) (t : Fin (T + 1)) (z : Memory n W) (D : Database n)
    (hD : t.val < dbSize D) : compressedStateAt A t (z, D) = 0 := by
  induction t using Fin.induction generalizing z D with
  | zero =>
    simp only [compressedStateAt, Fin.induction_zero]
    rw [act_kron_one_apply]
    apply Finset.sum_eq_zero; intro z' _
    have : D ≠ fun _ => none := by
      rintro rfl; simp [dbSize, dbSupport] at hD
    simp [tensorVec, ket, PiLp.single_apply, this]
  | succ s ih =>
    simp only [compressedStateAt, Fin.induction_succ]
    rw [act_kron_one_apply]
    apply Finset.sum_eq_zero; intro z' _
    rw [act_apply]
    rw [Finset.sum_eq_zero, mul_zero]
    rintro ⟨⟨⟨x, y⟩, w⟩, D0⟩ _
    obtain ⟨⟨x', y'⟩, w'⟩ := z'
    rw [compressedOracle_apply]
    split_ifs with h
    · have h1 := dbSize_le_of_agree D D0 x h.2.2
      have : (s.castSucc : Fin (T+1)).val < dbSize D0 := by
        simp only [Fin.val_succ] at hD; simp only [Fin.val_castSucc]; omega
      have := ih ((x, y), w) _ this
      simp only [compressedStateAt] at this ⊢
      rw [this, mul_zero]
    · simp

lemma sum_compressAll_update {m N : ℕ} (D E : Fin N → Option (Qubits m)) (x : Fin N) :
    ∑ y : Qubits m, compressAll N m (Function.update D x (some y)) E =
      if E x = none then (((2:ℝ)^m * sc m : ℝ) : ℂ) *
        ∏ i ∈ Finset.univ \ {x}, compressionUnitary m (D i) (E i) else 0 := by
  simp only [compressAll_apply]
  have : ∀ y : Qubits m, ∏ i, compressionUnitary m (Function.update D x (some y) i) (E i) =
      compressionUnitary m (some y) (E x) * ∏ i ∈ Finset.univ \ {x}, compressionUnitary m (D i) (E i) := by
    intro y
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
    simp only [Function.update_self]
    congr 1
    rw [Finset.sdiff_singleton_eq_erase]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp_rw [this]
  rw [← Finset.sum_mul, sum_C_some_left]
  split_ifs <;> simp

/-- rows of the compressed state are valid -/
theorem compressedStateAt_valid {W : Type} [Fintype W] [DecidableEq W] {T : ℕ}
    (A : QueryAlg (Input n) (Label n) W T) (t : Fin (T + 1)) (z : Memory n W) (D : Database n)
    (x : Input n) : ∑ y : Label n, compressedStateAt A t (z, Function.update D x (some y)) = 0 := by
  rw [compressedStateAt_eq]
  simp only [Kc, act_one_kron_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro E _
  rw [sum_compressAll_update]
  split_ifs with hE
  · rw [purified_not_some A t z E ⟨x, hE⟩, mul_zero]
  · rw [zero_mul]

end CODInfra

namespace CompressedOracleDuality.LabelSymmetric
open CODInfra

theorem gram_facts_proof {n S T : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : QueryAlg (Input n) (Label n) W T) (t : Fin (T + 1))
    (hn : 6 ≤ n) (hmem : 2 ^ n * 2 ^ n * Fintype.card W ≤ 2 ^ S) :
    (gramAt A t).PosSemidef ∧ (gramAt A t).trace = 1 ∧
    (gramAt A t).rank ≤ 2 ^ S ∧ SupportedAt (gramAt A t) t.val ∧ ValidMatrix (gramAt A t) := by
  refine ⟨Matrix.posSemidef_conjTranspose_mul_self _, ?_, ?_, ?_, ?_⟩
  · -- trace
    have h := norm_compressedStateAt A t
    have h2 : ∑ p, ‖compressedStateAt A t p‖ ^ 2 = 1 := by rw [← norm_sq_eq_sum, h]; simp
    rw [Fintype.sum_prod_type, Finset.sum_comm] at h2
    simp only [gramAt, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      coefficientAt]
    have : ∀ D z, star (compressedStateAt A t (z, D)) * compressedStateAt A t (z, D) =
        ((‖compressedStateAt A t (z, D)‖ ^ 2 : ℝ) : ℂ) := by
      intro D z
      rw [mul_comm]; push_cast; exact Complex.mul_conj' _
    simp_rw [this]
    rw [← Complex.ofReal_one, ← h2]
    push_cast; rfl
  · -- rank
    simp only [gramAt]
    rw [Matrix.rank_conjTranspose_mul_self]
    refine (Matrix.rank_le_card_height _).trans ?_
    simpa [Memory, Input, Label, card_qubits] using hmem
  · -- support
    intro D₁ D₂ h
    simp only [gramAt, Matrix.mul_apply, Matrix.conjTranspose_apply, coefficientAt]
    apply Finset.sum_eq_zero
    intro z _
    rcases h with h | h
    · rw [compressedStateAt_support A t z D₁ h]; simp
    · rw [compressedStateAt_support A t z D₂ h]; simp
  · -- validity
    intro v D x
    simp only [gramAt, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      coefficientAt, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro D' _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro z _
    simp only [mul_assoc]
    rw [← Finset.sum_mul, ← star_sum, compressedStateAt_valid, star_zero, zero_mul]


end CompressedOracleDuality.LabelSymmetric


-- ===== from Solutions/COD/Cells.lean =====

open QAlgorithms
open scoped BigOperators MatrixOrder ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace CODInfra

variable {N m : ℕ}

/-- cellwise tensor product of single-cell matrices -/
def tens (M : Fin N → Matrix (Option (Qubits m)) (Option (Qubits m)) ℂ) :
    Matrix (Fin N → Option (Qubits m)) (Fin N → Option (Qubits m)) ℂ :=
  fun D E => ∏ i, M i (D i) (E i)

lemma tens_mul (M M' : Fin N → Matrix (Option (Qubits m)) (Option (Qubits m)) ℂ) :
    tens M * tens M' = tens (fun i => M i * M' i) := by
  ext D F
  simp only [tens, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [sum_prod_cells (fun i e => M i (D i) e * M' i e (F i))]

lemma tens_one : tens (fun _ => (1 : Matrix (Option (Qubits m)) (Option (Qubits m)) ℂ)) =
    (1 : Matrix (Fin N → Option (Qubits m)) (Fin N → Option (Qubits m)) ℂ) := by
  ext D F
  simp only [tens, Matrix.one_apply]
  by_cases h : D = F
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, D i ≠ F i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- compression on the cells of `S`, identity elsewhere -/
def partC (S : Finset (Fin N)) : Matrix (Fin N → Option (Qubits m)) (Fin N → Option (Qubits m)) ℂ :=
  tens (fun i => if i ∈ S then compressionUnitary m else 1)

lemma partC_univ : partC (Finset.univ : Finset (Fin N)) = compressAll N m := by
  ext D E; simp [partC, tens, compressAll_apply]

lemma partC_mul_self (S : Finset (Fin N)) : partC (m := m) S * partC S = 1 := by
  rw [partC, tens_mul, ← tens_one]
  congr 1; funext i
  split_ifs <;> simp [C_mul_C]

lemma partC_conjTranspose (S : Finset (Fin N)) : (partC (m := m) S).conjTranspose = partC S := by
  ext D E
  simp only [Matrix.conjTranspose_apply, partC, tens, star_prod]
  apply Finset.prod_congr rfl; intro i _
  split_ifs
  · rw [C_star, C_symm]
  · simp only [Matrix.one_apply]; split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

lemma partC_ct_mul (S : Finset (Fin N)) : (partC (m := m) S).conjTranspose * partC S = 1 := by
  rw [partC_conjTranspose, partC_mul_self]

lemma partC_apply_ne {S : Finset (Fin N)} {x : Fin N} (hx : x ∉ S)
    (D E : Fin N → Option (Qubits m)) (h : D x ≠ E x) : partC S D E = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ x)
  simp [hx, Matrix.one_apply, h]

/-- the update bijection: databases ≃ (database with `⊥` at `x`) × (value at `x`). -/
lemma sum_update_split {M : Type*} [AddCommMonoid M] (x : Fin N)
    (F : (Fin N → Option (Qubits m)) → M) :
    ∑ E, F E = ∑ E, if E x = none then ∑ a, F (Function.update E x a) else 0 := by
  classical
  rw [← Finset.sum_filter]
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_nbij' (fun p => Function.update p.1 x p.2)
    (fun D => (Function.update D x none, D x))
  · intro p _; simp
  · intro D _; simp
  · rintro ⟨E, a⟩ hp
    have hp' : E x = none := by simpa using hp
    simp only [Function.update_idem, Function.update_self, Prod.mk.injEq, and_true]
    funext i; by_cases hi : i = x
    · subst hi; simp [hp']
    · simp [Function.update_of_ne hi]
  · intro D _; simp
  · intro p _; rfl

/-- peeling one compressed cell off -/
lemma partC_peel {S : Finset (Fin N)} {x : Fin N} (hx : x ∈ S) (D E : Fin N → Option (Qubits m)) :
    partC S D E = compressionUnitary m (D x) (E x) *
      partC (S.erase x) (Function.update D x (E x)) E := by
  simp only [partC, tens]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase Finset.univ (fun i => (if i ∈ S.erase x then compressionUnitary m else 1)
      (Function.update D x (E x) i) (E i)) (Finset.mem_univ x)]
  simp only [hx, if_true, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, if_false,
    Function.update_self, Matrix.one_apply_eq, one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hix := Finset.ne_of_mem_erase hi
  simp [hix, Function.update_of_ne hix]

lemma partC_vec_peel {S : Finset (Fin N)} {x : Fin N} (hx : x ∈ S) (v : EuclideanSpace ℂ (Fin N → Option (Qubits m)))
    (D : Fin N → Option (Qubits m)) :
    act (partC S) v D = ∑ a, compressionUnitary m (D x) a *
      act (partC (S.erase x)) v (Function.update D x a) := by
  simp only [act_apply]
  simp_rw [partC_peel hx D, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro E _
  rw [Finset.sum_eq_single (E x)]
  · ring
  · intro a _ ha
    rw [partC_apply_ne (Finset.notMem_erase x S) _ _ (by simpa using ha)]; simp
  · simp

lemma partC_update_notmem {S : Finset (Fin N)} {x : Fin N} (hx : x ∉ S)
    (D F : Fin N → Option (Qubits m)) (a b : Option (Qubits m)) :
    partC S (Function.update D x a) (Function.update F x b) =
      if a = b then partC S (Function.update D x none) (Function.update F x none) else 0 := by
  simp only [partC, tens]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase Finset.univ (fun i => (if i ∈ S then compressionUnitary m else 1)
      (Function.update D x none i) (Function.update F x none i)) (Finset.mem_univ x)]
  simp only [hx, if_false, Function.update_self, Matrix.one_apply, if_true, one_mul]
  have : ∏ i ∈ Finset.univ.erase x, (if i ∈ S then compressionUnitary m else 1)
      (Function.update D x a i) (Function.update F x b i) =
      ∏ i ∈ Finset.univ.erase x, (if i ∈ S then compressionUnitary m else 1)
      (Function.update D x none i) (Function.update F x none i) := by
    apply Finset.prod_congr rfl; intro i hi
    have hix := Finset.ne_of_mem_erase hi
    simp [Function.update_of_ne hix]
  rw [this]; split_ifs <;> simp

/-- a cell outside `S` stays valid under `partC S` -/
lemma partC_valid_notmem {S : Finset (Fin N)} {x : Fin N} (hx : x ∉ S)
    (v : EuclideanSpace ℂ (Fin N → Option (Qubits m)))
    (hv : ∀ E, ∑ u, v (Function.update E x (some u)) = 0) (D : Fin N → Option (Qubits m)) :
    ∑ u, act (partC S) v (Function.update D x (some u)) = 0 := by
  have key : ∀ a, act (partC S) v (Function.update D x a) = ∑ F, if F x = none then
      partC S (Function.update D x none) F * v (Function.update F x a) else 0 := by
    intro a
    rw [act_apply, sum_update_split x]
    apply Finset.sum_congr rfl; intro F _
    split_ifs with hF
    · rw [Finset.sum_eq_single a]
      · rw [partC_update_notmem hx D F a a, if_pos rfl]
        congr 2
        conv_rhs => rw [← Function.update_eq_self x F, hF]
      · intro b _ hb; rw [partC_update_notmem hx D F a b, if_neg (Ne.symm hb)]; simp
      · simp
    · rfl
  simp_rw [key]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro F _
  split_ifs
  · rw [← Finset.mul_sum, hv, mul_zero]
  · simp

/-- `partC S` commutes with conditioning on the content of a cell outside `S` -/
lemma partC_cond_notmem {S : Finset (Fin N)} {x : Fin N} (hx : x ∉ S)
    (p : Option (Qubits m) → Prop) [DecidablePred p]
    (v : EuclideanSpace ℂ (Fin N → Option (Qubits m))) (D : Fin N → Option (Qubits m)) :
    act (partC S) (WithLp.toLp 2 fun E => if p (E x) then v E else 0) D =
      if p (D x) then act (partC S) v D else 0 := by
  simp only [act_apply, WithLp.ofLp_toLp]
  split_ifs with hD
  · apply Finset.sum_congr rfl; intro E _
    by_cases hE : D x = E x
    · rw [← hE, if_pos hD]
    · rw [partC_apply_ne hx D E hE]; simp
  · apply Finset.sum_eq_zero; intro E _
    by_cases hE : D x = E x
    · rw [← hE, if_neg hD, mul_zero]
    · rw [partC_apply_ne hx D E hE]; simp

/-- the key single-cell identity: on a cell holding `some y`, compression only adds a multiple of
the `⊥`-entry (validity kills the uniform part). -/
lemma partC_peel_some {S : Finset (Fin N)} {x : Fin N} (hx : x ∈ S)
    (v : EuclideanSpace ℂ (Fin N → Option (Qubits m)))
    (hv : ∀ E, ∑ u, v (Function.update E x (some u)) = 0) (D : Fin N → Option (Qubits m))
    (y : Qubits m) (hD : D x = some y) :
    act (partC S) v D = act (partC (S.erase x)) v D +
      (sc m : ℂ) * act (partC (S.erase x)) v (Function.update D x none) := by
  rw [partC_vec_peel hx, Fintype.sum_option, hD, C_some_none]
  have hval := partC_valid_notmem (Finset.notMem_erase x S) v hv D
  simp only [C_some_some, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum, hval, mul_zero, sub_zero]
  rw [← hD, Function.update_eq_self]; ring

end CODInfra


-- ===== from Solutions/COD/TwoCell.lean =====

open QAlgorithms
open scoped BigOperators MatrixOrder ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace CODInfra

variable {N m : ℕ}

/-- restriction of a vector to a predicate -/
def restr (P : (Fin N → Option (Qubits m)) → Prop) [DecidablePred P]
    (v : EuclideanSpace ℂ (Fin N → Option (Qubits m))) : EuclideanSpace ℂ (Fin N → Option (Qubits m)) :=
  WithLp.toLp 2 fun D => if P D then v D else 0

lemma norm_sq_restr (P : (Fin N → Option (Qubits m)) → Prop) [DecidablePred P]
    (v : EuclideanSpace ℂ (Fin N → Option (Qubits m))) :
    ‖restr P v‖ ^ 2 = ∑ D, if P D then ‖v D‖ ^ 2 else 0 := by
  rw [norm_sq_eq_sum]; apply Finset.sum_congr rfl; intro D _
  simp only [restr, WithLp.ofLp_toLp]; split_ifs <;> simp

lemma norm_le_of_sq_le {ι : Type*} [Fintype ι] (v w : EuclideanSpace ℂ ι)
    (h : ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖w i‖ ^ 2) : ‖v‖ ≤ ‖w‖ := by
  rw [← norm_sq_eq_sum, ← norm_sq_eq_sum] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h

/-- partial compression on cells outside the conditioned ones preserves the norm of a restriction -/
lemma norm_partC_restr_cell {S : Finset (Fin N)} {x : Fin N} (hx : x ∉ S)
    (p : Option (Qubits m) → Prop) [DecidablePred p]
    (v : EuclideanSpace ℂ (Fin N → Option (Qubits m))) :
    ‖restr (fun D => p (D x)) (act (partC S) v)‖ = ‖restr (fun D => p (D x)) v‖ := by
  have : restr (fun D => p (D x)) (act (partC S) v) =
      act (partC S) (restr (fun D => p (D x)) v) := by
    ext D
    simp only [restr, WithLp.ofLp_toLp]
    rw [partC_cond_notmem hx p v D]
  rw [this, norm_act_of_unitary _ (partC_ct_mul S)]

/-- sum over databases with a prescribed cell, re-indexed at `⊥` -/
lemma sum_cell_some_shift (x : Fin N) (y : Qubits m) (Q : (Fin N → Option (Qubits m)) → Prop)
    [DecidablePred Q] (g : (Fin N → Option (Qubits m)) → ℝ)
    (hQ : ∀ D, Q D ↔ Q (Function.update D x none)) :
    ∑ D, (if D x = some y ∧ Q D then g (Function.update D x none) else 0) =
      ∑ E, (if E x = none ∧ Q E then g E else 0) := by
  rw [sum_update_split x]
  apply Finset.sum_congr rfl; intro E _
  by_cases hE : E x = none
  · rw [if_pos hE, Finset.sum_eq_single (some y)]
    · have h1 : Function.update (Function.update E x (some y)) x none = E := by
        rw [Function.update_idem, ← hE, Function.update_eq_self]
      simp only [Function.update_self, true_and, h1]
      have h2 : Q (Function.update E x (some y)) ↔ Q E := by rw [hQ, h1]
      by_cases hq : Q E
      · rw [if_pos (h2.2 hq), if_pos ⟨hE, hq⟩]
      · rw [if_neg (fun h => hq (h2.1 h)), if_neg (fun h => hq h.2)]
    · intro b _ hb; simp [hb]
    · simp
  · simp [hE]

lemma partC_apply_ne' {S : Finset (Fin N)} (D E : Fin N → Option (Qubits m))
    (h : ¬ ∀ i, i ∉ S → D i = E i) : partC S D E = 0 := by
  push Not at h
  obtain ⟨i, hi, hne⟩ := h
  exact partC_apply_ne hi D E hne

lemma partC_restr_comm {S : Finset (Fin N)} (P : (Fin N → Option (Qubits m)) → Prop)
    [DecidablePred P] (hP : ∀ D E, (∀ i, i ∉ S → D i = E i) → (P D ↔ P E))
    (v : EuclideanSpace ℂ (Fin N → Option (Qubits m))) :
    restr P (act (partC S) v) = act (partC S) (restr P v) := by
  ext D
  simp only [restr, WithLp.ofLp_toLp, act_apply]
  split_ifs with hD
  · apply Finset.sum_congr rfl; intro E _
    by_cases hDE : ∀ i, i ∉ S → D i = E i
    · rw [if_pos ((hP D E hDE).1 hD)]
    · rw [partC_apply_ne' D E hDE]; simp
  · symm; apply Finset.sum_eq_zero; intro E _
    by_cases hDE : ∀ i, i ∉ S → D i = E i
    · rw [if_neg (fun h => hD ((hP D E hDE).2 h)), mul_zero]
    · rw [partC_apply_ne' D E hDE]; simp

lemma norm_partC_restr {S : Finset (Fin N)} (P : (Fin N → Option (Qubits m)) → Prop)
    [DecidablePred P] (hP : ∀ D E, (∀ i, i ∉ S → D i = E i) → (P D ↔ P E))
    (v : EuclideanSpace ℂ (Fin N → Option (Qubits m))) :
    ‖restr P (act (partC S) v)‖ = ‖restr P v‖ := by
  rw [partC_restr_comm P hP, norm_act_of_unitary _ (partC_ct_mul S)]

/-- **Two-cell compression bound** (the `ℓ = 2` case of Zhandry's Lemma 5 on a valid vector). -/
theorem two_cell_bound (v : EuclideanSpace ℂ (Fin N → Option (Qubits m))) {x₁ x₂ : Fin N}
    (hx : x₁ ≠ x₂) (y : Qubits m)
    (hv1 : ∀ E, ∑ u, v (Function.update E x₁ (some u)) = 0)
    (hv2 : ∀ E, ∑ u, v (Function.update E x₂ (some u)) = 0) :
    ‖restr (fun D => D x₁ = some y ∧ D x₂ = some y) (act (compressAll N m) v)‖ ≤
      ‖restr (fun D => D x₁ = some y ∧ D x₂ = some y) v‖ + Real.sqrt 2 * sc m * ‖v‖ := by
  set S1 : Finset (Fin N) := Finset.univ.erase x₁ with hS1
  set S2 : Finset (Fin N) := S1.erase x₂ with hS2
  have hx1S1 : x₁ ∉ S1 := Finset.notMem_erase _ _
  have hx2S1 : x₂ ∈ S1 := Finset.mem_erase.2 ⟨Ne.symm hx, Finset.mem_univ _⟩
  have hx2S2 : x₂ ∉ S2 := Finset.notMem_erase _ _
  have hx1S2 : x₁ ∉ S2 := fun h => hx1S1 (Finset.mem_of_mem_erase h)
  set w1 := act (partC (m := m) S1) v
  set w2 := act (partC (m := m) S2) v
  set P : (Fin N → Option (Qubits m)) → Prop := fun D => D x₁ = some y ∧ D x₂ = some y
  set X : EuclideanSpace ℂ (Fin N → Option (Qubits m)) :=
    WithLp.toLp 2 fun D => if P D then w2 (Function.update D x₂ none) else 0
  set Y : EuclideanSpace ℂ (Fin N → Option (Qubits m)) :=
    WithLp.toLp 2 fun D => if P D then w1 (Function.update D x₁ none) else 0
  have hdecomp : restr P (act (compressAll N m) v) = restr P w2 + (sc m : ℂ) • X + (sc m : ℂ) • Y := by
    ext D
    simp only [restr, X, Y, WithLp.ofLp_toLp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs with hD
    · rw [← partC_univ]
      rw [partC_peel_some (Finset.mem_univ x₁) v hv1 D y hD.1]
      rw [partC_peel_some hx2S1 v hv2 D y hD.2]
    · simp only [mul_zero, add_zero]
  -- norms of the pieces
  have hX : ‖X‖ = ‖restr (fun D => D x₂ = none ∧ D x₁ = some y) v‖ := by
    rw [← norm_partC_restr (S := S2) _ (fun D E h => by rw [h x₂ hx2S2, h x₁ hx1S2]) v]
    have h1 : ‖X‖ ^ 2 = ‖restr (fun D => D x₂ = none ∧ D x₁ = some y) w2‖ ^ 2 := by
      rw [norm_sq_restr, norm_sq_eq_sum]
      have : ∀ D, ‖X D‖ ^ 2 = if D x₂ = some y ∧ D x₁ = some y then
          ‖w2 (Function.update D x₂ none)‖ ^ 2 else 0 := by
        intro D; simp only [X, P, WithLp.ofLp_toLp]
        by_cases h : D x₂ = some y ∧ D x₁ = some y
        · rw [if_pos ⟨h.2, h.1⟩, if_pos h]
        · rw [if_neg (fun h' => h ⟨h'.2, h'.1⟩), if_neg h]; simp
      simp_rw [this]
      exact sum_cell_some_shift x₂ y (fun D => D x₁ = some y) (fun E => ‖w2 E‖ ^ 2)
        (fun D => by rw [Function.update_of_ne hx])
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h1
  have hY : ‖Y‖ ≤ ‖restr (fun D => D x₁ = none) v‖ := by
    rw [← norm_partC_restr (S := S1) _ (fun D E h => by rw [h x₁ hx1S1]) v]
    have h1 : ‖Y‖ ^ 2 ≤ ‖restr (fun D => D x₁ = none) w1‖ ^ 2 := by
      rw [norm_sq_restr, norm_sq_eq_sum]
      have : ∀ D, ‖Y D‖ ^ 2 = if D x₁ = some y ∧ D x₂ = some y then
          ‖w1 (Function.update D x₁ none)‖ ^ 2 else 0 := by
        intro D; simp only [Y, P, WithLp.ofLp_toLp]
        split_ifs <;> simp
      simp_rw [this]
      rw [sum_cell_some_shift x₁ y (fun D => D x₂ = some y) (fun E => ‖w1 E‖ ^ 2)
        (fun D => by rw [Function.update_of_ne (Ne.symm hx)])]
      apply Finset.sum_le_sum; intro E _
      split_ifs <;> simp_all
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h1
  have hP2 : ‖restr P w2‖ = ‖restr P v‖ :=
    norm_partC_restr (S := S2) _ (fun D E h => by simp only [P]; rw [h x₁ hx1S2, h x₂ hx2S2]) v
  -- orthogonality of the two error pieces
  have horth : ‖restr (fun D => D x₂ = none ∧ D x₁ = some y) v‖ ^ 2 +
      ‖restr (fun D => D x₁ = none) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_restr, norm_sq_restr, norm_sq_eq_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro D _
    by_cases h1 : D x₁ = none
    · have : ¬ (D x₂ = none ∧ D x₁ = some y) := fun h => by rw [h1] at h; simp at h
      simp [h1, this]
    · simp only [h1, if_false, add_zero]; split_ifs <;> simp
  set a := ‖restr (fun D => D x₂ = none ∧ D x₁ = some y) v‖
  set b := ‖restr (fun D => D x₁ = none) v‖
  have hab : a + b ≤ Real.sqrt 2 * ‖v‖ := by
    have ha := norm_nonneg (restr (fun D => D x₂ = none ∧ D x₁ = some y) v)
    have hb := norm_nonneg (restr (fun D => D x₁ = none) v)
    rw [← Real.sqrt_sq (add_nonneg ha hb), ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (a - b)]
  have hsc := sc_pos m
  calc ‖restr P (act (compressAll N m) v)‖
      ≤ ‖restr P w2‖ + ‖(sc m : ℂ) • X‖ + ‖(sc m : ℂ) • Y‖ := by
        rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _) |>.trans
          (by rw [add_assoc])
    _ = ‖restr P v‖ + sc m * a + sc m * ‖Y‖ := by
        rw [hP2, norm_smul, norm_smul, hX, Complex.norm_real, Real.norm_of_nonneg hsc.le]
    _ ≤ ‖restr P v‖ + sc m * a + sc m * b := by gcongr
    _ = ‖restr P v‖ + sc m * (a + b) := by ring
    _ ≤ ‖restr P v‖ + sc m * (Real.sqrt 2 * ‖v‖) := by gcongr
    _ = _ := by ring

end CODInfra


-- ===== from Solutions/COD/Local54.lean =====

open QAlgorithms
open scoped BigOperators MatrixOrder ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace CODInfra

variable {m : ℕ}

/-- `Σ_y [y' = y + b] g y = g (y' - b)` -/
lemma sum_shift (y' b : Qubits m) (g : Qubits m → ℂ) :
    ∑ y : Qubits m, (if y' = y + b then g y else 0) = g (y' - b) := by
  rw [Finset.sum_eq_single (y' - b)]
  · simp
  · intro y _ hy; rw [if_neg]; intro h; apply hy; rw [h]; abel
  · simp

lemma sum_lam_none (y' : Qubits m) (g : Qubits m → ℂ) :
    ∑ y, lam y' y none * g y = g y' := by
  simp only [lam, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single y']
  · simp
  · intro y _ hy; rw [if_neg (Ne.symm hy)]
  · simp

lemma sum_lam_some (y' b : Qubits m) (g : Qubits m → ℂ) :
    ∑ y, lam y' y (some b) * g y = g (y' - b) := by
  simp only [lam, ite_mul, one_mul, zero_mul]
  exact sum_shift y' b g

lemma sum_sub_reindex (y' : Qubits m) (h : Qubits m → ℂ) :
    ∑ b : Qubits m, h (y' - b) = ∑ y, h y :=
  Fintype.sum_equiv (Equiv.subLeft y') _ _ (fun _ => rfl)

/-- closed form of the colliding output amplitude of one compressed query -/
lemma localM_closed (v : Qubits m) (f : Qubits m → Option (Qubits m) → ℂ) (hv : ∀ y, f y (some v) = 0)
    (y' : Qubits m) :
    ∑ y, ∑ a, localM m y' y (some v) a * f y a =
      ((sc m : ℂ) * f (y' - v) none - (((2:ℝ)^m)⁻¹ : ℂ) * ∑ u, f (y' - v) (some u)) -
      (((2:ℝ)^m)⁻¹ : ℂ) * ∑ y, ((sc m : ℂ) * f y none - (((2:ℝ)^m)⁻¹ : ℂ) * ∑ u, f y (some u)) +
      (((2:ℝ)^m)⁻¹ : ℂ) * (∑ u, f y' (some u) - ∑ b, f (y' - b) (some b)) := by
  have step1 : ∑ y, ∑ a, localM m y' y (some v) a * f y a =
      ∑ b, compressionUnitary m (some v) b * ∑ a, compressionUnitary m b a *
        ∑ y, lam y' y b * f y a := by
    simp only [localM, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]; arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro y _
    ring
  rw [step1, Fintype.sum_option]
  simp only [sum_lam_none, sum_lam_some]
  simp only [Fintype.sum_option, C_some_none, C_none_none, C_none_some, C_some_some, zero_mul,
    zero_add, sub_mul, ite_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_add, mul_sub, Finset.mul_sum,
    Finset.sum_add_distrib, hv]
  set c : ℂ := (((2:ℝ)^m)⁻¹ : ℂ) with hc
  have hc' : ((2:ℂ) ^ m)⁻¹ = c := by rw [hc]; push_cast; rfl
  simp only [hc'] at *
  have h1 : ∑ x : Qubits m, ∑ x_1 : Qubits m, (if v = x then c * f (y' - x) (some x_1) else 0) =
      ∑ x_1, c * f (y' - v) (some x_1) := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have h2 : ∑ x : Qubits m, c * ((sc m : ℂ) * f (y' - x) none) = ∑ x, c * ((sc m : ℂ) * f x none) :=
    sum_sub_reindex y' (fun y => c * ((sc m : ℂ) * f y none))
  have h3 : ∑ x : Qubits m, ∑ x_1 : Qubits m, c * (c * f (y' - x) (some x_1)) =
      ∑ x, ∑ x_1, c * (c * f x (some x_1)) :=
    sum_sub_reindex y' (fun y => ∑ x_1, c * (c * f y (some x_1)))
  have h4 : ∀ z : ℂ, (sc m : ℂ) * ((sc m : ℂ) * z) = c * z := by
    intro z; rw [← mul_assoc, sc_sq_C]
  rw [h1, h2, h3]
  simp only [h4, ← Finset.mul_sum]
  ring

lemma norm_toLp {ι : Type*} [Fintype ι] (g : ι → ℂ) :
    ‖(WithLp.toLp 2 g : EuclideanSpace ℂ ι)‖ = Real.sqrt (∑ i, ‖g i‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]

lemma norm_sum_sq_le_card {ι : Type*} [Fintype ι] (g : ι → ℂ) :
    ‖∑ i, g i‖ ^ 2 ≤ Fintype.card ι * ∑ i, ‖g i‖ ^ 2 := by
  calc ‖∑ i, g i‖ ^ 2 ≤ (∑ i, ‖g i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖g i‖)
        simpa using this
        

/-- subtracting the mean does not increase the `ℓ²` norm -/
lemma variance_le {ι : Type*} [Fintype ι] (g : ι → ℂ) (μ : ℂ)
    (hμ : (Fintype.card ι : ℂ) * μ = ∑ i, g i) :
    ∑ i, ‖g i - μ‖ ^ 2 ≤ ∑ i, ‖g i‖ ^ 2 := by
  let X : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => g i - μ
  let Y : EuclideanSpace ℂ ι := WithLp.toLp 2 fun _ => μ
  have hXY : inner ℂ X Y = 0 := by
    rw [inner_eq_sum]
    simp only [X, Y, WithLp.ofLp_toLp, star_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← star_sum, ← hμ]; simp [star_mul']
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero X Y hXY
  have hX : ‖X‖ ^ 2 = ∑ i, ‖g i - μ‖ ^ 2 := by rw [norm_sq_eq_sum]
  have hS : ‖X + Y‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 := by
    rw [norm_sq_eq_sum]; simp [X, Y]
  rw [← hX, ← hS, sq, sq, h]; nlinarith [mul_self_nonneg ‖Y‖]

lemma sqrt_card_div (m : ℕ) : Real.sqrt ((2:ℝ)^m) * ((2:ℝ)^m)⁻¹ = sc m := by
  have h1 : sc m = Real.sqrt ((2:ℝ) ^ m)⁻¹ := by rw [← sc_sq, Real.sqrt_sq (sc_pos m).le]
  rw [h1, Real.sqrt_inv]
  have hpos : 0 < Real.sqrt ((2:ℝ)^m) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt ((2:ℝ)^m) * Real.sqrt ((2:ℝ)^m) = (2:ℝ)^m := Real.mul_self_sqrt (by positivity)
  calc Real.sqrt ((2:ℝ)^m) * ((2:ℝ)^m)⁻¹ = Real.sqrt ((2:ℝ)^m) *
        (Real.sqrt ((2:ℝ)^m) * Real.sqrt ((2:ℝ)^m))⁻¹ := by rw [hsq]
    _ = (Real.sqrt ((2:ℝ)^m))⁻¹ := by field_simp

/-- per-label bound: `Σ_{y'} |O_v(y')|² ≤ (10/N) ‖f‖²` -/
lemma local_bound_one (v : Qubits m) (f : Qubits m → Option (Qubits m) → ℂ)
    (hv : ∀ y, f y (some v) = 0) :
    ∑ y', ‖∑ y, ∑ a, localM m y' y (some v) a * f y a‖ ^ 2 ≤
      10 / (2:ℝ)^m * ∑ y, ∑ a, ‖f y a‖ ^ 2 := by
  set c : ℂ := (((2:ℝ)^m)⁻¹ : ℂ) with hc
  set A : Qubits m → ℂ := fun y => f y none
  set B : Qubits m → ℂ := fun y => ∑ u, f y (some u)
  set E : Qubits m → ℂ := fun y' => ∑ b, f (y' - b) (some b)
  set F : Qubits m → ℂ := fun y => (sc m : ℂ) * A y - c * B y
  set μ : ℂ := c * ∑ y, F y
  set G : Qubits m → ℂ := fun y' => c * (B y' - E y')
  have hO : ∀ y', ∑ y, ∑ a, localM m y' y (some v) a * f y a = (F (y' - v) - μ) + G y' := by
    intro y'; rw [localM_closed v f hv y']
  simp_rw [hO]
  -- norms
  set a2 : ℝ := ∑ y, ‖A y‖ ^ 2
  set b2 : ℝ := ∑ y, ∑ u, ‖f y (some u)‖ ^ 2
  have hN : (0:ℝ) < (2:ℝ)^m := by positivity
  have hcard : (Fintype.card (Qubits m) : ℝ) = (2:ℝ)^m := by rw [card_qubits]; push_cast; rfl
  have hB : ∑ y, ‖B y‖ ^ 2 ≤ (2:ℝ)^m * b2 := by
    calc ∑ y, ‖B y‖ ^ 2 ≤ ∑ y, (2:ℝ)^m * ∑ u, ‖f y (some u)‖ ^ 2 := by
          apply Finset.sum_le_sum; intro y _
          have := norm_sum_sq_le_card (fun u => f y (some u))
          rw [hcard] at this; exact this
      _ = (2:ℝ)^m * b2 := by rw [← Finset.mul_sum]
  have hE : ∑ y, ‖E y‖ ^ 2 ≤ (2:ℝ)^m * b2 := by
    calc ∑ y', ‖E y'‖ ^ 2 ≤ ∑ y', (2:ℝ)^m * ∑ b, ‖f (y' - b) (some b)‖ ^ 2 := by
          apply Finset.sum_le_sum; intro y' _
          have := norm_sum_sq_le_card (fun b => f (y' - b) (some b))
          rw [hcard] at this; exact this
      _ = (2:ℝ)^m * b2 := by
          rw [← Finset.mul_sum]
          congr 1
          simp only [b2]
          conv_lhs => rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _
          exact Fintype.sum_equiv (Equiv.subRight b) _ (fun y => ‖f y (some b)‖ ^ 2) (fun _ => rfl)
  -- vector norms
  have hvF : Real.sqrt (∑ y, ‖F y‖ ^ 2) ≤ sc m * Real.sqrt a2 + sc m * Real.sqrt b2 := by
    have h1 : (WithLp.toLp 2 F : EuclideanSpace ℂ (Qubits m)) =
        (sc m : ℂ) • (WithLp.toLp 2 A : EuclideanSpace ℂ (Qubits m)) - c • WithLp.toLp 2 B := by
      ext y; simp [F]
    have h2 := norm_sub_le ((sc m : ℂ) • (WithLp.toLp 2 A : EuclideanSpace ℂ (Qubits m)))
      (c • WithLp.toLp 2 B)
    rw [← h1, norm_smul, norm_smul, norm_toLp, norm_toLp, norm_toLp] at h2
    refine h2.trans ?_
    have hcn : ‖c‖ = ((2:ℝ)^m)⁻¹ := by rw [hc]; simp [norm_inv, norm_pow]
    rw [hcn, Complex.norm_real, Real.norm_of_nonneg (sc_pos m).le]
    have : ((2:ℝ)^m)⁻¹ * Real.sqrt (∑ y, ‖B y‖ ^ 2) ≤ sc m * Real.sqrt b2 := by
      calc ((2:ℝ)^m)⁻¹ * Real.sqrt (∑ y, ‖B y‖ ^ 2) ≤ ((2:ℝ)^m)⁻¹ * Real.sqrt ((2:ℝ)^m * b2) := by
            gcongr
        _ = sc m * Real.sqrt b2 := by
            rw [Real.sqrt_mul hN.le, ← sqrt_card_div]; ring
    linarith
  have hvG : Real.sqrt (∑ y, ‖G y‖ ^ 2) ≤ 2 * sc m * Real.sqrt b2 := by
    have h1 : (WithLp.toLp 2 G : EuclideanSpace ℂ (Qubits m)) =
        c • ((WithLp.toLp 2 B : EuclideanSpace ℂ (Qubits m)) - WithLp.toLp 2 E) := by
      ext y; simp [G]
    have h2 := norm_sub_le (WithLp.toLp 2 B : EuclideanSpace ℂ (Qubits m)) (WithLp.toLp 2 E)
    have hB' := norm_toLp B
    have hE' := norm_toLp E
    rw [hB', hE'] at h2
    rw [← norm_toLp, h1, norm_smul]
    have hcn : ‖c‖ = ((2:ℝ)^m)⁻¹ := by rw [hc]; simp [norm_inv, norm_pow]
    rw [hcn]
    calc ((2:ℝ)^m)⁻¹ * ‖(WithLp.toLp 2 B : EuclideanSpace ℂ (Qubits m)) - WithLp.toLp 2 E‖
        ≤ ((2:ℝ)^m)⁻¹ * (Real.sqrt (∑ y, ‖B y‖ ^ 2) + Real.sqrt (∑ y, ‖E y‖ ^ 2)) := by
          gcongr
      _ ≤ ((2:ℝ)^m)⁻¹ * (Real.sqrt ((2:ℝ)^m * b2) + Real.sqrt ((2:ℝ)^m * b2)) := by
          gcongr
      _ = 2 * sc m * Real.sqrt b2 := by
          rw [Real.sqrt_mul hN.le, ← sqrt_card_div]; ring
  -- assemble
  have hμ : (Fintype.card (Qubits m) : ℂ) * μ = ∑ y, F y := by
    simp only [μ, hc]
    rw [card_qubits, ← mul_assoc]; push_cast
    rw [mul_inv_cancel₀ (two_pow_ne m), one_mul]
  have hvar := variance_le F μ hμ
  have hshift : ∑ y', ‖F (y' - v) - μ‖ ^ 2 = ∑ y, ‖F y - μ‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.subRight v) _ _ (fun _ => rfl)
  have hO2 : Real.sqrt (∑ y', ‖(F (y' - v) - μ) + G y'‖ ^ 2) ≤
      sc m * Real.sqrt a2 + 3 * sc m * Real.sqrt b2 := by
    have h1 := norm_add_le (WithLp.toLp 2 (fun y' => F (y' - v) - μ) : EuclideanSpace ℂ (Qubits m))
      (WithLp.toLp 2 G)
    rw [← WithLp.toLp_add, norm_toLp, norm_toLp, norm_toLp, hshift] at h1
    refine h1.trans ?_
    have := Real.sqrt_le_sqrt hvar
    linarith
  have hsum : ∑ y, ∑ a, ‖f y a‖ ^ 2 = a2 + b2 := by
    simp only [a2, b2, A, Fintype.sum_option, Finset.sum_add_distrib]
  rw [hsum]
  have hsq : ∑ y', ‖(F (y' - v) - μ) + G y'‖ ^ 2 ≤ (sc m * Real.sqrt a2 + 3 * sc m * Real.sqrt b2) ^ 2 := by
    have h0 : 0 ≤ ∑ y', ‖(F (y' - v) - μ) + G y'‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hO2 2
  refine hsq.trans ?_
  have ha := Real.sq_sqrt (Finset.sum_nonneg (fun y _ => sq_nonneg ‖A y‖) : 0 ≤ a2)
  have hb := Real.sq_sqrt (Finset.sum_nonneg (fun y _ => Finset.sum_nonneg
    (fun u _ => sq_nonneg ‖f y (some u)‖)) : 0 ≤ b2)
  have hsc2 : sc m ^ 2 = ((2:ℝ)^m)⁻¹ := sc_sq m
  have : (sc m * Real.sqrt a2 + 3 * sc m * Real.sqrt b2) ^ 2 ≤
      10 * sc m ^ 2 * (Real.sqrt a2 ^ 2 + Real.sqrt b2 ^ 2) := by
    nlinarith [sq_nonneg (3 * Real.sqrt a2 - Real.sqrt b2), sq_nonneg (sc m)]
  rw [ha, hb, hsc2] at this
  calc _ ≤ 10 * ((2:ℝ)^m)⁻¹ * (a2 + b2) := this
    _ = 10 / (2:ℝ)^m * (a2 + b2) := by ring

end CODInfra


-- ===== from Solutions/COD/Eq54.lean =====

open QAlgorithms
open scoped BigOperators MatrixOrder ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace CODInfra
open CompressedOracleDuality.LabelSymmetric

variable {N m : ℕ}

/-- the image of a basis state under the lookup unitary -/
def imL {W : Type*} (q : ((Fin N × Qubits m) × W) × (Fin N → Option (Qubits m))) :
    ((Fin N × Qubits m) × W) × (Fin N → Option (Qubits m)) :=
  (((q.1.1.1, match q.2 q.1.1.1 with | some v => q.1.1.2 + v | none => q.1.1.2), q.1.2), q.2)

lemma lookup_eq_ind {W : Type*} [DecidableEq W]
    (r q : ((Fin N × Qubits m) × W) × (Fin N → Option (Qubits m))) :
    lookupUnitary N m W r q = if r = imL q then 1 else 0 := by
  obtain ⟨⟨⟨x, y⟩, w⟩, D⟩ := r
  obtain ⟨⟨⟨x', y'⟩, w'⟩, D'⟩ := q
  simp only [lookupUnitary, Matrix.of_apply, imL, Prod.mk.injEq]
  apply if_congr _ rfl rfl
  tauto

lemma imL_injective {W : Type*} : Function.Injective (imL (N := N) (m := m) (W := W)) := by
  rintro ⟨⟨⟨x, y⟩, w⟩, D⟩ ⟨⟨⟨x', y'⟩, w'⟩, D'⟩ h
  simp only [imL, Prod.mk.injEq] at h
  obtain ⟨⟨⟨hx, hy⟩, hw⟩, hD⟩ := h
  subst hx hw hD
  cases hc : D x <;> simp only [hc] at hy
  · rw [hy]
  · rw [add_left_inj] at hy; rw [hy]

lemma lookup_ct_mul (W : Type*) [Fintype W] [DecidableEq W] :
    (lookupUnitary N m W).conjTranspose * lookupUnitary N m W = 1 := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, lookup_eq_ind]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply]
  by_cases h : p = q
  · subst h; simp
  · rw [if_neg (fun h' => h (imL_injective h')), if_neg h]

lemma compressedOracle_ct_mul (W : Type*) [Fintype W] [DecidableEq W] :
    (compressedOracle N m W).conjTranspose * compressedOracle N m W = 1 := by
  have hO : compressedOracle N m W = Kc N m W * lookupUnitary N m W * Kc N m W := rfl
  have hK : (Kc N m W).conjTranspose = Kc N m W := by
    have := Kc_ct_mul (n := N) (m := m) W
    have h2 := Kc_mul_Kc (n := N) (m := m) W
    calc (Kc N m W).conjTranspose = (Kc N m W).conjTranspose * (Kc N m W * Kc N m W) := by
          rw [h2, mul_one]
      _ = Kc N m W := by rw [← mul_assoc, this, one_mul]
  rw [hO, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hK]
  have e : Kc N m W * ((lookupUnitary N m W).conjTranspose * Kc N m W) *
      (Kc N m W * lookupUnitary N m W * Kc N m W) =
      Kc N m W * ((lookupUnitary N m W).conjTranspose * (Kc N m W * Kc N m W) *
        lookupUnitary N m W) * Kc N m W := by noncomm_ring
  rw [e, Kc_mul_Kc, mul_one, lookup_ct_mul, mul_one, Kc_mul_Kc]

lemma act_add {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    act M (u + v) = act M u + act M v := by
  simp only [act, WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]

lemma agree_sum {M : Type*} [AddCommMonoid M] (D' : Fin N → Option (Qubits m)) (x : Fin N)
    (g : (Fin N → Option (Qubits m)) → M) :
    ∑ D, (if (∀ i, i ≠ x → D' i = D i) then g D else 0) = ∑ a, g (Function.update D' x a) := by
  have hinj : Function.Injective (fun a : Option (Qubits m) => Function.update D' x a) := by
    intro a b h; have := congrFun h x; simpa using this
  rw [← Finset.sum_image (fun a _ b _ h => hinj h), ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext D
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h; refine ⟨D x, ?_⟩
    funext i; by_cases hi : i = x
    · subst hi; simp
    · rw [Function.update_of_ne hi, h i hi]
  · rintro ⟨a, rfl⟩ i hi; rw [Function.update_of_ne hi]

lemma act_CStO_apply {W : Type*} [Fintype W] [DecidableEq W]
    (φ : EuclideanSpace ℂ (((Fin N × Qubits m) × W) × (Fin N → Option (Qubits m))))
    (x' : Fin N) (y' : Qubits m) (w' : W) (D' : Fin N → Option (Qubits m)) :
    act (compressedOracle N m W) φ (((x', y'), w'), D') =
      ∑ y, ∑ a, localM m y' y (D' x') a * φ (((x', y), w'), Function.update D' x' a) := by
  rw [act_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [compressedOracle_apply]
  rw [Finset.sum_eq_single x']
  · apply Finset.sum_congr rfl; intro y _
    rw [Finset.sum_eq_single w']
    · simp only [true_and, ite_mul, zero_mul]
      rw [agree_sum D' x' (fun D => localM m y' y (D' x') (D x') * φ (((x', y), w'), D))]
      simp
    · intro w _ hw; apply Finset.sum_eq_zero; intro D _; simp [Ne.symm hw]
    · simp
  · intro x _ hx; apply Finset.sum_eq_zero; intro y _; apply Finset.sum_eq_zero; intro w _
    apply Finset.sum_eq_zero; intro D _; simp [Ne.symm hx]
  · simp

variable {n : ℕ}

lemma pd_apply {W : Type} [Fintype W] (b : Bool) (ψ : EuclideanSpace ℂ (Memory n W × Database n))
    (p : Memory n W × Database n) :
    projectDatabase b ψ p = (open Classical in
      if (if b then ¬ CollisionFree p.2 else CollisionFree p.2) then ψ p else 0) := rfl

lemma pd_split {W : Type} [Fintype W] (ψ : EuclideanSpace ℂ (Memory n W × Database n)) :
    projectDatabase false ψ + projectDatabase true ψ = ψ := by
  ext p; simp only [PiLp.add_apply, pd_apply]
  by_cases h : CollisionFree p.2 <;> simp [h]

lemma pd_add {W : Type} [Fintype W] (b : Bool) (u v : EuclideanSpace ℂ (Memory n W × Database n)) :
    projectDatabase b (u + v) = projectDatabase b u + projectDatabase b v := by
  ext p; simp only [PiLp.add_apply, pd_apply]
  classical
  by_cases h : (if b then ¬ CollisionFree p.2 else CollisionFree p.2)
  · simp only [h, if_true]
  · simp only [h, if_false, add_zero]

lemma pd_norm_le {W : Type} [Fintype W] (b : Bool) (ψ : EuclideanSpace ℂ (Memory n W × Database n)) :
    ‖projectDatabase b ψ‖ ≤ ‖ψ‖ := by
  apply norm_le_of_sq_le
  apply Finset.sum_le_sum; intro p _
  rw [pd_apply]
  classical
  by_cases h : (if b then ¬ CollisionFree p.2 else CollisionFree p.2)
  · simp only [h, if_true, le_refl]
  · simp only [h, if_false, norm_zero]; simp

lemma pd_kron {W : Type} [Fintype W] [DecidableEq W] (b : Bool) (U : Matrix (Memory n W) (Memory n W) ℂ)
    (ψ : EuclideanSpace ℂ (Memory n W × Database n)) :
    projectDatabase b (act (Matrix.kronecker U (1 : Matrix (Database n) (Database n) ℂ)) ψ) =
      act (Matrix.kronecker U (1 : Matrix (Database n) (Database n) ℂ)) (projectDatabase b ψ) := by
  ext ⟨z, D⟩
  rw [pd_apply, act_kron_one_apply, act_kron_one_apply]
  classical
  by_cases h : (if b then ¬ CollisionFree D else CollisionFree D)
  · simp only [h, if_true]
    apply Finset.sum_congr rfl; intro z' _; rw [pd_apply]; simp only [h, if_true]
  · simp only [h, if_false]
    symm; apply Finset.sum_eq_zero; intro z' _; rw [pd_apply]; simp only [h, if_false, mul_zero]

lemma not_cf_update_of_not_cf (R : Database n) (x : Input n) (hR : R x = none)
    (h : ¬ CollisionFree R) (a : Option (Label n)) : ¬ CollisionFree (Function.update R x a) := by
  intro hc; apply h
  intro x₁ x₂ y h1 h2
  have hx1 : x₁ ≠ x := by rintro rfl; rw [hR] at h1; simp at h1
  have hx2 : x₂ ≠ x := by rintro rfl; rw [hR] at h2; simp at h2
  apply hc x₁ x₂ y <;> rwa [Function.update_of_ne (by assumption)]

lemma cf_update_iff (R : Database n) (x : Input n) (hR : R x = none) (hcf : CollisionFree R)
    (v : Label n) : CollisionFree (Function.update R x (some v)) ↔ v ∉ dbRange R := by
  classical
  simp only [dbRange, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
  constructor
  · intro h x' hx'
    have hne : x' ≠ x := by rintro rfl; rw [hR] at hx'; simp at hx'
    have := h x' x v (by rwa [Function.update_of_ne hne]) (by simp)
    exact hne this
  · intro h x₁ x₂ y h1 h2
    by_cases hx1 : x₁ = x <;> by_cases hx2 : x₂ = x
    · rw [hx1, hx2]
    · subst hx1; simp at h1; subst h1
      rw [Function.update_of_ne hx2] at h2; exact absurd h2 (h x₂)
    · subst hx2; simp at h2; subst h2
      rw [Function.update_of_ne hx1] at h1; exact absurd h1 (h x₁)
    · rw [Function.update_of_ne hx1] at h1; rw [Function.update_of_ne hx2] at h2
      exact hcf x₁ x₂ y h1 h2

lemma card_dbRange_le (R : Database n) : (dbRange R).card ≤ dbSize R := by
  classical
  unfold dbRange dbSize dbSupport
  have : Finset.univ.filter (fun y => ∃ x, R x = some y) ⊆
      (Finset.univ.filter (fun x => R x ≠ none)).image (fun x => (R x).getD 0) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨x, hx⟩ := hy
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, by rw [hx]; simp, by rw [hx]; rfl⟩
  convert (Finset.card_le_card this).trans Finset.card_image_le

lemma fiber_bound (R : Database n) (x : Input n) (hR : R x = none)
    (f : Label n → Option (Label n) → ℂ)
    (hf : ∀ y a, ¬ CollisionFree (Function.update R x a) → f y a = 0) :
    ∑ b, ∑ y', (open Classical in if CollisionFree (Function.update R x b) then 0 else
      ‖∑ y, ∑ a, localM n y' y b a * f y a‖ ^ 2) ≤
      10 * (dbSize R : ℝ) / (2:ℝ) ^ n * ∑ y, ∑ a, ‖f y a‖ ^ 2 := by
  classical
  have hQ : 0 ≤ ∑ y, ∑ a, ‖f y a‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  by_cases hcf : CollisionFree R
  · -- only `b = some v` with `v ∈ range R` contribute
    rw [Fintype.sum_option]
    have hnone : CollisionFree (Function.update R x none) := by
      rw [← hR, Function.update_eq_self]; exact hcf
    simp only [hnone, if_true, Finset.sum_const_zero, zero_add]
    have : ∀ v : Label n, (∑ y', (if CollisionFree (Function.update R x (some v)) then (0:ℝ) else
        ‖∑ y, ∑ a, localM n y' y (some v) a * f y a‖ ^ 2)) =
        if v ∈ dbRange R then ∑ y', ‖∑ y, ∑ a, localM n y' y (some v) a * f y a‖ ^ 2 else 0 := by
      intro v
      by_cases hv : v ∈ dbRange R
      · rw [if_pos hv]; apply Finset.sum_congr rfl; intro y' _
        rw [if_neg (fun h => ((cf_update_iff R x hR hcf v).1 h) hv)]
      · rw [if_neg hv]; apply Finset.sum_eq_zero; intro y' _
        rw [if_pos ((cf_update_iff R x hR hcf v).2 hv)]
    simp_rw [this]
    rw [← Finset.sum_filter]
    calc ∑ v ∈ Finset.univ.filter (fun v => v ∈ dbRange R),
          ∑ y', ‖∑ y, ∑ a, localM n y' y (some v) a * f y a‖ ^ 2
        ≤ ∑ v ∈ Finset.univ.filter (fun v => v ∈ dbRange R), 10 / (2:ℝ)^n * ∑ y, ∑ a, ‖f y a‖ ^ 2 := by
          apply Finset.sum_le_sum; intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          apply local_bound_one v f
          intro y; apply hf
          intro h; exact ((cf_update_iff R x hR hcf v).1 h) hv
      _ = (dbRange R).card * (10 / (2:ℝ)^n * ∑ y, ∑ a, ‖f y a‖ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; congr 3; ext v; simp
      _ ≤ (dbSize R : ℝ) * (10 / (2:ℝ)^n * ∑ y, ∑ a, ‖f y a‖ ^ 2) := by
          gcongr; exact_mod_cast card_dbRange_le R
      _ = _ := by ring
  · have hf0 : ∀ y a, f y a = 0 := fun y a => hf y a (not_cf_update_of_not_cf R x hR hcf a)
    simp only [hf0, mul_zero, Finset.sum_const_zero, norm_zero]
    apply le_of_eq_of_le (b := 0)
    · apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro y' _
      split_ifs <;> simp
    · simp

lemma sum_mem_db_split {W : Type} [Fintype W]
    (F : Input n → Label n → W → Database n → ℝ) :
    ∑ p : Memory n W × Database n, F p.1.1.1 p.1.1.2 p.1.2 p.2 =
      ∑ x, ∑ w, ∑ R : Database n, (if R x = none then
        ∑ a, ∑ y, F x y w (Function.update R x a) else 0) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w _
  rw [Finset.sum_comm]
  rw [sum_update_split x (fun D => ∑ y, F x y w D)]

lemma dbSize_le_update (R : Database n) (x : Input n) (hR : R x = none) (a : Option (Label n)) :
    dbSize R ≤ dbSize (Function.update R x a) := by
  classical
  unfold dbSize dbSupport
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hix : i ≠ x := by rintro rfl; exact hi hR
  rwa [Function.update_of_ne hix]

theorem leak_sq_le {W : Type} [Fintype W] [DecidableEq W]
    (ψ : EuclideanSpace ℂ (Memory n W × Database n)) :
    ‖projectDatabase true (act (compressedOracle (2 ^ n) n W) (projectDatabase false ψ))‖ ^ 2 ≤
      10 / (2:ℝ) ^ n * ∑ p : Memory n W × Database n, (open Classical in
        if CollisionFree p.2 then (dbSize p.2 : ℝ) * ‖ψ p‖ ^ 2 else 0) := by
  classical
  set φ := projectDatabase false ψ with hφ
  have hφ0 : ∀ p : Memory n W × Database n, ¬ CollisionFree p.2 → φ p = 0 := by
    intro p hp; rw [hφ, pd_apply]; simp [hp]
  -- left side
  have hL : ‖projectDatabase true (act (compressedOracle (2 ^ n) n W) φ)‖ ^ 2 =
      ∑ x, ∑ w, ∑ R : Database n, (if R x = none then
        ∑ b, ∑ y', (if CollisionFree (Function.update R x b) then 0 else
          ‖∑ y, ∑ a, localM n y' y b a * φ (((x, y), w), Function.update R x a)‖ ^ 2) else 0) := by
    rw [norm_sq_eq_sum]
    have : ∀ p : Memory n W × Database n,
        ‖projectDatabase true (act (compressedOracle (2 ^ n) n W) φ) p‖ ^ 2 =
        (fun x y' w D' => if CollisionFree D' then (0:ℝ) else
          ‖act (compressedOracle (2 ^ n) n W) φ (((x, y'), w), D')‖ ^ 2) p.1.1.1 p.1.1.2 p.1.2 p.2 := by
      intro p; rw [pd_apply]; by_cases h : CollisionFree p.2 <;> simp [h]
    refine (Finset.sum_congr rfl (fun p _ => this p)).trans ((sum_mem_db_split (W := W)
      (fun x y' w D' => if CollisionFree D' then (0:ℝ) else
          ‖act (compressedOracle (2 ^ n) n W) φ (((x, y'), w), D')‖ ^ 2)).trans ?_)
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro w _
    apply Finset.sum_congr rfl; intro R _
    split_ifs with hR
    · apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro y' _
      split_ifs
      · rfl
      · rw [act_CStO_apply]; simp
    · rfl
  -- right side
  have hR : ∑ p : Memory n W × Database n, (if CollisionFree p.2 then (dbSize p.2 : ℝ) * ‖ψ p‖ ^ 2 else 0) =
      ∑ x, ∑ w, ∑ R : Database n, (if R x = none then
        ∑ a, ∑ y, (dbSize (Function.update R x a) : ℝ) * ‖φ (((x, y), w), Function.update R x a)‖ ^ 2
        else 0) := by
    have : ∀ p : Memory n W × Database n,
        (if CollisionFree p.2 then (dbSize p.2 : ℝ) * ‖ψ p‖ ^ 2 else 0) =
        (fun x y w D => (dbSize D : ℝ) * ‖φ (((x, y), w), D)‖ ^ 2) p.1.1.1 p.1.1.2 p.1.2 p.2 := by
      intro p; simp only [hφ, pd_apply]; by_cases h : CollisionFree p.2 <;> simp [h]
    exact (Finset.sum_congr rfl (fun p _ => this p)).trans (sum_mem_db_split (W := W)
      (fun x y w D => (dbSize D : ℝ) * ‖φ (((x, y), w), D)‖ ^ 2))
  rw [hL, hR, Finset.mul_sum]
  apply Finset.sum_le_sum; intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro w _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro R _
  split_ifs with hRx
  · refine (fiber_bound R x hRx (fun y a => φ (((x, y), w), Function.update R x a))
      (fun y a h => hφ0 _ h)).trans ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro a _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro y _
    have h1 : (dbSize R : ℝ) ≤ dbSize (Function.update R x a) := by
      exact_mod_cast dbSize_le_update R x hRx a
    have h2 := sq_nonneg ‖φ (((x, y), w), Function.update R x a)‖
    have hN : (0:ℝ) < (2:ℝ)^n := by positivity
    have e : 10 * (dbSize R : ℝ) / (2:ℝ) ^ n * ‖φ (((x, y), w), Function.update R x a)‖ ^ 2 =
        10 / (2:ℝ)^n * ((dbSize R : ℝ) * ‖φ (((x, y), w), Function.update R x a)‖ ^ 2) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right h1 h2
  · simp

end CODInfra

namespace CompressedOracleDuality.LabelSymmetric
open CODInfra

theorem progress_step {n T : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : QueryAlg (Input n) (Label n) W T) (t : Fin T) :
    progressAt A t.succ - progressAt A t.castSucc ≤ queryLeakage A t.castSucc := by
  have hstep : compressedStateAt A t.succ = act (Matrix.kronecker (A.U t.succ : Matrix _ _ ℂ)
      (1 : Matrix (Database n) (Database n) ℂ))
      (act (compressedOracle (2 ^ n) n W) (compressedStateAt A t.castSucc)) := by
    simp [compressedStateAt, Fin.induction_succ]
  set ψ := compressedStateAt A t.castSucc
  have h1 : progressAt A t.succ = ‖projectDatabase true (act (compressedOracle (2 ^ n) n W) ψ)‖ := by
    rw [progressAt, hstep, pd_kron, norm_act_of_unitary _ (kron_one_ct_mul _ (unitary_ct_mul _))]
  have h2 : act (compressedOracle (2 ^ n) n W) ψ = act (compressedOracle (2 ^ n) n W)
      (projectDatabase false ψ) + act (compressedOracle (2 ^ n) n W) (projectDatabase true ψ) := by
    rw [← act_add, pd_split]
  have h3 : ‖projectDatabase true (act (compressedOracle (2 ^ n) n W) (projectDatabase true ψ))‖ ≤
      progressAt A t.castSucc := by
    refine (pd_norm_le _ _).trans ?_
    rw [norm_act_of_unitary _ (compressedOracle_ct_mul W)]; rfl
  rw [h1, h2, pd_add]
  have := norm_add_le (projectDatabase true (act (compressedOracle (2 ^ n) n W) (projectDatabase false ψ)))
    (projectDatabase true (act (compressedOracle (2 ^ n) n W) (projectDatabase true ψ)))
  simp only [queryLeakage]
  linarith

lemma gram_diag_re {n T : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : QueryAlg (Input n) (Label n) W T) (t : Fin (T + 1)) (D : Database n) :
    (gramAt A t D D).re = ∑ z, ‖compressedStateAt A t (z, D)‖ ^ 2 := by
  simp only [gramAt, Matrix.mul_apply, Matrix.conjTranspose_apply, coefficientAt]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro z _
  have := Complex.mul_conj' (compressedStateAt A t (z, D))
  simp only [Complex.star_def] at *
  rw [mul_comm, this]; norm_cast

lemma capacity_eq {n T : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : QueryAlg (Input n) (Label n) W T) (t : Fin (T + 1)) :
    capacity (gramAt A t) = ∑ p : Memory n W × Database n, (open Classical in
      if CollisionFree p.2 then (dbSize p.2 : ℝ) * ‖compressedStateAt A t p‖ ^ 2 else 0) := by
  classical
  rw [capacity, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro D _
  split_ifs with h
  · rw [gram_diag_re, Finset.mul_sum]
  · simp

theorem equation_54_proof {n T : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : QueryAlg (Input n) (Label n) W T) (hn : 6 ≤ n) (t : Fin T) :
    progressAt A t.succ - progressAt A t.castSucc ≤ queryLeakage A t.castSucc ∧
    queryLeakage A t.castSucc ≤ Real.sqrt (16 * capacity (gramAt A t.castSucc) / (2 : ℝ) ^ n) := by
  refine ⟨progress_step A t, ?_⟩
  have h := leak_sq_le (W := W) (compressedStateAt A t.castSucc)
  rw [← capacity_eq] at h
  have hC : 0 ≤ capacity (gramAt A t.castSucc) := by
    rw [capacity_eq]; apply Finset.sum_nonneg; intro p _; split_ifs <;> positivity
  have hN : (0:ℝ) < (2:ℝ)^n := by positivity
  rw [queryLeakage]
  rw [← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  refine h.trans ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hN.le
  nlinarith

end CompressedOracleDuality.LabelSymmetric


-- ===== from Solutions/COD/MI.lean =====

open QAlgorithms
open scoped BigOperators MatrixOrder ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace CODInfo

lemma jensen_log {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, 0 < x i) :
    ∑ i ∈ s, w i * Real.log (x i) ≤ Real.log (∑ i ∈ s, w i * x i) := by
  have := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hw h1 (fun i hi => Set.mem_Ioi.2 (hx i hi))
  simpa [smul_eq_mul] using this

variable {α β : Type*} [Fintype α] [Fintype β]

def pa (P : α × β → ℝ) (a : α) : ℝ := ∑ b', P (a, b')
def qb (P : α × β → ℝ) (b : β) : ℝ := ∑ a', P (a', b)

lemma mi_eq (P : α × β → ℝ) :
    mutualInfoBits P = ∑ x : α × β, P x * Real.logb 2 (P x / (pa P x.1 * qb P x.2)) := by
  rw [mutualInfoBits, ← Fintype.sum_prod_type']; rfl

lemma pa_pos (P : α × β → ℝ) (hP : ∀ x, 0 ≤ P x) (x : α × β) (hx : P x ≠ 0) : 0 < pa P x.1 := by
  have : P x ≤ pa P x.1 := by
    unfold pa; exact Finset.single_le_sum (f := fun b' => P (x.1, b')) (fun b' _ => hP _)
      (Finset.mem_univ x.2)
  exact lt_of_lt_of_le (lt_of_le_of_ne (hP x) (Ne.symm hx)) this

lemma qb_pos (P : α × β → ℝ) (hP : ∀ x, 0 ≤ P x) (x : α × β) (hx : P x ≠ 0) : 0 < qb P x.2 := by
  have : P x ≤ qb P x.2 := by
    unfold qb; exact Finset.single_le_sum (f := fun a' => P (a', x.2)) (fun a' _ => hP _)
      (Finset.mem_univ x.1)
  exact lt_of_lt_of_le (lt_of_le_of_ne (hP x) (Ne.symm hx)) this

/-- Jensen upper bound on mutual information -/
theorem mi_upper (P : α × β → ℝ) (hP : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1) :
    mutualInfoBits P ≤ Real.logb 2 (∑ x : α × β,
      if P x = 0 then 0 else P x ^ 2 / (pa P x.1 * qb P x.2)) := by
  classical
  set s := Finset.univ.filter (fun x : α × β => P x ≠ 0)
  have hs1 : ∑ x ∈ s, P x = 1 := by
    rw [Finset.sum_filter_ne_zero]; exact h1
  rw [mi_eq]
  have e1 : ∑ x : α × β, P x * Real.logb 2 (P x / (pa P x.1 * qb P x.2)) =
      (∑ x ∈ s, P x * Real.log (P x / (pa P x.1 * qb P x.2))) / Real.log 2 := by
    rw [Finset.sum_div, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro x _
    by_cases h : P x = 0
    · simp [h]
    · rw [if_pos h, Real.logb, mul_div_assoc]
  have e2 : ∑ x : α × β, (if P x = 0 then 0 else P x ^ 2 / (pa P x.1 * qb P x.2)) =
      ∑ x ∈ s, P x * (P x / (pa P x.1 * qb P x.2)) := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro x _
    by_cases h : P x = 0
    · simp [h]
    · rw [if_neg h, if_pos h]; ring
  rw [e1, e2, Real.logb]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply jensen_log s _ _ (fun x _ => hP x) hs1
  intro x hx
  have hx' : P x ≠ 0 := (Finset.mem_filter.1 hx).2
  have := pa_pos P hP x hx'; have := qb_pos P hP x hx'
  have := lt_of_le_of_ne (hP x) (Ne.symm hx')
  positivity

/-- Donsker–Varadhan type lower bound on mutual information -/
theorem mi_lower (P : α × β → ℝ) (hP : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1) (f : α × β → ℝ)
    (hf : ∑ x : α × β, pa P x.1 * qb P x.2 * (2:ℝ) ^ f x ≤ 1) :
    ∑ x, P x * f x ≤ mutualInfoBits P := by
  classical
  set s := Finset.univ.filter (fun x : α × β => P x ≠ 0)
  have hs1 : ∑ x ∈ s, P x = 1 := by rw [Finset.sum_filter_ne_zero]; exact h1
  rw [mi_eq]
  have hpos : ∀ x ∈ s, 0 < P x ∧ 0 < pa P x.1 ∧ 0 < qb P x.2 := by
    intro x hx
    have hx' : P x ≠ 0 := (Finset.mem_filter.1 hx).2
    exact ⟨lt_of_le_of_ne (hP x) (Ne.symm hx'), pa_pos P hP x hx', qb_pos P hP x hx'⟩
  -- restrict both sums to the support
  have e1 : ∑ x, P x * f x = ∑ x ∈ s, P x * f x := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro x _
    by_cases h : P x = 0
    · simp [h]
    · rw [if_pos h]
  have e2 : ∑ x : α × β, P x * Real.logb 2 (P x / (pa P x.1 * qb P x.2)) =
      ∑ x ∈ s, P x * Real.logb 2 (P x / (pa P x.1 * qb P x.2)) := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro x _
    by_cases h : P x = 0
    · simp [h]
    · rw [if_pos h]
  rw [e1, e2]
  -- Jensen on `pa qb 2^f / P`
  have hJ := jensen_log s P (fun x => pa P x.1 * qb P x.2 * (2:ℝ) ^ f x / P x)
    (fun x _ => hP x) hs1 (fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hpos x hx; positivity)
  have hsum : ∑ x ∈ s, P x * (pa P x.1 * qb P x.2 * (2:ℝ) ^ f x / P x) ≤ 1 := by
    calc ∑ x ∈ s, P x * (pa P x.1 * qb P x.2 * (2:ℝ) ^ f x / P x)
        = ∑ x ∈ s, pa P x.1 * qb P x.2 * (2:ℝ) ^ f x := by
          apply Finset.sum_congr rfl; intro x hx
          have := (hpos x hx).1; field_simp
      _ ≤ ∑ x, pa P x.1 * qb P x.2 * (2:ℝ) ^ f x := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro x _ _
          have : 0 ≤ pa P x.1 := Finset.sum_nonneg (fun _ _ => hP _)
          have : 0 ≤ qb P x.2 := Finset.sum_nonneg (fun _ _ => hP _)
          positivity
      _ ≤ 1 := hf
  have hsum_pos : 0 < ∑ x ∈ s, P x * (pa P x.1 * qb P x.2 * (2:ℝ) ^ f x / P x) := by
    have hne : s.Nonempty := by
      by_contra hc; rw [Finset.not_nonempty_iff_eq_empty] at hc; rw [hc] at hs1; simp at hs1
    apply Finset.sum_pos _ hne
    intro x hx; obtain ⟨h1, h2, h3⟩ := hpos x hx; positivity
  have hlog : Real.log (∑ x ∈ s, P x * (pa P x.1 * qb P x.2 * (2:ℝ) ^ f x / P x)) ≤ 0 :=
    Real.log_nonpos hsum_pos.le hsum
  -- termwise identity
  have hterm : ∀ x ∈ s, P x * Real.logb 2 (P x / (pa P x.1 * qb P x.2)) =
      P x * f x - P x * Real.log (pa P x.1 * qb P x.2 * (2:ℝ) ^ f x / P x) / Real.log 2 := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hpos x hx
    have h2f : (0:ℝ) < (2:ℝ) ^ f x := by positivity
    rw [Real.logb, Real.log_div h1.ne' (by positivity), Real.log_div (by positivity) h1.ne',
      Real.log_mul (by positivity) h2f.ne', Real.log_rpow (by norm_num)]
    have hl2 : Real.log 2 ≠ 0 := by positivity
    field_simp; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : (∑ x ∈ s, P x * Real.log (pa P x.1 * qb P x.2 * (2:ℝ) ^ f x / P x)) / Real.log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (hJ.trans hlog) hl2.le
  linarith

end CODInfo


-- ===== from Solutions/COD/Info.lean =====

open QAlgorithms
open scoped BigOperators MatrixOrder ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

noncomputable section

namespace CODInfo
open CompressedOracleDuality.LabelSymmetric

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def chi (x : ℝ) : ℝ := if x = 0 then 0 else 1

/-- the orthogonal projection onto the range of `G` -/
def supportProj (G : Matrix ι ι ℂ) : Matrix ι ι ℂ := cfc chi G

lemma supportProj_mul_sqrt (G : Matrix ι ι ℂ) (hG : G.PosSemidef) :
    supportProj G * CFC.sqrt G = CFC.sqrt G := by
  have h0 : (0 : Matrix ι ι ℂ) ≤ G := Matrix.nonneg_iff_posSemidef.2 hG
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ G) := fun f => (Set.toFinite _).continuousOn f
  rw [supportProj, CFC.sqrt_eq_real_sqrt G h0,
    cfcₙ_eq_cfc (hf := Real.continuous_sqrt.continuousOn) (hf0 := by simp)]
  rw [← cfc_mul chi Real.sqrt G (hc _) (hc _)]
  congr 1; funext x; unfold chi; split_ifs with h <;> simp [h]

lemma supportProj_trace (G : Matrix ι ι ℂ) (hG : G.IsHermitian) :
    (supportProj G).trace = G.rank := by
  rw [supportProj, hG.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle]
  rw [Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal, hG.rank_eq_card_non_zero_eigs]
  simp only [Function.comp_apply, chi]
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp_all

lemma supportProj_idem (G : Matrix ι ι ℂ) : supportProj G * supportProj G = supportProj G := by
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ G) := fun f => (Set.toFinite _).continuousOn f
  rw [supportProj, ← cfc_mul chi chi G (hc _) (hc _)]
  congr 1; funext x; unfold chi; split_ifs <;> simp

lemma supportProj_herm (G : Matrix ι ι ℂ) : (supportProj G).conjTranspose = supportProj G := by
  have : IsSelfAdjoint (supportProj G) := cfc_predicate chi G
  exact this

lemma sqrt_herm (G : Matrix ι ι ℂ) : (CFC.sqrt G).conjTranspose = CFC.sqrt G := by
  have : (0 : Matrix ι ι ℂ) ≤ CFC.sqrt G := CFC.sqrt_nonneg G
  exact (Matrix.nonneg_iff_posSemidef.1 this).isHermitian

lemma norm_sum_mul_sq_le (x y : ι → ℂ) :
    ‖∑ c, x c * y c‖ ^ 2 ≤ (∑ c, ‖x c‖ ^ 2) * (∑ c, ‖y c‖ ^ 2) := by
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 fun c => star (x c)
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 y
  have h := norm_inner_le_norm (𝕜 := ℂ) u v
  have hi : inner ℂ u v = ∑ c, x c * y c := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [u, v, dotProduct, mul_comm]
  rw [hi] at h
  have hu : ‖u‖ ^ 2 = ∑ c, ‖x c‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]; simp [u]
  have hv : ‖v‖ ^ 2 = ∑ c, ‖y c‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  rw [← hu, ← hv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma diag_eq_sum_sq (M : Matrix ι ι ℂ) (hM : M.conjTranspose = M) (hidem : M * M = M) (b : ι) :
    M b b = ((∑ c, ‖M c b‖ ^ 2 : ℝ) : ℂ) := by
  conv_lhs => rw [← hidem, ← hM]
  rw [Matrix.mul_apply]; push_cast
  apply Finset.sum_congr rfl; intro c _
  rw [Matrix.conjTranspose_apply, hM, Complex.star_def, Complex.conj_mul']

lemma diag_eq_sum_sq_row (M : Matrix ι ι ℂ) (hM : M.conjTranspose = M) (a : ι) :
    (M * M) a a = ((∑ c, ‖M a c‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]; push_cast
  apply Finset.sum_congr rfl; intro c _
  have : M c a = star (M a c) := by
    rw [← hM]; rw [Matrix.conjTranspose_apply, hM]
  rw [this, Complex.star_def, Complex.mul_conj']

/-- `|(√G)_{ab}|² ≤ G_{aa} Π_{bb}` -/
theorem jointLaw_le_proj (G : Matrix ι ι ℂ) (hG : G.PosSemidef) (a b : ι) :
    ‖CFC.sqrt G a b‖ ^ 2 ≤ (G a a).re * (supportProj G b b).re := by
  set S := CFC.sqrt G
  set Pr := supportProj G
  have hSP : S * Pr = S := by
    have := congrArg Matrix.conjTranspose (supportProj_mul_sqrt G hG)
    rwa [Matrix.conjTranspose_mul, sqrt_herm, supportProj_herm] at this
  have hSS : S * S = G := CFC.sqrt_mul_sqrt_self G (Matrix.nonneg_iff_posSemidef.2 hG)
  have h1 : S a b = ∑ c, S a c * Pr c b := by
    conv_lhs => rw [← hSP]
    rw [Matrix.mul_apply]
  have hGa : (G a a).re = ∑ c, ‖S a c‖ ^ 2 := by
    rw [← hSS, diag_eq_sum_sq_row S (sqrt_herm G) a, Complex.ofReal_re]
  have hPb : (Pr b b).re = ∑ c, ‖Pr c b‖ ^ 2 := by
    rw [diag_eq_sum_sq Pr (supportProj_herm G) (supportProj_idem G) b, Complex.ofReal_re]
  rw [h1, hGa, hPb]
  exact norm_sum_mul_sq_le _ _

variable {n : ℕ}

lemma jointLaw_nonneg (G : DBMatrix n) (x : Database n × Database n) : 0 ≤ jointLaw G x :=
  Complex.normSq_nonneg _

lemma jointLaw_eq_sq (G : DBMatrix n) (x : Database n × Database n) :
    jointLaw G x = ‖sqrtGram G x.1 x.2‖ ^ 2 := by
  rw [jointLaw, Complex.normSq_eq_norm_sq]

lemma pa_jointLaw (G : DBMatrix n) (hG : G.PosSemidef) (htr : G.trace = 1) (a : Database n) :
    pa (jointLaw G) a = (G a a).re := (equation_24 G hG htr).2.1 a

lemma qb_jointLaw (G : DBMatrix n) (hG : G.PosSemidef) (htr : G.trace = 1) (b : Database n) :
    qb (jointLaw G) b = (G b b).re := (equation_24 G hG htr).2.2.1 b

lemma sum_diag_re (G : DBMatrix n) (htr : G.trace = 1) : ∑ D, (G D D).re = 1 := by
  have : (G.trace).re = 1 := by rw [htr]; simp
  rw [Matrix.trace, Complex.re_sum] at this; exact this

lemma jointLaw_sum (G : DBMatrix n) (hG : G.PosSemidef) (htr : G.trace = 1) :
    ∑ x, jointLaw G x = 1 := by
  rw [Fintype.sum_prod_type]
  have := fun a => pa_jointLaw G hG htr a
  simp only [pa] at this
  simp_rw [this]; exact sum_diag_re G htr

lemma rank_pos_of_trace (G : DBMatrix n) (htr : G.trace = 1) : 1 ≤ G.rank := by
  by_contra h
  push Not at h
  have h0 : G.rank = 0 := by omega
  have : G = 0 := by
    rw [Matrix.rank] at h0
    have h2 := Submodule.finrank_eq_zero.mp h0
    rw [LinearMap.range_eq_bot] at h2
    have : Matrix.toLin' G = 0 := by rw [Matrix.toLin'_apply']; exact h2
    simpa using congrArg Matrix.toLin'.symm this
  rw [this, Matrix.trace_zero] at htr; exact zero_ne_one htr

theorem info_le_log_rank (G : DBMatrix n) (hG : G.PosSemidef) (htr : G.trace = 1) :
    databaseInformation G ≤ Real.logb 2 G.rank := by
  classical
  set P := jointLaw G
  have hP := jointLaw_nonneg G
  have h1 := jointLaw_sum G hG htr
  have hup := mi_upper P hP h1
  refine hup.trans ?_
  -- bound the χ²-sum by the rank
  have hPr : ∀ b, 0 ≤ (supportProj G b b).re := by
    intro b
    rw [diag_eq_sum_sq _ (supportProj_herm G) (supportProj_idem G) b, Complex.ofReal_re]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hbound : ∑ x : Database n × Database n,
      (if P x = 0 then 0 else P x ^ 2 / (pa P x.1 * qb P x.2)) ≤ G.rank := by
    calc ∑ x : Database n × Database n, (if P x = 0 then 0 else P x ^ 2 / (pa P x.1 * qb P x.2))
        ≤ ∑ x : Database n × Database n,
          (if qb P x.2 = 0 then 0 else P x * (supportProj G x.2 x.2).re / qb P x.2) := by
          apply Finset.sum_le_sum; intro x _
          by_cases hx : P x = 0
          · rw [if_pos hx]; split_ifs
            · rfl
            · have := hPr x.2; have : 0 ≤ qb P x.2 := Finset.sum_nonneg (fun _ _ => hP _)
              positivity
          · rw [if_neg hx]
            have hpa := pa_pos P hP x hx
            have hqb := qb_pos P hP x hx
            rw [if_neg hqb.ne']
            have hle : P x ≤ pa P x.1 * (supportProj G x.2 x.2).re := by
              have := jointLaw_le_proj G hG x.1 x.2
              rw [pa_jointLaw G hG htr]
              simpa [P, jointLaw_eq_sq, sqrtGram] using this
            rw [div_le_div_iff₀ (by positivity) hqb, sq]
            have hPx : 0 ≤ P x := hP x
            calc P x * P x * qb P x.2 ≤ P x * (pa P x.1 * (supportProj G x.2 x.2).re) * qb P x.2 := by
                  gcongr
              _ = _ := by ring
      _ = ∑ b, (if qb P b = 0 then 0 else (supportProj G b b).re / qb P b * qb P b) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _
          split_ifs with hb
          · simp
          · simp only [qb]
            simp only [← Finset.sum_div, ← Finset.sum_mul]; ring
      _ ≤ ∑ b, (supportProj G b b).re := by
          apply Finset.sum_le_sum; intro b _
          split_ifs with hb
          · exact hPr b
          · rw [div_mul_cancel₀ _ hb]
      _ = G.rank := by
          have := supportProj_trace G hG.isHermitian
          have h2 := congrArg Complex.re this
          simpa [Matrix.trace, Complex.re_sum] using h2
  have hr : (0:ℝ) < G.rank := by exact_mod_cast rank_pos_of_trace G htr
  by_cases hs : ∑ x : Database n × Database n,
      (if P x = 0 then 0 else P x ^ 2 / (pa P x.1 * qb P x.2)) = 0
  · rw [hs, Real.logb_zero]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast rank_pos_of_trace G htr)
  · have hpos : 0 < ∑ x : Database n × Database n,
        (if P x = 0 then 0 else P x ^ 2 / (pa P x.1 * qb P x.2)) := by
      apply lt_of_le_of_ne _ (Ne.symm hs)
      apply Finset.sum_nonneg; intro x _
      split_ifs
      · rfl
      · have : 0 ≤ pa P x.1 := Finset.sum_nonneg (fun _ _ => hP _)
        have : 0 ≤ qb P x.2 := Finset.sum_nonneg (fun _ _ => hP _)
        positivity
    exact Real.logb_le_logb_of_le (by norm_num) hpos hbound

end CODInfo


-- ===== from Solutions/COD/Count.lean =====

open QAlgorithms
open scoped BigOperators MatrixOrder ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

noncomputable section

namespace CODInfo
open CompressedOracleDuality.LabelSymmetric CODInfra

variable {n : ℕ}

lemma mem_dbSupport (D : Database n) (x : Input n) : x ∈ dbSupport D ↔ D x ≠ none := by
  classical
  unfold dbSupport; simp

lemma mem_dbRange (D : Database n) (v : Label n) : v ∈ dbRange D ↔ ∃ x, D x = some v := by
  classical
  unfold dbRange; simp

lemma dbSupport_update_some (D : Database n) (x : Input n) (v : Label n) :
    dbSupport (Function.update D x (some v)) = insert x (dbSupport D) := by
  ext i
  rw [mem_dbSupport, Finset.mem_insert, mem_dbSupport]
  by_cases hi : i = x
  · subst hi; simp
  · rw [Function.update_of_ne hi]; simp [hi]

lemma dbRange_update_some (D : Database n) (x : Input n) (hx : D x = none) (v : Label n) :
    dbRange (Function.update D x (some v)) = insert v (dbRange D) := by
  ext u
  rw [mem_dbRange, Finset.mem_insert, mem_dbRange]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hix : i = x
    · subst hix; simp at hi; left; exact hi.symm
    · rw [Function.update_of_ne hix] at hi; right; exact ⟨i, hi⟩
  · rintro (rfl | ⟨i, hi⟩)
    · exact ⟨x, by simp⟩
    · have hix : i ≠ x := by rintro rfl; rw [hx] at hi; simp at hi
      exact ⟨i, by rw [Function.update_of_ne hix]; exact hi⟩

lemma card_dbRange_cf (D : Database n) (hD : CollisionFree D) : (dbRange D).card = dbSize D := by
  classical
  have : dbRange D = (dbSupport D).image (fun x => (D x).getD 0) := by
    ext v
    rw [mem_dbRange, Finset.mem_image]
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x, (mem_dbSupport D x).2 (by rw [hx]; simp), by rw [hx]; rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [mem_dbSupport] at hx
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hx
      exact ⟨x, by rw [hu]; rfl⟩
  rw [this, dbSize, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_dbSupport] at hx hy
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hx
  obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.1 hy
  simp only [hu, hu', Option.getD_some] at hxy
  subst hxy
  exact hD x y u hu hu'

/-- the collision-free databases with support `X` -/
def cls (X : Finset (Input n)) (D : Database n) : Prop := CollisionFree D ∧ dbSupport D = X

lemma cls_none_of_not_mem {X : Finset (Input n)} {D : Database n} (h : cls X D) {x : Input n}
    (hx : x ∉ X) : D x = none := by
  by_contra hc; apply hx; rw [← h.2, mem_dbSupport]; exact hc

lemma cls_insert_iff {X : Finset (Input n)} {x : Input n} (hx : x ∉ X) (E : Database n)
    (hE : E x = none) (a : Option (Label n)) :
    cls (insert x X) (Function.update E x a) ↔ ∃ v, a = some v ∧ cls X E ∧ v ∉ dbRange E := by
  constructor
  · rintro ⟨hcf, hsupp⟩
    cases a with
    | none =>
      exfalso
      have : x ∈ dbSupport (Function.update E x none) := by rw [hsupp]; exact Finset.mem_insert_self _ _
      rw [mem_dbSupport] at this; simp at this
    | some v =>
      refine ⟨v, rfl, ⟨?_, ?_⟩, ?_⟩
      · by_contra hc; exact not_cf_update_of_not_cf E x hE hc (some v) hcf
      · rw [dbSupport_update_some] at hsupp
        have hxE : x ∉ dbSupport E := by rw [mem_dbSupport]; simpa using hE
        ext i
        by_cases hix : i = x
        · subst hix; simp [hxE, hx]
        · have := congrArg (fun s => i ∈ s) hsupp
          simp only [Finset.mem_insert, hix, false_or, eq_iff_iff] at this
          exact this
      · have hcfE : CollisionFree E := by
          by_contra hc; exact not_cf_update_of_not_cf E x hE hc (some v) hcf
        exact (cf_update_iff E x hE hcfE v).1 hcf
  · rintro ⟨v, rfl, ⟨hcf, hsupp⟩, hv⟩
    exact ⟨(cf_update_iff E x hE hcf v).2 hv, by rw [dbSupport_update_some, hsupp]⟩

lemma sum_cls_insert {M : Type*} [AddCommMonoid M] {X : Finset (Input n)} {x : Input n}
    (hx : x ∉ X) (F : Database n → M) :
    (∑ D, open Classical in if cls (insert x X) D then F D else 0) =
      ∑ E, (open Classical in if cls X E then
        ∑ v, (if v ∉ dbRange E then F (Function.update E x (some v)) else 0) else 0) := by
  classical
  rw [sum_update_split x]
  apply Finset.sum_congr rfl; intro E _
  by_cases hE : E x = none
  · rw [if_pos hE, Fintype.sum_option]
    have h0 : ¬ cls (insert x X) (Function.update E x none) := by
      rw [cls_insert_iff hx E hE]; rintro ⟨v, hv, _⟩; simp at hv
    rw [if_neg h0, zero_add]
    by_cases hc : cls X E
    · rw [if_pos hc]; apply Finset.sum_congr rfl; intro v _
      by_cases hv : v ∈ dbRange E
      · rw [if_neg (by rw [cls_insert_iff hx E hE]; rintro ⟨w, hw, _, hw'⟩; cases hw; exact hw' hv),
          if_neg (not_not.2 hv)]
      · rw [if_pos (by rw [cls_insert_iff hx E hE]; exact ⟨v, rfl, hc, hv⟩), if_pos hv]
    · rw [if_neg hc]; apply Finset.sum_eq_zero; intro v _
      rw [if_neg (by rw [cls_insert_iff hx E hE]; rintro ⟨w, hw, hw', _⟩; exact hc hw')]
  · rw [if_neg hE, if_neg (fun hc => hE (cls_none_of_not_mem hc hx))]

lemma relabel_one (D : Database n) : relabel (1 : Equiv.Perm (Label n)) D = D := by
  funext i; simp [relabel]

lemma cls_empty {D : Database n} (h : cls ∅ D) : D = fun _ => none := by
  funext i; by_contra hc; have := (mem_dbSupport D i).2 hc; rw [h.2] at this; simp at this

/-- label symmetry acts transitively on each collision-free class -/
theorem cls_transitive (X : Finset (Input n)) :
    ∀ D D', cls X D → cls X D' → ∃ σ : Equiv.Perm (Label n), relabel σ D = D' := by
  classical
  induction X using Finset.induction_on with
  | empty =>
    intro D D' h h'
    exact ⟨1, by rw [relabel_one, cls_empty h, cls_empty h']⟩
  | insert x X hx ih =>
    intro D D' h h'
    have hDx : D x ≠ none := by rw [← mem_dbSupport, h.2]; exact Finset.mem_insert_self _ _
    have hD'x : D' x ≠ none := by rw [← mem_dbSupport, h'.2]; exact Finset.mem_insert_self _ _
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hDx
    obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.1 hD'x
    set D0 := Function.update D x none
    set D0' := Function.update D' x none
    have hD0x : D0 x = none := by simp [D0]
    have hD0'x : D0' x = none := by simp [D0']
    have eD : D = Function.update D0 x (some v) := by
      rw [Function.update_idem, ← hv, Function.update_eq_self]
    have eD' : D' = Function.update D0' x (some v') := by
      rw [Function.update_idem, ← hv', Function.update_eq_self]
    have h0 := (cls_insert_iff hx D0 hD0x (some v)).1 (eD ▸ h)
    have h0' := (cls_insert_iff hx D0' hD0'x (some v')).1 (eD' ▸ h')
    obtain ⟨_, hvv, hc0, hvr⟩ := h0
    obtain ⟨_, hvv', hc0', hvr'⟩ := h0'
    cases hvv; cases hvv'
    obtain ⟨σ0, hσ0⟩ := ih D0 D0' hc0 hc0'
    refine ⟨(Equiv.swap (σ0 v) v') * σ0, ?_⟩
    rw [eD, eD']
    funext i
    by_cases hix : i = x
    · subst hix; simp [relabel]
    · simp only [relabel, Function.update_of_ne hix]
      have hi := congrFun hσ0 i
      simp only [relabel] at hi
      cases hu : D0 i with
      | none => rw [hu] at hi; simp [← hi]
      | some u =>
        rw [hu] at hi
        simp only [Option.map_some, Equiv.Perm.coe_mul, Function.comp_apply]
        rw [← hi]
        simp only [Option.map_some, Option.some.injEq]
        apply Equiv.swap_apply_of_ne_of_ne
        · intro he; apply hvr; rw [σ0.injective he] at hu; exact (mem_dbRange D0 v).2 ⟨i, hu⟩
        · intro he; apply hvr'; rw [mem_dbRange]; exact ⟨i, by rw [← hi]; simp [he]⟩

/-- the matched-label weight `(N/t)^{|range D ∩ R|}` -/
def wt (r : ℝ) (R : Finset (Label n)) (D : Database n) : ℝ := r ^ (dbRange D ∩ R).card

lemma wt_update (r : ℝ) (R : Finset (Label n)) (E : Database n) (x : Input n) (hx : E x = none)
    (v : Label n) (hv : v ∉ dbRange E) :
    wt r R (Function.update E x (some v)) = wt r R E * (if v ∈ R then r else 1) := by
  unfold wt
  rw [dbRange_update_some E x hx v]
  split_ifs with hvR
  · rw [Finset.insert_inter_of_mem hvR,
      Finset.card_insert_of_notMem (fun h => hv (Finset.mem_inter.1 h).1), pow_succ]
  · rw [Finset.insert_inter_of_notMem hvR, mul_one]

lemma card_label (n : ℕ) : Fintype.card (Label n) = 2 ^ n := card_qubits n

lemma sum_not_mem_le (r t : ℝ) (R A : Finset (Label n)) (hr : r = (2:ℝ)^n / t) (ht1 : 1 ≤ t)
    (htN : t ≤ (2:ℝ)^n) (hR : (R.card : ℝ) ≤ t) (hA : (A.card : ℝ) ≤ t) :
    ∑ v, (if v ∉ A then (if v ∈ R then r else 1) else 0) ≤ 2 * ((2:ℝ)^n - A.card) := by
  classical
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ (by linarith)]; linarith
  have e : ∀ v : Label n, (if v ∉ A then (if v ∈ R then r else 1) else (0:ℝ)) =
      (if v ∉ A then 1 else 0) + (if v ∉ A ∧ v ∈ R then r - 1 else 0) := by
    intro v; by_cases h1 : v ∈ A <;> by_cases h2 : v ∈ R <;> simp [h1, h2]
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ v : Label n, (if v ∉ A then (1:ℝ) else 0) = (2:ℝ)^n - A.card := by
    rw [Finset.sum_boole]
    have : (Finset.univ.filter (fun v : Label n => v ∉ A)) = Aᶜ := by ext; simp
    have hle : A.card ≤ 2 ^ n := by
      have := Finset.card_le_univ A; rw [card_label] at this; exact this
    rw [this, Finset.card_compl, card_label, Nat.cast_sub hle]; push_cast; ring
  have h2 : ∑ v : Label n, (if v ∉ A ∧ v ∈ R then r - 1 else (0:ℝ)) ≤ R.card * (r - 1) := by
    calc ∑ v : Label n, (if v ∉ A ∧ v ∈ R then r - 1 else (0:ℝ))
        ≤ ∑ v : Label n, (if v ∈ R then r - 1 else (0:ℝ)) := by
          apply Finset.sum_le_sum; intro v _
          by_cases h1 : v ∈ A <;> by_cases h2 : v ∈ R <;> simp [h1, h2, hr1]
      _ = R.card * (r - 1) := by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have h3 : (R.card : ℝ) * (r - 1) ≤ t * (r - 1) := by gcongr
  have h4 : t * (r - 1) = (2:ℝ)^n - t := by rw [hr]; field_simp
  linarith

lemma card_not_mem (A : Finset (Label n)) :
    ∑ v : Label n, (if v ∉ A then (1:ℝ) else 0) = (2:ℝ)^n - A.card := by
  classical
  rw [Finset.sum_boole]
  have : (Finset.univ.filter (fun v : Label n => v ∉ A)) = Aᶜ := by ext; simp
  have hle : A.card ≤ 2 ^ n := by
    have := Finset.card_le_univ A; rw [card_label] at this; exact this
  rw [this, Finset.card_compl, card_label, Nat.cast_sub hle]; push_cast; ring

lemma cls_card_range {X : Finset (Input n)} {E : Database n} (h : cls X E) :
    (dbRange E).card = X.card := by
  rw [card_dbRange_cf E h.1, dbSize, h.2]

/-- matched-label counting: `Σ_{D ∈ class X} (N/t)^{|range D ∩ R|} ≤ 2^{|X|} · #class X` -/
theorem count_bound (r t : ℝ) (R : Finset (Label n)) (hr : r = (2:ℝ)^n / t) (ht1 : 1 ≤ t)
    (htN : t ≤ (2:ℝ)^n) (hR : (R.card : ℝ) ≤ t) (X : Finset (Input n)) (hX : (X.card : ℝ) ≤ t) :
    (∑ D, open Classical in if cls X D then wt r R D else 0) ≤
      (2:ℝ) ^ X.card * ∑ D, (open Classical in if cls X D then (1:ℝ) else 0) := by
  classical
  induction X using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero, one_mul]
    apply Finset.sum_le_sum; intro D _
    split_ifs with h
    · rw [cls_empty h]; simp [wt, dbRange]
    · rfl
  | insert x X hx ih =>
    rw [Finset.card_insert_of_notMem hx] at hX ⊢
    push_cast at hX
    have hX' : (X.card : ℝ) ≤ t := by linarith
    have hXN : (X.card : ℝ) ≤ (2:ℝ)^n := by linarith
    rw [sum_cls_insert hx, sum_cls_insert hx]
    have hL : ∀ E, (if cls X E then ∑ v, (if v ∉ dbRange E then
        wt r R (Function.update E x (some v)) else 0) else 0) ≤
        (if cls X E then wt r R E else 0) * (2 * ((2:ℝ)^n - X.card)) := by
      intro E
      split_ifs with hE
      · have hEx := cls_none_of_not_mem hE hx
        have e : ∀ v, (if v ∉ dbRange E then wt r R (Function.update E x (some v)) else 0) =
            wt r R E * (if v ∉ dbRange E then (if v ∈ R then r else 1) else 0) := by
          intro v
          by_cases hv : v ∈ dbRange E
          · simp [hv]
          · rw [if_pos hv, if_pos hv, wt_update r R E x hEx v hv]
        simp_rw [e]
        rw [← Finset.mul_sum]
        have hw : 0 ≤ wt r R E := by
          unfold wt; apply pow_nonneg; rw [hr]; positivity
        have := sum_not_mem_le r t R (dbRange E) hr ht1 htN hR (by rw [cls_card_range hE]; exact hX')
        rw [cls_card_range hE] at this
        exact mul_le_mul_of_nonneg_left this hw
      · simp
    have hR' : ∀ E, (if cls X E then ∑ v, (if v ∉ dbRange E then (1:ℝ) else 0) else 0) =
        (if cls X E then (1:ℝ) else 0) * ((2:ℝ)^n - X.card) := by
      intro E; split_ifs with hE
      · rw [card_not_mem, cls_card_range hE, one_mul]
      · simp
    calc ∑ E, (if cls X E then ∑ v, (if v ∉ dbRange E then
          wt r R (Function.update E x (some v)) else 0) else 0)
        ≤ ∑ E, (if cls X E then wt r R E else 0) * (2 * ((2:ℝ)^n - X.card)) :=
          Finset.sum_le_sum (fun E _ => hL E)
      _ = (∑ E, (if cls X E then wt r R E else 0)) * (2 * ((2:ℝ)^n - X.card)) := by
          rw [Finset.sum_mul]
      _ ≤ ((2:ℝ) ^ X.card * ∑ E, (if cls X E then (1:ℝ) else 0)) * (2 * ((2:ℝ)^n - X.card)) := by
          apply mul_le_mul_of_nonneg_right (ih hX') (by linarith)
      _ = (2:ℝ) ^ (X.card + 1) * ∑ E, (if cls X E then ∑ v, (if v ∉ dbRange E then (1:ℝ) else 0)
          else 0) := by
          simp_rw [hR']; rw [← Finset.sum_mul, pow_succ]; ring

end CODInfo


-- ===== from Solutions/COD/Eq67.lean =====

open QAlgorithms
open scoped BigOperators MatrixOrder ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

noncomputable section

namespace CODInfo
open CompressedOracleDuality.LabelSymmetric CODInfra

variable {n : ℕ}

lemma diag_zero_of_large (G : DBMatrix n) {t : ℕ} (hsupp : SupportedAt G t) (D : Database n)
    (hD : t < dbSize D) : G D D = 0 := hsupp D D (Or.inl hD)

lemma diag_re_nonneg (G : DBMatrix n) (hG : G.PosSemidef) (D : Database n) : 0 ≤ (G D D).re := by
  have := hG.diag_nonneg (i := D)
  exact (Complex.nonneg_iff.1 this).1

lemma diag_symm (G : DBMatrix n) (hsym : MatrixLabelSymmetric G) {X : Finset (Input n)}
    {D D' : Database n} (h : cls X D) (h' : cls X D') : (G D D).re = (G D' D').re := by
  obtain ⟨σ, hσ⟩ := cls_transitive X D D' h h'
  rw [← hσ, hsym σ D D]

/-- the class-wise inequality behind (62)–(63) -/
lemma class_bound (G : DBMatrix n) (hG : G.PosSemidef) (hsym : MatrixLabelSymmetric G) {t : ℕ}
    (hsupp : SupportedAt G t) (ht1 : 1 ≤ t) (htN : (t:ℝ) ≤ (2:ℝ)^n) (R : Finset (Label n))
    (hR : (R.card : ℝ) ≤ t) (X : Finset (Input n)) :
    (∑ D, open Classical in if cls X D then
      (G D D).re * (wt ((2:ℝ)^n / t) R D / (2:ℝ) ^ dbSize D) else 0) ≤
      ∑ D, (open Classical in if cls X D then (G D D).re else 0) := by
  classical
  by_cases hX : (X.card : ℝ) ≤ t
  · by_cases hne : ∃ D0, cls X D0
    · obtain ⟨D0, hD0⟩ := hne
      have e1 : ∀ D, (if cls X D then (G D D).re * (wt ((2:ℝ)^n / t) R D / (2:ℝ) ^ dbSize D) else 0) =
          (G D0 D0).re / (2:ℝ) ^ X.card * (if cls X D then wt ((2:ℝ)^n / t) R D else 0) := by
        intro D; split_ifs with h
        · rw [diag_symm G hsym h hD0, dbSize, h.2]; ring
        · simp
      have e2 : ∀ D, (if cls X D then (G D D).re else 0) =
          (G D0 D0).re * (if cls X D then (1:ℝ) else 0) := by
        intro D; split_ifs with h
        · rw [diag_symm G hsym h hD0, mul_one]
        · simp
      simp_rw [e1, e2]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hc := count_bound ((2:ℝ)^n / t) t R rfl (by exact_mod_cast ht1) htN hR X hX
      have hq := diag_re_nonneg G hG D0
      calc (G D0 D0).re / (2:ℝ) ^ X.card * ∑ D, (if cls X D then wt ((2:ℝ)^n / t) R D else 0)
          ≤ (G D0 D0).re / (2:ℝ) ^ X.card * ((2:ℝ) ^ X.card * ∑ D, (if cls X D then (1:ℝ) else 0)) := by
            apply mul_le_mul_of_nonneg_left hc (by positivity)
        _ = _ := by field_simp
    · push Not at hne
      apply le_of_eq; apply Finset.sum_congr rfl; intro D _; simp [hne D]
  · push Not at hX
    apply le_of_eq; apply Finset.sum_congr rfl; intro D _
    split_ifs with h
    · have : t < dbSize D := by
        rw [dbSize, h.2]; exact_mod_cast hX
      rw [diag_zero_of_large G hsupp D this]; simp
    · rfl

lemma sum_cf_split (g : Database n → ℝ) :
    (∑ D, open Classical in if CollisionFree D then g D else 0) =
      ∑ X : Finset (Input n), ∑ D, (open Classical in if cls X D then g D else 0) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro D _
  rw [Finset.sum_eq_single (dbSupport D)]
  · by_cases h : CollisionFree D
    · rw [if_pos h, if_pos ⟨h, rfl⟩]
    · rw [if_neg h, if_neg (fun h' => h h'.1)]
  · intro X _ hX; rw [if_neg (fun h' => hX h'.2.symm)]
  · simp

/-- the exponent used in the Donsker–Varadhan bound -/
def fDV (r : ℝ) (x : Database n × Database n) : ℝ :=
  open Classical in
  if CollisionFree x.2 then Real.logb 2 r * ((dbRange x.2 ∩ dbRange x.1).card : ℝ) - dbSize x.2 else 0

lemma two_rpow_fDV (r : ℝ) (hr : 0 < r) (x : Database n × Database n) :
    (2:ℝ) ^ fDV r x = (open Classical in if CollisionFree x.2 then
      wt r (dbRange x.1) x.2 / (2:ℝ) ^ dbSize x.2 else 1) := by
  classical
  unfold fDV wt
  split_ifs with h
  · rw [Real.rpow_sub (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num)
      (by norm_num) hr, Real.rpow_natCast, Real.rpow_natCast]
  · simp

lemma inner_le_one (G : DBMatrix n) (hG : G.PosSemidef) (htr : G.trace = 1)
    (hsym : MatrixLabelSymmetric G) {t : ℕ} (hsupp : SupportedAt G t) (ht1 : 1 ≤ t)
    (htN : (t:ℝ) ≤ (2:ℝ)^n) (D₁ : Database n) (hD₁ : dbSize D₁ ≤ t) :
    ∑ D, (G D D).re * (2:ℝ) ^ fDV ((2:ℝ)^n / t) (D₁, D) ≤ 1 := by
  classical
  have hr : (0:ℝ) < (2:ℝ)^n / t := by
    have : (0:ℝ) < t := by exact_mod_cast ht1
    positivity
  simp_rw [two_rpow_fDV _ hr]
  have e : ∀ D, (G D D).re * (if CollisionFree (D₁, D).2 then
      wt ((2:ℝ)^n / t) (dbRange (D₁, D).1) (D₁, D).2 / (2:ℝ) ^ dbSize (D₁, D).2 else 1) =
      (if CollisionFree D then (G D D).re * (wt ((2:ℝ)^n / t) (dbRange D₁) D / (2:ℝ) ^ dbSize D) else 0) +
      (if CollisionFree D then 0 else (G D D).re) := by
    intro D; by_cases h : CollisionFree D <;> simp [h]
  simp_rw [e]
  rw [Finset.sum_add_distrib, sum_cf_split]
  have hR : ((dbRange D₁).card : ℝ) ≤ t := by exact_mod_cast (card_dbRange_le D₁).trans hD₁
  have h1 : ∑ X : Finset (Input n), ∑ D, (if cls X D then
      (G D D).re * (wt ((2:ℝ)^n / t) (dbRange D₁) D / (2:ℝ) ^ dbSize D) else 0) ≤
      ∑ X : Finset (Input n), ∑ D, (if cls X D then (G D D).re else 0) :=
    Finset.sum_le_sum (fun X _ => class_bound G hG hsym hsupp ht1 htN (dbRange D₁) hR X)
  rw [← sum_cf_split (fun D => (G D D).re)] at h1
  have h2 : ∑ D, (if CollisionFree D then (G D D).re else 0) +
      ∑ D, (if CollisionFree D then 0 else (G D D).re) = 1 := by
    rw [← Finset.sum_add_distrib, ← sum_diag_re G htr]
    apply Finset.sum_congr rfl; intro D _; split_ifs <;> simp
  linarith

/-- (67), left inequality: `log(N/t) C₊ − C ≤ I(D; D̃)` -/
theorem eq67_lower (G : DBMatrix n) (hG : G.PosSemidef) (htr : G.trace = 1)
    (hsym : MatrixLabelSymmetric G) {t : ℕ} (hsupp : SupportedAt G t) (ht1 : 1 ≤ t)
    (htN : (t:ℝ) ≤ (2:ℝ)^n) :
    Real.logb 2 ((2:ℝ) ^ n / t) * matchedCount G - capacity G ≤ databaseInformation G := by
  classical
  set P := jointLaw G
  have hP := jointLaw_nonneg G
  have h1 := jointLaw_sum G hG htr
  have hpa : ∀ a, pa P a = (G a a).re := pa_jointLaw G hG htr
  have hqb : ∀ b, qb P b = (G b b).re := qb_jointLaw G hG htr
  have hDV := mi_lower P hP h1 (fDV ((2:ℝ)^n / t)) (by
    rw [Fintype.sum_prod_type]
    calc ∑ D₁, ∑ D, pa P (D₁, D).1 * qb P (D₁, D).2 * (2:ℝ) ^ fDV ((2:ℝ)^n / t) (D₁, D)
        ≤ ∑ D₁ : Database n, pa P D₁ := by
          apply Finset.sum_le_sum; intro D₁ _
          simp only [hpa, hqb, mul_assoc, ← Finset.mul_sum]
          by_cases hD : dbSize D₁ ≤ t
          · have := inner_le_one G hG htr hsym hsupp ht1 htN D₁ hD
            have hq := diag_re_nonneg G hG D₁
            calc (G D₁ D₁).re * ∑ D, (G D D).re * (2:ℝ) ^ fDV ((2:ℝ)^n / t) (D₁, D)
                ≤ (G D₁ D₁).re * 1 := mul_le_mul_of_nonneg_left this hq
              _ = _ := mul_one _
          · push Not at hD
            rw [diag_zero_of_large G hsupp D₁ hD]; simp
      _ = 1 := by simp only [hpa]; exact sum_diag_re G htr)
  refine le_of_eq_of_le ?_ hDV
  -- identify `Σ P f`
  unfold matchedCount capacity
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  have hcap : ∑ D : Database n, (if CollisionFree D then (dbSize D : ℝ) * (G D D).re else 0) =
      ∑ D₁ : Database n, ∑ D, P (D₁, D) * (if CollisionFree D then (dbSize D : ℝ) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro D _
    rw [← hqb D, qb, ← Finset.sum_mul]
    split_ifs <;> simp [mul_comm]
  rw [hcap, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro D₁ _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro D _
  simp only [fDV]
  split_ifs <;> ring

end CODInfo


-- ===== from Solutions/COD/Eq71.lean =====

open QAlgorithms
open scoped BigOperators MatrixOrder ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

noncomputable section

namespace CODInfo
open CompressedOracleDuality.LabelSymmetric CODInfra

variable {n : ℕ}

/-- relabelling as an equivalence of databases -/
def relabelEquiv' (σ : Equiv.Perm (Label n)) : Database n ≃ Database n where
  toFun := relabel σ
  invFun := relabel σ⁻¹
  left_inv D := by funext x; simp only [relabel]; cases D x <;> simp
  right_inv D := by funext x; simp only [relabel]; cases D x <;> simp

theorem sqrt_symm' (G : DBMatrix n) (hG : G.PosSemidef) (hs : MatrixLabelSymmetric G) :
    MatrixLabelSymmetric (sqrtGram G) := by
  intro σ D₁ D₂
  set e := relabelEquiv' (n := n) σ
  have hs' : G.submatrix e e = G := by ext a b; exact hs σ a b
  have hS : (0 : DBMatrix n) ≤ CFC.sqrt G := CFC.sqrt_nonneg G
  have hS' : (CFC.sqrt G).PosSemidef := Matrix.nonneg_iff_posSemidef.1 hS
  have h1 : (CFC.sqrt G).submatrix e e * (CFC.sqrt G).submatrix e e = G := by
    rw [Matrix.submatrix_mul_equiv, CFC.sqrt_mul_sqrt_self G (Matrix.nonneg_iff_posSemidef.2 hG), hs']
  have h2 : (0 : DBMatrix n) ≤ (CFC.sqrt G).submatrix e e :=
    Matrix.nonneg_iff_posSemidef.2 ((Matrix.posSemidef_submatrix_equiv e).2 hS')
  have := CFC.sqrt_unique h1 h2
  have h3 := congrFun (congrFun this D₁) D₂
  simp only [sqrtGram]
  rw [h3]; rfl

/-- validity of `√G` read along a row -/
lemma sqrt_row_valid (G : DBMatrix n) (hG : G.PosSemidef) (htr : G.trace = 1) (hv : ValidMatrix G)
    (D₁ E : Database n) (x : Input n) :
    ∑ y : Label n, sqrtGram G D₁ (Function.update E x (some y)) = 0 := by
  have hS := (equation_24 G hG htr).2.2.2 hv
  have := hS (Pi.single D₁ 1) E x
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  have hh : ∀ D, sqrtGram G D₁ D = star (sqrtGram G D D₁) := by
    intro D
    have := congrFun (congrFun (sqrt_herm G) D) D₁
    simp only [Matrix.conjTranspose_apply] at this
    show CFC.sqrt G D₁ D = star (CFC.sqrt G D D₁)
    rw [← this, star_star]
  simp_rw [hh, ← star_sum, this, star_zero]

lemma relabel_fix (σ : Equiv.Perm (Label n)) (D : Database n) (h : ∀ u ∈ dbRange D, σ u = u) :
    relabel σ D = D := by
  funext i; simp only [relabel]
  cases hD : D i with
  | none => rfl
  | some u => simp [h u ((mem_dbRange D u).2 ⟨i, hD⟩)]

lemma sqrt_swap (G : DBMatrix n) (hG : G.PosSemidef) (hsym : MatrixLabelSymmetric G)
    (D₁ E : Database n) (x : Input n) (hEx : E x = none) (v v' : Label n)
    (hv : v ∉ dbRange E ∪ dbRange D₁) (hv' : v' ∉ dbRange E ∪ dbRange D₁) :
    sqrtGram G D₁ (Function.update E x (some v)) = sqrtGram G D₁ (Function.update E x (some v')) := by
  have hS := sqrt_symm' G hG hsym (Equiv.swap v v') D₁ (Function.update E x (some v))
  have hfix : ∀ A : Database n, (∀ u ∈ dbRange A, u ∉ dbRange E ∪ dbRange D₁ → False) → True :=
    fun _ _ => trivial
  have h1 : relabel (Equiv.swap v v') D₁ = D₁ := by
    apply relabel_fix; intro u hu
    apply Equiv.swap_apply_of_ne_of_ne
    · rintro rfl; exact hv (Finset.mem_union_right _ hu)
    · rintro rfl; exact hv' (Finset.mem_union_right _ hu)
  have h2 : relabel (Equiv.swap v v') (Function.update E x (some v)) =
      Function.update E x (some v') := by
    funext i
    by_cases hi : i = x
    · subst hi; simp [relabel]
    · simp only [relabel, Function.update_of_ne hi]
      cases hE : E i with
      | none => rfl
      | some u =>
        have hu : u ∈ dbRange E := (mem_dbRange E u).2 ⟨i, hE⟩
        simp only [Option.map_some, Option.some.injEq]
        apply Equiv.swap_apply_of_ne_of_ne
        · rintro rfl; exact hv (Finset.mem_union_left _ hu)
        · rintro rfl; exact hv' (Finset.mem_union_left _ hu)
  rw [h1, h2] at hS; exact hS.symm

lemma jointLaw_zero_right (G : DBMatrix n) (hG : G.PosSemidef) (htr : G.trace = 1) {t : ℕ}
    (hsupp : SupportedAt G t) (D₁ D : Database n) (hD : t < dbSize D) : jointLaw G (D₁, D) = 0 := by
  have h := qb_jointLaw G hG htr D
  rw [diag_zero_of_large G hsupp D hD, Complex.zero_re] at h
  have hle : jointLaw G (D₁, D) ≤ qb (jointLaw G) D :=
    Finset.single_le_sum (f := fun a => jointLaw G (a, D)) (fun a _ => jointLaw_nonneg G _)
      (Finset.mem_univ D₁)
  linarith [jointLaw_nonneg G (D₁, D)]

lemma jointLaw_zero_left (G : DBMatrix n) (hG : G.PosSemidef) (htr : G.trace = 1) {t : ℕ}
    (hsupp : SupportedAt G t) (D₁ D : Database n) (hD : t < dbSize D₁) : jointLaw G (D₁, D) = 0 := by
  have h := pa_jointLaw G hG htr D₁
  rw [diag_zero_of_large G hsupp D₁ hD, Complex.zero_re] at h
  have hle : jointLaw G (D₁, D) ≤ pa (jointLaw G) D₁ :=
    Finset.single_le_sum (f := fun b => jointLaw G (D₁, b)) (fun b _ => jointLaw_nonneg G _)
      (Finset.mem_univ D)
  linarith [jointLaw_nonneg G (D₁, D)]

lemma dbSize_update_some (E : Database n) (x : Input n) (hx : E x = none) (v : Label n) :
    dbSize (Function.update E x (some v)) = dbSize E + 1 := by
  rw [dbSize, dbSupport_update_some, Finset.card_insert_of_notMem]; rfl
  rw [mem_dbSupport]; simpa using hx

lemma card_union_le_size (E D₁ : Database n) :
    ((dbRange E ∪ dbRange D₁).card : ℝ) ≤ dbSize E + dbSize D₁ := by
  have := (Finset.card_union_le (dbRange E) (dbRange D₁)).trans
    (add_le_add (card_dbRange_le E) (card_dbRange_le D₁))
  exact_mod_cast this

/-- one fibre of the unmatched-label bound: (68)–(70) -/
lemma unmatched_fiber (G : DBMatrix n) (hG : G.PosSemidef) (htr : G.trace = 1) (hv : ValidMatrix G)
    (hsym : MatrixLabelSymmetric G) {t : ℕ} (hsupp : SupportedAt G t) (ht1 : 1 ≤ t)
    (D₁ E : Database n) (x : Input n) (hEx : E x = none) :
    ∑ v, (open Classical in if v ∉ dbRange E ∪ dbRange D₁ then
      jointLaw G (D₁, Function.update E x (some v)) else 0) ≤
      (2 * t - 1) / (2:ℝ)^n * ∑ v, jointLaw G (D₁, Function.update E x (some v)) := by
  classical
  set B := dbRange E ∪ dbRange D₁
  set sv : Label n → ℂ := fun v => sqrtGram G D₁ (Function.update E x (some v))
  have hp : ∀ v, jointLaw G (D₁, Function.update E x (some v)) = ‖sv v‖ ^ 2 := fun v => by
    rw [jointLaw_eq_sq]
  simp_rw [hp]
  set a := ∑ v, (if v ∉ B then ‖sv v‖ ^ 2 else 0)
  set c := ∑ v, (if v ∈ B then ‖sv v‖ ^ 2 else 0)
  have hac : ∑ v, ‖sv v‖ ^ 2 = a + c := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro v _
    by_cases h : v ∈ B <;> simp [h]
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun v _ => by split_ifs <;> positivity)
  have hc0 : 0 ≤ c := Finset.sum_nonneg (fun v _ => by split_ifs <;> positivity)
  have hN : (0:ℝ) < (2:ℝ)^n := by positivity
  -- key inequality `N a ≤ |B| (a + c)`
  have key : (2:ℝ)^n * a ≤ B.card * (a + c) := by
    by_cases hex : ∃ v0, v0 ∉ B
    · obtain ⟨v0, hv0⟩ := hex
      have hconst : ∀ v, v ∉ B → sv v = sv v0 := fun v hvB =>
        sqrt_swap G hG hsym D₁ E x hEx v v0 hvB hv0
      have hsum : ∑ v, sv v = 0 := sqrt_row_valid G hG htr hv D₁ E x
      have hsplit : ∑ v, sv v = ((((2:ℝ)^n - B.card : ℝ)) : ℂ) * sv v0 + ∑ v ∈ B, sv v := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ B)]
        rw [add_comm]; congr 1
        · rw [Finset.sum_congr rfl (fun v hv => hconst v (Finset.mem_filter.1 hv).2),
            Finset.sum_const, nsmul_eq_mul]
          have := card_not_mem B
          rw [Finset.sum_boole] at this
          have h' : (((Finset.univ.filter (fun v : Label n => v ∉ B)).card : ℕ) : ℂ) =
              ((((2:ℝ)^n - B.card : ℝ)) : ℂ) := by exact_mod_cast this
          rw [h']
        · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      have ha : a = ((2:ℝ)^n - B.card) * ‖sv v0‖ ^ 2 := by
        simp only [a]
        rw [Finset.sum_congr rfl (fun v _ => show (if v ∉ B then ‖sv v‖ ^ 2 else 0) =
          (if v ∉ B then 1 else 0) * ‖sv v0‖ ^ 2 by
            by_cases h : v ∈ B <;> simp [h, hconst v]), ← Finset.sum_mul, card_not_mem]
      have hc : c = ∑ v ∈ B, ‖sv v‖ ^ 2 := by
        simp only [c]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hCS : ‖∑ v ∈ B, sv v‖ ^ 2 ≤ B.card * c := by
        rw [hc]
        calc ‖∑ v ∈ B, sv v‖ ^ 2 ≤ (∑ v ∈ B, ‖sv v‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ B.card * ∑ v ∈ B, ‖sv v‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      have hrel : ((((2:ℝ)^n - B.card : ℝ)) : ℂ) * sv v0 = -∑ v ∈ B, sv v := by
        rw [hsum] at hsplit; linear_combination -hsplit
      have hnorm : ((2:ℝ)^n - B.card) ^ 2 * ‖sv v0‖ ^ 2 ≤ B.card * c := by
        have := congrArg (fun z => ‖z‖ ^ 2) hrel
        simp only [norm_neg, norm_mul, mul_pow] at this
        have hsq : ((2:ℝ)^n - B.card) ^ 2 = ‖(((2:ℝ)^n - B.card : ℝ) : ℂ)‖ ^ 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [hsq, this]; exact hCS
      have hBN : (B.card : ℝ) ≤ (2:ℝ)^n := by
        have := Finset.card_le_univ B; rw [card_label] at this; exact_mod_cast this
      rw [ha]
      nlinarith [sq_nonneg ‖sv v0‖, mul_nonneg (sub_nonneg.2 hBN) (sq_nonneg ‖sv v0‖)]
    · push Not at hex
      have : a = 0 := by apply Finset.sum_eq_zero; intro v _; simp [hex v]
      rw [this]; simp only [mul_zero]; positivity
  -- size bound on the fibre
  rw [hac]
  by_cases hz : a + c = 0
  · have : a = 0 := by linarith
    have hc' : c = 0 := by linarith
    rw [this, hc']; simp
  · have hpos : 0 < a + c := lt_of_le_of_ne (by linarith) (Ne.symm hz)
    obtain ⟨v1, hv1⟩ : ∃ v1, jointLaw G (D₁, Function.update E x (some v1)) ≠ 0 := by
      by_contra hcon; push Not at hcon
      apply hz; rw [← hac]; apply Finset.sum_eq_zero; intro v _; rw [← hp]; exact hcon v
    have hD1 : dbSize D₁ ≤ t := by
      by_contra h; push Not at h; exact hv1 (jointLaw_zero_left G hG htr hsupp _ _ h)
    have hE1 : dbSize E + 1 ≤ t := by
      by_contra h; push Not at h
      rw [← dbSize_update_some E x hEx v1] at h
      exact hv1 (jointLaw_zero_right G hG htr hsupp _ _ h)
    have hB : (B.card : ℝ) ≤ 2 * t - 1 := by
      have := card_union_le_size E D₁
      have h1 : (dbSize E : ℝ) + 1 ≤ t := by exact_mod_cast hE1
      have h2 : (dbSize D₁ : ℝ) ≤ t := by exact_mod_cast hD1
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hN]
    nlinarith

lemma card_sdiff_le_cells (D : Database n) (R : Finset (Label n)) :
    ((dbRange D \ R).card : ℝ) ≤ ∑ x, (open Classical in
      if ∃ v, D x = some v ∧ v ∉ R then (1:ℝ) else 0) := by
  classical
  rw [Finset.sum_boole]
  have : dbRange D \ R ⊆ (Finset.univ.filter (fun x => ∃ v, D x = some v ∧ v ∉ R)).image
      (fun x => (D x).getD 0) := by
    intro u hu
    rw [Finset.mem_sdiff, mem_dbRange] at hu
    obtain ⟨⟨x, hx⟩, huR⟩ := hu
    rw [Finset.mem_image]
    exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, u, hx, huR⟩, by rw [hx]; rfl⟩
  exact_mod_cast (Finset.card_le_card this).trans Finset.card_image_le

lemma sum_cells_eq_size (D : Database n) :
    ∑ x, (if D x ≠ none then (1:ℝ) else 0) = dbSize D := by
  classical
  rw [Finset.sum_boole, dbSize, dbSupport]

/-- (71), first inequality -/
theorem eq71_bound (G : DBMatrix n) (hG : G.PosSemidef) (htr : G.trace = 1) (hv : ValidMatrix G)
    (hsym : MatrixLabelSymmetric G) {t : ℕ} (hsupp : SupportedAt G t) :
    unmatchedCount G ≤ (t : ℝ) * (2 * (t : ℝ) - 1) / (2 : ℝ) ^ n := by
  classical
  have hP := jointLaw_nonneg G
  have hN : (0:ℝ) < (2:ℝ)^n := by positivity
  unfold unmatchedCount
  rcases Nat.eq_zero_or_pos t with ht0 | ht1
  · subst ht0
    simp only [Nat.cast_zero, zero_mul, zero_div]
    apply le_of_eq; apply Finset.sum_eq_zero; intro D₁ _; apply Finset.sum_eq_zero; intro D _
    by_cases hD : 0 < dbSize D
    · rw [jointLaw_zero_right G hG htr hsupp D₁ D hD, zero_mul]
    · have hD0 : dbSize D = 0 := by omega
      have : dbRange D = ∅ := by
        have := card_dbRange_le D; rw [hD0] at this
        exact Finset.card_eq_zero.1 (by omega)
      simp [this]
  -- step (a)–(b): reduce to fibres
  have hfib : ∀ D₁ : Database n, ∑ D, jointLaw G (D₁, D) * (if CollisionFree D then
      ((dbRange D \ dbRange D₁).card : ℝ) else 0) ≤
      (2 * t - 1) / (2:ℝ)^n * ∑ D, (dbSize D : ℝ) * jointLaw G (D₁, D) := by
    intro D₁
    have h1 : ∀ D, jointLaw G (D₁, D) * (if CollisionFree D then
        ((dbRange D \ dbRange D₁).card : ℝ) else 0) ≤ ∑ x, (if CollisionFree D ∧
          ∃ v, D x = some v ∧ v ∉ dbRange D₁ then jointLaw G (D₁, D) else 0) := by
      intro D
      split_ifs with hcf
      · have := card_sdiff_le_cells D (dbRange D₁)
        calc jointLaw G (D₁, D) * ((dbRange D \ dbRange D₁).card : ℝ)
            ≤ jointLaw G (D₁, D) * ∑ x, (if ∃ v, D x = some v ∧ v ∉ dbRange D₁ then (1:ℝ) else 0) :=
              mul_le_mul_of_nonneg_left this (hP _)
          _ = _ := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
              by_cases h : ∃ v, D x = some v ∧ v ∉ dbRange D₁
              · rw [if_pos h, if_pos ⟨hcf, h⟩, mul_one]
              · rw [if_neg h, if_neg (fun h' => h h'.2), mul_zero]
      · rw [mul_zero]; apply Finset.sum_nonneg; intro x _; split_ifs <;> simp_all
    refine (Finset.sum_le_sum (fun D _ => h1 D)).trans ?_
    rw [Finset.sum_comm]
    -- per cell `x`
    have h2 : ∀ x : Input n, ∑ D, (if CollisionFree D ∧ ∃ v, D x = some v ∧ v ∉ dbRange D₁ then
        jointLaw G (D₁, D) else 0) ≤ (2 * t - 1) / (2:ℝ)^n *
          ∑ D, (if D x ≠ none then jointLaw G (D₁, D) else 0) := by
      intro x
      rw [sum_update_split x, sum_update_split x (fun D => if D x ≠ none then jointLaw G (D₁, D) else 0),
        Finset.mul_sum]
      apply Finset.sum_le_sum; intro E _
      by_cases hEx : E x = none
      · rw [if_pos hEx, if_pos hEx, Fintype.sum_option, Fintype.sum_option]
        have n1 : (if CollisionFree (Function.update E x none) ∧ ∃ v, Function.update E x none x = some v ∧
            v ∉ dbRange D₁ then jointLaw G (D₁, Function.update E x none) else 0) = 0 := by
          rw [if_neg]; rintro ⟨_, w, hw, _⟩; simp at hw
        have n2 : (if Function.update E x none x ≠ none then jointLaw G (D₁, Function.update E x none)
            else 0) = 0 := by simp
        have s2 : ∀ v, (if Function.update E x (some v) x ≠ none then
            jointLaw G (D₁, Function.update E x (some v)) else 0) =
            jointLaw G (D₁, Function.update E x (some v)) := fun v => by simp
        have s1 : ∀ v, (if CollisionFree (Function.update E x (some v)) ∧ ∃ w,
            Function.update E x (some v) x = some w ∧ w ∉ dbRange D₁ then
            jointLaw G (D₁, Function.update E x (some v)) else 0) ≤
            (if v ∉ dbRange E ∪ dbRange D₁ then jointLaw G (D₁, Function.update E x (some v)) else 0) := by
          intro v
          by_cases hc : CollisionFree (Function.update E x (some v)) ∧ ∃ w,
              Function.update E x (some v) x = some w ∧ w ∉ dbRange D₁
          · obtain ⟨hcf, w, hw, hwD⟩ := hc
            simp only [Function.update_self, Option.some.injEq] at hw
            subst hw
            have hEcf : CollisionFree E := by
              by_contra h; exact not_cf_update_of_not_cf E x hEx h (some v) hcf
            have hvE := (cf_update_iff E x hEx hEcf v).1 hcf
            rw [if_pos ⟨hcf, v, by simp, hwD⟩, if_pos (by rw [Finset.mem_union]; tauto)]
          · rw [if_neg hc]; split_ifs <;> simp [hP]
        have h4 := unmatched_fiber G hG htr hv hsym hsupp ht1 D₁ E x hEx
        rw [n1, n2, zero_add, zero_add, Finset.sum_congr rfl (fun v _ => s2 v)]
        exact (Finset.sum_le_sum (fun v _ => s1 v)).trans h4
      · simp [hEx]
    refine (Finset.sum_le_sum (fun x _ => h2 x)).trans ?_
    rw [← Finset.mul_sum]
    apply le_of_eq; congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro D _
    rw [← sum_cells_eq_size D, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x _
    split_ifs <;> simp
  -- step (e)–(f)
  have ht1' : (1:ℝ) ≤ t := by exact_mod_cast ht1
  have hcoef : 0 ≤ (2 * (t:ℝ) - 1) / (2:ℝ)^n := by
    apply div_nonneg _ hN.le; linarith
  calc ∑ D₁, ∑ D, jointLaw G (D₁, D) * (if CollisionFree D then
        ((dbRange D \ dbRange D₁).card : ℝ) else 0)
      ≤ ∑ D₁ : Database n, (2 * t - 1) / (2:ℝ)^n * ∑ D, (dbSize D : ℝ) * jointLaw G (D₁, D) :=
        Finset.sum_le_sum (fun D₁ _ => hfib D₁)
    _ ≤ ∑ D₁ : Database n, (2 * t - 1) / (2:ℝ)^n * ∑ D, (t : ℝ) * jointLaw G (D₁, D) := by
        apply Finset.sum_le_sum; intro D₁ _
        apply mul_le_mul_of_nonneg_left _ hcoef
        apply Finset.sum_le_sum; intro D _
        by_cases hD : t < dbSize D
        · rw [jointLaw_zero_right G hG htr hsupp D₁ D hD]; simp
        · push Not at hD
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (hP _)
    _ = (t : ℝ) * (2 * (t : ℝ) - 1) / (2 : ℝ) ^ n := by
        simp only [← Finset.mul_sum]
        rw [← Fintype.sum_prod_type', jointLaw_sum G hG htr]; ring

end CODInfo


-- ===== from Solutions/COD/L44.lean =====

open QAlgorithms
open scoped BigOperators MatrixOrder ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

noncomputable section

namespace CODInfo
open CompressedOracleDuality.LabelSymmetric CODInfra

variable {n : ℕ}

lemma capacity_le_t (G : DBMatrix n) (hG : G.PosSemidef) (htr : G.trace = 1) {t : ℕ}
    (hsupp : SupportedAt G t) : capacity G ≤ t := by
  classical
  unfold capacity
  calc ∑ D, (if CollisionFree D then (dbSize D : ℝ) * (G D D).re else 0)
      ≤ ∑ D, (t : ℝ) * (G D D).re := by
        apply Finset.sum_le_sum; intro D _
        have hq := diag_re_nonneg G hG D
        split_ifs
        · by_cases hD : t < dbSize D
          · rw [diag_zero_of_large G hsupp D hD]; simp
          · push Not at hD; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) hq
        · positivity
    _ = t := by rw [← Finset.mul_sum, sum_diag_re G htr, mul_one]

lemma capacity_split (G : DBMatrix n) (hG : G.PosSemidef) (htr : G.trace = 1) :
    capacity G = matchedCount G + unmatchedCount G := by
  classical
  unfold capacity matchedCount unmatchedCount
  rw [← Finset.sum_add_distrib]
  conv_rhs => arg 2; ext x; rw [← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro D _
  split_ifs with hcf
  · rw [← qb_jointLaw G hG htr D, qb, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro D₁ _
    rw [← mul_add, ← card_dbRange_cf D hcf, mul_comm]
    congr 1
    have := Finset.card_inter_add_card_sdiff (dbRange D) (dbRange D₁)
    exact_mod_cast this.symm
  · simp

lemma matched_nonneg (G : DBMatrix n) : 0 ≤ matchedCount G := by
  classical
  unfold matchedCount
  apply Finset.sum_nonneg; intro _ _; apply Finset.sum_nonneg; intro _ _
  apply mul_nonneg (jointLaw_nonneg G _); split_ifs <;> positivity

lemma logb_two_pow (n : ℕ) : Real.logb 2 ((2:ℝ) ^ n) = n := by
  rw [Real.logb_pow]; simp

theorem lemma_4_4_proof {t : ℕ} (G : DBMatrix n) (hn : 6 ≤ n)
    (ht : t ^ 2 ≤ 2 ^ n) (hG : G.PosSemidef) (htr : G.trace = 1)
    (hvalid : ValidMatrix G) (hsym : MatrixLabelSymmetric G) (hsupp : SupportedAt G t) :
    capacity G ≤ min (t : ℝ)
      (4 * Real.logb 2 G.rank / Real.logb 2 ((2 : ℝ) ^ n) + 8 * (t : ℝ) ^ 2 / (2 : ℝ) ^ n) ∧
    (∀ S : ℕ, n ≤ S → G.rank ≤ 2 ^ S →
      capacity G ≤ min (t : ℝ) (12 * (S : ℝ) / Real.logb 2 ((2 : ℝ) ^ n))) := by
  rw [logb_two_pow]
  have hnr : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0:ℝ) < (2:ℝ)^n := by positivity
  have hCt := capacity_le_t G hG htr hsupp
  have hLr : 0 ≤ Real.logb 2 G.rank :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast rank_pos_of_trace G htr)
  have hC0 : 0 ≤ capacity G := by
    unfold capacity; apply Finset.sum_nonneg; intro D _
    split_ifs
    · exact mul_nonneg (by positivity) (diag_re_nonneg G hG D)
    · rfl
  have ht2 : (t:ℝ) ^ 2 ≤ (2:ℝ)^n := by exact_mod_cast ht
  -- the main estimate
  have hmain : capacity G ≤ 4 * Real.logb 2 G.rank / n + 8 * (t:ℝ) ^ 2 / (2:ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos t with h0 | ht1
    · subst h0
      have : capacity G ≤ 0 := by simpa using hCt
      have : 0 ≤ 4 * Real.logb 2 G.rank / n := by positivity
      simp; linarith
    · have ht1r : (1:ℝ) ≤ t := by exact_mod_cast ht1
      have htN : (t:ℝ) ≤ (2:ℝ)^n := by nlinarith
      have h67 := eq67_lower G hG htr hsym hsupp ht1 htN
      have hI := info_le_log_rank G hG htr
      have h71 := eq71_bound G hG htr hvalid hsym hsupp
      have hsplit := capacity_split G hG htr
      have hm0 := matched_nonneg G
      -- `log₂(N/t) ≥ n/2`
      have hlog : (n : ℝ) / 2 ≤ Real.logb 2 ((2:ℝ)^n / t) := by
        rw [Real.logb_div hN.ne' (by positivity), logb_two_pow]
        have : 2 * Real.logb 2 t ≤ n := by
          have h1 : Real.logb 2 ((t:ℝ)^2) ≤ Real.logb 2 ((2:ℝ)^n) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) ht2
          rw [Real.logb_pow, logb_two_pow] at h1; push_cast at h1; linarith
        linarith
      have hA : (n:ℝ) / 2 * matchedCount G ≤ Real.logb 2 G.rank + capacity G := by
        have := mul_le_mul_of_nonneg_right hlog hm0
        linarith
      have hU : unmatchedCount G ≤ 2 * (t:ℝ) ^ 2 / (2:ℝ)^n := by
        refine h71.trans ?_
        apply div_le_div_of_nonneg_right _ hN.le; nlinarith
      -- algebra: C (n/2 - 1) ≤ Lr + (n/2) C₋
      set C := capacity G
      set Lr := Real.logb 2 G.rank
      have hkey : C * ((n:ℝ) - 2) ≤ 2 * Lr + n * unmatchedCount G := by
        have e1 : (n:ℝ)/2 * matchedCount G = (n:ℝ)/2 * C - (n:ℝ)/2 * unmatchedCount G := by
          rw [hsplit]; ring
        have e2 : C * ((n:ℝ) - 2) = 2 * ((n:ℝ)/2 * C) - 2 * C := by ring
        have e3 : (n:ℝ) * unmatchedCount G = 2 * ((n:ℝ)/2 * unmatchedCount G) := by ring
        linarith
      have hn2 : (0:ℝ) < n - 2 := by linarith
      have hC : C ≤ (2 * Lr + n * unmatchedCount G) / (n - 2) := by
        rw [le_div_iff₀ hn2]; linarith
      have hU0 : 0 ≤ unmatchedCount G := by
        unfold unmatchedCount
        apply Finset.sum_nonneg; intro _ _; apply Finset.sum_nonneg; intro _ _
        apply mul_nonneg (jointLaw_nonneg G _); split_ifs <;> positivity
      have hfrac : (2 * Lr + n * unmatchedCount G) / (n - 2) ≤
          3 * Lr / n + 3 / 2 * unmatchedCount G := by
        rw [div_le_iff₀ hn2]
        have hnpos : (0:ℝ) < n := by linarith
        have hA1 : 2 * Lr ≤ 3 * Lr / n * (n - 2) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hnpos]; nlinarith
        have hA2 : (n:ℝ) * unmatchedCount G ≤ 3 / 2 * unmatchedCount G * (n - 2) := by nlinarith
        rw [add_mul]; linarith
      have hfin : 3 * Lr / n + 3 / 2 * unmatchedCount G ≤ 4 * Lr / n + 8 * (t:ℝ) ^ 2 / (2:ℝ)^n := by
        have h1 : 3 * Lr / n ≤ 4 * Lr / n := by
          apply div_le_div_of_nonneg_right _ (by linarith); linarith
        have h2 : 3 / 2 * unmatchedCount G ≤ 8 * (t:ℝ) ^ 2 / (2:ℝ)^n := by
          have : 3 / 2 * (2 * (t:ℝ) ^ 2 / (2:ℝ)^n) ≤ 8 * (t:ℝ) ^ 2 / (2:ℝ)^n := by
            rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hN.le; nlinarith
          linarith
        linarith
      linarith
  refine ⟨le_min hCt hmain, ?_⟩
  intro S hS hrank
  refine le_min hCt (hmain.trans ?_)
  have hSr : (n:ℝ) ≤ S := by exact_mod_cast hS
  have hnpos : (0:ℝ) < n := by linarith
  have hLS : Real.logb 2 G.rank ≤ S := by
    have h1 : (0:ℝ) < G.rank := by exact_mod_cast rank_pos_of_trace G htr
    have h2 : (G.rank : ℝ) ≤ (2:ℝ) ^ S := by exact_mod_cast hrank
    calc Real.logb 2 G.rank ≤ Real.logb 2 ((2:ℝ) ^ S) := Real.logb_le_logb_of_le (by norm_num) h1 h2
      _ = S := logb_two_pow S
  have h1 : 4 * Real.logb 2 G.rank / n ≤ 4 * S / n := by
    apply div_le_div_of_nonneg_right _ hnpos.le; linarith
  have h2 : 8 * (t:ℝ) ^ 2 / (2:ℝ) ^ n ≤ 8 * S / n := by
    have : 8 * (t:ℝ) ^ 2 / (2:ℝ) ^ n ≤ 8 := by rw [div_le_iff₀ hN]; linarith
    have : (8:ℝ) ≤ 8 * S / n := by rw [le_div_iff₀ hnpos]; linarith
    linarith
  have e : 12 * (S:ℝ) / n = 4 * S / n + 8 * S / n := by ring
  linarith

end CODInfo


end

open QAlgorithms CompressedOracleDuality.LabelSymmetric
open scoped BigOperators MatrixOrder ComplexOrder

theorem solution {n t : ℕ} (G : DBMatrix n) (hn : 6 ≤ n)
    (ht : t ^ 2 ≤ 2 ^ n) (hG : G.PosSemidef) (htr : G.trace = 1)
    (hvalid : ValidMatrix G) (hsym : MatrixLabelSymmetric G) (hsupp : SupportedAt G t) :
    capacity G ≤ min (t : ℝ)
      (4 * Real.logb 2 G.rank / Real.logb 2 ((2 : ℝ) ^ n) + 8 * (t : ℝ) ^ 2 / (2 : ℝ) ^ n) ∧
    (∀ S : ℕ, n ≤ S → G.rank ≤ 2 ^ S →
      capacity G ≤ min (t : ℝ) (12 * (S : ℝ) / Real.logb 2 ((2 : ℝ) ^ n))) :=
  CODInfo.lemma_4_4_proof G hn ht hG htr hvalid hsym hsupp
