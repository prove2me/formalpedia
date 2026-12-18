-- Prove2me | solution 1 for ConstTimeSurgeryHGP.proposition_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:25:23.428705+00:00
-- url     : https://prove2.me/submissions/e21ed163-3b60-4008-89ee-9a83b7138a3a

import Definitions.hex_7c.hex_36.Def_ConstTimeSurgeryHGP_Toric

open ConstTimeSurgeryHGP
open scoped Kronecker

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Prop9Aux

open BasedComplex

/-- Over a field, a vector orthogonal to `ker A` lies in the range of `Aᵀ`. -/
lemma mem_range_transpose {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n (ZMod 2)) (v : n → ZMod 2) (hv : ∀ w, A.mulVec w = 0 → v ⬝ᵥ w = 0) :
    ∃ u : m → ZMod 2, v = A.transpose.mulVec u := by
  have hmem : dotProductEquiv (ZMod 2) n v ∈
      (LinearMap.ker (Matrix.mulVecLin A)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    simp [hv w hw]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨ψ, hψ⟩ := hmem
  refine ⟨(dotProductEquiv (ZMod 2) m).symm ψ, ?_⟩
  set u := (dotProductEquiv (ZMod 2) m).symm ψ with hu
  have hψu : ψ = dotProductEquiv (ZMod 2) m u := by rw [hu, LinearEquiv.apply_symm_apply]
  have key : ∀ w, u ⬝ᵥ A.mulVec w = v ⬝ᵥ w := by
    intro w
    have := congrArg (fun φ : Module.Dual (ZMod 2) (n → ZMod 2) => φ w) hψ
    simp only [LinearMap.dualMap_apply, Matrix.mulVecLin_apply, hψu] at this
    simpa using this
  funext j
  have := key (Pi.single j 1)
  rw [Matrix.dotProduct_mulVec, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
  rw [Matrix.mulVec_transpose]
  exact this.symm

lemma kron_bd_apply {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α (ZMod 2)) (B : Matrix β β (ZMod 2)) (u u' : α) (v v' : β) :
    (A ⊗ₖ (1 : Matrix β β (ZMod 2)) + (1 : Matrix α α (ZMod 2)) ⊗ₖ B) (u, v) (u', v') =
      A u u' * (if v = v' then 1 else 0) + (if u = u' then 1 else 0) * B v v' := by
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma kron_bdT_mulVec {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α (ZMod 2)) (B : Matrix β β (ZMod 2)) (x : α × β → ZMod 2) (u : α) (v : β) :
    (A ⊗ₖ (1 : Matrix β β (ZMod 2)) + (1 : Matrix α α (ZMod 2)) ⊗ₖ B).transpose.mulVec x (u, v) =
      A.transpose.mulVec (fun u' => x (u', v)) u + B.transpose.mulVec (fun v' => x (u, v')) v := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]
  simp only [kron_bd_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun u' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'
      simp [hu']
    · simp

lemma kron_bd_mulVec {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α (ZMod 2)) (B : Matrix β β (ZMod 2)) (x : α × β → ZMod 2) (u : α) (v : β) :
    (A ⊗ₖ (1 : Matrix β β (ZMod 2)) + (1 : Matrix α α (ZMod 2)) ⊗ₖ B).mulVec x (u, v) =
      A.mulVec (fun u' => x (u', v)) u + B.mulVec (fun v' => x (u, v')) v := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [kron_bd_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun u' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'
      simp [Ne.symm hu']
    · simp

/-- The coboundary of the tensor product acts factorwise. -/
lemma sum_tensor' {G D : BasedComplex} {M : Type} [AddCommMonoid M] (f : (tensor G D).Cell → M) :
    ∑ p, f p = ∑ u : G.Cell, ∑ v : D.Cell, f (u, v) :=
  Fintype.sum_prod_type f

lemma tensor_bdT_mulVec {G D : BasedComplex} (x : (tensor G D).Cell → ZMod 2) (u : G.Cell)
    (v : D.Cell) :
    (tensor G D).bd.transpose.mulVec x (u, v) =
      G.bd.transpose.mulVec (fun u' => x (u', v)) u +
        D.bd.transpose.mulVec (fun v' => x (u, v')) v :=
  kron_bdT_mulVec G.bd D.bd x u v

/-- The boundary of the tensor product acts factorwise. -/
lemma tensor_bd_mulVec {G D : BasedComplex} (x : (tensor G D).Cell → ZMod 2) (u : G.Cell)
    (v : D.Cell) :
    (tensor G D).bd.mulVec x (u, v) =
      G.bd.mulVec (fun u' => x (u', v)) u + D.bd.mulVec (fun v' => x (u, v')) v :=
  kron_bd_mulVec G.bd D.bd x u v

lemma wt_eq_sum {X : Type} [Fintype X] (x : X → ZMod 2) :
    wt x = ∑ a, if x a ≠ 0 then 1 else 0 := by
  unfold wt; rw [Finset.card_filter]

lemma zmod2_add_eq_zero' (a : ZMod 2) (h : a + 1 = 0) : a = 1 := by
  revert a h; decide

lemma zmod2_eq_one (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  revert x hx; decide

lemma two_add_self {X : Type} (u : X → ZMod 2) : u + u = 0 := by
  funext p; exact CharTwo.add_self_eq_zero (u p)

/-- A chain orthogonal to all cycles of its degree is a coboundary of a chain one degree lower. -/
lemma exists_coboundary (G : BasedComplex) (k : ℤ) (z : G.Cell → ZMod 2) (hz : G.IsChain k z)
    (horth : ∀ w, G.IsChain k w → G.bd.mulVec w = 0 → z ⬝ᵥ w = 0) :
    ∃ α, G.IsChain (k - 1) α ∧ z = G.bd.transpose.mulVec α := by
  classical
  obtain ⟨u, hu⟩ := mem_range_transpose G.bd z (by
    intro w hw
    let wk : G.Cell → ZMod 2 := fun e => if G.deg e = k then w e else 0
    have hwk : G.IsChain k wk := by
      intro e he
      by_contra h
      exact he (if_neg h)
    have hbwk : G.bd.mulVec wk = 0 := by
      funext e'
      have h0 := congrFun hw e'
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
      by_cases he' : G.deg e' + 1 = k
      · rw [← h0]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hbe : G.bd e' e = 0
        · simp [hbe]
        · have := G.bd_deg e' e hbe
          simp only [wk, if_pos (by omega : G.deg e = k)]
      · refine Finset.sum_eq_zero fun e _ => ?_
        by_cases hbe : G.bd e' e = 0
        · simp [hbe]
        · have := G.bd_deg e' e hbe
          simp only [wk, if_neg (by omega : ¬ G.deg e = k), mul_zero]
    have hzw : z ⬝ᵥ w = z ⬝ᵥ wk := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : G.deg e = k
      · simp [wk, he]
      · have : z e = 0 := by by_contra h; exact he (hz e h)
        simp [this]
    rw [hzw]
    exact horth wk hwk hbwk)
  let α : G.Cell → ZMod 2 := fun e => if G.deg e = k - 1 then u e else 0
  refine ⟨α, ?_, ?_⟩
  · intro e he
    by_contra h
    exact he (if_neg h)
  · funext e
    rw [hu]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    by_cases he : G.deg e = k
    · refine Finset.sum_congr rfl fun e' _ => ?_
      by_cases hbe : G.bd e' e = 0
      · simp [hbe]
      · have := G.bd_deg e' e hbe
        simp only [α, if_pos (by omega : G.deg e' = k - 1)]
    · have h1 : (∑ e', G.bd e' e * α e') = 0 := by
        refine Finset.sum_eq_zero fun e' _ => ?_
        by_cases hbe : G.bd e' e = 0
        · simp [hbe]
        · have := G.bd_deg e' e hbe
          simp only [α, if_neg (by omega : ¬ G.deg e' = k - 1), mul_zero]
      rw [h1]
      have hze : z e = 0 := by by_contra h; exact he (hz e h)
      rw [← hze, hu]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

lemma zmod2_add_eq_zero : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

lemma chain_add {X : BasedComplex} {k : ℤ} {u v : X.Cell → ZMod 2} (hu : X.IsChain k u)
    (hv : X.IsChain k v) : X.IsChain k (u + v) := by
  intro p hp
  by_cases h : u p = 0
  · have : v p ≠ 0 := by simpa [h] using hp
    exact hv p this
  · exact hu p h

lemma coboundary_chain (X : BasedComplex) (k : ℤ) (y : X.Cell → ZMod 2) (hy : X.IsChain k y) :
    X.IsChain (k + 1) (X.bd.transpose.mulVec y) := by
  intro e he
  obtain ⟨e', _, he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have h1 : X.bd e' e ≠ 0 := left_ne_zero_of_mul he'
  have h2 : y e' ≠ 0 := right_ne_zero_of_mul he'
  have := X.bd_deg e' e h1
  rw [hy e' h2] at this
  omega

lemma bdT_bdT (X : BasedComplex) (y : X.Cell → ZMod 2) :
    X.bd.transpose.mulVec (X.bd.transpose.mulVec y) = 0 := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, X.bd_sq, Matrix.transpose_zero,
    Matrix.zero_mulVec]

lemma cone_bdT_mulVec {A C : BasedComplex} (f : ChainMap A C) (α : A.Cell → ZMod 2)
    (β : C.Cell → ZMod 2) :
    (cone f).bd.transpose.mulVec (Sum.elim α β : (cone f).Cell → ZMod 2) =
      (Sum.elim (A.bd.transpose.mulVec α + f.mat.transpose.mulVec β) (C.bd.transpose.mulVec β) :
        (cone f).Cell → ZMod 2) := by
  show (Matrix.fromBlocks A.bd 0 f.mat C.bd).transpose.mulVec (Sum.elim α β) = _
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.transpose_zero, Matrix.zero_mulVec, zero_add]

lemma kron_one_transpose_mulVec {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype γ] (A : Matrix γ α (ZMod 2)) (x : γ × β → ZMod 2) (u : α) (v : β) :
    (A ⊗ₖ (1 : Matrix β β (ZMod 2))).transpose.mulVec x (u, v) =
      A.transpose.mulVec (fun q => x (q, v)) u := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma tensorId_matT_mulVec {A C D : BasedComplex} (f : ChainMap A C)
    (x : (tensor C D).Cell → ZMod 2) (u : A.Cell) (v : D.Cell) :
    (f.tensorId D).mat.transpose.mulVec x (u, v) = f.mat.transpose.mulVec (fun q => x (q, v)) u :=
  kron_one_transpose_mulVec f.mat x u v

/-- The column sums of the cyclic repetition check matrix vanish. -/
lemma cycMat_col_sum {d : ℕ} (j : Fin d) : ∑ k, cycMat d k j = 0 := by
  simp only [cycMat, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact CharTwo.add_self_eq_zero 1

/-- The row sums of the cyclic repetition check matrix vanish. -/
lemma cycMat_row_sum {d : ℕ} (k : Fin d) : ∑ j, cycMat d k j = 0 := by
  simp only [cycMat, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have : (∑ j : Fin d, if k = finRotate d j then (1 : ZMod 2) else 0) = 1 := by
    rw [Finset.sum_eq_single ((finRotate d).symm k)]
    · rw [Equiv.apply_symm_apply, if_pos rfl]
    · intro j _ hj
      rw [if_neg]
      intro hk
      apply hj
      rw [hk, Equiv.symm_apply_apply]
    · simp
  rw [this]
  exact CharTwo.add_self_eq_zero 1

lemma toric_bd_apply {M d : ℕ} (p q : (toricCopies M d).Cell) :
    (toricCopies M d).bd p q =
      Matrix.fromBlocks 0 0 ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ cycMat d) 0 p q := rfl

lemma cyc_bd_apply {d : ℕ} (p q : (cycComplex d).Cell) :
    (cycComplex d).bd p q = Matrix.fromBlocks 0 0 (cycMat d) 0 p q := rfl

lemma mulVec_mul_const {α β : Type} [Fintype β] (A : Matrix α β (ZMod 2)) (x : β → ZMod 2)
    (c : ZMod 2) : A.mulVec (fun i => x i * c) = fun k => A.mulVec x k * c := by
  funext k; simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

lemma mulVec_const_mul {α β : Type} [Fintype β] (A : Matrix α β (ZMod 2)) (x : β → ZMod 2)
    (c : ZMod 2) : A.mulVec (fun i => c * x i) = fun k => c * A.mulVec x k := by
  funext k; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sum_cone' {A C : BasedComplex} (f : ChainMap A C) {N : Type} [AddCommMonoid N]
    (F : (cone f).Cell → N) :
    ∑ p, F p = ∑ x : A.Cell, F (Sum.inl x) + ∑ x : C.Cell, F (Sum.inr x) :=
  Fintype.sum_sum_type F

lemma sum_toric' {M d : ℕ} {N : Type} [AddCommMonoid N] (F : (toricCopies M d).Cell → N) :
    ∑ p, F p = ∑ x : Fin M × Fin d, F (Sum.inl x) + ∑ x : Fin M × Fin d, F (Sum.inr x) :=
  Fintype.sum_sum_type F

lemma sum_cyc' {d : ℕ} {N : Type} [AddCommMonoid N] (F : (cycComplex d).Cell → N) :
    ∑ p, F p = ∑ x : Fin d, F (Sum.inl x) + ∑ x : Fin d, F (Sum.inr x) :=
  Fintype.sum_sum_type F

/-- The all-ones check vector of copy `m` is a cocycle of `C′•` (standard form). -/
lemma toric_onesT {M d : ℕ} (m : Fin M) :
    (Matrix.fromBlocks (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))
      (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))
      ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ cycMat d)
      (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))).transpose.mulVec
      (Sum.elim 0 (fun p : Fin M × Fin d => if p.1 = m then 1 else 0)) = 0 := by
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
  simp only [Matrix.transpose_zero, Matrix.zero_mulVec, zero_add, add_zero, Matrix.mulVec_zero,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hH : ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ cycMat d).transpose.mulVec
      (fun p : Fin M × Fin d => if p.1 = m then 1 else 0) = 0 := by
    funext q
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Pi.zero_apply]
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single q.1]
    · by_cases hq : q.1 = m
      · simp only [if_pos rfl, if_pos hq]
        exact cycMat_col_sum q.2
      · simp [hq]
    · intro m' _ hm'
      simp [hm']
    · simp
  rw [hH]
  exact Sum.elim_zero_zero

/-- A bit of the cyclic repetition complex is a cocycle (standard form). -/
lemma cyc_bitT {d : ℕ} (j : Fin d) :
    (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) (ZMod 2)) (0 : Matrix (Fin d) (Fin d) (ZMod 2))
      (cycMat d) (0 : Matrix (Fin d) (Fin d) (ZMod 2))).transpose.mulVec
      (fun v : Fin d ⊕ Fin d => if v = Sum.inl j then 1 else 0) = 0 := by
  have e : (fun v : Fin d ⊕ Fin d => if v = Sum.inl j then (1 : ZMod 2) else 0) =
      Sum.elim (fun i => if i = j then 1 else 0) 0 := by
    funext v; cases v <;> simp
  rw [e, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
  simp only [Matrix.transpose_zero, Matrix.zero_mulVec, zero_add, add_zero, Matrix.mulVec_zero,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact Sum.elim_zero_zero

lemma cyc_bitT' {d : ℕ} (j : Fin d) :
    (cycComplex d).bd.transpose.mulVec
      (Sum.elim (fun i => if i = j then 1 else 0) 0 : Fin d ⊕ Fin d → ZMod 2) = 0 := by
  show (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) (ZMod 2))
      (0 : Matrix (Fin d) (Fin d) (ZMod 2)) (cycMat d)
      (0 : Matrix (Fin d) (Fin d) (ZMod 2))).transpose.mulVec
      (Sum.elim (fun i => if i = j then 1 else 0) 0) = 0
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
  simp only [Matrix.transpose_zero, Matrix.zero_mulVec, zero_add, add_zero, Matrix.mulVec_zero,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact Sum.elim_zero_zero

/-- Bits of `C′•` have zero coboundary (standard form). -/
lemma toric_bitT {M d : ℕ} (u : Fin M × Fin d → ZMod 2) :
    (Matrix.fromBlocks (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))
      (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))
      ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ cycMat d)
      (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))).transpose.mulVec
      (Sum.elim u 0) = 0 := by
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
  simp only [Matrix.transpose_zero, Matrix.zero_mulVec, zero_add, add_zero, Matrix.mulVec_zero,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact Sum.elim_zero_zero

/-- The all-checks vector of the cyclic repetition complex is a cocycle (standard form). -/
lemma cyc_checksT {d : ℕ} :
    (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) (ZMod 2)) (0 : Matrix (Fin d) (Fin d) (ZMod 2))
      (cycMat d) (0 : Matrix (Fin d) (Fin d) (ZMod 2))).transpose.mulVec
      (Sum.elim 0 (fun _ => 1)) = 0 := by
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
  simp only [Matrix.transpose_zero, Matrix.zero_mulVec, zero_add, add_zero, Matrix.mulVec_zero,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  have h : (cycMat d).transpose.mulVec (fun _ => (1 : ZMod 2)) = 0 := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, Pi.zero_apply]
    exact cycMat_col_sum j
  rw [h]
  exact Sum.elim_zero_zero

/-- A 1-cycle of `C′•` is a cycle of each copy (standard form). -/
lemma toric_cycle {M d : ℕ} (cp : Fin M × Fin d → ZMod 2)
    (h : (Matrix.fromBlocks (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))
      (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))
      ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ cycMat d)
      (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))).mulVec (Sum.elim cp 0) = 0)
    (m' : Fin M) (k : Fin d) : ∑ j, cycMat d k j * cp (m', j) = 0 := by
  rw [Matrix.fromBlocks_mulVec] at h
  have h2 := congrFun h (Sum.inr (m', k))
  simp only [Sum.elim_inr, Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero, Pi.zero_apply,
    Sum.elim_comp_inl, Sum.elim_comp_inr] at h2
  rw [← h2]
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single m']
  · simp
  · intro m'' _ hm''
    simp [Ne.symm hm'']
  · simp

/-- The kernel of the cyclic repetition check matrix consists of constants. -/
lemma cyc_ker_const {n : ℕ} (y : Fin (n + 1) → ZMod 2)
    (hy : ∀ k, ∑ j, cycMat (n + 1) k j * y j = 0) : ∀ k, y k = y 0 := by
  have hstep : ∀ j, y (finRotate (n + 1) j) = y j := by
    intro j
    have h := hy (finRotate (n + 1) j)
    simp only [cycMat, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    have h2 : (∑ x : Fin (n + 1), if finRotate (n + 1) j = finRotate (n + 1) x then y x else 0) =
        y j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hx
        rw [if_neg]
        intro hx'
        exact hx ((finRotate (n + 1)).injective hx').symm
      · simp
    rw [h2] at h
    exact zmod2_add_eq_zero _ _ h
  intro k
  induction k using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← Fin.coeSucc_eq_succ, ← finRotate_apply, hstep, ih]

end Prop9Aux

open Prop9Aux in
/-- Proposition 9 (arXiv:2603.02157v1, p. 27): in the toric setting, every degree-1 chain of
`cone(g ⊗ id_D)` homologous to a vertical logical `Z̄^v = (0, 0, c′ ⊗ e_l, 0)` with
`c′ ∈ ker ∂′_C`, `c′ ∉ span{b ⊗ 1_d}`, has Hamming weight at least `d`. -/
theorem solution {M d : ℕ} (b : Fin M → ZMod 2) {G : BasedComplex}
    (g : ChainMap G (toricCopies M d)) (w : ℕ) (hg : IsToricGadget g b w)
    (hB15 : CondB15 g (orthSubspace fun _ : Fin 1 => b))
    (cp : Fin M × Fin d → ZMod 2) (hcp : (toricCopies M d).IsCycle 1 (bitVec cp))
    (hnot : ∀ s : ZMod 2, cp ≠ s • fun p => b p.1) (l : Fin d)
    (z : (cone (g.tensorId (cycComplex d))).Cell → ZMod 2)
    (hz : (cone (g.tensorId (cycComplex d))).IsBoundary 1
      (z + inclVec (g.tensorId (cycComplex d))
        (tensorVec (bitVec cp) (repCheckVec (Pi.single l 1))))) :
    d ≤ wt z := by
  classical
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; exact Nat.zero_le _
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  -- `c′` is constant along each copy
  have hcyc : ∀ m' k, ∑ j, cycMat (n + 1) k j * cp (m', j) = 0 :=
    toric_cycle cp hcp.2
  have hconst : ∀ m' k, cp (m', k) = cp (m', 0) := fun m' =>
    cyc_ker_const (fun j => cp (m', j)) (hcyc m')
  let c' : Fin M → ZMod 2 := fun m' => cp (m', 0)
  -- a vector of `{b}^⊥` detecting `c′`
  obtain ⟨x, hxb, hxc⟩ : ∃ x : Fin M → ZMod 2, x ⬝ᵥ b = 0 ∧ x ⬝ᵥ c' ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu⟩ := mem_range_transpose (fun (_ : Fin 1) => b) c' (by
      intro y hy
      have hyb : y ⬝ᵥ b = 0 := by
        have := congrFun hy 0
        simp only [Matrix.mulVec, Pi.zero_apply] at this
        rw [dotProduct_comm]; exact this
      rw [dotProduct_comm]
      exact hcon y hyb)
    apply hnot (u 0)
    funext p
    rw [hconst p.1 p.2]
    have := congrFun hu p.1
    simp only [Matrix.mulVec, dotProduct] at this
    rw [Fin.sum_univ_one] at this
    show c' p.1 = u 0 * b p.1
    rw [this, mul_comm]
    rfl
  have hx1 : x ⬝ᵥ c' = 1 := zmod2_eq_one _ hxc
  have hxB : x ∈ orthSubspace fun _ : Fin 1 => b := fun _ => hxb
  -- the cocycles `W_k`
  let X : Fin (n + 1) → (toricCopies M (n + 1)).Cell → ZMod 2 := fun k =>
    (Sum.elim (fun p : Fin M × Fin (n + 1) => x p.1 * (Pi.single k 1 : Fin (n + 1) → ZMod 2) p.2) 0 :
      (Fin M × Fin (n + 1)) ⊕ (Fin M × Fin (n + 1)) → ZMod 2)
  let oneD : (cycComplex (n + 1)).Cell → ZMod 2 :=
    (Sum.elim 0 (fun _ => 1) : Fin (n + 1) ⊕ Fin (n + 1) → ZMod 2)
  have hXcoc : ∀ k, (toricCopies M (n + 1)).bd.transpose.mulVec (X k) = 0 := fun k =>
    toric_bitT _
  have hDone : (cycComplex (n + 1)).bd.transpose.mulVec oneD = 0 := cyc_checksT
  have hgX : ∀ k, g.mat.transpose.mulVec (X k) = 0 := fun k => hB15 x hxB k
  let β : Fin (n + 1) → (toricCopies M (n + 1)).Cell × (cycComplex (n + 1)).Cell → ZMod 2 :=
    fun k p => X k p.1 * oneD p.2
  let W : Fin (n + 1) → (cone (g.tensorId (cycComplex (n + 1)))).Cell → ZMod 2 := fun k =>
    Sum.elim (0 : G.Cell × (cycComplex (n + 1)).Cell → ZMod 2) (β k)
  have hWcocyc : ∀ k, (cone (g.tensorId (cycComplex (n + 1)))).bd.transpose.mulVec (W k) = 0 := by
    intro k
    have hX : (tensor G (cycComplex (n + 1))).bd.transpose.mulVec
        (0 : (tensor G (cycComplex (n + 1))).Cell → ZMod 2) +
        (g.tensorId (cycComplex (n + 1))).mat.transpose.mulVec (β k) = 0 := by
      rw [Matrix.mulVec_zero, zero_add]
      funext p
      obtain ⟨u, v⟩ := p
      have h2 := tensorId_matT_mulVec (D := cycComplex (n + 1)) g (β k) u v
      show (g.tensorId (cycComplex (n + 1))).mat.transpose.mulVec (β k) (u, v) = 0
      rw [h2]
      show g.mat.transpose.mulVec (fun q => X k q * oneD v) u = 0
      rw [mulVec_mul_const, hgX k]
      simp
    have hY : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).bd.transpose.mulVec (β k) =
        0 := by
      funext p
      obtain ⟨q, v⟩ := p
      have h1 := tensor_bdT_mulVec (β k) q v
      show (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).bd.transpose.mulVec (β k) (q, v)
        = 0
      rw [h1]
      show (toricCopies M (n + 1)).bd.transpose.mulVec (fun q' => X k q' * oneD v) q +
        (cycComplex (n + 1)).bd.transpose.mulVec (fun v' => X k q * oneD v') v = 0
      rw [mulVec_mul_const, mulVec_const_mul, hXcoc k, hDone]
      simp
    have := cone_bdT_mulVec (g.tensorId (cycComplex (n + 1)))
      (0 : (tensor G (cycComplex (n + 1))).Cell → ZMod 2) (β k)
    rw [hX, hY] at this
    exact this.trans Sum.elim_zero_zero
  -- each `W_k` pairs to `1` with `Z̄^v`
  have hWZ : ∀ k, W k ⬝ᵥ inclVec (g.tensorId (cycComplex (n + 1)))
      (tensorVec (bitVec cp) (repCheckVec (Pi.single l 1))) = 1 := by
    intro k
    show ∑ p : (G.Cell × (Fin (n + 1) ⊕ Fin (n + 1))) ⊕
        (((Fin M × Fin (n + 1)) ⊕ (Fin M × Fin (n + 1))) × (Fin (n + 1) ⊕ Fin (n + 1))),
      (Sum.elim (0 : G.Cell × (Fin (n + 1) ⊕ Fin (n + 1)) → ZMod 2)
        (fun p : ((Fin M × Fin (n + 1)) ⊕ (Fin M × Fin (n + 1))) × (Fin (n + 1) ⊕ Fin (n + 1)) =>
          (Sum.elim (fun p : Fin M × Fin (n + 1) =>
              x p.1 * (Pi.single k 1 : Fin (n + 1) → ZMod 2) p.2) 0 :
            (Fin M × Fin (n + 1)) ⊕ (Fin M × Fin (n + 1)) → ZMod 2) p.1 *
          (Sum.elim 0 (fun _ => 1) : Fin (n + 1) ⊕ Fin (n + 1) → ZMod 2) p.2)) p *
      (Sum.elim 0 (fun p : ((Fin M × Fin (n + 1)) ⊕ (Fin M × Fin (n + 1))) ×
            (Fin (n + 1) ⊕ Fin (n + 1)) =>
          (Sum.elim cp 0 : (Fin M × Fin (n + 1)) ⊕ (Fin M × Fin (n + 1)) → ZMod 2) p.1 *
          (Sum.elim 0 (Pi.single l 1) : Fin (n + 1) ⊕ Fin (n + 1) → ZMod 2) p.2) :
        (G.Cell × (Fin (n + 1) ⊕ Fin (n + 1))) ⊕
          (((Fin M × Fin (n + 1)) ⊕ (Fin M × Fin (n + 1))) × (Fin (n + 1) ⊕ Fin (n + 1))) →
          ZMod 2) p = 1
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero, mul_one,
      one_mul]
    refine Eq.trans ?_ hx1
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single l]
      · simp [hconst m' k, c']
      · intro i _ hi; simp [hi]
      · simp
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [Pi.single_apply, hk']
    · simp
  obtain ⟨y, _, hyz⟩ := hz
  have hWz : ∀ k, W k ⬝ᵥ z = 1 := by
    intro k
    have h0 : W k ⬝ᵥ (z + inclVec (g.tensorId (cycComplex (n + 1)))
        (tensorVec (bitVec cp) (repCheckVec (Pi.single l 1)))) = 0 := by
      rw [hyz, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWcocyc k, zero_dotProduct]
    rw [dotProduct_add, hWZ k] at h0
    exact zmod2_add_eq_zero' _ h0
  -- a support cell of `z` on each column `k`
  let kc : (cone (g.tensorId (cycComplex (n + 1)))).Cell → Fin (n + 1) :=
    (Sum.elim (fun _ => 0) (fun p => (Sum.elim (fun q => q.2) (fun q => q.2) :
      (Fin M × Fin (n + 1)) ⊕ (Fin M × Fin (n + 1)) → Fin (n + 1)) p.1) :
      (G.Cell × (Fin (n + 1) ⊕ Fin (n + 1))) ⊕
        (((Fin M × Fin (n + 1)) ⊕ (Fin M × Fin (n + 1))) × (Fin (n + 1) ⊕ Fin (n + 1))) →
        Fin (n + 1))
  have hex : ∀ k, ∃ p, z p ≠ 0 ∧ kc p = k := by
    intro k
    have h1 : W k ⬝ᵥ z ≠ 0 := by rw [hWz k]; exact one_ne_zero
    obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    refine ⟨p, right_ne_zero_of_mul hp, ?_⟩
    have hWp : W k p ≠ 0 := left_ne_zero_of_mul hp
    rcases p with ⟨u, v⟩ | ⟨q, v⟩
    · exact absurd rfl hWp
    · have hXq : X k q ≠ 0 := left_ne_zero_of_mul hWp
      rcases q with ⟨m', k'⟩ | q
      · have : (Pi.single k 1 : Fin (n + 1) → ZMod 2) k' ≠ 0 := right_ne_zero_of_mul hXq
        show k' = k
        by_contra hk; exact this (by simp [Pi.single_apply, hk])
      · exact absurd rfl hXq
  choose p hpz hpd using hex
  unfold wt
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (n + 1))))
    (t := Finset.univ.filter fun a => z a ≠ 0) p
    (fun k _ => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]; exact hpz k)
    (fun j _ k _ hjk => by
      have := hpd j
      rw [hjk, hpd k] at this
      exact this.symm)
  simpa using hcard
