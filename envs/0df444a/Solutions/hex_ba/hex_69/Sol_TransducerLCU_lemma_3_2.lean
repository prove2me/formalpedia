-- Prove2me | solution 1 for TransducerLCU.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:39:45.169996+00:00
-- url     : https://prove2.me/submissions/3fffc571-a96f-4aa0-9f25-35bf5806b93a

import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
import Theorems.hex_f2.hex_ba.Thm_TransducerLCU_lemma_2_7

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix

namespace T32
open TransducerLCU

open scoped Matrix.Norms.L2Operator in
lemma opNorm_le_of {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ v : n → ℂ, vnorm (A *ᵥ v) ≤ C * vnorm v) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC (fun x => ?_)
  have h1 := h (WithLp.equiv 2 _ x)
  simp only [vnorm] at h1
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  convert h1 using 2
  · simp [Matrix.toEuclideanLin]
  · rfl

open scoped Matrix.Norms.L2Operator in
lemma vnorm_le_of_opNorm {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (v : n → ℂ) : vnorm (A *ᵥ v) ≤ ‖A‖ * vnorm v := by
  have h := Matrix.l2_opNorm_mulVec A ((WithLp.equiv 2 _).symm v)
  simp only [vnorm]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  convert h using 2
  · simp
  · rfl

lemma vnorm_sq {n : Type} [Fintype n] (v : n → ℂ) : vnorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  unfold vnorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => by positivity))]

lemma vnorm_nonneg {n : Type} [Fintype n] (v : n → ℂ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

lemma vnorm_eq_norm {n : Type} [Fintype n] (v : n → ℂ) :
    vnorm v = ‖(WithLp.equiv 2 (n → ℂ)).symm v‖ := by
  unfold vnorm
  rw [EuclideanSpace.norm_eq]
  rfl

lemma vnorm_add {n : Type} [Fintype n] (u v : n → ℂ) : vnorm (u + v) ≤ vnorm u + vnorm v := by
  rw [vnorm_eq_norm, vnorm_eq_norm, vnorm_eq_norm]
  have : (WithLp.equiv 2 (n → ℂ)).symm (u + v) =
      (WithLp.equiv 2 (n → ℂ)).symm u + (WithLp.equiv 2 (n → ℂ)).symm v := rfl
  rw [this]
  exact norm_add_le _ _

lemma vnorm_sub {n : Type} [Fintype n] (u v : n → ℂ) : vnorm (u - v) ≤ vnorm u + vnorm v := by
  rw [vnorm_eq_norm, vnorm_eq_norm, vnorm_eq_norm]
  have : (WithLp.equiv 2 (n → ℂ)).symm (u - v) =
      (WithLp.equiv 2 (n → ℂ)).symm u - (WithLp.equiv 2 (n → ℂ)).symm v := rfl
  rw [this]
  exact norm_sub_le _ _

lemma vnorm_unitary {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (v : n → ℂ) : vnorm (U *ᵥ v) = vnorm v := by
  have hUU : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have h1 : ∀ w : n → ℂ, ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
    intro w
    push_cast
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have h2 : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one]
  unfold vnorm
  congr 1
  have := h1 (U *ᵥ v)
  rw [h2, ← h1 v] at this
  exact_mod_cast this

section Wiring
variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ]
  {L' : ℕ} (K : Fin (L' + 1) → Type)

/-- Private index set: `L'` wires (copies of `ι`) and all private spaces. -/
abbrev Priv := (Fin L' × ι) ⊕ (Σ j, K j)

/-- Input wiring: global public input feeds stage 0, wire `i` feeds stage `i+1`. -/
def sig0 : ι ⊕ Priv (ι := ι) K ≃ (Σ j : Fin (L' + 1), ι ⊕ K j) where
  toFun x := match x with
    | Sum.inl a => ⟨0, Sum.inl a⟩
    | Sum.inr (Sum.inl (i, a)) => ⟨i.succ, Sum.inl a⟩
    | Sum.inr (Sum.inr ⟨j, c⟩) => ⟨j, Sum.inr c⟩
  invFun z := match z with
    | ⟨j, Sum.inl a⟩ => Fin.cases (motive := fun _ => ι ⊕ Priv (ι := ι) K) (Sum.inl a)
        (fun i => Sum.inr (Sum.inl (i, a))) j
    | ⟨j, Sum.inr c⟩ => Sum.inr (Sum.inr ⟨j, c⟩)
  left_inv x := by
    match x with
    | Sum.inl a => simp
    | Sum.inr (Sum.inl (i, a)) => simp
    | Sum.inr (Sum.inr ⟨j, c⟩) => simp
  right_inv z := by
    match z with
    | ⟨j, Sum.inl a⟩ =>
      cases j using Fin.cases with
      | zero => simp
      | succ i => simp
    | ⟨j, Sum.inr c⟩ => simp

/-- Output wiring: stage `L'` feeds the global public output, stage `i < L'` feeds wire `i`. -/
def sig1 : ι ⊕ Priv (ι := ι) K ≃ (Σ j : Fin (L' + 1), ι ⊕ K j) where
  toFun x := match x with
    | Sum.inl a => ⟨Fin.last L', Sum.inl a⟩
    | Sum.inr (Sum.inl (i, a)) => ⟨i.castSucc, Sum.inl a⟩
    | Sum.inr (Sum.inr ⟨j, c⟩) => ⟨j, Sum.inr c⟩
  invFun z := match z with
    | ⟨j, Sum.inl a⟩ => Fin.lastCases (motive := fun _ => ι ⊕ Priv (ι := ι) K) (Sum.inl a)
        (fun i => Sum.inr (Sum.inl (i, a))) j
    | ⟨j, Sum.inr c⟩ => Sum.inr (Sum.inr ⟨j, c⟩)
  left_inv x := by
    match x with
    | Sum.inl a => simp
    | Sum.inr (Sum.inl (i, a)) => simp
    | Sum.inr (Sum.inr ⟨j, c⟩) => simp
  right_inv z := by
    match z with
    | ⟨j, Sum.inl a⟩ =>
      cases j using Fin.lastCases with
      | last => simp
      | cast i => simp
    | ⟨j, Sum.inr c⟩ => simp

lemma bd_sum {J : Type} [Fintype J] [DecidableEq J] (G : J → Type) [∀ j, Fintype (G j)]
    [∀ j, DecidableEq (G j)] (S : ∀ j, Matrix (G j) (G j) ℂ) (f : (Σ j, G j) → ℂ) (j : J) (u : G j) :
    ∑ z, Matrix.blockDiagonal' S ⟨j, u⟩ z * f z = ∑ u', S j u u' * f ⟨j, u'⟩ := by
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl (fun u' _ => ?_)
    rw [Matrix.blockDiagonal'_apply_eq]
  · intro j' _ hj'
    refine Finset.sum_eq_zero (fun u' _ => ?_)
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hj'), zero_mul]
  · simp

lemma submatrix_unitary {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A ∈ Matrix.unitaryGroup n ℂ) (f g : m ≃ n) :
    A.submatrix f g ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
    (Matrix.mem_unitaryGroup_iff').mp hA, Matrix.submatrix_one_equiv]

lemma bd_unitary {J : Type} [Fintype J] [DecidableEq J] (G : J → Type) [∀ j, Fintype (G j)]
    [∀ j, DecidableEq (G j)] (S : ∀ j, Matrix (G j) (G j) ℂ)
    (hS : ∀ j, S j ∈ Matrix.unitaryGroup (G j) ℂ) :
    Matrix.blockDiagonal' S ∈ Matrix.unitaryGroup (Σ j, G j) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.blockDiagonal'_conjTranspose,
    ← Matrix.blockDiagonal'_mul]
  have : (fun j => (S j)ᴴ * S j) = fun j => (1 : Matrix (G j) (G j) ℂ) := by
    funext j
    rw [← Matrix.star_eq_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp (hS j)
  rw [this]
  exact Matrix.blockDiagonal'_one

/-- Partial products `V_{m-1} ⋯ V_0`. -/
def preN (V : Fin (L' + 1) → Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | m + 1 => (if h : m < L' + 1 then V ⟨m, h⟩ else 1) * preN V m

lemma orderedProd_eq_aux : ∀ (m : ℕ) (W : Fin m → Matrix ι ι ℂ) (A : Matrix ι ι ℂ),
    (List.ofFn W).foldl (fun acc M => M * acc) A =
      (List.ofFn W).foldl (fun acc M => M * acc) 1 * A := by
  intro m
  induction m with
  | zero => intro W A; simp
  | succ m ih =>
    intro W A
    rw [List.ofFn_succ, List.foldl_cons, List.foldl_cons, ih, ih (fun i => W i.succ) (W 0 * 1)]
    rw [Matrix.mul_one, Matrix.mul_assoc]

lemma orderedProd_snoc (m : ℕ) (W : Fin (m + 1) → Matrix ι ι ℂ) :
    orderedProd W = W (Fin.last m) * orderedProd (fun i : Fin m => W i.castSucc) := by
  unfold orderedProd
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma preN_eq (V : Fin (L' + 1) → Matrix ι ι ℂ) :
    ∀ m (hm : m ≤ L' + 1), preN V m = orderedProd (fun i : Fin m => V ⟨i, by omega⟩) := by
  intro m
  induction m with
  | zero => intro _; simp [preN, orderedProd]
  | succ m ih =>
    intro hm
    rw [orderedProd_snoc, preN, dif_pos (by omega), ih (by omega)]
    rfl

variable [∀ j, Fintype (K j)] [∀ j, DecidableEq (K j)]

def Sc (S : ∀ j, Matrix (ι ⊕ K j) (ι ⊕ K j) ℂ) : Matrix (ι ⊕ Priv (ι := ι) K) (ι ⊕ Priv (ι := ι) K) ℂ :=
  (Matrix.blockDiagonal' S).submatrix (sig1 K) (sig0 K)

def Gc (V : Fin (L' + 1) → Matrix ι ι ℂ) (Γ : ∀ j, Matrix (K j) ι ℂ) : Matrix (Priv (ι := ι) K) ι ℂ :=
  fun p b => match p with
    | Sum.inl (i, a) => preN V (i + 1) a b
    | Sum.inr ⟨j, c⟩ => (Γ j * preN V j) c b

lemma sum_sig0 (S : ∀ j, Matrix (ι ⊕ K j) (ι ⊕ K j) ℂ) (x : ι ⊕ Priv (ι := ι) K)
    (g : ι ⊕ Priv (ι := ι) K → ℂ) :
    ∑ y, Sc K S x y * g y = ∑ z, Matrix.blockDiagonal' S (sig1 K x) z * g ((sig0 K).symm z) := by
  rw [← (sig0 K).symm.sum_comp]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  simp [Sc]

lemma trans_eq (V : Fin (L' + 1) → Matrix ι ι ℂ) (S : ∀ j, Matrix (ι ⊕ K j) (ι ⊕ K j) ℂ)
    (Γ : ∀ j, Matrix (K j) ι ℂ) (hS : ∀ j, IsTransducer (S j) (V j) (Γ j)) :
    Sc K S * Matrix.fromRows (1 : Matrix ι ι ℂ) (Gc K V Γ) =
      Matrix.fromRows (orderedProd V) (Gc K V Γ) := by
  ext x b
  rw [Matrix.mul_apply, sum_sig0]
  have hIn : ∀ z : (Σ j : Fin (L' + 1), ι ⊕ K j),
      Matrix.fromRows (1 : Matrix ι ι ℂ) (Gc K V Γ) ((sig0 K).symm z) b =
        (Matrix.fromRows (1 : Matrix ι ι ℂ) (Γ z.1) * preN V z.1) z.2 b := by
    intro z
    obtain ⟨j, u⟩ := z
    rw [Matrix.fromRows_mul, Matrix.one_mul]
    cases u with
    | inl a =>
      cases j using Fin.cases with
      | zero => simp [sig0, preN]
      | succ i => simp [sig0, Gc]
    | inr c => simp [sig0, Gc]
  simp only [hIn]
  have key : ∀ (j : Fin (L' + 1)) (u : ι ⊕ K j),
      ∑ u', S j u u' * (Matrix.fromRows (1 : Matrix ι ι ℂ) (Γ j) * preN V j) u' b =
        (Matrix.fromRows (V j) (Γ j) * preN V j) u b := by
    intro j u
    have h2 : S j * Matrix.fromRows (1 : Matrix ι ι ℂ) (Γ j) = Matrix.fromRows (V j) (Γ j) := (hS j).2
    rw [← h2, Matrix.mul_assoc, Matrix.mul_apply]
  match x with
  | Sum.inl a =>
    have e : sig1 K (Sum.inl a) = ⟨Fin.last L', Sum.inl a⟩ := rfl
    rw [e, bd_sum]
    simp only
    rw [key, Matrix.fromRows_mul, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inl,
      ← preN_eq V (L' + 1) le_rfl]
    simp only [preN, dif_pos (show L' < L' + 1 by omega)]
    rfl
  | Sum.inr (Sum.inl (i, a)) =>
    have e : sig1 K (Sum.inr (Sum.inl (i, a))) = ⟨i.castSucc, Sum.inl a⟩ := rfl
    rw [e, bd_sum]
    simp only
    rw [key, Matrix.fromRows_mul, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    simp only [Gc, preN, dif_pos (show (i : ℕ) < L' + 1 by omega)]
    rfl
  | Sum.inr (Sum.inr ⟨j, c⟩) =>
    have e : sig1 K (Sum.inr (Sum.inr ⟨j, c⟩) : ι ⊕ Priv (ι := ι) K) =
        (⟨j, Sum.inr c⟩ : Σ j : Fin (L' + 1), ι ⊕ K j) := rfl
    rw [e, bd_sum]
    simp only
    rw [key, Matrix.fromRows_mul, Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inr]
    rfl

lemma vnorm_priv_sq (x : Priv (ι := ι) K → ℂ) :
    vnorm x ^ 2 = ∑ i : Fin L', vnorm (fun a => x (Sum.inl (i, a))) ^ 2 +
      ∑ j, vnorm (fun c => x (Sum.inr ⟨j, c⟩)) ^ 2 := by
  rw [vnorm_sq, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
  simp only [vnorm_sq]

lemma preN_unitary (V : Fin (L' + 1) → Matrix ι ι ℂ) (hV : ∀ j, V j ∈ Matrix.unitaryGroup ι ℂ) :
    ∀ m, preN V m ∈ Matrix.unitaryGroup ι ℂ := by
  intro m
  induction m with
  | zero => exact one_mem _
  | succ m ih =>
    simp only [preN]
    split_ifs with h
    · exact Submonoid.mul_mem _ (hV _) ih
    · rw [Matrix.one_mul]; exact ih

open scoped Matrix.Norms.L2Operator in
lemma w_bound (V : Fin (L' + 1) → Matrix ι ι ℂ) (hV : ∀ j, V j ∈ Matrix.unitaryGroup ι ℂ)
    (Γ : ∀ j, Matrix (K j) ι ℂ) :
    wComplexity (Gc K V Γ) ≤ (L' : ℝ) + ∑ j, wComplexity (Γ j) := by
  unfold wComplexity
  set C := (L' : ℝ) + ∑ j, ‖Γ j‖ ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hb : ‖Gc K V Γ‖ ≤ Real.sqrt C := by
    apply opNorm_le_of _ _ (Real.sqrt_nonneg _)
    intro v
    have hsq : vnorm (Gc K V Γ *ᵥ v) ^ 2 ≤ C * vnorm v ^ 2 := by
      rw [vnorm_priv_sq]
      have e1 : ∀ i : Fin L', (fun a => (Gc K V Γ *ᵥ v) (Sum.inl (i, a))) = preN V (i + 1) *ᵥ v := by
        intro i; funext a; simp [Matrix.mulVec, dotProduct, Gc]
      have e2 : ∀ j, (fun c => (Gc K V Γ *ᵥ v) (Sum.inr ⟨j, c⟩)) = (Γ j * preN V j) *ᵥ v := by
        intro j; funext c; simp [Matrix.mulVec, dotProduct, Gc]
      simp only [e1, e2]
      have t1 : ∀ i : Fin L', vnorm (preN V (i + 1) *ᵥ v) ^ 2 = vnorm v ^ 2 := by
        intro i; rw [vnorm_unitary _ (preN_unitary V hV _)]
      have t2 : ∀ j, vnorm ((Γ j * preN V j) *ᵥ v) ^ 2 ≤ ‖Γ j‖ ^ 2 * vnorm v ^ 2 := by
        intro j
        rw [← Matrix.mulVec_mulVec]
        have := vnorm_le_of_opNorm (Γ j) (preN V j *ᵥ v)
        rw [vnorm_unitary _ (preN_unitary V hV _)] at this
        have h0 := vnorm_nonneg (Γ j *ᵥ (preN V j *ᵥ v))
        calc vnorm (Γ j *ᵥ (preN V j *ᵥ v)) ^ 2 ≤ (‖Γ j‖ * vnorm v) ^ 2 :=
              pow_le_pow_left₀ h0 this 2
          _ = ‖Γ j‖ ^ 2 * vnorm v ^ 2 := by ring
      simp only [t1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (L' : ℝ) * vnorm v ^ 2 + ∑ j, vnorm ((Γ j * preN V j) *ᵥ v) ^ 2
          ≤ (L' : ℝ) * vnorm v ^ 2 + ∑ j, ‖Γ j‖ ^ 2 * vnorm v ^ 2 := by
            gcongr with j; exact t2 j
        _ = C * vnorm v ^ 2 := by rw [hC, ← Finset.sum_mul]; ring
    have h1 : vnorm (Gc K V Γ *ᵥ v) ≤ Real.sqrt (C * vnorm v ^ 2) :=
      Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_mul hC0, Real.sqrt_sq (vnorm_nonneg v)] at h1
    exact h1
  have := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [Real.sq_sqrt hC0] at this
  exact this

def hprev (x : Priv (ι := ι) K → ℂ) (j : Fin (L' + 1)) : ι → ℂ :=
  Fin.cases (motive := fun _ => ι → ℂ) 0 (fun i a => x (Sum.inl (i, a))) j

def inp (x : Priv (ι := ι) K → ℂ) (j : Fin (L' + 1)) : ι ⊕ K j → ℂ :=
  Sum.elim (hprev K x j) (fun c => x (Sum.inr ⟨j, c⟩))

lemma Tc_apply (S : ∀ j, Matrix (ι ⊕ K j) (ι ⊕ K j) ℂ) (x : Priv (ι := ι) K → ℂ)
    (p : Priv (ι := ι) K) :
    (tBlock (Sc K S) *ᵥ x) p =
      (S (sig1 K (Sum.inr p)).1 *ᵥ inp K x (sig1 K (Sum.inr p)).1) (sig1 K (Sum.inr p)).2 := by
  have h1 : (tBlock (Sc K S) *ᵥ x) p = ∑ y, Sc K S (Sum.inr p) y * Sum.elim (0 : ι → ℂ) x y := by
    simp only [Matrix.mulVec, dotProduct, tBlock, Matrix.toBlocks₂₂, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add]
  rw [h1, sum_sig0]
  have hinp : ∀ (j : Fin (L' + 1)) (u' : ι ⊕ K j),
      Sum.elim (0 : ι → ℂ) x ((sig0 K).symm ⟨j, u'⟩) = inp K x j u' := by
    intro j u'
    cases u' with
    | inl a =>
      cases j using Fin.cases with
      | zero => simp [sig0, inp, hprev]
      | succ i => simp [sig0, inp, hprev]
    | inr c => simp [sig0, inp]
  obtain ⟨j₁, u⟩ := sig1 K (Sum.inr p)
  rw [bd_sum]
  simp only [hinp]
  rfl

lemma S_mulVec_inl (Sj : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (u : ι → ℂ) (w : κ → ℂ) (a : ι) :
    (Sj *ᵥ Sum.elim u w) (Sum.inl a) = (dBlock Sj *ᵥ u + eBlock Sj *ᵥ w) a := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks Sj]
  rw [Matrix.fromBlocks_mulVec]
  rfl

lemma S_mulVec_inr (Sj : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (u : ι → ℂ) (w : κ → ℂ) (c : κ) :
    (Sj *ᵥ Sum.elim u w) (Sum.inr c) = (bBlock Sj *ᵥ u + tBlock Sj *ᵥ w) c := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks Sj]
  rw [Matrix.fromBlocks_mulVec]
  rfl

lemma stage_eqs (V : Fin (L' + 1) → Matrix ι ι ℂ) (S : ∀ j, Matrix (ι ⊕ K j) (ι ⊕ K j) ℂ)
    (Γ : ∀ j, Matrix (K j) ι ℂ) (hS : ∀ j, IsTransducer (S j) (V j) (Γ j))
    (hT : ∀ j, IsUnit (1 - tBlock (S j))) (x : Priv (ι := ι) K → ℂ) :
    (∀ j, (fun c => x (Sum.inr ⟨j, c⟩)) =
        (1 - tBlock (S j))⁻¹ *ᵥ (fun c => ((1 - tBlock (Sc K S)) *ᵥ x) (Sum.inr ⟨j, c⟩)) +
          Γ j *ᵥ hprev K x j) ∧
    (∀ i : Fin L', (fun a => x (Sum.inl (i, a))) =
        (fun a => ((1 - tBlock (Sc K S)) *ᵥ x) (Sum.inl (i, a))) + V i.castSucc *ᵥ hprev K x i.castSucc +
          V i.castSucc *ᵥ ((Γ i.castSucc)ᴴ *ᵥ (fun c => ((1 - tBlock (Sc K S)) *ᵥ x) (Sum.inr ⟨i.castSucc, c⟩)))) := by
  have hy : ∀ p, ((1 - tBlock (Sc K S)) *ᵥ x) p = x p - (tBlock (Sc K S) *ᵥ x) p := by
    intro p; rw [Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
  -- the k-equations
  have hk : ∀ j, (1 - tBlock (S j)) *ᵥ (fun c => x (Sum.inr ⟨j, c⟩)) =
      (fun c => ((1 - tBlock (Sc K S)) *ᵥ x) (Sum.inr ⟨j, c⟩)) + bBlock (S j) *ᵥ hprev K x j := by
    intro j
    funext c
    simp only [Pi.add_apply]
    rw [hy (Sum.inr ⟨j, c⟩), Tc_apply]
    have e : sig1 K (Sum.inr (Sum.inr ⟨j, c⟩) : ι ⊕ Priv (ι := ι) K) =
        (⟨j, Sum.inr c⟩ : Σ j : Fin (L' + 1), ι ⊕ K j) := rfl
    rw [e]
    simp only
    rw [show inp K x j = Sum.elim (hprev K x j) (fun c => x (Sum.inr ⟨j, c⟩)) from rfl, S_mulVec_inr]
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply]
    ring
  have hkk : ∀ j, (fun c => x (Sum.inr ⟨j, c⟩)) =
      (1 - tBlock (S j))⁻¹ *ᵥ (fun c => ((1 - tBlock (Sc K S)) *ᵥ x) (Sum.inr ⟨j, c⟩)) +
        Γ j *ᵥ hprev K x j := by
    intro j
    obtain ⟨⟨hVu, hVeq⟩, hΓeq, ⟨hER, -⟩, -⟩ := lemma_2_7 (S j) (V j) (Γ j) (hS j) (hT j)
    have hΓ' : Γ j = (1 - tBlock (S j))⁻¹ * bBlock (S j) := hΓeq
    have hinv : (1 - tBlock (S j))⁻¹ * (1 - tBlock (S j)) = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hT j))
    calc (fun c => x (Sum.inr ⟨j, c⟩)) =
          ((1 - tBlock (S j))⁻¹ * (1 - tBlock (S j))) *ᵥ (fun c => x (Sum.inr ⟨j, c⟩)) := by
            rw [hinv, Matrix.one_mulVec]
      _ = _ := by
            rw [← Matrix.mulVec_mulVec, hk j, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← hΓ']
  refine ⟨hkk, ?_⟩
  intro i
  obtain ⟨⟨hVu, hVeq⟩, hΓeq, ⟨hER, -⟩, -⟩ :=
    lemma_2_7 (S i.castSucc) (V i.castSucc) (Γ i.castSucc) (hS _) (hT _)
  have hV' : V i.castSucc = dBlock (S i.castSucc) +
      eBlock (S i.castSucc) * (1 - tBlock (S i.castSucc))⁻¹ * bBlock (S i.castSucc) := hVeq
  have hΓ' : Γ i.castSucc = (1 - tBlock (S i.castSucc))⁻¹ * bBlock (S i.castSucc) := hΓeq
  have hER' : eBlock (S i.castSucc) * (1 - tBlock (S i.castSucc))⁻¹ =
      V i.castSucc * (Γ i.castSucc)ᴴ := hER
  have hh : (fun a => x (Sum.inl (i, a))) =
      (fun a => ((1 - tBlock (Sc K S)) *ᵥ x) (Sum.inl (i, a))) +
        (dBlock (S i.castSucc) *ᵥ hprev K x i.castSucc +
          eBlock (S i.castSucc) *ᵥ (fun c => x (Sum.inr ⟨i.castSucc, c⟩))) := by
    funext a
    rw [Pi.add_apply, hy, Tc_apply]
    have e : sig1 K (Sum.inr (Sum.inl (i, a)) : ι ⊕ Priv (ι := ι) K) =
        (⟨i.castSucc, Sum.inl a⟩ : Σ j : Fin (L' + 1), ι ⊕ K j) := rfl
    rw [e]
    simp only
    rw [show inp K x i.castSucc = Sum.elim (hprev K x i.castSucc)
      (fun c => x (Sum.inr ⟨i.castSucc, c⟩)) from rfl, S_mulVec_inl]
    ring
  have h1 : ∀ v : ι → ℂ, V i.castSucc *ᵥ v =
      dBlock (S i.castSucc) *ᵥ v + eBlock (S i.castSucc) *ᵥ (Γ i.castSucc *ᵥ v) := by
    intro v
    rw [hV', Matrix.add_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hΓ']
  have h2 : ∀ w : K i.castSucc → ℂ, V i.castSucc *ᵥ ((Γ i.castSucc)ᴴ *ᵥ w) =
      eBlock (S i.castSucc) *ᵥ ((1 - tBlock (S i.castSucc))⁻¹ *ᵥ w) := by
    intro w
    rw [Matrix.mulVec_mulVec, ← hER', ← Matrix.mulVec_mulVec]
  rw [hh, hkk i.castSucc, h1, h2, Matrix.mulVec_add]
  abel

lemma sqrt_cs (w a b : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt w * a + b) ^ 2 ≤ (1 + w) * (a ^ 2 + b ^ 2) := by
  have h1 := Real.sq_sqrt hw
  have h2 : 0 ≤ (a - Real.sqrt w * b) ^ 2 := sq_nonneg _
  nlinarith [Real.sqrt_nonneg w]

lemma vnorm_le_sq {n : Type} [Fintype n] (v : n → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : vnorm v ^ 2 ≤ C ^ 2) : vnorm v ≤ C := by
  nlinarith [vnorm_nonneg v]

open scoped Matrix.Norms.L2Operator in
lemma apriori (V : Fin (L' + 1) → Matrix ι ι ℂ) (S : ∀ j, Matrix (ι ⊕ K j) (ι ⊕ K j) ℂ)
    (Γ : ∀ j, Matrix (K j) ι ℂ) (hS : ∀ j, IsTransducer (S j) (V j) (Γ j))
    (hT : ∀ j, IsUnit (1 - tBlock (S j))) (Km wm : ℝ)
    (hR : ∀ j, ‖(1 - tBlock (S j))⁻¹‖ ≤ Km) (hG : ∀ j, ‖Γ j‖ ^ 2 ≤ wm) (hK0 : 0 ≤ Km)
    (hw0 : 0 ≤ wm) (x : Priv (ι := ι) K → ℂ) :
    vnorm x ≤ (Km + L' * (1 + wm)) * vnorm ((1 - tBlock (Sc K S)) *ᵥ x) := by
  set y := (1 - tBlock (Sc K S)) *ᵥ x with hydef
  obtain ⟨hkk, hhh⟩ := stage_eqs K V S Γ hS hT x
  have hVu : ∀ j, V j ∈ Matrix.unitaryGroup ι ℂ := fun j => (lemma_2_7 (S j) (V j) (Γ j) (hS j) (hT j)).1.1
  have hGs : ∀ j, ‖Γ j‖ ≤ Real.sqrt wm := fun j => Real.le_sqrt_of_sq_le (hG j)
  set h : Fin L' → ι → ℂ := fun i a => x (Sum.inl (i, a)) with hhdef
  set yh : Fin L' → ι → ℂ := fun i a => y (Sum.inl (i, a)) with hyhdef
  set yk : ∀ j, K j → ℂ := fun j c => y (Sum.inr ⟨j, c⟩) with hykdef
  -- decomposition x = xa + xb
  set xa : Priv (ι := ι) K → ℂ := fun p => match p with
    | Sum.inl _ => 0
    | Sum.inr ⟨j, c⟩ => ((1 - tBlock (S j))⁻¹ *ᵥ yk j) c with hxa
  set xb : Priv (ι := ι) K → ℂ := fun p => match p with
    | Sum.inl (i, a) => h i a
    | Sum.inr ⟨j, c⟩ => (Γ j *ᵥ hprev K x j) c with hxb
  have hx : x = xa + xb := by
    funext p
    match p with
    | Sum.inl (i, a) => simp [hxa, hxb, hhdef]
    | Sum.inr ⟨j, c⟩ =>
      have := congrFun (hkk j) c
      simp only [Pi.add_apply] at this
      simp only [Pi.add_apply, hxa, hxb, hykdef]
      exact this
  -- norm of y splits
  have hy2 : vnorm y ^ 2 = ∑ i, vnorm (yh i) ^ 2 + ∑ j, vnorm (yk j) ^ 2 := vnorm_priv_sq K y
  -- bound on xa
  have hxa2 : vnorm xa ≤ Km * vnorm y := by
    apply vnorm_le_sq _ _ (mul_nonneg hK0 (vnorm_nonneg _))
    rw [vnorm_priv_sq]
    have e1 : ∀ i : Fin L', vnorm (fun a => xa (Sum.inl (i, a))) = 0 := by
      intro i; simp [hxa, vnorm]
    have e2 : ∀ j, vnorm (fun c => xa (Sum.inr ⟨j, c⟩)) ^ 2 ≤ Km ^ 2 * vnorm (yk j) ^ 2 := by
      intro j
      have : (fun c => xa (Sum.inr ⟨j, c⟩)) = (1 - tBlock (S j))⁻¹ *ᵥ yk j := by
        funext c; simp [hxa]
      rw [this]
      have h1 := vnorm_le_of_opNorm ((1 - tBlock (S j))⁻¹) (yk j)
      have h2 : vnorm ((1 - tBlock (S j))⁻¹ *ᵥ yk j) ≤ Km * vnorm (yk j) :=
        h1.trans (mul_le_mul_of_nonneg_right (hR j) (vnorm_nonneg _))
      have h3 := vnorm_nonneg ((1 - tBlock (S j))⁻¹ *ᵥ yk j)
      calc vnorm ((1 - tBlock (S j))⁻¹ *ᵥ yk j) ^ 2 ≤ (Km * vnorm (yk j)) ^ 2 :=
            pow_le_pow_left₀ h3 h2 2
        _ = Km ^ 2 * vnorm (yk j) ^ 2 := by ring
    simp only [e1]
    have hsum : ∑ j, vnorm (fun c => xa (Sum.inr ⟨j, c⟩)) ^ 2 ≤ Km ^ 2 * ∑ j, vnorm (yk j) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun j _ => e2 j)
    have hyk : ∑ j, vnorm (yk j) ^ 2 ≤ vnorm y ^ 2 := by
      rw [hy2]; have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (vnorm (yh i)))
      linarith
    have hK2 : 0 ≤ Km ^ 2 := sq_nonneg _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      zero_add]
    calc ∑ j, vnorm (fun c => xa (Sum.inr ⟨j, c⟩)) ^ 2 ≤ Km ^ 2 * ∑ j, vnorm (yk j) ^ 2 := hsum
      _ ≤ Km ^ 2 * vnorm y ^ 2 := mul_le_mul_of_nonneg_left hyk hK2
      _ = (Km * vnorm y) ^ 2 := by ring
  -- recursion for the wires
  have hprev0 : hprev K x 0 = 0 := rfl
  have hprevS : ∀ i : Fin L', hprev K x i.succ = h i := fun i => rfl
  set c : Fin L' → ℝ := fun i => Real.sqrt wm * vnorm (yk i.castSucc) + vnorm (yh i) with hcdef
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    simp only [hcdef]; exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (vnorm_nonneg _)) (vnorm_nonneg _)
  have hrec : ∀ i : Fin L', vnorm (h i) ≤ vnorm (hprev K x i.castSucc) + c i := by
    intro i
    have e := hhh i
    have hh' : h i = yh i + V i.castSucc *ᵥ hprev K x i.castSucc +
        V i.castSucc *ᵥ ((Γ i.castSucc)ᴴ *ᵥ yk i.castSucc) := e
    rw [hh']
    have t1 := vnorm_add (yh i + V i.castSucc *ᵥ hprev K x i.castSucc)
      (V i.castSucc *ᵥ ((Γ i.castSucc)ᴴ *ᵥ yk i.castSucc))
    have t2 := vnorm_add (yh i) (V i.castSucc *ᵥ hprev K x i.castSucc)
    rw [vnorm_unitary _ (hVu _)] at t1 t2
    have t3 := vnorm_le_of_opNorm ((Γ i.castSucc)ᴴ) (yk i.castSucc)
    rw [Matrix.l2_opNorm_conjTranspose] at t3
    have t4 : ‖Γ i.castSucc‖ * vnorm (yk i.castSucc) ≤ Real.sqrt wm * vnorm (yk i.castSucc) :=
      mul_le_mul_of_nonneg_right (hGs _) (vnorm_nonneg _)
    simp only [hcdef]
    linarith
  set cN : ℕ → ℝ := fun l => if hl : l < L' then c ⟨l, hl⟩ else 0 with hcN
  have hcN0 : ∀ l, 0 ≤ cN l := fun l => by simp only [hcN]; split_ifs <;> [exact hc0 _; exact le_rfl]
  have hind : ∀ m (hm : m < L'), vnorm (h ⟨m, hm⟩) ≤ ∑ l ∈ Finset.range (m + 1), cN l := by
    intro m
    induction m with
    | zero =>
      intro hm
      have := hrec ⟨0, hm⟩
      have e : (⟨0, hm⟩ : Fin L').castSucc = 0 := rfl
      rw [e, hprev0] at this
      have hz : vnorm (0 : ι → ℂ) = 0 := by simp [vnorm]
      rw [hz, zero_add] at this
      rw [zero_add, Finset.sum_range_one]
      have h3 : cN 0 = c ⟨0, hm⟩ := by simp only [hcN, dif_pos hm]
      rw [h3]
      exact this
    | succ m ih =>
      intro hm
      have := hrec ⟨m + 1, hm⟩
      have e : (⟨m + 1, hm⟩ : Fin L').castSucc = (⟨m, by omega⟩ : Fin L').succ := rfl
      rw [e, hprevS] at this
      rw [Finset.sum_range_succ]
      have h2 := ih (by omega)
      have h3 : cN (m + 1) = c ⟨m + 1, hm⟩ := by simp only [hcN, dif_pos hm]
      linarith
  set Tsum := ∑ i, c i with hTsum
  have hTeq : Tsum = ∑ l ∈ Finset.range L', cN l := by
    rw [hTsum, ← Fin.sum_univ_eq_sum_range (fun l => cN l) L']
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hcN, dif_pos i.2]
  have hbound : ∀ i, vnorm (h i) ≤ Tsum := by
    intro i
    have h1 := hind i.1 i.2
    have h2 : ∑ l ∈ Finset.range (i.1 + 1), cN l ≤ ∑ l ∈ Finset.range L', cN l :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (show i.1 + 1 ≤ L' by have := i.2; omega))
        (fun l _ _ => hcN0 l)
    rw [hTeq]
    exact h1.trans h2
  have hT0 : 0 ≤ Tsum := Finset.sum_nonneg (fun i _ => hc0 i)
  have hsumh : ∑ i, vnorm (h i) ^ 2 ≤ L' * Tsum ^ 2 := by
    calc ∑ i, vnorm (h i) ^ 2 ≤ ∑ _i : Fin L', Tsum ^ 2 :=
          Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (vnorm_nonneg _) (hbound i) 2)
      _ = L' * Tsum ^ 2 := by simp
  have hT2 : Tsum ^ 2 ≤ L' * ((1 + wm) * vnorm y ^ 2) := by
    have h1 : Tsum ^ 2 ≤ (Finset.univ : Finset (Fin L')).card * ∑ i, c i ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : ∀ i, c i ^ 2 ≤ (1 + wm) * (vnorm (yk i.castSucc) ^ 2 + vnorm (yh i) ^ 2) := fun i =>
      sqrt_cs wm _ _ hw0 (vnorm_nonneg _) (vnorm_nonneg _)
    have h3 : ∑ i, c i ^ 2 ≤ (1 + wm) * vnorm y ^ 2 := by
      calc ∑ i, c i ^ 2 ≤ ∑ i : Fin L', (1 + wm) * (vnorm (yk i.castSucc) ^ 2 + vnorm (yh i) ^ 2) :=
            Finset.sum_le_sum (fun i _ => h2 i)
        _ = (1 + wm) * (∑ i : Fin L', vnorm (yk i.castSucc) ^ 2 + ∑ i, vnorm (yh i) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (1 + wm) * vnorm y ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            rw [hy2]
            have h4 : ∑ i : Fin L', vnorm (yk i.castSucc) ^ 2 ≤ ∑ j, vnorm (yk j) ^ 2 := by
              rw [Fin.sum_univ_castSucc (fun j => vnorm (yk j) ^ 2)]
              have := sq_nonneg (vnorm (yk (Fin.last L')))
              linarith
            linarith
    calc Tsum ^ 2 ≤ L' * ∑ i, c i ^ 2 := h1
      _ ≤ L' * ((1 + wm) * vnorm y ^ 2) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  have hxb2 : vnorm xb ≤ L' * (1 + wm) * vnorm y := by
    apply vnorm_le_sq _ _ (by have := vnorm_nonneg y; positivity)
    rw [vnorm_priv_sq]
    have e1 : ∀ i : Fin L', vnorm (fun a => xb (Sum.inl (i, a))) = vnorm (h i) := by
      intro i; simp [hxb, hhdef]
    have e2 : ∀ j, vnorm (fun c => xb (Sum.inr ⟨j, c⟩)) ^ 2 ≤ wm * vnorm (hprev K x j) ^ 2 := by
      intro j
      have : (fun c => xb (Sum.inr ⟨j, c⟩)) = Γ j *ᵥ hprev K x j := by
        funext c; simp [hxb]
      rw [this]
      have h1 := vnorm_le_of_opNorm (Γ j) (hprev K x j)
      have h2 := vnorm_nonneg (Γ j *ᵥ hprev K x j)
      calc vnorm (Γ j *ᵥ hprev K x j) ^ 2 ≤ (‖Γ j‖ * vnorm (hprev K x j)) ^ 2 :=
            pow_le_pow_left₀ h2 h1 2
        _ = ‖Γ j‖ ^ 2 * vnorm (hprev K x j) ^ 2 := by ring
        _ ≤ wm * vnorm (hprev K x j) ^ 2 := mul_le_mul_of_nonneg_right (hG j) (sq_nonneg _)
    have e3 : ∑ j, vnorm (hprev K x j) ^ 2 = ∑ i, vnorm (h i) ^ 2 := by
      rw [Fin.sum_univ_succ, hprev0]
      have hz : vnorm (0 : ι → ℂ) = 0 := by simp [vnorm]
      rw [hz]
      simp only [hprevS]
      ring
    simp only [e1]
    have hs2 : ∑ j, vnorm (fun c => xb (Sum.inr ⟨j, c⟩)) ^ 2 ≤ wm * ∑ i, vnorm (h i) ^ 2 := by
      rw [← e3, Finset.mul_sum]; exact Finset.sum_le_sum (fun j _ => e2 j)
    have hL : (0 : ℝ) ≤ L' := Nat.cast_nonneg _
    calc ∑ i, vnorm (h i) ^ 2 + ∑ j, vnorm (fun c => xb (Sum.inr ⟨j, c⟩)) ^ 2
        ≤ (1 + wm) * ∑ i, vnorm (h i) ^ 2 := by linarith
      _ ≤ (1 + wm) * (L' * Tsum ^ 2) := mul_le_mul_of_nonneg_left hsumh (by linarith)
      _ ≤ (1 + wm) * (L' * (L' * ((1 + wm) * vnorm y ^ 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_left hT2 hL
      _ = (L' * (1 + wm) * vnorm y) ^ 2 := by ring
  rw [hx]
  calc vnorm (xa + xb) ≤ vnorm xa + vnorm xb := vnorm_add _ _
    _ ≤ Km * vnorm y + L' * (1 + wm) * vnorm y := add_le_add hxa2 hxb2
    _ = (Km + L' * (1 + wm)) * vnorm y := by ring

end Wiring

lemma vnorm_comp_equiv {m n : Type} [Fintype m] [Fintype n] (w : m → ℂ) (g : n ≃ m) :
    vnorm (w ∘ g) = vnorm w := by
  unfold vnorm
  congr 1
  exact Equiv.sum_comp g (fun i => ‖w i‖ ^ 2)

open scoped Matrix.Norms.L2Operator in
lemma opNorm_submatrix_le {m₁ n₁ m₂ n₂ : Type} [Fintype m₁] [DecidableEq m₁] [Fintype n₁]
    [DecidableEq n₁] [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (A : Matrix m₁ n₁ ℂ) (g : m₂ ≃ m₁) (h : n₂ ≃ n₁) : ‖A.submatrix g h‖ ≤ ‖A‖ := by
  apply opNorm_le_of _ _ (norm_nonneg _)
  intro v
  have e : (A.submatrix g h) *ᵥ v = (A *ᵥ (v ∘ h.symm)) ∘ g := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp]
    rw [← h.sum_comp]
    simp
  rw [e, vnorm_comp_equiv]
  have := vnorm_le_of_opNorm A (v ∘ h.symm)
  rw [vnorm_comp_equiv] at this
  exact this

section Final
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L' : ℕ} (K : Fin (L' + 1) → Type)
  [∀ j, Fintype (K j)] [∀ j, DecidableEq (K j)]

open scoped Matrix.Norms.L2Operator in
lemma core (V : Fin (L' + 1) → Matrix ι ι ℂ) (S : ∀ j, Matrix (ι ⊕ K j) (ι ⊕ K j) ℂ)
    (Γ : ∀ j, Matrix (K j) ι ℂ) (hS : ∀ j, IsTransducer (S j) (V j) (Γ j))
    (hT : ∀ j, IsUnit (1 - tBlock (S j))) :
    IsUnit (1 - tBlock (Sc K S)) ∧ IsTransducer (Sc K S) (orderedProd V) (Gc K V Γ) ∧
      wComplexity (Gc K V Γ) ≤ (L' : ℝ) + ∑ j, wComplexity (Γ j) ∧
      resolventNorm (Sc K S) ≤ (⨆ j, resolventNorm (S j)) + (L' : ℝ) * (1 + ⨆ j, wComplexity (Γ j)) := by
  have hVu : ∀ j, V j ∈ Matrix.unitaryGroup ι ℂ := fun j => (lemma_2_7 (S j) (V j) (Γ j) (hS j) (hT j)).1.1
  set Km := ⨆ j, resolventNorm (S j) with hKm
  set wm := ⨆ j, wComplexity (Γ j) with hwm
  have hR : ∀ j, ‖(1 - tBlock (S j))⁻¹‖ ≤ Km := fun j =>
    le_ciSup (f := fun j => resolventNorm (S j)) (Set.finite_range _).bddAbove j
  have hG : ∀ j, ‖Γ j‖ ^ 2 ≤ wm := fun j =>
    le_ciSup (f := fun j => wComplexity (Γ j)) (Set.finite_range _).bddAbove j
  have hK0 : 0 ≤ Km := (norm_nonneg _).trans (hR 0)
  have hw0 : 0 ≤ wm := (sq_nonneg _).trans (hG 0)
  have hap := apriori K V S Γ hS hT Km wm hR hG hK0 hw0
  have hunit : IsUnit (1 - tBlock (Sc K S)) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x₁ x₂ hx
    have h0 : (1 - tBlock (Sc K S)) *ᵥ (x₁ - x₂) = 0 := by
      rw [Matrix.mulVec_sub, hx, sub_self]
    have h1 := hap (x₁ - x₂)
    rw [h0] at h1
    have hz : vnorm (0 : Priv (ι := ι) K → ℂ) = 0 := by simp [vnorm]
    rw [hz, mul_zero] at h1
    have h2 : vnorm (x₁ - x₂) = 0 := le_antisymm h1 (vnorm_nonneg _)
    unfold vnorm at h2
    rw [Real.sqrt_eq_zero (Finset.sum_nonneg (fun i _ => by positivity))] at h2
    funext p
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h2 p (Finset.mem_univ p)
    have h4 : (x₁ - x₂) p = 0 := by simpa using h3
    exact sub_eq_zero.mp h4
  refine ⟨hunit, ⟨?_, trans_eq K V S Γ hS⟩, w_bound K V hVu Γ, ?_⟩
  · exact submatrix_unitary _ (bd_unitary _ S (fun j => (hS j).1)) _ _
  · unfold resolventNorm
    apply opNorm_le_of _ _ (by positivity)
    intro y
    have h1 := hap ((1 - tBlock (Sc K S))⁻¹ *ᵥ y)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      Matrix.one_mulVec] at h1
    exact h1

end Final

end T32

open T32 TransducerLCU in
open scoped Matrix.Norms.L2Operator in
theorem solution (L : ℕ) (hL : 1 ≤ L) {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Fin L → Type) [∀ j, Fintype (K j)] [∀ j, DecidableEq (K j)] :
    ∃ (n : ℕ) (σ₀ σ₁ : ι ⊕ Fin n ≃ (Σ j : Fin L, ι ⊕ K j)),
      ∀ (V : Fin L → Matrix ι ι ℂ) (S : ∀ j, Matrix (ι ⊕ K j) (ι ⊕ K j) ℂ)
        (Γ : ∀ j, Matrix (K j) ι ℂ),
        (∀ j, IsTransducer (S j) (V j) (Γ j)) → (∀ j, IsUnit (1 - tBlock (S j))) →
        IsUnit (1 - tBlock ((Matrix.blockDiagonal' S).submatrix σ₁ σ₀)) ∧
        ∃ Γc : Matrix (Fin n) ι ℂ,
          IsTransducer ((Matrix.blockDiagonal' S).submatrix σ₁ σ₀) (orderedProd V) Γc ∧
          wComplexity Γc ≤ (L - 1 : ℝ) + ∑ j, wComplexity (Γ j) ∧
          resolventNorm ((Matrix.blockDiagonal' S).submatrix σ₁ σ₀) ≤
            (⨆ j, resolventNorm (S j)) + (L - 1 : ℝ) * (1 + ⨆ j, wComplexity (Γ j)) := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  set e := Fintype.equivFin (Priv (ι := ι) K) with he
  set f : ι ⊕ Fin (Fintype.card (Priv (ι := ι) K)) ≃ ι ⊕ Priv (ι := ι) K :=
    Equiv.sumCongr (Equiv.refl ι) e.symm with hf
  refine ⟨Fintype.card (Priv (ι := ι) K), f.trans (sig0 K), f.trans (sig1 K),
    fun V S Γ hS hT => ?_⟩
  obtain ⟨hU, hTr, hw, hK⟩ := core K V S Γ hS hT
  have hcast : ((L' + 1 : ℕ) : ℝ) - 1 = (L' : ℝ) := by push_cast; ring
  have hSc : (Matrix.blockDiagonal' S).submatrix (f.trans (sig1 K)) (f.trans (sig0 K)) =
      (Sc K S).submatrix f f := rfl
  have htB : tBlock ((Sc K S).submatrix f f) = (tBlock (Sc K S)).submatrix e.symm e.symm := rfl
  have hone : (1 : Matrix (Fin (Fintype.card (Priv (ι := ι) K))) (Fin (Fintype.card (Priv (ι := ι) K))) ℂ) -
      (tBlock (Sc K S)).submatrix e.symm e.symm = (1 - tBlock (Sc K S)).submatrix e.symm e.symm := by
    ext i j
    simp [Matrix.sub_apply, Matrix.one_apply, Matrix.submatrix_apply]
  rw [hSc, htB, hone, hcast]
  refine ⟨(Matrix.isUnit_submatrix_equiv _ _).mpr hU, (Gc K V Γ).submatrix e.symm id, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact submatrix_unitary _ hTr.1 _ _
  · have h1 : Matrix.fromRows (1 : Matrix ι ι ℂ) ((Gc K V Γ).submatrix e.symm id) =
        (Matrix.fromRows (1 : Matrix ι ι ℂ) (Gc K V Γ)).submatrix f (Equiv.refl ι) := by
      ext p b
      cases p <;> rfl
    have h2 : Matrix.fromRows (orderedProd V) ((Gc K V Γ).submatrix e.symm id) =
        (Matrix.fromRows (orderedProd V) (Gc K V Γ)).submatrix f (Equiv.refl ι) := by
      ext p b
      cases p <;> rfl
    rw [h1, h2, Matrix.submatrix_mul_equiv, hTr.2]
  · unfold wComplexity
    have := opNorm_submatrix_le (Gc K V Γ) e.symm (Equiv.refl ι)
    have h3 : ‖(Gc K V Γ).submatrix e.symm id‖ ^ 2 ≤ ‖Gc K V Γ‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) this 2
    unfold wComplexity at hw
    linarith
  · unfold resolventNorm
    rw [htB, hone, Matrix.inv_submatrix_equiv]
    have := opNorm_submatrix_le ((1 - tBlock (Sc K S))⁻¹) e.symm e.symm
    unfold resolventNorm at hK
    linarith
