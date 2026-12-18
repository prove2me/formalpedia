-- Prove2me | solution 1 for LatticeLindbladSim.lemma_3_16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:42:03.248679+00:00
-- url     : https://prove2.me/submissions/cc5cce5f-66cc-4862-b140-f6c1078a0d2b

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation
import Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision
import Definitions.hex_0b.hex_81.Def_LatticeLindbladSim_Compressed
import Theorems.hex_b5.hex_7a.Thm_LatticeLindbladSim_lemma_3_11

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false

open Matrix
open scoped Matrix Kronecker

open LatticeLindbladSim
attribute [local instance] Classical.propDecidable

namespace L316Aux

variable {S : Type} [Fintype S] [DecidableEq S] {P : Type} [Fintype P] [DecidableEq P]

/-- The operator with blocks `A a b` on `S × (P → Fin 2)`. -/
def blk (A : (P → Fin 2) → (P → Fin 2) → Matrix S S ℂ) : Matrix (S × (P → Fin 2)) (S × (P → Fin 2)) ℂ :=
  Matrix.of fun p q => A p.2 q.2 p.1 q.1

lemma blk_apply (A : (P → Fin 2) → (P → Fin 2) → Matrix S S ℂ) (s s' : S) (a b : P → Fin 2) :
    blk A (s, a) (s', b) = A a b s s' := rfl

lemma blk_mul (A B : (P → Fin 2) → (P → Fin 2) → Matrix S S ℂ) :
    blk A * blk B = blk (fun a b => ∑ c, A a c * B c b) := by
  ext ⟨s, a⟩ ⟨s', b⟩
  simp only [Matrix.mul_apply, blk_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rw [Finset.sum_comm]

lemma blk_one : (1 : Matrix (S × (P → Fin 2)) (S × (P → Fin 2)) ℂ) =
    blk (fun a b => if a = b then 1 else 0) := by
  ext ⟨s, a⟩ ⟨s', b⟩
  rw [blk_apply]
  by_cases h : a = b
  · subst h
    simp [Matrix.one_apply]
  · simp [Matrix.one_apply, h]

lemma blk_ext (A B : (P → Fin 2) → (P → Fin 2) → Matrix S S ℂ) (h : ∀ a b, A a b = B a b) :
    blk A = blk B := by
  have : A = B := funext fun a => funext fun b => h a b
  rw [this]

/-- The product formula for factors acting on distinct registers. -/
lemma prod_formula (M : P → Fin 2 → Fin 2 → Matrix S S ℂ) (ℓ : List P) (hℓ : ℓ.Nodup) :
    (ℓ.map fun x => blk (fun a b => if (∀ y, y ≠ x → a y = b y) then M x (a x) (b x) else 0)).prod =
      blk (fun a b => if (∀ y, y ∉ ℓ → a y = b y) then (ℓ.map fun x => M x (a x) (b x)).prod
        else 0) := by
  induction ℓ with
  | nil =>
    rw [List.map_nil, List.prod_nil, blk_one]
    apply blk_ext
    intro a b
    have : (∀ y, y ∉ ([] : List P) → a y = b y) ↔ a = b := by
      constructor
      · intro h; funext y; exact h y (by simp)
      · rintro rfl y _; rfl
    by_cases hab : a = b
    · rw [if_pos hab, if_pos (this.mpr hab)]; simp
    · rw [if_neg hab, if_neg (fun h => hab (this.mp h))]
  | cons x ℓ ih =>
    have hx : x ∉ ℓ := (List.nodup_cons.mp hℓ).1
    rw [List.map_cons, List.prod_cons, ih (List.nodup_cons.mp hℓ).2, blk_mul]
    apply blk_ext
    intro a b
    rw [Finset.sum_eq_single (Function.update a x (b x))]
    · by_cases hab : ∀ y, y ∉ x :: ℓ → a y = b y
      · have h1 : ∀ y, y ≠ x → a y = Function.update a x (b x) y := by
          intro y hy; rw [Function.update_of_ne hy]
        have h2 : ∀ y, y ∉ ℓ → Function.update a x (b x) y = b y := by
          intro y hy
          by_cases hyx : y = x
          · subst hyx; rw [Function.update_self]
          · rw [Function.update_of_ne hyx]
            exact hab y (by simp [hyx, hy])
        rw [if_pos h1, if_pos h2, if_pos hab, Function.update_self, List.map_cons, List.prod_cons]
        congr 2
        apply List.map_congr_left
        intro y hy
        have hyx : y ≠ x := fun h => hx (h ▸ hy)
        rw [Function.update_of_ne hyx]
      · rw [if_neg hab]
        have : ¬ ∀ y, y ∉ ℓ → Function.update a x (b x) y = b y := by
          intro h2
          apply hab
          intro y hy
          have hyx : y ≠ x := fun h => hy (h ▸ List.mem_cons_self)
          have hyl : y ∉ ℓ := fun h => hy (List.mem_cons_of_mem x h)
          have := h2 y hyl
          rwa [Function.update_of_ne hyx] at this
        rw [if_neg this, Matrix.mul_zero]
    · intro c _ hc
      by_cases h1 : ∀ y, y ≠ x → a y = c y
      · by_cases h2 : ∀ y, y ∉ ℓ → c y = b y
        · exfalso
          apply hc
          funext y
          by_cases hyx : y = x
          · subst hyx; rw [Function.update_self]; exact h2 y hx
          · rw [Function.update_of_ne hyx]; exact (h1 y hyx).symm
        · rw [if_neg h2, Matrix.mul_zero]
      · rw [if_neg h1, Matrix.zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Splitting off one register -/

/-- The registers other than `x`. -/
abbrev RestP (x : P) := {y : P // y ≠ x} → Fin 2

/-- The splitting `S × (P → Fin 2) ≃ (S × Fin 2) × RestP x`. -/
def Φ (x : P) : S × (P → Fin 2) ≃ (S × Fin 2) × RestP x :=
  ((Equiv.refl S).prodCongr (Equiv.funSplitAt x (Fin 2))).trans
    (Equiv.prodAssoc S (Fin 2) (RestP x)).symm

/-- The configuration with `α` on register `x` and `r` on the others. -/
def mk (x : P) (α : Fin 2) (r : RestP x) : P → Fin 2 :=
  (Equiv.funSplitAt x (Fin 2)).symm (α, r)

lemma Φ_symm_apply (x : P) (s : S) (α : Fin 2) (r : RestP x) :
    (Φ (S := S) x).symm ((s, α), r) = (s, mk x α r) := rfl

lemma mk_self (x : P) (α : Fin 2) (r : RestP x) : mk x α r x = α := by
  simp [mk, Equiv.funSplitAt_symm_apply]

lemma mk_ne (x : P) (α : Fin 2) (r : RestP x) (y : P) (hy : y ≠ x) :
    mk x α r y = r ⟨y, hy⟩ := by
  simp [mk, Equiv.funSplitAt_symm_apply, hy]

lemma mk_rest_iff (x : P) (α β : Fin 2) (r r' : RestP x) :
    (∀ y, y ≠ x → mk x α r y = mk x β r' y) ↔ r = r' := by
  constructor
  · intro h
    funext ⟨y, hy⟩
    have := h y hy
    rwa [mk_ne _ _ _ y hy, mk_ne _ _ _ y hy] at this
  · rintro rfl y hy
    rw [mk_ne _ _ _ y hy, mk_ne _ _ _ y hy]

lemma lowerQ_mk (x : P) (α β : Fin 2) (r r' : RestP x) :
    lowerQ x (mk x α r) (mk x β r') =
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) α β * (1 : Matrix (RestP x) (RestP x) ℂ) r r' := by
  unfold lowerQ
  simp only [mk_self, mk_rest_iff]
  by_cases hr : r = r'
  · subst hr
    fin_cases α <;> fin_cases β <;> simp [Matrix.single_apply]
  · simp [hr, Matrix.one_apply]

lemma reindex_coupling (L : Op S) (x : P) :
    (coupling L x).submatrix (Φ x).symm (Φ x).symm =
      (L ⊗ₖ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))ᴴ +
        Lᴴ ⊗ₖ Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) ⊗ₖ (1 : Matrix (RestP x) (RestP x) ℂ) := by
  ext ⟨⟨i, b⟩, r⟩ ⟨⟨i', b'⟩, r'⟩
  simp only [Matrix.submatrix_apply, Φ_symm_apply, coupling, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, lowerQ_mk]
  have h1 : star ((1 : Matrix (RestP x) (RestP x) ℂ) r' r) =
      (1 : Matrix (RestP x) (RestP x) ℂ) r r' := by
    by_cases hr : r = r'
    · subst hr; simp
    · simp [Matrix.one_apply, hr, Ne.symm hr]
  rw [star_mul', h1]
  ring

lemma reindex_exp (x : P) (X : Matrix (S × (P → Fin 2)) (S × (P → Fin 2)) ℂ) :
    (NormedSpace.exp X).submatrix (Φ x).symm (Φ x).symm =
      NormedSpace.exp (X.submatrix (Φ x).symm (Φ x).symm) := by
  have h : Matrix.reindexAlgEquiv ℂ ℂ (Φ x) (NormedSpace.exp X) =
      NormedSpace.exp (Matrix.reindexAlgEquiv ℂ ℂ (Φ x) X) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.map_exp (Matrix.reindexAlgEquiv ℂ ℂ (Φ x))
      (continuous_id.matrix_reindex _ _) X
  simpa [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply] using h

/-- `X ↦ X ⊗ 1` as a ring homomorphism. -/
noncomputable def kronOne (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] :
    Matrix m m ℂ →+* Matrix (m × n) (m × n) ℂ where
  toFun X := X ⊗ₖ (1 : Matrix n n ℂ)
  map_one' := Matrix.one_kronecker_one
  map_mul' X Y := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  map_zero' := Matrix.zero_kronecker _
  map_add' X Y := Matrix.add_kronecker X Y _

lemma exp_kron_one {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : Matrix m m ℂ) :
    NormedSpace.exp (X ⊗ₖ (1 : Matrix n n ℂ)) = NormedSpace.exp X ⊗ₖ (1 : Matrix n n ℂ) := by
  have hc : Continuous (kronOne m n) := by
    apply continuous_matrix
    rintro ⟨i, x⟩ ⟨j, y⟩
    exact (continuous_id.matrix_elem i j).mul continuous_const
  have h : kronOne m n (NormedSpace.exp X) = NormedSpace.exp (kronOne m n X) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.map_exp (kronOne m n) hc X
  exact h.symm

/-- Block form of one collision exponential (Lemma 3.11 on register `x`). -/
lemma exp_coupling_blk (L : Op S) (x : P) (δ : ℝ) (hδ : 0 ≤ δ) :
    NormedSpace.exp ((-Complex.I * (Real.sqrt δ : ℂ)) • coupling L x) =
      blk (fun a b => if (∀ y, y ≠ x → a y = b y) then
        ((Real.sqrt δ : ℂ) ^ (if a x = b x then 0 else 1)) • Rblk δ L (a x) (b x) else 0) := by
  apply (Matrix.reindex (Φ (S := S) x) (Φ x)).injective
  simp only [Matrix.reindex_apply]
  have hsm : ∀ (M : Matrix (S × (P → Fin 2)) (S × (P → Fin 2)) ℂ) (c : ℂ),
      (c • M).submatrix (Φ x).symm (Φ x).symm = c • M.submatrix (Φ x).symm (Φ x).symm :=
    fun M c => rfl
  rw [reindex_exp, hsm, reindex_coupling, ← Matrix.smul_kronecker, exp_kron_one,
    LatticeLindbladSim.lemma_3_11 L δ hδ]
  ext ⟨⟨s, α⟩, r⟩ ⟨⟨s', β⟩, r'⟩
  simp only [Matrix.submatrix_apply, Φ_symm_apply, blk_apply, Matrix.kroneckerMap_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, mk_rest_iff, mk_self]
  by_cases hr : r = r'
  · subst hr
    simp only [Matrix.one_apply_eq, mul_one, if_true]
    fin_cases α <;> fin_cases β <;> simp [Fin.sum_univ_two]
  · simp [hr, Matrix.one_apply]

lemma kron_one_mul_blk (X : Matrix S S ℂ) (A : (P → Fin 2) → (P → Fin 2) → Matrix S S ℂ) :
    (X ⊗ₖ (1 : Matrix (P → Fin 2) (P → Fin 2) ℂ)) * blk A = blk (fun a b => X * A a b) := by
  ext ⟨s, a⟩ ⟨s', b⟩
  simp only [Matrix.mul_apply, blk_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply]
  rw [Finset.sum_comm]
  simp

/-- Block form of one factor `e^{-iδh} e^{-i√δ V_x}` of `Û`. -/
lemma factor_blk (h L : Op S) (x : P) (δ : ℝ) (hδ : 0 ≤ δ) :
    NormedSpace.exp ((-Complex.I * (δ : ℂ)) • (h ⊗ₖ (1 : Matrix (P → Fin 2) (P → Fin 2) ℂ))) *
      NormedSpace.exp ((-Complex.I * (Real.sqrt δ : ℂ)) • coupling L x) =
    blk (fun a b => if (∀ y, y ≠ x → a y = b y) then
      ((Real.sqrt δ : ℂ) ^ (if a x = b x then 0 else 1)) •
        (NormedSpace.exp ((-Complex.I * (δ : ℂ)) • h) * Rblk δ L (a x) (b x)) else 0) := by
  rw [exp_coupling_blk L x δ hδ, ← Matrix.smul_kronecker, exp_kron_one, kron_one_mul_blk]
  apply blk_ext
  intro a b
  split_ifs <;> simp [Matrix.mul_smul]

lemma list_prod_smul {ι : Type} (l : List ι) (c : ι → ℂ) (N : ι → Matrix S S ℂ) :
    (l.map fun x => c x • N x).prod = (l.map c).prod • (l.map N).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons, smul_mul_smul_comm]

lemma blk_sum_single (A : (P → Fin 2) → (P → Fin 2) → Matrix S S ℂ) :
    (∑ a : P → Fin 2, ∑ b : P → Fin 2, A a b ⊗ₖ Matrix.single a b (1 : ℂ)) = blk A := by
  ext ⟨s, a⟩ ⟨s', b⟩
  rw [blk_apply, Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp [Matrix.kroneckerMap_apply, Matrix.single_apply]
    · intro b' _ hb'
      simp [Matrix.kroneckerMap_apply, Matrix.single_apply, Ne.symm hb', hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha'
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro b' _
    simp [Matrix.kroneckerMap_apply, Matrix.single_apply, Ne.symm ha', ha']
  · intro h; exact absurd (Finset.mem_univ _) h

end L316Aux


open L316Aux in
/-- **Lemma 3.16** (arXiv:2609.36203v1, p. 19). The matrix elements of the excitation-truncated
collision unitary are `⟨a|Π^{≤n_c} Û Π^{≤n_c}|b⟩ = √δ^{|a △ b|} R^(δ)_{a,b}` for `a, b ∈ B^{≤n_c}`. -/
theorem solution (n d : ℕ) (C : CollSetting n d) (hC : C.Admissible) (nc : ℕ) (hnc : 1 ≤ nc) :
    C.projB nc * C.hatU * C.projB nc =
      ∑ a : C.Cfg, ∑ b : C.Cfg,
        if C.InB nc a ∧ C.InB nc b then
          ((Real.sqrt C.δ : ℂ) ^ C.symmDiffCard a b) • (C.Rab a b ⊗ₖ Matrix.single a b (1 : ℂ))
        else 0 := by
  have hδ : 0 ≤ C.δ := hC.1.le
  set ℓ : List C.Pos := ((List.ofFn fun τ : Fin C.T0 =>
    (List.ofFn fun j : Fin C.K => ((j, τ) : C.Pos)).reverse).reverse).flatten with hℓ
  have hmem : ∀ x : C.Pos, x ∈ ℓ := by
    rintro ⟨j, τ⟩
    rw [hℓ, List.mem_flatten]
    refine ⟨(List.ofFn fun j : Fin C.K => ((j, τ) : C.Pos)).reverse, ?_, ?_⟩
    · rw [List.mem_reverse, List.mem_ofFn]
      exact ⟨τ, rfl⟩
    · rw [List.mem_reverse, List.mem_ofFn]
      exact ⟨j, rfl⟩
  have hnd : ℓ.Nodup := by
    rw [hℓ, List.nodup_flatten]
    constructor
    · intro l hl
      rw [List.mem_reverse, List.mem_ofFn] at hl
      obtain ⟨τ, rfl⟩ := hl
      rw [List.nodup_reverse, List.nodup_ofFn]
      intro j j' h
      exact (Prod.mk.inj h).1
    · rw [List.pairwise_reverse, List.pairwise_ofFn]
      intro τ τ' hττ'
      intro x hx hx'
      rw [List.mem_reverse, List.mem_ofFn] at hx hx'
      obtain ⟨j, rfl⟩ := hx
      obtain ⟨j', hj'⟩ := hx'
      have := congrArg Prod.snd hj'
      simp only at this
      exact absurd this (ne_of_lt hττ')
  set M : C.Pos → Fin 2 → Fin 2 → Op (Sys n d) := fun x α β =>
    ((Real.sqrt C.δ : ℂ) ^ (if α = β then 0 else 1)) •
      (NormedSpace.exp ((-Complex.I * (C.δ : ℂ)) • C.h x.1) * Rblk C.δ (C.L x.1) α β) with hM
  have hU : C.hatU = (ℓ.map fun x => blk (fun a b =>
      if (∀ y, y ≠ x → a y = b y) then M x (a x) (b x) else 0)).prod := by
    unfold CollSetting.hatU
    simp only [hℓ, List.map_flatten, List.prod_flatten, List.map_reverse, List.map_ofFn,
      Function.comp_def, factor_blk _ _ _ C.δ hδ]
    rfl
  have hR : ∀ a b : C.Cfg, (ℓ.map fun x => M x (a x) (b x)).prod =
      ((Real.sqrt C.δ : ℂ) ^ C.symmDiffCard a b) • C.Rab a b := by
    intro a b
    rw [hM]
    simp only
    rw [list_prod_smul]
    congr 1
    · rw [← List.prod_toFinset _ hnd]
      have hu : ℓ.toFinset = Finset.univ := by
        ext x; simp [hmem x]
      rw [hu, Finset.prod_pow_eq_pow_sum]
      congr 1
      unfold CollSetting.symmDiffCard
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : a x = b x <;> simp [h]
    · unfold CollSetting.Rab
      simp only [hℓ, List.map_flatten, List.prod_flatten, List.map_reverse, List.map_ofFn,
        Function.comp_def]
  have hP : C.projB nc = blk (fun a b : C.Cfg => if a = b then
      (if C.InB nc a then (1 : Op (Sys n d)) else 0) else 0) := by
    ext ⟨s, a⟩ ⟨s', b⟩
    rw [blk_apply]
    unfold CollSetting.projB
    rw [Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hss : s = s'
      · subst hss
        by_cases hB : C.InB nc a <;> simp [hB]
      · have : (s, a) ≠ (s', a) := fun h => hss (Prod.mk.inj h).1
        rw [if_neg this]
        by_cases hB : C.InB nc a <;> simp [hB, Matrix.one_apply, hss]
    · have : (s, a) ≠ (s', b) := fun h => hab (Prod.mk.inj h).2
      rw [if_neg this, if_neg hab]
      rfl
  rw [hU, prod_formula M ℓ hnd, hP, blk_mul, blk_mul]
  have hrhs : (∑ a : C.Cfg, ∑ b : C.Cfg,
        if C.InB nc a ∧ C.InB nc b then
          ((Real.sqrt C.δ : ℂ) ^ C.symmDiffCard a b) • (C.Rab a b ⊗ₖ Matrix.single a b (1 : ℂ))
        else 0) = ∑ a : C.Cfg, ∑ b : C.Cfg,
          (if C.InB nc a ∧ C.InB nc b then
            ((Real.sqrt C.δ : ℂ) ^ C.symmDiffCard a b) • C.Rab a b else 0) ⊗ₖ
              Matrix.single a b (1 : ℂ) := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    split_ifs
    · rw [Matrix.smul_kronecker]
    · rw [Matrix.zero_kronecker]
  rw [hrhs, blk_sum_single]
  apply blk_ext
  intro a b
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp only [if_true]
      have hall : ∀ y, y ∉ ℓ → a y = b y := fun y hy => absurd (hmem y) hy
      rw [if_pos hall, hR]
      by_cases ha : C.InB nc a <;> by_cases hb : C.InB nc b <;> simp [ha, hb]
    · intro c _ hc
      rw [if_neg (Ne.symm hc), Matrix.zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    rw [if_neg hc, Matrix.mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
