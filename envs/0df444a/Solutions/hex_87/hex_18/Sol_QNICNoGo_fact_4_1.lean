-- Prove2me | solution 1 for QNICNoGo.fact_4_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:34:11.243939+00:00
-- url     : https://prove2.me/submissions/7a898f66-4be5-4c22-b72c-02c32f92ac40

import Definitions.hex_99.hex_19.Def_QNICNoGo_Supermap

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Matrix ComplexOrder

open QNICNoGo

namespace QNICAux39F

open Matrix

section simps
variable {a b e : Type}

@[simp] lemma entryL_apply' (i : a) (j : b) (X : Matrix a b ℂ) : entryL i j X = X i j := rfl

@[simp] lemma matOfLin_apply' {V : Type} [AddCommMonoid V] [Module ℂ V] {b' c' : Type}
    (L : b' → c' → (V →ₗ[ℂ] ℂ)) (v : V) (i : b') (j : c') : matOfLin L v i j = L i j v := rfl

@[simp] lemma prependL_apply' (τ : Matrix e e ℂ) (X : Matrix a a ℂ) (i j : e × a) :
    prependL τ X i j = τ i.1 j.1 * X i.2 j.2 := rfl

@[simp] lemma appendR_apply' (τ : Matrix e e ℂ) (X : Matrix a a ℂ) (i j : a × e) :
    appendR τ X i j = τ i.2 j.2 * X i.1 j.1 := rfl

@[simp] lemma blkR_apply' (e₁ e₂ : e) (X : Matrix (a × e) (a × e) ℂ) (x y : a) :
    blkR e₁ e₂ X x y = X (x, e₁) (y, e₂) := rfl

@[simp] lemma blkL_apply' (e₁ e₂ : e) (X : Matrix (e × a) (e × a) ℂ) (x y : a) :
    blkL e₁ e₂ X x y = X (e₁, x) (e₂, y) := rfl

@[simp] lemma rei_apply' (σ : a ≃ b) (X : Matrix a a ℂ) (i j : b) :
    rei σ X i j = X (σ.symm i) (σ.symm j) := rfl

@[simp] lemma ptr1_apply' [Fintype e] (X : Matrix (e × a) (e × a) ℂ) (i j : a) :
    ptr1 X i j = ∑ k : e, X (k, i) (k, j) := by
  simp [ptr1, LinearMap.sum_apply]

@[simp] lemma ptr2_apply' [Fintype e] (X : Matrix (a × e) (a × e) ℂ) (i j : a) :
    ptr2 X i j = ∑ k : e, X (i, k) (j, k) := by
  simp [ptr2, LinearMap.sum_apply]

@[simp] lemma mulLeftL_apply' [Fintype a] (P X : Matrix a a ℂ) : mulLeftL P X = P * X := rfl

@[simp] lemma ampR_apply' {c : Type} (N : LMap a c) (X : Matrix (a × e) (a × e) ℂ) (i j : c × e) :
    ampR N e X i j = N (blkR i.2 j.2 X) i.1 j.1 := rfl

@[simp] lemma ampL_apply' {c : Type} (N : LMap a c) (X : Matrix (e × a) (e × a) ℂ) (i j : e × c) :
    ampL e N X i j = N (blkL i.1 j.1 X) i.2 j.2 := rfl

@[simp] lemma phiPlus_apply' [Fintype a] [DecidableEq a] (i j : a × a) :
    phiPlus a i j = if i.1 = i.2 ∧ j.1 = j.2 then ((Fintype.card a : ℂ))⁻¹ else 0 := rfl

end simps

variable {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

lemma blk_X (ρ : Matrix (a × b) (a × b) ℂ) (z x z2 x2 : a) :
    blkR (z, x) (z2, x2) (rei (bellEq₁ a b) (prependL (phiPlus a) ρ)) =
      ((Fintype.card a : ℂ))⁻¹ • prependL (ketbra z z2) (blkL x x2 ρ) := by
  ext p q
  simp [bellEq₁, ketbra, Matrix.single_apply]
  done

/-- The map `B_N(σ) = |a|⁻² ∑_{w,w'} ⟨w'| N(|w'⟩⟨w| ⊗ σ) |w⟩`. -/
noncomputable def redMap (N : LMap (a × b) (a × c)) : LMap b c :=
  ((Fintype.card a : ℂ) ^ 2)⁻¹ • ∑ w : a, ∑ w' : a, blkL w' w ∘ₗ N ∘ₗ prependL (ketbra w' w)

lemma kron_phi_one : Matrix.kronecker (phiPlus a) (1 : Matrix (a × c) (a × c) ℂ) =
    Matrix.of fun p q => phiPlus a p.1 q.1 * (if p.2 = q.2 then 1 else 0) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp [Matrix.kronecker_apply, Matrix.one_apply]

lemma sum_diag {β : Type} [AddCommMonoid β] (f : a × a → β) :
    ∑ k : a × a, (if k.1 = k.2 then f k else 0) = ∑ w : a, f (w, w) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [Finset.sum_ite_eq]

lemma ptr1_phi_mul (W : Matrix ((a × a) × (a × c)) ((a × a) × (a × c)) ℂ) (i j : a × c) :
    ptr1 (Matrix.kronecker (phiPlus a) (1 : Matrix (a × c) (a × c) ℂ) * W) i j =
      ((Fintype.card a : ℂ))⁻¹ * ∑ w : a, ∑ w' : a, W ((w', w'), i) ((w, w), j) := by
  rw [kron_phi_one, ptr1_apply']
  have h1 : ∀ k : a × a, ((Matrix.of fun p q : (a × a) × (a × c) =>
      phiPlus a p.1 q.1 * (if p.2 = q.2 then (1 : ℂ) else 0)) * W) (k, i) (k, j) =
      ∑ u : a × a, (if k.1 = k.2 then (if u.1 = u.2 then
        ((Fintype.card a : ℂ))⁻¹ * W (u, i) (k, j) else 0) else 0) := by
    intro k
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Matrix.of_apply, phiPlus_apply', mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    by_cases hk : k.1 = k.2 <;> by_cases hu : u.1 = u.2 <;> simp [hk, hu]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ u : a × a, ∑ k : a × a, (if k.1 = k.2 then (if u.1 = u.2 then
        ((Fintype.card a : ℂ))⁻¹ * W (u, i) (k, j) else 0) else 0) =
      ∑ w : a, (if u.1 = u.2 then ((Fintype.card a : ℂ))⁻¹ * W (u, i) ((w, w), j) else 0) :=
    fun u => sum_diag _
  simp only [h2]
  rw [Finset.sum_comm]
  have h3 : ∀ w : a, ∑ u : a × a, (if u.1 = u.2 then
      ((Fintype.card a : ℂ))⁻¹ * W (u, i) ((w, w), j) else 0) =
      ∑ w' : a, ((Fintype.card a : ℂ))⁻¹ * W ((w', w'), i) ((w, w), j) :=
    fun w => sum_diag _
  simp only [h3, ← Finset.mul_sum]


lemma bellProj_eq (N : LMap (a × b) (a × c)) : bellProj a b c N = ampL a (redMap N) := by
  apply LinearMap.ext
  intro ρ
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  have hb : bellProj a b c N ρ = ptr1 (Matrix.kronecker (phiPlus a)
      (1 : Matrix (a × c) (a × c) ℂ) * rei (bellEq₂ a c)
        (ampR N (a × a) (rei (bellEq₁ a b) (prependL (phiPlus a) ρ)))) := rfl
  rw [hb, ptr1_phi_mul]
  simp only [rei_apply', ampR_apply']
  simp only [bellEq₂, Equiv.coe_fn_symm_mk, blk_X, map_smul, Matrix.smul_apply, smul_eq_mul]
  simp only [ampL_apply', redMap, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, Matrix.smul_apply, Matrix.sum_apply, blkL_apply', smul_eq_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
  ring

/-! ### Complete positivity toolkit -/

lemma blkR_ampR {α β e : Type} (M : LMap α β) (Z : Matrix (α × e) (α × e) ℂ) (e₁ e₂ : e) :
    blkR e₁ e₂ (ampR M e Z) = M (blkR e₁ e₂ Z) := by
  ext x y; rfl

lemma ampR_comp {α β γ e : Type} (N : LMap β γ) (M : LMap α β) :
    ampR (N ∘ₗ M) e = ampR N e ∘ₗ ampR M e := by
  apply LinearMap.ext; intro Z; ext i j
  simp only [ampR_apply', LinearMap.comp_apply, blkR_ampR]

lemma isCP_comp {α β γ : Type} {N : LMap β γ} {M : LMap α β} (hN : IsCP N) (hM : IsCP M) :
    IsCP (N ∘ₗ M) := by
  intro e _ _ Z hZ
  rw [ampR_comp, LinearMap.comp_apply]
  exact hN e _ (hM e Z hZ)

lemma isCP_rei {α β : Type} (σ : α ≃ β) : IsCP (rei σ) := by
  intro e _ _ Z hZ
  have h : ampR (rei σ) e Z = Z.submatrix (fun p : β × e => (σ.symm p.1, p.2))
      (fun p : β × e => (σ.symm p.1, p.2)) := by
    ext i j; rfl
  rw [h]
  exact hZ.submatrix _

lemma isCP_prependL {α e' : Type} [Fintype α] [Fintype e'] [DecidableEq e'] (τ : Matrix e' e' ℂ)
    (hτ : τ.PosSemidef) : IsCP (prependL (a := α) τ) := by
  intro e _ _ Z hZ
  have h : ampR (prependL (a := α) τ) e Z = (Matrix.kronecker τ Z).submatrix
      (fun p : (e' × α) × e => (p.1.1, (p.1.2, p.2)))
      (fun p : (e' × α) × e => (p.1.1, (p.1.2, p.2))) := by
    ext i j; rfl
  rw [h]
  exact (hτ.kronecker hZ).submatrix _

lemma kron_one_eq {α β e : Type} [DecidableEq e] (V : Matrix β α ℂ) :
    Matrix.kronecker V (1 : Matrix e e ℂ) =
      Matrix.of fun (p : β × e) (q : α × e) => V p.1 q.1 * (if p.2 = q.2 then 1 else 0) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp [Matrix.kronecker_apply, Matrix.one_apply]

lemma ampR_conjL {α β e : Type} [Fintype α] [Fintype β] [Fintype e] [DecidableEq e]
    (V : Matrix β α ℂ) (Z : Matrix (α × e) (α × e) ℂ) :
    ampR (conjL V) e Z = Matrix.kronecker V (1 : Matrix e e ℂ) * Z *
      (Matrix.kronecker V (1 : Matrix e e ℂ))ᴴ := by
  rw [kron_one_eq]
  ext ⟨i, f₁⟩ ⟨j, f₂⟩
  simp only [ampR_apply', conjL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
    blkR_apply', Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  simp [Finset.sum_mul, mul_ite, ite_mul, Finset.sum_ite_eq]
  simp only [apply_ite (starRingEnd ℂ), map_zero, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

lemma isCP_conjL {α β : Type} [Fintype α] [Fintype β] (V : Matrix β α ℂ) : IsCP (conjL V) := by
  intro e _ _ Z hZ
  rw [ampR_conjL]
  exact hZ.mul_mul_conjTranspose_same _

/-! ### The two halves of the Bell projection -/

lemma phiPlus_eq : phiPlus a = ((Fintype.card a : ℂ))⁻¹ •
    vecMulVec (fun k : a × a => if k.1 = k.2 then (1 : ℂ) else 0)
      (star (fun k : a × a => if k.1 = k.2 then (1 : ℂ) else 0)) := by
  ext i j
  simp only [phiPlus_apply', Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;> simp [hi, hj]

lemma phiPlus_psd : (phiPlus a).PosSemidef := by
  rw [phiPlus_eq]
  refine (posSemidef_vecMulVec_self_star _).smul ?_
  have : ((Fintype.card a : ℂ))⁻¹ = (((Fintype.card a : ℝ))⁻¹ : ℝ) := by push_cast; rfl
  rw [this]
  exact Complex.zero_le_real.mpr (by positivity)

lemma trace_rei {α β : Type} [Fintype α] [Fintype β] (σ : α ≃ β) (W : Matrix α α ℂ) :
    (rei σ W).trace = W.trace := by
  simp only [Matrix.trace, Matrix.diag, rei_apply']
  exact Equiv.sum_comp σ.symm (fun j => W j j)

/-- The "preparation" half `X(ρ) = Φ⁺ ⊗ ρ`, reordered. -/
noncomputable abbrev Xpart (a b : Type) [Fintype a] [DecidableEq a] :
    LMap (a × b) ((a × b) × (a × a)) :=
  rei (bellEq₁ a b) ∘ₗ prependL (phiPlus a)

/-- The coefficient `|a|^{-1/2}`. -/
noncomputable def kap (a : Type) [Fintype a] : ℂ := (((Real.sqrt (Fintype.card a))⁻¹ : ℝ) : ℂ)

lemma kap_sq : kap a * star (kap a) = ((Fintype.card a : ℂ))⁻¹ := by
  rw [kap, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast; rfl

/-- `⟨Φ⁺|_{ZA'} ⊗ 1_{AC}` as a matrix `(A ⊗ C) ← (Z ⊗ A') ⊗ (A ⊗ C)`. -/
noncomputable def V0 (a c : Type) [Fintype a] [DecidableEq a] [DecidableEq c] :
    Matrix (a × c) ((a × a) × (a × c)) ℂ :=
  Matrix.of fun i u => if u.2 = i ∧ u.1.1 = u.1.2 then kap a else 0

lemma V0_sum_left (f : (a × a) × (a × c) → ℂ) (i : a × c) :
    ∑ u, V0 a c i u * f u = kap a * ∑ w : a, f ((w, w), i) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum, ← sum_diag (fun u : a × a => kap a * f (u, i))]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [V0, Matrix.of_apply, ite_and, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]

lemma V0_sum_right (g : (a × a) × (a × c) → ℂ) (j : a × c) :
    ∑ v, g v * star (V0 a c j v) = star (kap a) * ∑ w : a, g ((w, w), j) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum, ← sum_diag (fun u : a × a => star (kap a) * g (u, j))]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [V0, Matrix.of_apply, ite_and, apply_ite star, star_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  split_ifs <;> ring

lemma conjL_V0 : (conjL (V0 a c) : LMap ((a × a) × (a × c)) (a × c)) =
    ptr1 ∘ₗ mulLeftL (Matrix.kronecker (phiPlus a) (1 : Matrix (a × c) (a × c) ℂ)) := by
  apply LinearMap.ext; intro W; ext i j
  rw [LinearMap.comp_apply, mulLeftL_apply', ptr1_phi_mul]
  simp only [conjL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [V0_sum_right (fun v : (a × a) × (a × c) => ∑ u : (a × a) × (a × c), V0 a c i u * W u v) j]
  have hl : ∀ v, ∑ u, V0 a c i u * W u v = kap a * ∑ w' : a, W ((w', w'), i) v :=
    fun v => V0_sum_left (fun u => W u v) i
  simp only [hl]
  rw [← kap_sq]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
  ring

lemma V0_mul_conj [Nonempty a] : V0 a c * (V0 a c)ᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [V0_sum_right (fun v => V0 a c i v) j]
  simp only [V0, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [and_true, if_true]
    have h2 : ∀ w : a, (if w = w then kap a else 0) = kap a := fun w => if_pos rfl
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hk := kap_sq (a := a)
    have hn : (Fintype.card a : ℂ) * ((Fintype.card a : ℂ))⁻¹ = 1 :=
      mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
    linear_combination (Fintype.card a : ℂ) * hk + hn
  · simp [Ne.symm hij, hij]

/-- The "measurement" half `Y(W) = Tr_{ZA'}[(Φ⁺ ⊗ 1) W]`, after reordering. -/
noncomputable abbrev Ypart (a c : Type) [Fintype a] [DecidableEq a] [Fintype c] [DecidableEq c] :
    LMap ((a × c) × (a × a)) (a × c) :=
  ptr1 ∘ₗ mulLeftL (Matrix.kronecker (phiPlus a) (1 : Matrix (a × c) (a × c) ℂ)) ∘ₗ
    rei (bellEq₂ a c)

lemma Ypart_eq : Ypart a c = conjL (V0 a c) ∘ₗ rei (bellEq₂ a c) := by
  rw [conjL_V0]; rfl

lemma trace_prependL {α e' : Type} [Fintype α] [Fintype e'] (τ : Matrix e' e' ℂ)
    (W : Matrix α α ℂ) : (prependL τ W).trace = τ.trace * W.trace := by
  simp only [Matrix.trace, Matrix.diag, prependL_apply']
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma trace_phiPlus [Nonempty a] : (phiPlus a).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, phiPlus_apply', and_self]
  rw [sum_diag (fun _ : a × a => ((Fintype.card a : ℂ))⁻¹)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card a : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma Xpart_subchannel : IsSubchannel (Xpart a b) := by
  refine ⟨isCP_comp (isCP_rei _) (isCP_prependL _ phiPlus_psd), ?_⟩
  intro W hW
  rw [LinearMap.comp_apply, trace_rei, trace_prependL]
  rcases isEmpty_or_nonempty a with ha | ha
  · simp [Matrix.trace]
  · rw [trace_phiPlus, one_mul]

lemma re_trace_mul_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  open scoped MatrixOrder in
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have h1 : (star C * C * B).trace = (C * B * Cᴴ).trace := by
    rw [star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 := (hB.mul_mul_conjTranspose_same C).trace_nonneg
  rw [h1]
  exact (Complex.nonneg_iff.mp h2).1

lemma Ypart_subchannel : IsSubchannel (Ypart a c) := by
  refine ⟨?_, ?_⟩
  · rw [Ypart_eq]
    exact isCP_comp (isCP_conjL _) (isCP_rei _)
  · intro W hW
    rw [Ypart_eq, LinearMap.comp_apply]
    have hW' : (rei (bellEq₂ a c) W).PosSemidef := hW.submatrix _
    rw [← trace_rei (bellEq₂ a c) W]
    set W' := rei (bellEq₂ a c) W
    rcases isEmpty_or_nonempty a with ha | ha
    · simp [Matrix.trace]
    · have hP : ((V0 a c)ᴴ * V0 a c) * ((V0 a c)ᴴ * V0 a c) = (V0 a c)ᴴ * V0 a c := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (V0 a c), V0_mul_conj, Matrix.one_mul]
      have hPh : ((V0 a c)ᴴ * V0 a c)ᴴ = (V0 a c)ᴴ * V0 a c := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose]
      have h1P : (1 - (V0 a c)ᴴ * V0 a c).PosSemidef := by
        have e : 1 - (V0 a c)ᴴ * V0 a c =
            (1 - (V0 a c)ᴴ * V0 a c)ᴴ * (1 - (V0 a c)ᴴ * V0 a c) := by
          rw [conjTranspose_sub, conjTranspose_one, hPh, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP]
          abel
        rw [e]; exact posSemidef_conjTranspose_mul_self _
      have htr : (conjL (V0 a c) W').trace = ((V0 a c)ᴴ * V0 a c * W').trace := by
        simp only [conjL, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      have hnn := re_trace_mul_nonneg h1P hW'
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hnn
      rw [htr]
      linarith

lemma blkL_prependL_ketbra (σ : Matrix b b ℂ) (w w' : a) :
    blkL w' w (prependL (ketbra w' w) σ) = σ := by
  ext y y2
  simp [ketbra]

lemma redMap_ampL [Nonempty a] (B : LMap b c) : redMap (ampL a B) = B := by
  apply LinearMap.ext; intro σ; ext y y2
  simp only [redMap, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    Matrix.smul_apply, Matrix.sum_apply, blkL_apply', ampL_apply', smul_eq_mul,
    blkL_prependL_ketbra, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card a : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

end QNICAux39F

open QNICAux39F

theorem solution {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] :
    IsRetraction (bellProj a b c) (idTensorSet a b c) ∧
      (∀ N : LMap (a × b) (a × c), bellProj a b c N ∈ idTensorSet a b c) ∧
      PhysReal (bellProj a b c) := by
  have hmem : ∀ N : LMap (a × b) (a × c), bellProj a b c N ∈ idTensorSet a b c :=
    fun N => ⟨redMap N, bellProj_eq N⟩
  refine ⟨⟨fun N _ => hmem N, ?_⟩, hmem, ?_⟩
  · rintro m ⟨B, rfl⟩
    rcases isEmpty_or_nonempty a with ha | ha
    · apply LinearMap.ext; intro ρ; ext i j
      exact (IsEmpty.false i.1).elim
    · rw [bellProj_eq, redMap_ampL]
  · exact ⟨a × a, inferInstance, inferInstance, Xpart a b, Ypart a c, Xpart_subchannel,
      Ypart_subchannel, fun N => rfl⟩
