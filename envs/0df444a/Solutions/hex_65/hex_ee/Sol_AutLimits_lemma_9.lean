-- Prove2me | solution 1 for AutLimits.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:34:29.942333+00:00
-- url     : https://prove2.me/submissions/98b700e7-2070-4536-8217-eb48d4915a91

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

namespace P2M_65ee93f8

set_option linter.unusedSectionVars false

variable {Q : Type} [Fintype Q] [DecidableEq Q]

@[simp] lemma qubitOf_inl' (i : Q) : qubitOf (Sum.inl i : Q ⊕ Q) = i := rfl
@[simp] lemma qubitOf_inr' (i : Q) : qubitOf (Sum.inr i : Q ⊕ Q) = i := rfl
@[simp] lemma bitType_inl' (i : Q) : bitType (Sum.inl i : Q ⊕ Q) = 0 := rfl
@[simp] lemma bitType_inr' (i : Q) : bitType (Sum.inr i : Q ⊕ Q) = 1 := rfl

/-- Restriction of a binary vector to the qubits satisfying `P`. -/
def projL (P : Q → Prop) [DecidablePred P] : BVec Q →ₗ[ZMod 2] BVec Q where
  toFun v := fun p => if P (qubitOf p) then v p else 0
  map_add' v w := by
    funext p
    by_cases h : P (qubitOf p) <;> simp [h]
  map_smul' c v := by
    funext p
    by_cases h : P (qubitOf p) <;> simp [h]

lemma projL_apply (P : Q → Prop) [DecidablePred P] (v : BVec Q) (p : Q ⊕ Q) :
    projL P v p = if P (qubitOf p) then v p else 0 := rfl

/-- If restriction to the qubits satisfying `P` preserves the stabilizer space of an
indecomposable code, then `P` holds everywhere or nowhere. -/
lemma split_of_proj {k : ℕ} (C : StabilizerCode Q k) (hC : ¬ IsDecomposable C)
    (P : Q → Prop) [DecidablePred P]
    (hA : ∀ v ∈ C.space, projL P v ∈ C.space) :
    (∀ i, ¬ P i) ∨ (∀ i, P i) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1 h2
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  apply hC
  have hB : ∀ v ∈ C.space, projL (fun i => ¬ P i) v ∈ C.space := by
    intro v hv
    have : projL (fun i => ¬ P i) v = v - projL P v := by
      funext p
      by_cases h : P (qubitOf p) <;> simp [projL_apply, h]
    rw [this]
    exact C.space.sub_mem hv (hA v hv)
  refine ⟨{i | P i}, ⟨i, hi⟩, ⟨j, hj⟩, C.space.map (projL P),
    C.space.map (projL (fun i => ¬ P i)), ?_, ?_, ?_⟩
  · rintro _ ⟨w, _, rfl⟩ q hq
    simp only [Set.mem_ofPred_eq] at hq
    exact ⟨by simp [projL_apply, hq], by simp [projL_apply, hq]⟩
  · rintro _ ⟨w, _, rfl⟩ q hq
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hq
    exact ⟨by simp [projL_apply, hq], by simp [projL_apply, hq]⟩
  · apply le_antisymm
    · intro v hv
      have hsplit : v = projL P v + projL (fun i => ¬ P i) v := by
        funext p
        by_cases h : P (qubitOf p) <;> simp [projL_apply, h]
      rw [hsplit]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hv) (Submodule.mem_map_of_mem hv)
    · apply sup_le
      · rintro _ ⟨w, hw, rfl⟩
        exact hA w hw
      · rintro _ ⟨w, hw, rfl⟩
        exact hB w hw

lemma sum_ite_helper (a b : Q) (x : ZMod 2) (y : Q → ZMod 2) :
    (∑ c, (if a = c then x else 0) * (if c = b then y c else 0)) =
      if a = b then x * y a else 0 := by
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b <;> simp [h]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

lemma lm_ll (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (a b : Q) :
    localMat V (Sum.inl a) (Sum.inl b) = if a = b then V a 0 0 else 0 := rfl
lemma lm_lr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (a b : Q) :
    localMat V (Sum.inl a) (Sum.inr b) = if a = b then V a 0 1 else 0 := rfl
lemma lm_rl (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (a b : Q) :
    localMat V (Sum.inr a) (Sum.inl b) = if a = b then V a 1 0 else 0 := rfl
lemma lm_rr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (a b : Q) :
    localMat V (Sum.inr a) (Sum.inr b) = if a = b then V a 1 1 else 0 := rfl

lemma localMat_mul (V W : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    localMat V * localMat W = localMat (fun i => V i * W i) := by
  ext p q
  cases p <;> cases q <;>
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, lm_ll, lm_lr, lm_rl, lm_rr]
    rw [sum_ite_helper, sum_ite_helper]
    split_ifs with h
    · subst h
      simp [Fin.sum_univ_two]
    · simp

lemma localMat_one : localMat (fun _ : Q => (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 1 := by
  ext p q
  cases p <;> cases q <;>
  · simp only [lm_ll, lm_lr, lm_rl, lm_rr]
    split_ifs with h <;> simp [h, Matrix.one_apply]

lemma localMat_add (V W : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    localMat V + localMat W = localMat (fun i => V i + W i) := by
  ext p q
  cases p <;> cases q <;>
  · simp only [Matrix.add_apply, lm_ll, lm_lr, lm_rl, lm_rr]
    split_ifs with h <;> simp

lemma localMat_pow (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (n : ℕ) :
    localMat V ^ n = localMat (fun i => V i ^ n) := by
  induction n with
  | zero => simp [localMat_one]
  | succ n ih => rw [pow_succ, ih, localMat_mul]; simp [pow_succ]

lemma localMat_ind_mulVec (P : Q → Prop) [DecidablePred P] (v : BVec Q) :
    localMat (fun i => if P i then (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) else 0) *ᵥ v =
      projL P v := by
  funext p
  rw [projL_apply]
  cases p with
  | inl a =>
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, lm_ll, lm_lr, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
    by_cases ha : P a <;> simp [ha]
  | inr a =>
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, lm_rl, lm_rr, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
    by_cases ha : P a <;> simp [ha]

lemma lm_mulVec_inl (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (v : BVec Q) (a : Q) :
    (localMat V *ᵥ v) (Sum.inl a) = V a 0 0 * v (Sum.inl a) + V a 0 1 * v (Sum.inr a) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, lm_ll, lm_lr, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

lemma lm_mulVec_inr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (v : BVec Q) (a : Q) :
    (localMat V *ᵥ v) (Sum.inr a) = V a 1 0 * v (Sum.inl a) + V a 1 1 * v (Sum.inr a) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, lm_rl, lm_rr, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

lemma key6 : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod 2), X.det ≠ 0 →
    X = cI ∨ X = cS ∨ X = cHSH ∨ X = cH ∨ X = cHS ∨ X = cSH := by
  unfold cI cS cHSH cH cHS cSH
  decide

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

lemma permMat_one : permMat (1 : Equiv.Perm Q) = 1 := by
  ext p q
  simp [permMat, Matrix.one_apply]

lemma mask_eq (m x : Q → ZMod 2) :
    (fun i => if m i = 1 then x i else 0) = fun i => m i * x i := by
  funext i
  rcases zmod2_cases (m i) with h | h <;> simp [h]

end P2M_65ee93f8

open P2M_65ee93f8

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : CSSCode Q k)
    (hC : ¬ IsDecomposable C.toStabilizerCode) (hS : IsSSD C) (V : Q → GL (Fin 2) (ZMod 2))
    (hV : Preserves C.toStabilizerCode (autMat 1 V)) :
    ∃ c ∈ ({cI, cS, cHSH, cH, cHS, cSH} : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))),
      ∀ i, (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) = c := by
  set V' : Q → Matrix (Fin 2) (Fin 2) (ZMod 2) := fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))
    with hV'def
  set M := autMat 1 V with hMdef
  have hM : M = localMat V' := by
    rw [hMdef, autMat, permMat_one, one_mul]
  have hpres : ∀ v ∈ C.space, M *ᵥ v ∈ C.space := by
    intro v hv
    have : Matrix.toLin' M v ∈ C.space.map (Matrix.toLin' M) := Submodule.mem_map_of_mem hv
    rw [hV, Matrix.toLin'_apply] at this
    exact this
  have hSS : C.cz = C.cx := hS.symm
  -- each entry pattern masks `C_x` into itself
  have hmask : ∀ r s : Fin 2, ∀ x ∈ C.cx, (fun i => V' i r s * x i) ∈ C.cx := by
    have hX : ∀ x ∈ C.cx, (fun i => V' i 0 0 * x i) ∈ C.cx ∧ (fun i => V' i 1 0 * x i) ∈ C.cx := by
      intro x hx
      have hv : (Sum.elim x 0 : BVec Q) ∈ C.space := by
        rw [C.space_eq]
        refine ⟨?_, ?_⟩
        · have : xPart (Sum.elim x 0 : BVec Q) = x := by funext i; simp [xPart]
          rw [this]; exact hx
        · have : zPart (Sum.elim x 0 : BVec Q) = 0 := by funext i; simp [zPart]
          rw [this]; exact C.cz.zero_mem
      have h := hpres _ hv
      rw [C.space_eq, hM] at h
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, ?_⟩
      · have : xPart (localMat V' *ᵥ (Sum.elim x 0 : BVec Q)) = fun i => V' i 0 0 * x i := by
          funext i; simp [xPart, lm_mulVec_inl]
        rw [← this]; exact h1
      · have : zPart (localMat V' *ᵥ (Sum.elim x 0 : BVec Q)) = fun i => V' i 1 0 * x i := by
          funext i; simp [zPart, lm_mulVec_inr]
        rw [← this, ← hSS]; exact h2
    have hZ : ∀ x ∈ C.cx, (fun i => V' i 0 1 * x i) ∈ C.cx ∧ (fun i => V' i 1 1 * x i) ∈ C.cx := by
      intro x hx
      have hv : (Sum.elim 0 x : BVec Q) ∈ C.space := by
        rw [C.space_eq]
        refine ⟨?_, ?_⟩
        · have : xPart (Sum.elim 0 x : BVec Q) = 0 := by funext i; simp [xPart]
          rw [this]; exact C.cx.zero_mem
        · have : zPart (Sum.elim 0 x : BVec Q) = x := by funext i; simp [zPart]
          rw [this, hSS]; exact hx
      have h := hpres _ hv
      rw [C.space_eq, hM] at h
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, ?_⟩
      · have : xPart (localMat V' *ᵥ (Sum.elim 0 x : BVec Q)) = fun i => V' i 0 1 * x i := by
          funext i; simp [xPart, lm_mulVec_inl]
        rw [← this]; exact h1
      · have : zPart (localMat V' *ᵥ (Sum.elim 0 x : BVec Q)) = fun i => V' i 1 1 * x i := by
          funext i; simp [zPart, lm_mulVec_inr]
        rw [← this, ← hSS]; exact h2
    intro r s x hx
    fin_cases r <;> fin_cases s
    · exact (hX x hx).1
    · exact (hZ x hx).1
    · exact (hX x hx).2
    · exact (hZ x hx).2
  -- hence each entry pattern is constant
  have hconst : ∀ r s : Fin 2, ∀ i j, V' i r s = V' j r s := by
    intro r s
    have hA : ∀ v ∈ C.space, projL (fun i => V' i r s = 1) v ∈ C.space := by
      intro v hv
      rw [C.space_eq] at hv ⊢
      obtain ⟨hx, hz⟩ := hv
      refine ⟨?_, ?_⟩
      · have : xPart (projL (fun i => V' i r s = 1) v) = fun i => V' i r s * xPart v i := by
          rw [← mask_eq]
          funext i
          by_cases h : V' i r s = 1 <;> simp [xPart, projL_apply, h]
        rw [this]; exact hmask r s _ hx
      · have : zPart (projL (fun i => V' i r s = 1) v) = fun i => V' i r s * zPart v i := by
          rw [← mask_eq]
          funext i
          by_cases h : V' i r s = 1 <;> simp [zPart, projL_apply, h]
        rw [this, hSS]; rw [hSS] at hz; exact hmask r s _ hz
    intro i j
    rcases split_of_proj C.toStabilizerCode hC _ hA with h | h
    · have hi := h i
      have hj := h j
      rcases zmod2_cases (V' i r s) with h1 | h1 <;>
        rcases zmod2_cases (V' j r s) with h2 | h2 <;> simp_all
    · rw [h i, h j]
  rcases isEmpty_or_nonempty Q with hQ | ⟨⟨i₀⟩⟩
  · exact ⟨cI, by simp, fun i => isEmptyElim i⟩
  · refine ⟨V' i₀, ?_, ?_⟩
    · have hdet : (V' i₀).det ≠ 0 := (Matrix.isUnits_det_units (V i₀)).ne_zero
      rcases key6 _ hdet with h | h | h | h | h | h <;> simp [h]
    · intro i
      ext r s
      exact hconst r s i i₀
