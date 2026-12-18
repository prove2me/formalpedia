-- Prove2me | solution 1 for IncidenceSlotSemanticBridge
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T10:36:07.106687+00:00
-- url     : https://prove2.me/submissions/86b90266-98f0-46ac-bdc3-e2a6d0e04322

import Definitions.hex_5f.hex_67.Def_IncidenceSlotSemantics

namespace IncidenceTreeDP.SlotSemantics

open IncidenceIPS

variable {R : Type*} [CommRing R]

private theorem local_product_specializes (x z : R) (a b : Bool)
    (hz : z = -(x * x + x)) :
    ∑ out : Bool,
      localProductCoeff z a b out * localRepresent x out =
      localRepresent x a * localRepresent x b := by
  cases a <;> cases b <;> simp [localProductCoeff, localRepresent, hz]

private theorem tensor_kernel_specializes {V : Type*} [Fintype V]
    [DecidableEq V] (x z : V → R) (a b : BasisIndex V)
    (hz : ∀ i, z i = -(x i * x i + x i)) :
    ∑ out : BasisIndex V,
      (∏ i : V, localProductCoeff (z i) (a i) (b i) (out i)) *
        (∏ i : V, localRepresent (x i) (out i)) =
      (∏ i : V, localRepresent (x i) (a i)) *
        (∏ i : V, localRepresent (x i) (b i)) := by
  calc
    _ = ∑ out : BasisIndex V,
        ∏ i : V, (localProductCoeff (z i) (a i) (b i) (out i) *
          localRepresent (x i) (out i)) := by
      apply Finset.sum_congr rfl
      intro out hout
      rw [Finset.prod_mul_distrib]
    _ = ∏ i : V, ∑ out : Bool,
        localProductCoeff (z i) (a i) (b i) out *
          localRepresent (x i) out := by
      rw [Fintype.prod_sum]
    _ = _ := by
      rw [Finset.prod_congr rfl]
      intro i hi
      exact local_product_specializes (x i) (z i) (a i) (b i) (hz i)
    _ = _ := by rw [Finset.prod_mul_distrib]

private theorem tensorRepresent_multiply {V : Type*} [Fintype V]
    [DecidableEq V] (x z : V → R)
    (hz : ∀ i, z i = -(x i * x i + x i))
    (A B : TensorState (R := R) V) :
    tensorRepresent x (tensorMultiply z A B) =
      tensorRepresent x A * tensorRepresent x B := by
  classical
  unfold tensorRepresent tensorMultiply
  calc
    (∑ out : BasisIndex V,
      (∑ a : BasisIndex V, ∑ b : BasisIndex V,
        (∏ i : V, localProductCoeff (z i) (a i) (b i) (out i)) *
          A a * B b) *
        (∏ i : V, localRepresent (x i) (out i))) =
      ∑ a : BasisIndex V, ∑ b : BasisIndex V,
        A a * B b *
          ∑ out : BasisIndex V,
            (∏ i : V, localProductCoeff (z i) (a i) (b i) (out i)) *
              (∏ i : V, localRepresent (x i) (out i)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        ext a
        rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro out hout
      ring
    _ = ∑ a : BasisIndex V, ∑ b : BasisIndex V,
        A a * B b *
          ((∏ i : V, localRepresent (x i) (a i)) *
            (∏ i : V, localRepresent (x i) (b i))) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [tensor_kernel_specializes x z a b hz]
    _ =
      (∑ a : BasisIndex V, A a * ∏ i : V, localRepresent (x i) (a i)) *
      (∑ b : BasisIndex V, B b * ∏ i : V, localRepresent (x i) (b i)) := by
      rw [Fintype.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      ring

private theorem tensorRepresent_add_source {V : Type*} [Fintype V]
    [DecidableEq V] (x : V → R) (A B : TensorState (R := R) V) :
    tensorRepresent x (tensorAdd A B) =
      tensorRepresent x A + tensorRepresent x B := by
  classical
  unfold tensorRepresent tensorAdd
  calc
    (∑ q, (A q + B q) * ∏ i, localRepresent (x i) (q i)) =
        ∑ q, (A q * ∏ i, localRepresent (x i) (q i) +
          B q * ∏ i, localRepresent (x i) (q i)) := by
      apply Finset.sum_congr rfl
      intro q hq
      ring
    _ = _ := Finset.sum_add_distrib

private theorem tensorRepresent_unit_source {V : Type*} [Fintype V]
    [DecidableEq V] (x : V → R) :
    tensorRepresent x (tensorUnit (R := R) (V := V)) = 1 := by
  classical
  simp [tensorRepresent, tensorUnit, localRepresent]

private theorem tensorRepresent_variable_source {V : Type*} [Fintype V]
    [DecidableEq V] (x : V → R) (v : V) :
    tensorRepresent x (tensorVariableBasis (R := R) v) = x v := by
  classical
  simp [tensorRepresent, tensorVariableBasis, localRepresent, Function.update]

private theorem tensorRepresent_literal_source {V : Type*} [Fintype V]
    [DecidableEq V] (x : V → R) (v : V) (useU : Bool) :
    tensorRepresent x (tensorLiteral (R := R) v useU) =
      if useU then x v else 1 + x v := by
  cases useU
  · change tensorRepresent x
      (tensorAdd (tensorUnit (R := R) (V := V))
        (tensorVariableBasis (R := R) v)) = 1 + x v
    rw [tensorRepresent_add_source, tensorRepresent_unit_source,
      tensorRepresent_variable_source]
  · change tensorRepresent x (tensorVariableBasis (R := R) v) = x v
    exact tensorRepresent_variable_source x v

/-- Native specialization: the tensor interpreter agrees with the ordinary
polynomial interpretation of every source-slot expression. -/
theorem encodeSlotExpr_native_polynomial {V : Type*} [Fintype V]
    [DecidableEq V] (x z : V → R)
    (hz : ∀ i, z i = -(x i * x i + x i)) (e : SlotExpr V) :
    tensorRepresent x (encodeSlotExpr z e) = slotPolynomial x e := by
  induction e with
  | zero =>
      simp [encodeSlotExpr, slotPolynomial, tensorRepresent]
  | unit =>
      exact tensorRepresent_unit_source x
  | literal v useU =>
      exact tensorRepresent_literal_source x v useU
  | add left right ihLeft ihRight =>
      change tensorRepresent x
          (tensorAdd (encodeSlotExpr z left) (encodeSlotExpr z right)) =
        slotPolynomial x left + slotPolynomial x right
      rw [tensorRepresent_add_source, ihLeft, ihRight]
  | mul left right ihLeft ihRight =>
      change tensorRepresent x
          (tensorMultiply z (encodeSlotExpr z left) (encodeSlotExpr z right)) =
        slotPolynomial x left * slotPolynomial x right
      rw [tensorRepresent_multiply x z hz, ihLeft, ihRight]

/-- At zero slot, this theorem is only pointwise: x must be Boolean and the
coefficient ring must have characteristic two. It is not an identity for
arbitrary polynomial variables. -/
theorem encodeSlotExpr_zero_slot_boolean {V : Type*} [Fintype V]
    [DecidableEq V] (x : V → R) (hchar2 : ∀ r : R, r + r = 0)
    (hbool : ∀ i, x i = 0 ∨ x i = 1) (e : SlotExpr V) :
    tensorRepresent x (encodeSlotExpr (fun _ => 0) e) = slotPolynomial x e := by
  have hz : ∀ i, (fun _ : V => (0 : R)) i = -(x i * x i + x i) := by
    intro i
    rcases hbool i with h | h
    · rw [h]
      simp
    · rw [h]
      have h11 : (1 : R) + 1 = 0 := hchar2 1
      simp [h11]
  exact encodeSlotExpr_native_polynomial x (fun _ => 0) hz e

private theorem slotLiteralProduct_polynomial {V : Type*} (x : V → R)
    (lits : List (V × Bool)) :
    slotPolynomial x (slotLiteralProduct lits) = literalProduct x lits := by
  induction lits with
  | nil => simp [slotLiteralProduct, slotPolynomial, literalProduct]
  | cons lit rest ih =>
      rcases lit with ⟨v, useU⟩
      simp [slotLiteralProduct, slotPolynomial, literalProduct, ih]

private theorem slotClauseFactor_polynomial {V : Type*} (x : V → R)
    (lits : List (V × Bool)) :
    slotPolynomial x (slotClauseFactor lits) = 1 + literalProduct x lits := by
  simp [slotClauseFactor, slotPolynomial, slotLiteralProduct_polynomial]

theorem source_clause_native_identity {V : Type*} [Fintype V]
    [DecidableEq V] (x z : V → R)
    (hz : ∀ i, z i = -(x i * x i + x i)) (lits : List (V × Bool)) :
    tensorRepresent x (encodeSlotExpr z (slotClauseFactor lits)) =
      1 + literalProduct x lits := by
  rw [encodeSlotExpr_native_polynomial x z hz]
  exact slotClauseFactor_polynomial x lits

theorem source_clause_zero_slot_identity {V : Type*} [Fintype V]
    [DecidableEq V] (x : V → R) (hchar2 : ∀ r : R, r + r = 0)
    (hbool : ∀ i, x i = 0 ∨ x i = 1) (lits : List (V × Bool)) :
    tensorRepresent x (encodeSlotExpr (fun _ => 0) (slotClauseFactor lits)) =
      1 + literalProduct x lits := by
  rw [encodeSlotExpr_zero_slot_boolean x hchar2 hbool]
  exact slotClauseFactor_polynomial x lits

end IncidenceTreeDP.SlotSemantics

/-- Combined metadata target: the native identity is general, while the
zero-slot conclusion is explicitly restricted to Boolean points. -/
theorem IncidenceSlotSemanticBridge {R : Type*} [CommRing R] :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (x z : V → R),
      (∀ i, z i = -(x i * x i + x i)) →
      ∀ e : IncidenceTreeDP.SlotSemantics.SlotExpr V,
        IncidenceIPS.tensorRepresent x
            (IncidenceTreeDP.SlotSemantics.encodeSlotExpr z e) =
          IncidenceTreeDP.SlotSemantics.slotPolynomial x e) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (x : V → R),
      (∀ r : R, r + r = 0) →
      (∀ i, x i = 0 ∨ x i = 1) →
      ∀ e : IncidenceTreeDP.SlotSemantics.SlotExpr V,
        IncidenceIPS.tensorRepresent x
            (IncidenceTreeDP.SlotSemantics.encodeSlotExpr (fun _ => 0) e) =
          IncidenceTreeDP.SlotSemantics.slotPolynomial x e) := by
  constructor
  · intro V _ _ x z hz e
    exact IncidenceTreeDP.SlotSemantics.encodeSlotExpr_native_polynomial
      x z hz e
  · intro V _ _ x hchar2 hbool e
    exact IncidenceTreeDP.SlotSemantics.encodeSlotExpr_zero_slot_boolean
      x hchar2 hbool e

/-- Contract theorem, deliberately at the root namespace for the publisher. -/
theorem solution {R : Type*} [CommRing R] :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (x z : V → R),
      (∀ i, z i = -(x i * x i + x i)) →
      ∀ e : IncidenceTreeDP.SlotSemantics.SlotExpr V,
        IncidenceIPS.tensorRepresent x
            (IncidenceTreeDP.SlotSemantics.encodeSlotExpr z e) =
          IncidenceTreeDP.SlotSemantics.slotPolynomial x e) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (x : V → R),
      (∀ r : R, r + r = 0) →
      (∀ i, x i = 0 ∨ x i = 1) →
      ∀ e : IncidenceTreeDP.SlotSemantics.SlotExpr V,
        IncidenceIPS.tensorRepresent x
            (IncidenceTreeDP.SlotSemantics.encodeSlotExpr (fun _ => 0) e) =
          IncidenceTreeDP.SlotSemantics.slotPolynomial x e) :=
  IncidenceSlotSemanticBridge

#print axioms solution
