-- Prove2me | solution 1 for CxH24.transport_first_on_wider_register
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T22:20:35.860734+00:00
-- url     : https://prove2.me/submissions/76cf8e9a-cc1c-4b10-968a-8dc3e32929d7

import Theorems.hex_c1.hex_32.Thm_CxH24_transport_first
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Matrix IntMul.Kappa.R6.Cx P8Lift Butterfly
open scoped Kronecker

namespace CxH24Ambient

private def front {m : ℕ} {κ : Type} (x : Addr (2 + m) κ) : Addr 2 κ :=
  fun p => x (Fin.castAdd m p.1, p.2)

private def back {m : ℕ} {κ : Type} (x : Addr (2 + m) κ) : Addr m κ :=
  fun p => x (Fin.natAdd 2 p.1, p.2)

private def join {m : ℕ} {κ : Type} (x : Addr 2 κ) (y : Addr m κ) : Addr (2 + m) κ :=
  fun p => Fin.addCases (fun i => x (i, p.2)) (fun j => y (j, p.2)) p.1

private def splitAddr (m : ℕ) (κ : Type) : Addr (2 + m) κ ≃ Addr 2 κ × Addr m κ where
  toFun x := (front x, back x)
  invFun p := join p.1 p.2
  left_inv x := by
    funext p
    obtain ⟨i, c⟩ := p
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [front, join]
    · simp [back, join]
  right_inv p := by
    rcases p with ⟨x, y⟩
    apply Prod.ext
    · funext q
      simp [front, join]
    · funext q
      simp [back, join]

private theorem split_eq {m : ℕ} {κ : Type} {x y : Addr (2 + m) κ} :
    x = y ↔ front x = front y ∧ back x = back y := by
  change x = y ↔ (splitAddr m κ x).1 = (splitAddr m κ y).1 ∧
    (splitAddr m κ x).2 = (splitAddr m κ y).2
  rw [← Prod.ext_iff, (splitAddr m κ).injective.eq_iff]

private def splitIndex (m : ℕ) (κ : Type) :
    Unit × Addr (2 + m) κ ≃ (Unit × Addr 2 κ) × Addr m κ :=
  (Equiv.prodCongr (Equiv.refl Unit) (splitAddr m κ)).trans (Equiv.prodAssoc _ _ _).symm

private noncomputable def padMatrix {m : ℕ} {κ : Type} [Fintype κ] (M : ROp Unit 2 κ)
    [DecidableEq κ] : ROp Unit (2 + m) κ :=
  Matrix.reindexRingEquiv ℂ (splitIndex m κ).symm (M ⊗ₖ (1 : Matrix (Addr m κ) (Addr m κ) ℂ))

private theorem padMatrix_apply {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (M : ROp Unit 2 κ) (x y : Addr (2 + m) κ) :
    padMatrix M ((), x) ((), y) =
      if back x = back y then M ((), front x) ((), front y) else 0 := by
  change M ((), front x) ((), front y) * (1 : Matrix (Addr m κ) (Addr m κ) ℂ) (back x) (back y) = _
  rw [Matrix.one_apply]
  split_ifs <;> simp

private theorem padMatrix_one {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] :
    padMatrix (m := m) (1 : ROp Unit 2 κ) = 1 := by
  unfold padMatrix
  rw [Matrix.one_kronecker_one, map_one]

private theorem padMatrix_mul {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (A B : ROp Unit 2 κ) : padMatrix (m := m) (A * B) = padMatrix A * padMatrix B := by
  unfold padMatrix
  rw [← map_mul, ← Matrix.mul_kronecker_mul, mul_one]

private def padStep (m : ℕ) : HStep Unit 2 → HStep Unit (2 + m)
  | .gate G => .gate G
  | .rowAdd w i j h => .rowAdd w (Fin.castAdd m i) (Fin.castAdd m j)
      (fun eq => h (Fin.castAdd_inj.mp eq))
  | .phase w k₀ k₁ a => .phase w k₀ k₁ (Fin.addCases a (fun _ => 0))
  | .perm σ => .perm σ
  | .child w S neg => .child w (S.map (Fin.castAddEmb m)) (neg.map (Fin.castAddEmb m))

private theorem separated {m : ℕ} (i : Fin m) (j : Fin 2) :
    Fin.natAdd 2 i ≠ Fin.castAdd m j := by
  intro h
  have hval := congrArg Fin.val h
  change 2 + i.val = j.val at hval
  omega

private theorem row_front {m : ℕ} {κ : Type} (i j : Fin 2) (x : Addr (2 + m) κ) :
    front (rowAddr (Fin.castAdd m i) (Fin.castAdd m j) x) = rowAddr i j (front x) := by
  funext p
  simp [front, rowAddr, Fin.castAdd_inj]

private theorem row_back {m : ℕ} {κ : Type} (i j : Fin 2) (x : Addr (2 + m) κ) :
    back (rowAddr (Fin.castAdd m i) (Fin.castAdd m j) x) = back x := by
  funext p
  simp [back, rowAddr, separated]

private theorem phase_exponent {m : ℕ} {κ : Type} [Fintype κ]
    (k₀ k₁ : ℕ) (a : Fin 2 → ℕ) (x : Addr (2 + m) κ) :
    RStep.phExp k₀ k₁ (Fin.addCases a (fun _ => 0)) x = RStep.phExp k₀ k₁ a (front x) := by
  unfold RStep.phExp
  rw [Fintype.sum_prod_type, Fin.sum_univ_add, Fintype.sum_prod_type]
  simp [front]

private theorem in_front {m : ℕ} (i : Fin 2) (S : Finset (Fin 2)) :
    Fin.castAdd m i ∈ S.map (Fin.castAddEmb m) ↔ i ∈ S := by
  constructor
  · intro h
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp h
    change Fin.castAdd m j = Fin.castAdd m i at hji
    exact Fin.castAdd_inj.mp hji ▸ hj
  · intro hi
    exact Finset.mem_map.mpr ⟨i, hi, rfl⟩

private theorem not_in_back {m : ℕ} (i : Fin m) (S : Finset (Fin 2)) :
    Fin.natAdd 2 i ∉ S.map (Fin.castAddEmb m) := by
  intro hi
  obtain ⟨j, _, heq⟩ := Finset.mem_map.mp hi
  exact separated i j heq.symm

private theorem child_split {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (S neg : Finset (Fin 2)) (x y : Addr (2 + m) κ) :
    tensF (slotFam (S.map (Fin.castAddEmb m)) (neg.map (Fin.castAddEmb m))) x y =
      tensF (slotFam S neg) (front x) (front y) *
        (1 : Matrix (Addr m κ) (Addr m κ) ℂ) (back x) (back y) := by
  rw [← congrFun₂ (tensF_one (ι := Fin m × κ)) (back x) (back y)]
  simp only [tensF, Fintype.prod_prod_type]
  rw [Fin.prod_univ_add]
  simp only [slotFam, in_front, not_in_back, if_false, front]
  rfl

private theorem step_semantics {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (s : HStep Unit 2) : (padStep m s).den (chEx (κ := κ)) = padMatrix (s.den chEx) := by
  ext ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩
  rw [padMatrix_apply]
  cases s with
  | gate G =>
    simp only [padStep, HStep.den, RStep.den]
    by_cases h : back x = back y <;> simp [split_eq, h]
  | rowAdd w i j hij =>
    cases w
    simp only [padStep, HStep.den, RStep.den, if_true]
    have hrow : y = rowAddr (Fin.castAdd m i) (Fin.castAdd m j) x ↔
        front y = rowAddr i j (front x) ∧ back y = back x := by
      rw [split_eq, row_front, row_back]
    simp only [hrow]
    by_cases h : back x = back y
    · rw [if_pos h]
      simp only [and_iff_left h.symm]
    · rw [if_neg h]
      exact if_neg (fun conj => h conj.2.symm)
  | phase w k₀ k₁ a =>
    cases w
    simp only [padStep, HStep.den, RStep.den, Matrix.diagonal_apply, if_true,
      phase_exponent, Prod.mk.injEq, true_and]
    by_cases h : back x = back y <;> simp [split_eq, h]
  | perm σ =>
    have hσ : σ () = () := Subsingleton.elim _ _
    simp only [padStep, HStep.den, RStep.den, hσ, true_and]
    by_cases h : back x = back y <;> simp [split_eq, h]
  | child w S neg =>
    cases w
    simp only [padStep, HStep.den, signedOp_chEx, wireOp, blockOp, if_true]
    rw [child_split, Matrix.one_apply]
    split_ifs <;> simp

private theorem list_semantics {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (l : List (HStep Unit 2)) : denListH (chEx (κ := κ)) (l.map (padStep m)) =
      padMatrix (denListH chEx l) := by
  induction l with
  | nil => simp [padMatrix_one]
  | cons s l ih =>
    rw [List.map_cons, denListH_cons, denListH_cons, ih, step_semantics, padMatrix_mul]

private theorem padWidths (m : ℕ) (l : List (HStep Unit 2)) :
    (l.map (padStep m)).filterMap HStep.width = l.filterMap HStep.width := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [List.filterMap_cons, HStep.width, padStep, ih]

private theorem no_gate (m : ℕ) (G : Matrix Unit Unit ℂ) :
    HStep.gate G ∉ CxH24.firstSteps.map (padStep m) := by
  intro member
  obtain ⟨s, hs, heq⟩ := List.mem_map.mp member
  cases s with
  | gate G' =>
    simp [CxH24.firstSteps, CxH24.charStep, CxAlternatingPlane.steps,
      CxAlternatingPlane.paritySteps, CxAlternatingPlane.swapSteps,
      CxAlternatingPlane.middle, CxAlternatingPlane.scalar, CxPhaseWrap.program] at hs
  | rowAdd | phase | perm | child => simp [padStep] at heq

end CxH24Ambient

open CxH24Ambient CxGaussSigned CxPlaneReuse CxPlaneFourier

theorem solution (m : ℕ) :
    ∃ l : List (HStep Unit (2 + m)), l.length = 13 ∧ l.filterMap HStep.width = [2] ∧
      (∀ G : Matrix Unit Unit ℂ, HStep.gate G ∉ l) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (n : ℕ)
        (L : Vector 2 →ₗ[Bit] Vector n)
        (_weights : ∀ z, rawWeight L z % 4 = rawWeight CxH24.firstPlane z % 4)
        (_pairing : ∀ z w, gram L z w = gram CxH24.firstPlane z w)
        (x y : Addr (2 + m) κ),
        denListH chEx l ((), x) ((), y) =
          if (∀ i : Fin m, ∀ c : κ, x (Fin.natAdd 2 i, c) = y (Fin.natAdd 2 i, c)) then
            ∏ c, modelKernel L
              (coords (x (Fin.castAdd m (0 : Fin 2), c)) (x (Fin.castAdd m (1 : Fin 2), c)))
              (coords (y (Fin.castAdd m (0 : Fin 2), c)) (y (Fin.castAdd m (1 : Fin 2), c)))
          else 0 := by
  refine ⟨CxH24.firstSteps.map (padStep m), ?_, ?_, no_gate m, ?_⟩
  · rw [List.length_map]
    decide +kernel
  · rw [padWidths]
    decide +kernel
  · intro κ _ _ n L weights pairing x y
    rw [list_semantics, padMatrix_apply]
    have hback : back x = back y ↔ ∀ i : Fin m, ∀ c : κ,
        x (Fin.natAdd 2 i, c) = y (Fin.natAdd 2 i, c) := by
      constructor
      · intro h i c
        exact congrFun h (i, c)
      · intro h
        funext p
        exact h p.1 p.2
    by_cases h : back x = back y
    · simp only [if_pos h, if_pos (hback.mp h)]
      exact CxH24.transport_first L weights pairing (front x) (front y)
    · simp only [if_neg h, if_neg (fun h' => h (hback.mpr h'))]
