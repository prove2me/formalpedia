-- Prove2me | solution 1 for BooleanDefinitionIPSPullbackLeafBound.leaf_bound_pullback
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T01:57:06.270594+00:00
-- url     : https://prove2.me/submissions/08059b5e-7a92-42b4-b379-c5a8e0e7a651

import Definitions.hex_ab.hex_36.Def_Def_BooleanDefinitionIPSPullbackLeafBound
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators


-- CorrectionProgress.lean

noncomputable section
namespace BooleanDefinitionIPSPullbackLeafBound

private theorem two_eq_zero {n : ℕ} : (2 : Poly n) = 0 := by
  simpa only [one_add_one_eq_two] using ZModModule.add_self (1 : Poly n)

private theorem three_eq_one {n : ℕ} : (3 : Poly n) = 1 := by
  calc
    (3 : Poly n) = 2 + 1 := by ring
    _ = 1 := by simp [two_eq_zero]

private theorem defect_add {n : ℕ} (p q : Poly n) :
    (p + q) * (p + q) + (p + q) = (p * p + p) + (q * q + q) := by
  ring_nf
  simp [two_eq_zero]

private theorem defect_mul {n : ℕ} (p q : Poly n) :
    (p * q) * (p * q) + p * q =
      p * p * (q * q + q) + q * (p * p + p) := by
  ring_nf
  simp [two_eq_zero]

private theorem defect_neg {n : ℕ} (p : Poly n) :
    (1 + p) * (1 + p) + (1 + p) = p * p + p := by
  ring_nf
  simp [two_eq_zero, three_eq_one]

private theorem defect_or {n : ℕ} (p q : Poly n) :
    (p + q + p * q) * (p + q + p * q) + (p + q + p * q) =
      (p * p + p) + (q * q + q) +
        (p * p * (q * q + q) + q * (p * p + p)) := by
  rw [defect_add, defect_add, defect_mul]

def inputLift {n r : ℕ} (p : Poly n) : BasePoly n r :=
  MvPolynomial.rename Sum.inl p

private theorem actual_inputLift {n r : ℕ} (old : Fin r → Poly n) (p : Poly n) :
    MvPolynomial.eval₂ MvPolynomial.C (actualBaseAssignment old) (inputLift p) = p := by
  simp [inputLift, MvPolynomial.eval₂_rename, actualBaseAssignment,
    Function.comp_def, MvPolynomial.eval₂_eta]

def booleanIndex {n g r : ℕ} {D : BoolDag n g} (I : ExtendedIPS D r)
    (i : Fin n) : Fin r := Classical.choose (I.originalBooleanIncluded i)

def booleanWitness {n g r : ℕ} {D : BoolDag n g} (I : ExtendedIPS D r)
    (i : Fin n) : BasePoly n r :=
  MvPolynomial.X (Sum.inr (booleanIndex I i))

private theorem actual_booleanWitness {n g r : ℕ} {D : BoolDag n g}
    (I : ExtendedIPS D r) (i : Fin n) :
    MvPolynomial.eval₂ MvPolynomial.C (actualBaseAssignment I.originalConstraints)
      (booleanWitness I i) =
        (MvPolynomial.X i : Poly n) * MvPolynomial.X i + MvPolynomial.X i := by
  simpa [booleanWitness, booleanIndex, actualBaseAssignment, MvPolynomial.eval₂_X] using
    Classical.choose_spec (I.originalBooleanIncluded i)

private theorem zero_booleanWitness {n g r : ℕ} {D : BoolDag n g}
    (I : ExtendedIPS D r) (i : Fin n) :
    MvPolynomial.eval₂ MvPolynomial.C zeroBaseAssignment (booleanWitness I i) = 0 := by
  simp [booleanWitness, zeroBaseAssignment, MvPolynomial.eval₂_X]

/-- A shared-recursive representative of the Boolean defect of each wire. -/
def correctionFuel {n g r : ℕ} (D : BoolDag n g) (I : ExtendedIPS D r) :
    ℕ → Wire n g → BasePoly n r
  | 0, w => if h : w.val < n then booleanWitness I ⟨w.val, h⟩ else 0
  | fuel + 1, w =>
      if h : w.val < n then booleanWitness I ⟨w.val, h⟩ else
        let j : Fin g := ⟨w.val - n, by omega⟩
        let p := inputLift (r := r) (wirePolynomialFuel D fuel (D.left j))
        let q := inputLift (r := r) (wirePolynomialFuel D fuel (D.right j))
        let cp := correctionFuel D I fuel (D.left j)
        let cq := correctionFuel D I fuel (D.right j)
        match D.op j with
        | BoolOp.and => p * p * cq + q * cp
        | BoolOp.or => cp + cq + (p * p * cq + q * cp)
        | BoolOp.neg => cp
        | BoolOp.constZero => 0
        | BoolOp.constOne => 0

private theorem correctionFuel_zero {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) (fuel : ℕ) (w : Wire n g) :
    MvPolynomial.eval₂ MvPolynomial.C zeroBaseAssignment (correctionFuel D I fuel w) = 0 := by
  induction fuel generalizing w with
  | zero =>
      by_cases hw : w.val < n <;> simp [correctionFuel, hw, zero_booleanWitness]
  | succ fuel ih =>
      by_cases hw : w.val < n
      · simp [correctionFuel, hw, zero_booleanWitness]
      · let j : Fin g := ⟨w.val - n, by omega⟩
        cases hop : D.op j <;>
          simp [correctionFuel, hw, j, hop, MvPolynomial.eval₂_add,
            MvPolynomial.eval₂_mul, ih]

private theorem correctionFuel_actual {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) (fuel : ℕ) (w : Wire n g) :
    MvPolynomial.eval₂ MvPolynomial.C (actualBaseAssignment I.originalConstraints)
        (correctionFuel D I fuel w) =
      wirePolynomialFuel D fuel w * wirePolynomialFuel D fuel w +
        wirePolynomialFuel D fuel w := by
  induction fuel generalizing w with
  | zero =>
      by_cases hw : w.val < n <;>
        simp [correctionFuel, wirePolynomialFuel, hw, actual_booleanWitness]
  | succ fuel ih =>
      by_cases hw : w.val < n
      · simp [correctionFuel, wirePolynomialFuel, hw, actual_booleanWitness]
      · let j : Fin g := ⟨w.val - n, by omega⟩
        cases hop : D.op j with
        | and =>
            simpa [correctionFuel, wirePolynomialFuel, hw, j, hop,
              MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, actual_inputLift, ih] using
              (defect_mul (wirePolynomialFuel D fuel (D.left j))
                (wirePolynomialFuel D fuel (D.right j))).symm
        | or =>
            simpa [correctionFuel, wirePolynomialFuel, hw, j, hop,
              MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, actual_inputLift, ih] using
              (defect_or (wirePolynomialFuel D fuel (D.left j))
                (wirePolynomialFuel D fuel (D.right j))).symm
        | neg =>
            simpa [correctionFuel, wirePolynomialFuel, hw, j, hop, ih] using
              (defect_neg (wirePolynomialFuel D fuel (D.left j))).symm
        | constZero =>
            simp [correctionFuel, wirePolynomialFuel, hw, j, hop]
        | constOne =>
            simpa [correctionFuel, wirePolynomialFuel, hw, j, hop, one_add_one_eq_two] using
              (two_eq_zero (n := n)).symm

theorem wireFuel_stable {n g : ℕ} (D : BoolDag n g) (fuel : ℕ) :
    ∀ (w : Wire n g), w.val < fuel →
      wirePolynomialFuel D (fuel + 1) w = wirePolynomialFuel D fuel w := by
  induction fuel with
  | zero =>
      intro w hw
      omega
  | succ fuel ih =>
      intro w hval
      by_cases hw : w.val < n
      · simp [wirePolynomialFuel, hw]
      · let j : Fin g := ⟨w.val - n, by omega⟩
        have hj : n + j.val = w.val := by
          dsimp [j]
          omega
        have hleft (hz : D.op j ≠ BoolOp.constZero) (ho : D.op j ≠ BoolOp.constOne) :
            (D.left j).val < fuel := by
          have h := D.leftEarlier j hz ho
          omega
        have hright (hb : D.op j = BoolOp.and ∨ D.op j = BoolOp.or) :
            (D.right j).val < fuel := by
          have h := D.rightEarlier j hb
          omega
        cases hop : D.op j with
        | constZero => simp [wirePolynomialFuel, hw, j, hop]
        | constOne => simp [wirePolynomialFuel, hw, j, hop]
        | neg =>
            have hl := ih (D.left j) (hleft (by simp [hop]) (by simp [hop]))
            conv_lhs => rw [wirePolynomialFuel, dif_neg hw]
            conv_rhs => rw [wirePolynomialFuel, dif_neg hw]
            dsimp only [j] at hop hl
            simp only [hop, hl]
        | and =>
            have hl := ih (D.left j) (hleft (by simp [hop]) (by simp [hop]))
            have hr := ih (D.right j) (hright (Or.inl hop))
            conv_lhs => rw [wirePolynomialFuel, dif_neg hw]
            conv_rhs => rw [wirePolynomialFuel, dif_neg hw]
            dsimp only [j] at hop hl hr
            simp only [hop, hl, hr]
        | or =>
            have hl := ih (D.left j) (hleft (by simp [hop]) (by simp [hop]))
            have hr := ih (D.right j) (hright (Or.inr hop))
            conv_lhs => rw [wirePolynomialFuel, dif_neg hw]
            conv_rhs => rw [wirePolynomialFuel, dif_neg hw]
            dsimp only [j] at hop hl hr
            simp only [hop, hl, hr]

private theorem wireFuel_input {n g : ℕ} (D : BoolDag n g)
    (fuel : ℕ) (i : Fin n) :
    wirePolynomialFuel D fuel (⟨i.val, by omega⟩ : Wire n g) = MvPolynomial.X i := by
  cases fuel <;> simp [wirePolynomialFuel, i.isLt]

theorem wirePolynomial_gate {n g : ℕ} (D : BoolDag n g) (j : Fin g) :
    wirePolynomial D (⟨n + j.val, by omega⟩ : Wire n g) =
      match D.op j with
      | BoolOp.and => wirePolynomial D (D.left j) * wirePolynomial D (D.right j)
      | BoolOp.or => wirePolynomial D (D.left j) + wirePolynomial D (D.right j) +
          wirePolynomial D (D.left j) * wirePolynomial D (D.right j)
      | BoolOp.neg => 1 + wirePolynomial D (D.left j)
      | BoolOp.constZero => 0
      | BoolOp.constOne => 1 := by
  have hsize : n + g = (n + g - 1) + 1 := by
    have hj := j.isLt
    omega
  have hleft (hz : D.op j ≠ BoolOp.constZero) (ho : D.op j ≠ BoolOp.constOne) :
      (D.left j).val < n + g - 1 := by
    have h := D.leftEarlier j hz ho
    have hj := j.isLt
    omega
  have hright (hb : D.op j = BoolOp.and ∨ D.op j = BoolOp.or) :
      (D.right j).val < n + g - 1 := by
    have h := D.rightEarlier j hb
    have hj := j.isLt
    omega
  have hnot : ¬ n + j.val < n := by omega
  have hgate : wirePolynomialFuel D (n + g) (⟨n + j.val, by omega⟩ : Wire n g) =
      wirePolynomialFuel D ((n + g - 1) + 1) (⟨n + j.val, by omega⟩ : Wire n g) :=
    congrArg (fun fuel => wirePolynomialFuel D fuel (⟨n + j.val, by omega⟩ : Wire n g)) hsize
  cases hop : D.op j with
  | constZero =>
      unfold wirePolynomial
      conv_lhs => rw [hgate, wirePolynomialFuel, dif_neg hnot]
      simp [hop]
  | constOne =>
      unfold wirePolynomial
      conv_lhs => rw [hgate, wirePolynomialFuel, dif_neg hnot]
      simp [hop]
  | neg =>
      have hl := wireFuel_stable D (n + g - 1) (D.left j)
        (hleft (by simp [hop]) (by simp [hop]))
      rw [← hsize] at hl
      unfold wirePolynomial
      conv_lhs => rw [hgate, wirePolynomialFuel, dif_neg hnot]
      simp [hop, ← hl]
  | and =>
      have hl := wireFuel_stable D (n + g - 1) (D.left j)
        (hleft (by simp [hop]) (by simp [hop]))
      have hr := wireFuel_stable D (n + g - 1) (D.right j) (hright (Or.inl hop))
      rw [← hsize] at hl hr
      unfold wirePolynomial
      conv_lhs => rw [hgate, wirePolynomialFuel, dif_neg hnot]
      simp [hop, ← hl, ← hr]
  | or =>
      have hl := wireFuel_stable D (n + g - 1) (D.left j)
        (hleft (by simp [hop]) (by simp [hop]))
      have hr := wireFuel_stable D (n + g - 1) (D.right j) (hright (Or.inr hop))
      rw [← hsize] at hl hr
      unfold wirePolynomial
      conv_lhs => rw [hgate, wirePolynomialFuel, dif_neg hnot]
      simp [hop, ← hl, ← hr]

def localCorrection {n g r : ℕ} (D : BoolDag n g) (I : ExtendedIPS D r)
    (j : Fin g) (slot : ClauseSlot) : BasePoly n r :=
  let p := inputLift (r := r) (wirePolynomial D (D.left j))
  let q := inputLift (r := r) (wirePolynomial D (D.right j))
  let cp := correctionFuel D I (n + g) (D.left j)
  let cq := correctionFuel D I (n + g) (D.right j)
  let co := correctionFuel D I (n + g) (⟨n + j.val, by omega⟩ : Wire n g)
  match D.op j with
  | BoolOp.and =>
      if slot.val = 0 then q * cp else if slot.val = 1 then p * cq else co
  | BoolOp.or =>
      if slot.val = 0 then (1 + q) * cp
      else if slot.val = 1 then (1 + p) * cq else co
  | BoolOp.neg => if slot.val = 0 ∨ slot.val = 1 then cp else 0
  | BoolOp.constZero => 0
  | BoolOp.constOne => 0

private theorem localCorrection_zero {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) (j : Fin g) (slot : ClauseSlot) :
    MvPolynomial.eval₂ MvPolynomial.C zeroBaseAssignment (localCorrection D I j slot) = 0 := by
  cases hop : D.op j <;>
    by_cases h0 : slot.val = 0 <;> by_cases h1 : slot.val = 1 <;>
      simp [localCorrection, hop, h0, h1, MvPolynomial.eval₂_add,
        MvPolynomial.eval₂_mul, correctionFuel_zero]

private theorem localCorrection_actual {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) (j : Fin g) (slot : ClauseSlot) :
    MvPolynomial.eval₂ MvPolynomial.C (actualBaseAssignment I.originalConstraints)
        (localCorrection D I j slot) =
      MvPolynomial.eval₂ MvPolynomial.C (extendWireSubstitution D) (D.localClause j slot) := by
  have hcorr (w : Wire n g) :
      MvPolynomial.eval₂ MvPolynomial.C (actualBaseAssignment I.originalConstraints)
          (correctionFuel D I (n + g) w) =
        wirePolynomial D w * wirePolynomial D w + wirePolynomial D w :=
    correctionFuel_actual D I (n + g) w
  have hgate := wirePolynomial_gate D j
  cases hop : D.op j <;> by_cases h0 : slot.val = 0 <;> by_cases h1 : slot.val = 1
  all_goals try simp only [hop] at hgate
  all_goals simp [localCorrection, BoolDag.localClause, hop, h0, h1,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_X,
    MvPolynomial.eval₂_one, actual_inputLift, hcorr, extendWireSubstitution, wireX]
  all_goals try rw [hgate]
  all_goals try ring_nf
  all_goals simp [two_eq_zero, three_eq_one]

def canonicalConstraintImage {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) : ConstraintIndex n g r → BasePoly n r
  | Sum.inl j => MvPolynomial.X (Sum.inr j)
  | Sum.inr (Sum.inl w) => correctionFuel D I (n + g) w
  | Sum.inr (Sum.inr (j, slot)) => localCorrection D I j slot

/-- Formal substitution for every extension Boolean axiom and local Tseitin clause. -/
def canonicalPullbackSubstitution {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) : PullbackSubstitution D r I.originalConstraints where
  constraintImage := canonicalConstraintImage D I
  originalConstraintImage := by
    intro j
    rfl
  zeroCompatible := by
    intro c
    rcases c with j | (w | ⟨j, slot⟩)
    · simp [canonicalConstraintImage, zeroBaseAssignment, MvPolynomial.eval₂_X]
    · exact correctionFuel_zero D I (n + g) w
    · exact localCorrection_zero D I j slot
  actualCompatible := by
    intro c
    rcases c with j | (w | ⟨j, slot⟩)
    · simp only [canonicalConstraintImage, MvPolynomial.eval₂_X, actualBaseAssignment,
        BoolDag.constraintPolynomial, MvPolynomial.eval₂_rename, Function.comp_def,
        extendWireSubstitution]
      simpa [wirePolynomial, wireFuel_input] using
        (MvPolynomial.eval₂_eta (I.originalConstraints j)).symm
    · simpa [canonicalConstraintImage, BoolDag.constraintPolynomial, wireX,
        extendWireSubstitution, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X, wirePolynomial] using correctionFuel_actual D I (n + g) w
    · exact localCorrection_actual D I j slot
  rootAssertion := I.rootAssertion

private theorem eval₂_compose_variables {α β γ : Type}
    (f : β → MvPolynomial γ F2) (g : α → MvPolynomial β F2)
    (p : MvPolynomial α F2) :
    MvPolynomial.eval₂ MvPolynomial.C f (MvPolynomial.eval₂ MvPolynomial.C g p) =
      MvPolynomial.eval₂ MvPolynomial.C
        (fun x => MvPolynomial.eval₂ MvPolynomial.C f (g x)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp
  | add p q hp hq =>
      simp [MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
      simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp]

private theorem zero_inputLift {n r : ℕ} (p : Poly n) :
    MvPolynomial.eval₂ MvPolynomial.C (zeroBaseAssignment (n := n) (r := r))
      (inputLift p) = p := by
  simp [inputLift, MvPolynomial.eval₂_rename, zeroBaseAssignment,
    Function.comp_def, MvPolynomial.eval₂_eta]

theorem pullback_zero_composition {n g r : ℕ} {D : BoolDag n g}
    {old : Fin r → Poly n} (σ : PullbackSubstitution D r old)
    (p : ExtPoly n g r) :
    MvPolynomial.eval₂ MvPolynomial.C zeroBaseAssignment
        (MvPolynomial.eval₂ MvPolynomial.C (pullbackVariableImage σ) p) =
      MvPolynomial.eval₂ MvPolynomial.C (extendWireSubstitution D)
        (MvPolynomial.eval₂ MvPolynomial.C zeroPlaceholderSubstitution p) := by
  rw [eval₂_compose_variables, eval₂_compose_variables]
  congr 1
  funext v
  rcases v with w | c
  · change MvPolynomial.eval₂ MvPolynomial.C zeroBaseAssignment
        (inputLift (wirePolynomial D w)) =
      MvPolynomial.eval₂ MvPolynomial.C (extendWireSubstitution D) (wireX w)
    rw [zero_inputLift]
    simp [wireX, extendWireSubstitution, MvPolynomial.eval₂_X]
  · simp [pullbackVariableImage, zeroPlaceholderSubstitution, σ.zeroCompatible]

theorem pullback_actual_composition {n g r : ℕ} {D : BoolDag n g}
    {old : Fin r → Poly n} (σ : PullbackSubstitution D r old)
    (p : ExtPoly n g r) :
    MvPolynomial.eval₂ MvPolynomial.C (actualBaseAssignment old)
        (MvPolynomial.eval₂ MvPolynomial.C (pullbackVariableImage σ) p) =
      MvPolynomial.eval₂ MvPolynomial.C (extendWireSubstitution D)
        (MvPolynomial.eval₂ MvPolynomial.C (actualPlaceholderSubstitution D old) p) := by
  rw [eval₂_compose_variables, eval₂_compose_variables]
  congr 1
  funext v
  rcases v with w | c
  · change MvPolynomial.eval₂ MvPolynomial.C (actualBaseAssignment old)
        (inputLift (wirePolynomial D w)) =
      MvPolynomial.eval₂ MvPolynomial.C (extendWireSubstitution D) (wireX w)
    rw [actual_inputLift]
    simp [wireX, extendWireSubstitution, MvPolynomial.eval₂_X]
  · simp [pullbackVariableImage, actualPlaceholderSubstitution, σ.actualCompatible]

def pulledPolynomial {n g r : ℕ} {D : BoolDag n g} (I : ExtendedIPS D r)
    (σ : PullbackSubstitution D r I.originalConstraints) : BasePoly n r :=
  MvPolynomial.eval₂ MvPolynomial.C (pullbackVariableImage σ) I.certificate.eval

theorem pulledPolynomial_zero {n g r : ℕ} {D : BoolDag n g}
    (I : ExtendedIPS D r) (σ : PullbackSubstitution D r I.originalConstraints) :
    MvPolynomial.eval₂ MvPolynomial.C zeroBaseAssignment (pulledPolynomial I σ) = 0 := by
  unfold pulledPolynomial
  rw [pullback_zero_composition, I.zeroIdentity]
  simp

theorem pulledPolynomial_actual {n g r : ℕ} {D : BoolDag n g}
    (I : ExtendedIPS D r) (σ : PullbackSubstitution D r I.originalConstraints) :
    MvPolynomial.eval₂ MvPolynomial.C (actualBaseAssignment I.originalConstraints)
        (pulledPolynomial I σ) = 1 := by
  unfold pulledPolynomial
  rw [pullback_actual_composition, I.refutationIdentity]
  simp

end BooleanDefinitionIPSPullbackLeafBound
end


-- DegreeProgress.lean

noncomputable section
open scoped BigOperators
namespace BooleanDefinitionIPSPullbackLeafBound

/-- Substitution by polynomials of degree at most M multiplies semantic total
    degree by at most M, including all cancellations in the source polynomial. -/
theorem totalDegree_aeval_le_mul
    {ι κ : Type*} [Fintype ι]
    (f : ι → MvPolynomial κ F2) (M : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ M) (P : MvPolynomial ι F2) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree * M := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  simp only [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e he
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_pow]
  calc
    ((algebraMap F2 (MvPolynomial κ F2)) (P.coeff e) *
        ∏ i : ι, f i ^ e i).totalDegree ≤
        ((algebraMap F2 (MvPolynomial κ F2)) (P.coeff e)).totalDegree +
          (∏ i : ι, f i ^ e i).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ ∑ i : ι, e i * M := by
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
      calc
        (∏ i : ι, f i ^ e i).totalDegree ≤
            ∑ i : ι, (f i ^ e i).totalDegree :=
              MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ i : ι, e i * M := by
          apply Finset.sum_le_sum
          intro i _
          exact le_trans (MvPolynomial.totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hf i))
    _ = (∑ i : ι, e i) * M := by rw [Finset.sum_mul]
    _ = e.sum (fun _ a => a) * M := by
      rw [Finsupp.sum_fintype e (fun _ a => a) (by intro _; rfl)]
    _ ≤ P.totalDegree * M := Nat.mul_le_mul_right M (MvPolynomial.le_totalDegree he)

theorem wireDegreeFuel_le_leafCount {n g : ℕ} (D : BoolDag n g) :
    ∀ (fuel : ℕ) (w : Wire n g),
      (wirePolynomialFuel D fuel w).totalDegree ≤ unfoldedLeafCountFuel D fuel w := by
  classical
  intro fuel
  induction fuel with
  | zero =>
      intro w
      simp only [wirePolynomialFuel, unfoldedLeafCountFuel]
      split
      · simp [MvPolynomial.totalDegree_X]
      · simp [MvPolynomial.totalDegree_zero]
  | succ fuel ih =>
      intro w
      by_cases hw : w.val < n
      · simp [wirePolynomialFuel, unfoldedLeafCountFuel, hw, MvPolynomial.totalDegree_X]
      · let j : Fin g := ⟨w.val - n, by omega⟩
        let p := wirePolynomialFuel D fuel (D.left j)
        let q := wirePolynomialFuel D fuel (D.right j)
        let lp := unfoldedLeafCountFuel D fuel (D.left j)
        let lq := unfoldedLeafCountFuel D fuel (D.right j)
        have hp : p.totalDegree ≤ lp := ih (D.left j)
        have hq : q.totalDegree ≤ lq := ih (D.right j)
        have hpoly :
            wirePolynomialFuel D (fuel + 1) w =
              match D.op j with
              | BoolOp.and => p * q
              | BoolOp.or => p + q + p * q
              | BoolOp.neg => 1 + p
              | BoolOp.constZero => 0
              | BoolOp.constOne => 1 := by
          simp only [wirePolynomialFuel, dif_neg hw]
          change (match D.op j with
              | BoolOp.and => p * q
              | BoolOp.or => p + q + p * q
              | BoolOp.neg => 1 + p
              | BoolOp.constZero => 0
              | BoolOp.constOne => 1) = _
          rfl
        have hleaf :
            unfoldedLeafCountFuel D (fuel + 1) w =
              match D.op j with
              | BoolOp.and | BoolOp.or => lp + lq
              | BoolOp.neg => lp
              | BoolOp.constZero | BoolOp.constOne => 1 := by
          cases hop : D.op j <;>
            simp [unfoldedLeafCountFuel, hw, j, lp, lq, hop]
        rw [hpoly, hleaf]
        cases hop : D.op j with
        | and =>
            exact le_trans (MvPolynomial.totalDegree_mul p q) (Nat.add_le_add hp hq)
        | or =>
            change (p + q + p * q).totalDegree ≤ lp + lq
            have hadd := MvPolynomial.totalDegree_add p q
            have hmul := MvPolynomial.totalDegree_mul p q
            have hsum := MvPolynomial.totalDegree_add (p + q) (p * q)
            omega
        | neg =>
            change (1 + p).totalDegree ≤ lp
            have hadd := MvPolynomial.totalDegree_add (1 : Poly n) p
            simp only [MvPolynomial.totalDegree_one, Nat.zero_max] at hadd
            omega
        | constZero => simp [MvPolynomial.totalDegree_zero]
        | constOne => simp [MvPolynomial.totalDegree_one]

theorem correctionDegreeFuel_le_leafCount {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) :
    ∀ (fuel : ℕ) (w : Wire n g),
      (correctionFuel D I fuel w).totalDegree ≤ 2 * unfoldedLeafCountFuel D fuel w := by
  classical
  intro fuel
  induction fuel with
  | zero =>
      intro w
      simp only [correctionFuel, unfoldedLeafCountFuel]
      split
      · simp [booleanWitness, MvPolynomial.totalDegree_X]
      · simp [MvPolynomial.totalDegree_zero]
  | succ fuel ih =>
      intro w
      by_cases hw : w.val < n
      · simp [correctionFuel, unfoldedLeafCountFuel, hw, booleanWitness,
          MvPolynomial.totalDegree_X]
      · let j : Fin g := ⟨w.val - n, by omega⟩
        let p := inputLift (r := r) (wirePolynomialFuel D fuel (D.left j))
        let q := inputLift (r := r) (wirePolynomialFuel D fuel (D.right j))
        let cp := correctionFuel D I fuel (D.left j)
        let cq := correctionFuel D I fuel (D.right j)
        let lp := unfoldedLeafCountFuel D fuel (D.left j)
        let lq := unfoldedLeafCountFuel D fuel (D.right j)
        have hp : p.totalDegree ≤ lp := by
          exact le_trans (MvPolynomial.totalDegree_rename_le Sum.inl _)
            (wireDegreeFuel_le_leafCount D fuel (D.left j))
        have hq : q.totalDegree ≤ lq := by
          exact le_trans (MvPolynomial.totalDegree_rename_le Sum.inl _)
            (wireDegreeFuel_le_leafCount D fuel (D.right j))
        have hcp : cp.totalDegree ≤ 2 * lp := ih (D.left j)
        have hcq : cq.totalDegree ≤ 2 * lq := ih (D.right j)
        have hpoly :
            correctionFuel D I (fuel + 1) w =
              match D.op j with
              | BoolOp.and => p * p * cq + q * cp
              | BoolOp.or => cp + cq + (p * p * cq + q * cp)
              | BoolOp.neg => cp
              | BoolOp.constZero | BoolOp.constOne => 0 := by
          simp only [correctionFuel, dif_neg hw]
          change (match D.op j with
              | BoolOp.and => p * p * cq + q * cp
              | BoolOp.or => cp + cq + (p * p * cq + q * cp)
              | BoolOp.neg => cp
              | BoolOp.constZero | BoolOp.constOne => 0) = _
          rfl
        have hleaf :
            unfoldedLeafCountFuel D (fuel + 1) w =
              match D.op j with
              | BoolOp.and | BoolOp.or => lp + lq
              | BoolOp.neg => lp
              | BoolOp.constZero | BoolOp.constOne => 1 := by
          cases hop : D.op j <;>
            simp [unfoldedLeafCountFuel, hw, j, lp, lq, hop]
        rw [hpoly, hleaf]
        have hp2 := MvPolynomial.totalDegree_mul p p
        have hp2cq := MvPolynomial.totalDegree_mul (p * p) cq
        have hqcp := MvPolynomial.totalDegree_mul q cp
        have hand := MvPolynomial.totalDegree_add (p * p * cq) (q * cp)
        cases hop : D.op j with
        | and =>
            change (p * p * cq + q * cp).totalDegree ≤ 2 * (lp + lq)
            omega
        | or =>
            change (cp + cq + (p * p * cq + q * cp)).totalDegree ≤ 2 * (lp + lq)
            have hsum := MvPolynomial.totalDegree_add cp cq
            have hor := MvPolynomial.totalDegree_add (cp + cq) (p * p * cq + q * cp)
            omega
        | neg => exact hcp
        | constZero => simp [MvPolynomial.totalDegree_zero]
        | constOne => simp [MvPolynomial.totalDegree_zero]
theorem leafCountFuel_stable {n g : ℕ} (D : BoolDag n g) (fuel : ℕ) :
    ∀ (w : Wire n g), w.val < fuel →
      unfoldedLeafCountFuel D (fuel + 1) w = unfoldedLeafCountFuel D fuel w := by
  induction fuel with
  | zero =>
      intro w hw
      omega
  | succ fuel ih =>
      intro w hval
      by_cases hw : w.val < n
      · simp [unfoldedLeafCountFuel, hw]
      · let j : Fin g := ⟨w.val - n, by omega⟩
        have hj : n + j.val = w.val := by dsimp [j]; omega
        have hleft (hz : D.op j ≠ BoolOp.constZero) (ho : D.op j ≠ BoolOp.constOne) :
            (D.left j).val < fuel := by
          have h := D.leftEarlier j hz ho
          omega
        have hright (hb : D.op j = BoolOp.and ∨ D.op j = BoolOp.or) :
            (D.right j).val < fuel := by
          have h := D.rightEarlier j hb
          omega
        cases hop : D.op j with
        | constZero => simp [unfoldedLeafCountFuel, hw, j, hop]
        | constOne => simp [unfoldedLeafCountFuel, hw, j, hop]
        | neg =>
            have hl := ih (D.left j) (hleft (by simp [hop]) (by simp [hop]))
            conv_lhs => rw [unfoldedLeafCountFuel, dif_neg hw]
            conv_rhs => rw [unfoldedLeafCountFuel, dif_neg hw]
            dsimp only [j] at hop hl
            simp only [hop, hl]
        | and =>
            have hl := ih (D.left j) (hleft (by simp [hop]) (by simp [hop]))
            have hr := ih (D.right j) (hright (Or.inl hop))
            conv_lhs => rw [unfoldedLeafCountFuel, dif_neg hw]
            conv_rhs => rw [unfoldedLeafCountFuel, dif_neg hw]
            dsimp only [j] at hop hl hr
            simp only [hop, hl, hr]
        | or =>
            have hl := ih (D.left j) (hleft (by simp [hop]) (by simp [hop]))
            have hr := ih (D.right j) (hright (Or.inr hop))
            conv_lhs => rw [unfoldedLeafCountFuel, dif_neg hw]
            conv_rhs => rw [unfoldedLeafCountFuel, dif_neg hw]
            dsimp only [j] at hop hl hr
            simp only [hop, hl, hr]

theorem binaryGate_leafCount {n g : ℕ} (D : BoolDag n g) (j : Fin g)
    (hb : D.op j = BoolOp.and ∨ D.op j = BoolOp.or) :
    unfoldedLeafCount D (⟨n + j.val, by omega⟩ : Wire n g) =
      unfoldedLeafCount D (D.left j) + unfoldedLeafCount D (D.right j) := by
  have hsize : n + g = (n + g - 1) + 1 := by have := j.isLt; omega
  have hz : D.op j ≠ BoolOp.constZero := by rcases hb with h | h <;> simp [h]
  have ho : D.op j ≠ BoolOp.constOne := by rcases hb with h | h <;> simp [h]
  have hlidx : (D.left j).val < n + g - 1 := by
    have h := D.leftEarlier j hz ho
    have := j.isLt
    omega
  have hridx : (D.right j).val < n + g - 1 := by
    have h := D.rightEarlier j hb
    have := j.isLt
    omega
  have hl := leafCountFuel_stable D (n + g - 1) (D.left j) hlidx
  have hr := leafCountFuel_stable D (n + g - 1) (D.right j) hridx
  rw [← hsize] at hl hr
  unfold unfoldedLeafCount
  have hgate : unfoldedLeafCountFuel D (n + g) (⟨n + j.val, by omega⟩ : Wire n g) =
      unfoldedLeafCountFuel D ((n + g - 1) + 1) (⟨n + j.val, by omega⟩ : Wire n g) :=
    congrArg (fun fuel => unfoldedLeafCountFuel D fuel
      (⟨n + j.val, by omega⟩ : Wire n g)) hsize
  conv_lhs => rw [hgate, unfoldedLeafCountFuel, dif_neg (by omega : ¬ n + j.val < n)]
  rcases hb with h | h <;> simp [h, ← hl, ← hr]


theorem wireDegree_le_leafBound {n g L : ℕ} (D : BoolDag n g)
    (hL : ∀ w, unfoldedLeafCount D w ≤ L) (w : Wire n g) :
    (wirePolynomial D w).totalDegree ≤ L :=
  le_trans (wireDegreeFuel_le_leafCount D (n + g) w) (hL w)

theorem correctionDegree_le_leafBound {n g r L : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) (hL : ∀ w, unfoldedLeafCount D w ≤ L)
    (w : Wire n g) : (correctionFuel D I (n + g) w).totalDegree ≤ 2 * L :=
  le_trans (correctionDegreeFuel_le_leafCount D I (n + g) w)
    (Nat.mul_le_mul_left 2 (hL w))

theorem localCorrection_degree_le_leafBound {n g r L : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) (hL : ∀ w, unfoldedLeafCount D w ≤ L)
    (j : Fin g) (slot : ClauseSlot) :
    (localCorrection D I j slot).totalDegree ≤ 2 * L := by
  classical
  let p := inputLift (r := r) (wirePolynomial D (D.left j))
  let q := inputLift (r := r) (wirePolynomial D (D.right j))
  let cp := correctionFuel D I (n + g) (D.left j)
  let cq := correctionFuel D I (n + g) (D.right j)
  let co := correctionFuel D I (n + g) (⟨n + j.val, by omega⟩ : Wire n g)
  let lp := unfoldedLeafCount D (D.left j)
  let lq := unfoldedLeafCount D (D.right j)
  have hp : p.totalDegree ≤ lp := by
    exact le_trans (MvPolynomial.totalDegree_rename_le Sum.inl _)
      (wireDegreeFuel_le_leafCount D (n + g) (D.left j))
  have hq : q.totalDegree ≤ lq := by
    exact le_trans (MvPolynomial.totalDegree_rename_le Sum.inl _)
      (wireDegreeFuel_le_leafCount D (n + g) (D.right j))
  have hcp : cp.totalDegree ≤ 2 * lp := correctionDegreeFuel_le_leafCount D I _ _
  have hcq : cq.totalDegree ≤ 2 * lq := correctionDegreeFuel_le_leafCount D I _ _
  have hco : co.totalDegree ≤ 2 * L := correctionDegree_le_leafBound D I hL _
  have hcpBound : cp.totalDegree ≤ 2 * L := correctionDegree_le_leafBound D I hL _
  have hsum (hb : D.op j = BoolOp.and ∨ D.op j = BoolOp.or) : lp + lq ≤ L := by
    have h := hL (⟨n + j.val, by omega⟩ : Wire n g)
    rw [binaryGate_leafCount D j hb] at h
    exact h
  have hqcp (hb : D.op j = BoolOp.and ∨ D.op j = BoolOp.or) :
      (q * cp).totalDegree ≤ 2 * L := by
    have hm := MvPolynomial.totalDegree_mul q cp
    have hs := hsum hb
    omega
  have hpcq (hb : D.op j = BoolOp.and ∨ D.op j = BoolOp.or) :
      (p * cq).totalDegree ≤ 2 * L := by
    have hm := MvPolynomial.totalDegree_mul p cq
    have hs := hsum hb
    omega
  have h1q : (1 + q).totalDegree ≤ lq := by
    have h := MvPolynomial.totalDegree_add (1 : BasePoly n r) q
    simp only [MvPolynomial.totalDegree_one, Nat.zero_max] at h
    omega
  have h1p : (1 + p).totalDegree ≤ lp := by
    have h := MvPolynomial.totalDegree_add (1 : BasePoly n r) p
    simp only [MvPolynomial.totalDegree_one, Nat.zero_max] at h
    omega
  have h1qcp (hb : D.op j = BoolOp.and ∨ D.op j = BoolOp.or) :
      ((1 + q) * cp).totalDegree ≤ 2 * L := by
    have hm := MvPolynomial.totalDegree_mul (1 + q) cp
    have hs := hsum hb
    omega
  have h1pcq (hb : D.op j = BoolOp.and ∨ D.op j = BoolOp.or) :
      ((1 + p) * cq).totalDegree ≤ 2 * L := by
    have hm := MvPolynomial.totalDegree_mul (1 + p) cq
    have hs := hsum hb
    omega
  cases hop : D.op j with
  | and =>
      have hb : D.op j = BoolOp.and ∨ D.op j = BoolOp.or := Or.inl hop
      by_cases h0 : slot.val = 0
      · simpa [localCorrection, hop, h0, p, q, cp, cq, co] using hqcp hb
      · by_cases h1 : slot.val = 1
        · simpa [localCorrection, hop, h0, h1, p, q, cp, cq, co] using hpcq hb
        · simpa [localCorrection, hop, h0, h1, p, q, cp, cq, co] using hco
  | or =>
      have hb : D.op j = BoolOp.and ∨ D.op j = BoolOp.or := Or.inr hop
      by_cases h0 : slot.val = 0
      · simpa [localCorrection, hop, h0, p, q, cp, cq, co] using h1qcp hb
      · by_cases h1 : slot.val = 1
        · simpa [localCorrection, hop, h0, h1, p, q, cp, cq, co] using h1pcq hb
        · simpa [localCorrection, hop, h0, h1, p, q, cp, cq, co] using hco
  | neg =>
      simp only [localCorrection, hop]
      split
      · exact hcpBound
      · simp [MvPolynomial.totalDegree_zero]
  | constZero => simp [localCorrection, hop, MvPolynomial.totalDegree_zero]
  | constOne => simp [localCorrection, hop, MvPolynomial.totalDegree_zero]

theorem canonicalVariableImage_degree_le {n g r L : ℕ} (D : BoolDag n g)
    (hOne : 1 ≤ L) (hL : ∀ w, unfoldedLeafCount D w ≤ L)
    (I : ExtendedIPS D r) (v : ExtVar n g r) :
    (pullbackVariableImage (canonicalPullbackSubstitution D I) v).totalDegree ≤ 2 * L := by
  rcases v with w | (j | (w | ⟨j, slot⟩))
  · change (inputLift (r := r) (wirePolynomial D w)).totalDegree ≤ _
    calc
      _ ≤ (wirePolynomial D w).totalDegree := MvPolynomial.totalDegree_rename_le Sum.inl _
      _ ≤ L := wireDegree_le_leafBound D hL w
      _ ≤ 2 * L := by omega
  · change (canonicalConstraintImage D I (Sum.inl j)).totalDegree ≤ _
    simpa [canonicalConstraintImage, MvPolynomial.totalDegree_X] using
      (show 1 ≤ 2 * L by omega)
  · change (canonicalConstraintImage D I (Sum.inr (Sum.inl w))).totalDegree ≤ _
    exact correctionDegree_le_leafBound D I hL w
  · change (canonicalConstraintImage D I (Sum.inr (Sum.inr (j, slot)))).totalDegree ≤ _
    exact localCorrection_degree_le_leafBound D I hL j slot

theorem pulledPolynomial_degree_le {n g r L Ddeg : ℕ} (D : BoolDag n g)
    (hOne : 1 ≤ L) (hL : ∀ w, unfoldedLeafCount D w ≤ L)
    (I : ExtendedIPS D r) (hDegree : I.certificate.eval.totalDegree ≤ Ddeg) :
    (pulledPolynomial I (canonicalPullbackSubstitution D I)).totalDegree ≤ 2 * L * Ddeg := by
  have h := totalDegree_aeval_le_mul
    (pullbackVariableImage (canonicalPullbackSubstitution D I)) (2 * L)
    (canonicalVariableImage_degree_le D hOne hL I) I.certificate.eval
  rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq] at h
  change (pulledPolynomial I (canonicalPullbackSubstitution D I)).totalDegree ≤ _ at h
  calc
    _ ≤ I.certificate.eval.totalDegree * (2 * L) := h
    _ ≤ Ddeg * (2 * L) := Nat.mul_le_mul_right _ hDegree
    _ = 2 * L * Ddeg := by rw [Nat.mul_comm]

end BooleanDefinitionIPSPullbackLeafBound
end


-- PrefixContract.lean

noncomputable section
namespace BooleanDefinitionIPSPullbackLeafBound

/-- An actual topologically ordered shared arithmetic prefix.  It makes every
    definition-gate polynomial, Boolean defect representative and local clause
    representative available to later certificate nodes. -/
structure PullbackPrefix {n g r : ℕ} (D : BoolDag n g) (I : ExtendedIPS D r) where
  gateCount : ℕ
  node : Fin gateCount → CircuitNode (BaseVar n r) gateCount
  value : Fin gateCount → BasePoly n r
  leftEarlier : ∀ i l s, node i = .add l s → l < i
  rightEarlier : ∀ i l s, node i = .add l s → s < i
  mulLeftEarlier : ∀ i l s, node i = .mul l s → l < i
  mulRightEarlier : ∀ i l s, node i = .mul l s → s < i
  valueSpec : ∀ i, value i =
    match node i with
    | .input v => MvPolynomial.X v
    | .zero => 0
    | .one => 1
    | .add l s => value l + value s
    | .mul l s => value l * value s
  zero : Fin gateCount
  zeroSpec : value zero = 0
  wire : Fin g → Fin gateCount
  wireSpec : ∀ j, value (wire j) =
    inputLift (wirePolynomial D (⟨n + j.val, by omega⟩ : Wire n g))
  correction : Fin g → Fin gateCount
  correctionSpec : ∀ j, value (correction j) =
    correctionFuel D I (n + g) (⟨n + j.val, by omega⟩ : Wire n g)
  clause : Fin g → ClauseSlot → Fin gateCount
  clauseSpec : ∀ j slot, value (clause j slot) = localCorrection D I j slot
  sizeBound : gateCount ≤ 32 * g + 2

end BooleanDefinitionIPSPullbackLeafBound
end


-- PrefixBuild.lean

noncomputable section
namespace BooleanDefinitionIPSPullbackLeafBound

/-- With no definition gates, the shared prefix consists of its two genuine
constant circuit nodes.  This is the base case for the general prefix builder. -/
theorem existsPullbackPrefix_zero {n r : ℕ} (D : BoolDag n 0)
    (I : ExtendedIPS D r) : Nonempty (PullbackPrefix D I) := by
  let node : Fin 2 → CircuitNode (BaseVar n r) 2 :=
    Fin.cases CircuitNode.zero (fun _ => CircuitNode.one)
  let value : Fin 2 → BasePoly n r :=
    Fin.cases 0 (fun _ => 1)
  refine ⟨{
    gateCount := 2
    node := node
    value := value
    leftEarlier := ?_
    rightEarlier := ?_
    mulLeftEarlier := ?_
    mulRightEarlier := ?_
    valueSpec := ?_
    zero := ⟨0, by omega⟩
    zeroSpec := rfl
    wire := fun j => Fin.elim0 j
    wireSpec := ?_
    correction := fun j => Fin.elim0 j
    correctionSpec := ?_
    clause := fun j slot => Fin.elim0 j
    clauseSpec := ?_
    sizeBound := by omega
  }⟩
  · intro i l s h
    fin_cases i
    · simp [node] at h
    · change CircuitNode.one = CircuitNode.add l s at h
      cases h
  · intro i l s h
    fin_cases i
    · simp [node] at h
    · change CircuitNode.one = CircuitNode.add l s at h
      cases h
  · intro i l s h
    fin_cases i
    · simp [node] at h
    · change CircuitNode.one = CircuitNode.mul l s at h
      cases h
  · intro i l s h
    fin_cases i
    · simp [node] at h
    · change CircuitNode.one = CircuitNode.mul l s at h
      cases h
  · intro i
    fin_cases i <;> rfl
  · intro j
    exact Fin.elim0 j
  · intro j
    exact Fin.elim0 j
  · intro j slot
    exact Fin.elim0 j

theorem correctionFuel_stable {n g r : ℕ} (D : BoolDag n g) (I : ExtendedIPS D r)
    (fuel : ℕ) : ∀ (w : Wire n g), w.val < fuel →
      correctionFuel D I (fuel + 1) w = correctionFuel D I fuel w := by
  induction fuel with
  | zero =>
      intro w hw
      omega
  | succ fuel ih =>
      intro w hval
      by_cases hw : w.val < n
      · simp [correctionFuel, hw]
      · let j : Fin g := ⟨w.val - n, by omega⟩
        have hj : n + j.val = w.val := by dsimp [j]; omega
        have hleft (hz : D.op j ≠ BoolOp.constZero) (ho : D.op j ≠ BoolOp.constOne) :
            (D.left j).val < fuel := by
          have h := D.leftEarlier j hz ho
          omega
        have hright (hb : D.op j = BoolOp.and ∨ D.op j = BoolOp.or) :
            (D.right j).val < fuel := by
          have h := D.rightEarlier j hb
          omega
        cases hop : D.op j with
        | constZero => simp [correctionFuel, hw, j, hop]
        | constOne => simp [correctionFuel, hw, j, hop]
        | neg =>
            have hl := ih (D.left j) (hleft (by simp [hop]) (by simp [hop]))
            conv_lhs => rw [correctionFuel, dif_neg hw]
            conv_rhs => rw [correctionFuel, dif_neg hw]
            dsimp only [j] at hop hl
            simp only [hop, hl]
        | and =>
            have hlidx := hleft (by simp [hop]) (by simp [hop])
            have hridx := hright (Or.inl hop)
            have hcl := ih (D.left j) hlidx
            have hcr := ih (D.right j) hridx
            have hpl := wireFuel_stable D fuel (D.left j) hlidx
            have hpr := wireFuel_stable D fuel (D.right j) hridx
            conv_lhs => rw [correctionFuel, dif_neg hw]
            conv_rhs => rw [correctionFuel, dif_neg hw]
            dsimp only [j] at hop hcl hcr hpl hpr
            simp only [hop, hcl, hcr, hpl, hpr]
        | or =>
            have hlidx := hleft (by simp [hop]) (by simp [hop])
            have hridx := hright (Or.inr hop)
            have hcl := ih (D.left j) hlidx
            have hcr := ih (D.right j) hridx
            have hpl := wireFuel_stable D fuel (D.left j) hlidx
            have hpr := wireFuel_stable D fuel (D.right j) hridx
            conv_lhs => rw [correctionFuel, dif_neg hw]
            conv_rhs => rw [correctionFuel, dif_neg hw]
            dsimp only [j] at hop hcl hcr hpl hpr
            simp only [hop, hcl, hcr, hpl, hpr]

theorem correctionFuel_gate {n g r : ℕ} (D : BoolDag n g) (I : ExtendedIPS D r)
    (j : Fin g) :
    correctionFuel D I (n + g) (⟨n + j.val, by omega⟩ : Wire n g) =
      let p := inputLift (r := r) (wirePolynomial D (D.left j))
      let q := inputLift (r := r) (wirePolynomial D (D.right j))
      let cp := correctionFuel D I (n + g) (D.left j)
      let cq := correctionFuel D I (n + g) (D.right j)
      match D.op j with
      | BoolOp.and => p * p * cq + q * cp
      | BoolOp.or => cp + cq + (p * p * cq + q * cp)
      | BoolOp.neg => cp
      | BoolOp.constZero | BoolOp.constOne => 0 := by
  have hsize : n + g = (n + g - 1) + 1 := by have hj := j.isLt; omega
  have hleft (hz : D.op j ≠ BoolOp.constZero) (ho : D.op j ≠ BoolOp.constOne) :
      (D.left j).val < n + g - 1 := by
    have h := D.leftEarlier j hz ho
    have hj := j.isLt
    omega
  have hright (hb : D.op j = BoolOp.and ∨ D.op j = BoolOp.or) :
      (D.right j).val < n + g - 1 := by
    have h := D.rightEarlier j hb
    have hj := j.isLt
    omega
  have hnot : ¬ n + j.val < n := by omega
  have hgate : correctionFuel D I (n + g) (⟨n + j.val, by omega⟩ : Wire n g) =
      correctionFuel D I ((n + g - 1) + 1) (⟨n + j.val, by omega⟩ : Wire n g) :=
    congrArg (fun fuel => correctionFuel D I fuel (⟨n + j.val, by omega⟩ : Wire n g)) hsize
  cases hop : D.op j with
  | constZero =>
      conv_lhs => rw [hgate, correctionFuel, dif_neg hnot]
      simp [hop]
  | constOne =>
      conv_lhs => rw [hgate, correctionFuel, dif_neg hnot]
      simp [hop]
  | neg =>
      have hcl := correctionFuel_stable D I (n + g - 1) (D.left j)
        (hleft (by simp [hop]) (by simp [hop]))
      rw [← hsize] at hcl
      conv_lhs => rw [hgate, correctionFuel, dif_neg hnot]
      simp [hop, ← hcl]
  | and =>
      have hlidx := hleft (by simp [hop]) (by simp [hop])
      have hridx := hright (Or.inl hop)
      have hcl := correctionFuel_stable D I (n + g - 1) (D.left j) hlidx
      have hcr := correctionFuel_stable D I (n + g - 1) (D.right j) hridx
      have hpl := wireFuel_stable D (n + g - 1) (D.left j) hlidx
      have hpr := wireFuel_stable D (n + g - 1) (D.right j) hridx
      rw [← hsize] at hcl hcr hpl hpr
      conv_lhs => rw [hgate, correctionFuel, dif_neg hnot]
      simp [hop, wirePolynomial, ← hcl, ← hcr, ← hpl, ← hpr]
  | or =>
      have hlidx := hleft (by simp [hop]) (by simp [hop])
      have hridx := hright (Or.inr hop)
      have hcl := correctionFuel_stable D I (n + g - 1) (D.left j) hlidx
      have hcr := correctionFuel_stable D I (n + g - 1) (D.right j) hridx
      have hpl := wireFuel_stable D (n + g - 1) (D.left j) hlidx
      have hpr := wireFuel_stable D (n + g - 1) (D.right j) hridx
      rw [← hsize] at hcl hcr hpl hpr
      conv_lhs => rw [hgate, correctionFuel, dif_neg hnot]
      simp [hop, wirePolynomial, ← hcl, ← hcr, ← hpl, ← hpr]

end BooleanDefinitionIPSPullbackLeafBound


-- AppendBuild.lean

noncomputable section
namespace BooleanDefinitionIPSPullbackLeafBound

/-- The explicit layout reserved for a prefix followed by the source certificate. -/
def appendSize {n g r : ℕ} {D : BoolDag n g} {I : ExtendedIPS D r}
    (P : PullbackPrefix D I) : ℕ := P.gateCount + I.certificate.size

def prefixIndex {n g r : ℕ} {D : BoolDag n g} {I : ExtendedIPS D r}
    (P : PullbackPrefix D I) (i : Fin P.gateCount) : Fin (appendSize P) :=
  ⟨i.val, by dsimp [appendSize]; exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩

def sourceIndex {n g r : ℕ} {D : BoolDag n g} {I : ExtendedIPS D r}
    (P : PullbackPrefix D I) (i : Fin I.certificate.size) : Fin (appendSize P) :=
  ⟨P.gateCount + i.val, by
    dsimp [appendSize]
    exact Nat.add_lt_add_left i.isLt P.gateCount⟩

@[simp] theorem prefixIndex_val {n g r : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (P : PullbackPrefix D I) (i : Fin P.gateCount) :
    (prefixIndex P i).val = i.val := rfl

@[simp] theorem sourceIndex_val {n g r : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (P : PullbackPrefix D I) (i : Fin I.certificate.size) :
    (sourceIndex P i).val = P.gateCount + i.val := rfl

theorem prefixIndex_lt_sourceIndex {n g r : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (P : PullbackPrefix D I)
    (i : Fin P.gateCount) (j : Fin I.certificate.size) :
    prefixIndex P i < sourceIndex P j := by
  apply Fin.lt_def.mpr
  simp only [prefixIndex_val, sourceIndex_val]
  omega

theorem sourceIndex_preserves_lt {n g r : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (P : PullbackPrefix D I)
    {i j : Fin I.certificate.size} (h : i < j) :
    sourceIndex P i < sourceIndex P j := by
  apply Fin.lt_def.mpr
  simp only [sourceIndex_val]
  exact Nat.add_lt_add_left (Fin.lt_def.mp h) P.gateCount

/-- Prefix nodes can be embedded without changing any of their polynomial inputs. -/
def liftPrefixNode {n g r : ℕ} {D : BoolDag n g} {I : ExtendedIPS D r}
    (P : PullbackPrefix D I) (i : Fin P.gateCount) :
    CircuitNode (BaseVar n r) (appendSize P) :=
  match P.node i with
  | .input v => .input v
  | .zero => .zero
  | .one => .one
  | .add l q => .add (prefixIndex P l) (prefixIndex P q)
  | .mul l q => .mul (prefixIndex P l) (prefixIndex P q)

theorem liftPrefixNode_add_leftEarlier {n g r : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (P : PullbackPrefix D I)
    (i : Fin P.gateCount) (l q : Fin P.gateCount)
    (h : P.node i = .add l q) :
    prefixIndex P l < prefixIndex P i := by
  apply Fin.lt_iff_val_lt_val.mpr
  simp
  exact P.leftEarlier i l q h

theorem liftPrefixNode_add_rightEarlier {n g r : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (P : PullbackPrefix D I)
    (i : Fin P.gateCount) (l q : Fin P.gateCount)
    (h : P.node i = .add l q) :
    prefixIndex P q < prefixIndex P i := by
  apply Fin.lt_iff_val_lt_val.mpr
  simp
  exact P.rightEarlier i l q h

theorem liftPrefixNode_mul_leftEarlier {n g r : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (P : PullbackPrefix D I)
    (i : Fin P.gateCount) (l q : Fin P.gateCount)
    (h : P.node i = .mul l q) :
    prefixIndex P l < prefixIndex P i := by
  apply Fin.lt_def.mpr
  simp only [prefixIndex_val]
  exact P.mulLeftEarlier i l q h

theorem liftPrefixNode_mul_rightEarlier {n g r : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (P : PullbackPrefix D I)
    (i : Fin P.gateCount) (l q : Fin P.gateCount)
    (h : P.node i = .mul l q) :
    prefixIndex P q < prefixIndex P i := by
  apply Fin.lt_def.mpr
  simp only [prefixIndex_val]
  exact P.mulRightEarlier i l q h

def prefixZeroIndex {n g r : ℕ} {D : BoolDag n g} {I : ExtendedIPS D r}
    (P : PullbackPrefix D I) : Fin (appendSize P) := prefixIndex P P.zero

theorem prefixZero_lt_sourceIndex {n g r : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (P : PullbackPrefix D I)
    (i : Fin I.certificate.size) : prefixZeroIndex P < sourceIndex P i :=
  prefixIndex_lt_sourceIndex P P.zero i

def sourceInputNode {n g r : ℕ} {D : BoolDag n g} {I : ExtendedIPS D r}
    (P : PullbackPrefix D I) : ExtVar n g r → CircuitNode (BaseVar n r) (appendSize P)
  | Sum.inl w =>
      if h : w.val < n then .input (Sum.inl ⟨w.val, h⟩)
      else .add (prefixIndex P (P.wire ⟨w.val - n, by have := w.isLt; omega⟩)) (prefixZeroIndex P)
  | Sum.inr (Sum.inl j) => .input (Sum.inr j)
  | Sum.inr (Sum.inr (Sum.inl w)) =>
      if h : w.val < n then .input (Sum.inr (booleanIndex I ⟨w.val, h⟩))
      else .add (prefixIndex P (P.correction ⟨w.val - n, by have := w.isLt; omega⟩)) (prefixZeroIndex P)
  | Sum.inr (Sum.inr (Sum.inr (j, slot))) =>
      .add (prefixIndex P (P.clause j slot)) (prefixZeroIndex P)

def appendedSourceNode {n g r : ℕ} {D : BoolDag n g} {I : ExtendedIPS D r}
    (P : PullbackPrefix D I) (i : Fin I.certificate.size) :
    CircuitNode (BaseVar n r) (appendSize P) :=
  match I.certificate.node i with
  | .input v => sourceInputNode P v
  | .zero => .zero
  | .one => .one
  | .add l s => .add (sourceIndex P l) (sourceIndex P s)
  | .mul l s => .mul (sourceIndex P l) (sourceIndex P s)

def appendedNode {n g r : ℕ} {D : BoolDag n g} {I : ExtendedIPS D r}
    (P : PullbackPrefix D I) (i : Fin (appendSize P)) :
    CircuitNode (BaseVar n r) (appendSize P) :=
  if h : i.val < P.gateCount then
    liftPrefixNode P ⟨i.val, h⟩
  else
    appendedSourceNode P ⟨i.val - P.gateCount, by
      have hi := i.isLt
      dsimp [appendSize] at hi
      omega⟩

def appendedValue {n g r : ℕ} {D : BoolDag n g} {I : ExtendedIPS D r}
    (P : PullbackPrefix D I) (i : Fin (appendSize P)) : BasePoly n r :=
  if h : i.val < P.gateCount then
    P.value ⟨i.val, h⟩
  else
    MvPolynomial.eval₂ MvPolynomial.C
      (pullbackVariableImage (canonicalPullbackSubstitution D I))
      (I.certificate.value ⟨i.val - P.gateCount, by
        have hi := i.isLt
        change i.val < P.gateCount + I.certificate.gateCount at hi
        omega⟩)

@[simp] theorem appendedValue_prefix {n g r : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (P : PullbackPrefix D I) (i : Fin P.gateCount) :
    appendedValue P (prefixIndex P i) = P.value i := by
  simp [appendedValue, i.isLt]

@[simp] theorem appendedValue_source {n g r : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (P : PullbackPrefix D I) (i : Fin I.certificate.size) :
    appendedValue P (sourceIndex P i) =
      MvPolynomial.eval₂ MvPolynomial.C
        (pullbackVariableImage (canonicalPullbackSubstitution D I)) (I.certificate.value i) := by
  have h : ¬ (sourceIndex P i).val < P.gateCount := by
    simp
  simp only [appendedValue, dif_neg h]
  congr 2
  apply Fin.ext
  simp

@[simp] theorem appendedNode_prefix {n g r : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (P : PullbackPrefix D I) (i : Fin P.gateCount) :
    appendedNode P (prefixIndex P i) = liftPrefixNode P i := by
  simp [appendedNode, i.isLt]

@[simp] theorem appendedNode_source {n g r : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (P : PullbackPrefix D I) (i : Fin I.certificate.size) :
    appendedNode P (sourceIndex P i) = appendedSourceNode P i := by
  simp [appendedNode, sourceIndex, Nat.not_lt.mpr (Nat.le_add_right _ _)]

theorem wirePolynomial_input_append {n g : ℕ} (D : BoolDag n g) (i : Fin n) :
    wirePolynomial D (⟨i.val, by omega⟩ : Wire n g) = MvPolynomial.X i := by
  have hinput (fuel : ℕ) :
      wirePolynomialFuel D fuel (⟨i.val, by omega⟩ : Wire n g) = MvPolynomial.X i := by
    cases fuel <;> simp [wirePolynomialFuel, i.isLt]
  exact hinput (n + g)

theorem correctionFuel_input_append {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) (fuel : ℕ) (i : Fin n) :
    correctionFuel D I fuel (⟨i.val, by omega⟩ : Wire n g) = booleanWitness I i := by
  cases fuel <;> simp [correctionFuel, i.isLt]

def interpretAppendedNode {n g r : ℕ} {D : BoolDag n g} {I : ExtendedIPS D r}
    (P : PullbackPrefix D I) (node : CircuitNode (BaseVar n r) (appendSize P)) :
    BasePoly n r :=
  match node with
  | .input v => MvPolynomial.X v
  | .zero => 0
  | .one => 1
  | .add l s => appendedValue P l + appendedValue P s
  | .mul l s => appendedValue P l * appendedValue P s

theorem sourceInputNode_value {n g r : ℕ} {D : BoolDag n g} {I : ExtendedIPS D r}
    (P : PullbackPrefix D I) (v : ExtVar n g r) :
    interpretAppendedNode P (sourceInputNode P v) =
      pullbackVariableImage (canonicalPullbackSubstitution D I) v := by
  rcases v with w | (j | (w | ⟨j, slot⟩))
  · by_cases hw : w.val < n
    · let i : Fin n := ⟨w.val, hw⟩
      have hwire : w = (⟨i.val, by omega⟩ : Wire n g) := Fin.ext rfl
      have hp : wirePolynomial D w = MvPolynomial.X i := by
        rw [hwire]
        exact wirePolynomial_input_append D i
      simp [sourceInputNode, interpretAppendedNode, hw, pullbackVariableImage,
        hp, MvPolynomial.rename_X, i]
    · let j : Fin g := ⟨w.val - n, by have := w.isLt; omega⟩
      have hwire : w = (⟨n + j.val, by omega⟩ : Wire n g) := by
        apply Fin.ext
        dsimp [j]
        omega
      simp [sourceInputNode, interpretAppendedNode, hw, prefixZeroIndex,
        P.zeroSpec, P.wireSpec, pullbackVariableImage, inputLift, ← hwire, j]
  · simp [sourceInputNode, interpretAppendedNode, pullbackVariableImage,
      canonicalPullbackSubstitution, canonicalConstraintImage]
  · by_cases hw : w.val < n
    · let i : Fin n := ⟨w.val, hw⟩
      have hwire : w = (⟨i.val, by omega⟩ : Wire n g) := Fin.ext rfl
      have hc : correctionFuel D I (n + g) w = booleanWitness I i := by
        rw [hwire]
        exact correctionFuel_input_append D I _ i
      simp [sourceInputNode, interpretAppendedNode, hw, pullbackVariableImage,
        canonicalPullbackSubstitution, canonicalConstraintImage, hc, booleanWitness, i]
    · let j : Fin g := ⟨w.val - n, by have := w.isLt; omega⟩
      have hwire : w = (⟨n + j.val, by omega⟩ : Wire n g) := by
        apply Fin.ext
        dsimp [j]
        omega
      simp [sourceInputNode, interpretAppendedNode, hw, prefixZeroIndex,
        P.zeroSpec, P.correctionSpec, pullbackVariableImage,
        canonicalPullbackSubstitution, canonicalConstraintImage, ← hwire, j]
  · simp [sourceInputNode, interpretAppendedNode, prefixZeroIndex, P.zeroSpec, P.clauseSpec,
      pullbackVariableImage, canonicalPullbackSubstitution, canonicalConstraintImage]

def nodeOrdered {n g r : ℕ} {D : BoolDag n g} {I : ExtendedIPS D r}
    (P : PullbackPrefix D I) (i : Fin (appendSize P))
    (node : CircuitNode (BaseVar n r) (appendSize P)) : Prop :=
  match node with
  | .add l s => l < i ∧ s < i
  | .mul l s => l < i ∧ s < i
  | _ => True

theorem sourceInputNode_ordered {n g r : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (P : PullbackPrefix D I) (i : Fin I.certificate.size)
    (v : ExtVar n g r) :
    nodeOrdered P (sourceIndex P i) (sourceInputNode P v) := by
  rcases v with w | (j | (w | ⟨j, slot⟩))
  · by_cases hw : w.val < n
    · simp [sourceInputNode, hw, nodeOrdered]
    · simp only [sourceInputNode, dif_neg hw, nodeOrdered]
      exact ⟨prefixIndex_lt_sourceIndex P _ i, prefixZero_lt_sourceIndex P i⟩
  · simp [sourceInputNode, nodeOrdered]
  · by_cases hw : w.val < n
    · simp [sourceInputNode, hw, nodeOrdered]
    · simp only [sourceInputNode, dif_neg hw, nodeOrdered]
      exact ⟨prefixIndex_lt_sourceIndex P _ i, prefixZero_lt_sourceIndex P i⟩
  · simp only [sourceInputNode, nodeOrdered]
    exact ⟨prefixIndex_lt_sourceIndex P _ i, prefixZero_lt_sourceIndex P i⟩

theorem appendedNode_ordered {n g r : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (P : PullbackPrefix D I) (i : Fin (appendSize P)) :
    nodeOrdered P i (appendedNode P i) := by
  by_cases hi : i.val < P.gateCount
  · let j : Fin P.gateCount := ⟨i.val, hi⟩
    have heq : prefixIndex P j = i := Fin.ext rfl
    rw [← heq, appendedNode_prefix]
    cases hnode : P.node j with
    | input v => simp [liftPrefixNode, hnode, nodeOrdered]
    | zero => simp [liftPrefixNode, hnode, nodeOrdered]
    | one => simp [liftPrefixNode, hnode, nodeOrdered]
    | add l s =>
        simp only [liftPrefixNode, hnode, nodeOrdered]
        exact ⟨liftPrefixNode_add_leftEarlier P j l s hnode,
          liftPrefixNode_add_rightEarlier P j l s hnode⟩
    | mul l s =>
        simp only [liftPrefixNode, hnode, nodeOrdered]
        exact ⟨liftPrefixNode_mul_leftEarlier P j l s hnode,
          liftPrefixNode_mul_rightEarlier P j l s hnode⟩
  · let j : Fin I.certificate.size := ⟨i.val - P.gateCount, by
      have bound := i.isLt
      dsimp [appendSize] at bound
      omega⟩
    have heq : sourceIndex P j = i := by
      apply Fin.ext
      simp only [sourceIndex_val]
      dsimp [j]
      omega
    rw [← heq, appendedNode_source]
    cases hnode : I.certificate.node j with
    | input v =>
        simpa only [appendedSourceNode, hnode] using sourceInputNode_ordered P j v
    | zero => simp [appendedSourceNode, hnode, nodeOrdered]
    | one => simp [appendedSourceNode, hnode, nodeOrdered]
    | add l s =>
        simp only [appendedSourceNode, hnode, nodeOrdered]
        exact ⟨sourceIndex_preserves_lt P (I.certificate.leftEarlier j l s hnode),
          sourceIndex_preserves_lt P (I.certificate.rightEarlier j l s hnode)⟩
    | mul l s =>
        simp only [appendedSourceNode, hnode, nodeOrdered]
        exact ⟨sourceIndex_preserves_lt P (I.certificate.mulLeftEarlier j l s hnode),
          sourceIndex_preserves_lt P (I.certificate.mulRightEarlier j l s hnode)⟩

theorem appendedNode_value {n g r : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (P : PullbackPrefix D I) (i : Fin (appendSize P)) :
    appendedValue P i = interpretAppendedNode P (appendedNode P i) := by
  by_cases hi : i.val < P.gateCount
  · let j : Fin P.gateCount := ⟨i.val, hi⟩
    have heq : prefixIndex P j = i := Fin.ext rfl
    rw [← heq, appendedValue_prefix, appendedNode_prefix]
    cases hnode : P.node j <;>
      simpa [liftPrefixNode, interpretAppendedNode, hnode] using P.valueSpec j
  · let j : Fin I.certificate.size := ⟨i.val - P.gateCount, by
      have bound := i.isLt
      dsimp [appendSize] at bound
      omega⟩
    have heq : sourceIndex P j = i := by
      apply Fin.ext
      simp only [sourceIndex_val]
      dsimp [j]
      omega
    rw [← heq, appendedValue_source, appendedNode_source]
    rw [I.certificate.valueSpec j]
    cases hnode : I.certificate.node j with
    | input v =>
        simp only [hnode, MvPolynomial.eval₂_X, appendedSourceNode]
        exact (sourceInputNode_value P v).symm
    | zero =>
        simp [hnode, appendedSourceNode, interpretAppendedNode]
    | one =>
        simp [hnode, appendedSourceNode, interpretAppendedNode]
    | add l s =>
        simp only [hnode, appendedSourceNode, interpretAppendedNode, MvPolynomial.eval₂_add]
        rw [appendedValue_source P l, appendedValue_source P s]
    | mul l s =>
        simp only [hnode, appendedSourceNode, interpretAppendedNode, MvPolynomial.eval₂_mul]
        rw [appendedValue_source P l, appendedValue_source P s]

def appendedCircuit {n g r : ℕ} {D : BoolDag n g} {I : ExtendedIPS D r}
    (P : PullbackPrefix D I) : CircuitDag (BaseVar n r) where
  gateCount := appendSize P
  node := appendedNode P
  leftEarlier := by
    intro i l s h
    have ho := appendedNode_ordered P i
    rw [h] at ho
    exact ho.1
  rightEarlier := by
    intro i l s h
    have ho := appendedNode_ordered P i
    rw [h] at ho
    exact ho.2
  mulLeftEarlier := by
    intro i l s h
    have ho := appendedNode_ordered P i
    rw [h] at ho
    exact ho.1
  mulRightEarlier := by
    intro i l s h
    have ho := appendedNode_ordered P i
    rw [h] at ho
    exact ho.2
  value := appendedValue P
  valueSpec := by
    intro i
    have h := appendedNode_value P i
    cases e : appendedNode P i <;>
      simp only [e, interpretAppendedNode] at h ⊢ <;> exact h
  output := sourceIndex P I.certificate.output

theorem existsAppendedCircuit {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) (P : PullbackPrefix D I) :
    ∃ C : CircuitDag (BaseVar n r),
      C.size ≤ P.gateCount + I.certificate.size ∧
      C.eval = pulledPolynomial I (canonicalPullbackSubstitution D I) := by
  refine ⟨appendedCircuit P, le_rfl, ?_⟩
  change appendedValue P (sourceIndex P I.certificate.output) = _
  simpa only [pulledPolynomial, CircuitDag.eval] using
    (appendedValue_source P I.certificate.output)

end BooleanDefinitionIPSPullbackLeafBound
end


-- PrefixGateBuild.lean

noncomputable section
namespace BooleanDefinitionIPSPullbackLeafBound

def prefixGateSize (g : ℕ) : ℕ := 2 + 32 * g

def zeroGate (g : ℕ) : Fin (prefixGateSize g) := ⟨0, by simp [prefixGateSize]⟩
def oneGate (g : ℕ) : Fin (prefixGateSize g) := ⟨1, by dsimp [prefixGateSize]; omega⟩

def stageGate {g : ℕ} (j : Fin g) (t : Fin 32) : Fin (prefixGateSize g) :=
  ⟨2 + 32 * j.val + t.val, by
    have hj := j.isLt
    have ht := t.isLt
    dsimp [prefixGateSize]
    omega⟩

@[simp] theorem stageGate_val {g : ℕ} (j : Fin g) (t : Fin 32) :
    (stageGate j t).val = 2 + 32 * j.val + t.val := rfl

theorem zeroGate_lt_stageGate {g : ℕ} (j : Fin g) (t : Fin 32) :
    zeroGate g < stageGate j t := by
  apply Fin.lt_def.mpr
  simp [zeroGate]

theorem oneGate_lt_stageGate {g : ℕ} (j : Fin g) (t : Fin 32) :
    oneGate g < stageGate j t := by
  apply Fin.lt_def.mpr
  simp only [oneGate, stageGate_val]
  omega

theorem priorStage_lt_stage {g : ℕ} (j k : Fin g) (t s : Fin 32) (h : j < k) :
    stageGate j t < stageGate k s := by
  apply Fin.lt_def.mpr
  simp only [stageGate_val]
  have ht := t.isLt
  have hval := Fin.lt_def.mp h
  omega

theorem priorSlot_lt_slot {g : ℕ} (j : Fin g) (t s : Fin 32) (h : t < s) :
    stageGate j t < stageGate j s := by
  apply Fin.lt_def.mpr
  simp only [stageGate_val]
  have hval := Fin.lt_def.mp h
  omega

/-- A child is copied from an earlier gate or introduced directly as a variable.
    Its Boolean defect uses the corresponding original Boolean placeholder. -/
def childPolynomialNode {n g r : ℕ} (D : BoolDag n g) (j : Fin g)
    (w : Wire n g) (hw : w.val < n + j.val) :
    CircuitNode (BaseVar n r) (prefixGateSize g) :=
  if h : w.val < n then .input (Sum.inl ⟨w.val, h⟩)
  else .add (stageGate (⟨w.val - n, by have := w.isLt; omega⟩ : Fin g) ⟨14, by omega⟩)
    (zeroGate g)

def childCorrectionNode {n g r : ℕ} (D : BoolDag n g) (I : ExtendedIPS D r)
    (j : Fin g) (w : Wire n g) (hw : w.val < n + j.val) :
    CircuitNode (BaseVar n r) (prefixGateSize g) :=
  if h : w.val < n then .input (Sum.inr (booleanIndex I ⟨w.val, h⟩))
  else .add (stageGate (⟨w.val - n, by have := w.isLt; omega⟩ : Fin g) ⟨15, by omega⟩)
    (zeroGate g)

def stagePolynomial {n g r : ℕ} (D : BoolDag n g) (j : Fin g) : BasePoly n r :=
  if D.op j = BoolOp.constZero ∨ D.op j = BoolOp.constOne then 0
  else inputLift (wirePolynomial D (D.left j))

def stageRightPolynomial {n g r : ℕ} (D : BoolDag n g) (j : Fin g) : BasePoly n r :=
  if D.op j = BoolOp.and ∨ D.op j = BoolOp.or then inputLift (wirePolynomial D (D.right j))
  else 0

def stageCorrection {n g r : ℕ} (D : BoolDag n g) (I : ExtendedIPS D r)
    (j : Fin g) : BasePoly n r :=
  if D.op j = BoolOp.constZero ∨ D.op j = BoolOp.constOne then 0
  else correctionFuel D I (n + g) (D.left j)

def stageRightCorrection {n g r : ℕ} (D : BoolDag n g) (I : ExtendedIPS D r)
    (j : Fin g) : BasePoly n r :=
  if D.op j = BoolOp.and ∨ D.op j = BoolOp.or then correctionFuel D I (n + g) (D.right j)
  else 0

def stageNode {n g r : ℕ} (D : BoolDag n g) (I : ExtendedIPS D r)
    (j : Fin g) (t : Fin 32) : CircuitNode (BaseVar n r) (prefixGateSize g) :=
  let atSlot (s : Fin 32) := stageGate j s
  let z := zeroGate g
  let o := oneGate g
  match t.val with
  | 0 => if h : D.op j = BoolOp.constZero ∨ D.op j = BoolOp.constOne then .zero
         else childPolynomialNode D j (D.left j)
           (D.leftEarlier j (fun hz => h (Or.inl hz)) (fun ho => h (Or.inr ho)))
  | 1 => if h : D.op j = BoolOp.constZero ∨ D.op j = BoolOp.constOne then .zero
         else childCorrectionNode D I j (D.left j)
           (D.leftEarlier j (fun hz => h (Or.inl hz)) (fun ho => h (Or.inr ho)))
  | 2 => if h : D.op j = BoolOp.and ∨ D.op j = BoolOp.or then
           childPolynomialNode D j (D.right j) (D.rightEarlier j h)
         else .zero
  | 3 => if h : D.op j = BoolOp.and ∨ D.op j = BoolOp.or then
           childCorrectionNode D I j (D.right j) (D.rightEarlier j h)
         else .zero
  | 4 => .mul (atSlot 0) (atSlot 0)
  | 5 => .mul (atSlot 4) (atSlot 3)
  | 6 => .mul (atSlot 2) (atSlot 1)
  | 7 => .add (atSlot 5) (atSlot 6)
  | 8 => .add (atSlot 1) (atSlot 3)
  | 9 => .add (atSlot 8) (atSlot 7)
  | 10 => .mul (atSlot 0) (atSlot 2)
  | 11 => .add (atSlot 0) (atSlot 2)
  | 12 => .add (atSlot 11) (atSlot 10)
  | 13 => .add o (atSlot 0)
  | 14 => match D.op j with
          | BoolOp.and => .add (atSlot 10) z
          | BoolOp.or => .add (atSlot 12) z
          | BoolOp.neg => .add (atSlot 13) z
          | BoolOp.constZero => .add z z
          | BoolOp.constOne => .add o z
  | 15 => match D.op j with
          | BoolOp.and => .add (atSlot 7) z
          | BoolOp.or => .add (atSlot 9) z
          | BoolOp.neg => .add (atSlot 1) z
          | BoolOp.constZero | BoolOp.constOne => .zero
  | 16 => .mul (atSlot 0) (atSlot 3)
  | 17 => .add o (atSlot 2)
  | 18 => .mul (atSlot 17) (atSlot 1)
  | 19 => .add o (atSlot 0)
  | 20 => .mul (atSlot 19) (atSlot 3)
  | 21 => match D.op j with
          | BoolOp.and => .add (atSlot 6) z
          | BoolOp.or => .add (atSlot 18) z
          | BoolOp.neg => .add (atSlot 1) z
          | BoolOp.constZero | BoolOp.constOne => .zero
  | 22 => match D.op j with
          | BoolOp.and => .add (atSlot 16) z
          | BoolOp.or => .add (atSlot 20) z
          | BoolOp.neg => .add (atSlot 1) z
          | BoolOp.constZero | BoolOp.constOne => .zero
  | 23 => match D.op j with
          | BoolOp.and => .add (atSlot 15) z
          | BoolOp.or => .add (atSlot 15) z
          | BoolOp.neg => .zero
          | BoolOp.constZero | BoolOp.constOne => .zero
  | _ => .zero

def stageValue {n g r : ℕ} (D : BoolDag n g) (I : ExtendedIPS D r)
    (j : Fin g) (t : Fin 32) : BasePoly n r :=
  let p := stagePolynomial (r := r) D j
  let q := stageRightPolynomial (r := r) D j
  let cp := stageCorrection D I j
  let cq := stageRightCorrection D I j
  match t.val with
  | 0 => p
  | 1 => cp
  | 2 => q
  | 3 => cq
  | 4 => p * p
  | 5 => p * p * cq
  | 6 => q * cp
  | 7 => p * p * cq + q * cp
  | 8 => cp + cq
  | 9 => cp + cq + (p * p * cq + q * cp)
  | 10 => p * q
  | 11 => p + q
  | 12 => p + q + p * q
  | 13 => 1 + p
  | 14 => inputLift (wirePolynomial D (⟨n + j.val, by omega⟩ : Wire n g))
  | 15 => correctionFuel D I (n + g) (⟨n + j.val, by omega⟩ : Wire n g)
  | 16 => p * cq
  | 17 => 1 + q
  | 18 => (1 + q) * cp
  | 19 => 1 + p
  | 20 => (1 + p) * cq
  | 21 => localCorrection D I j 0
  | 22 => localCorrection D I j 1
  | 23 => localCorrection D I j 2
  | _ => 0

def builtPrefixNode {n g r : ℕ} (D : BoolDag n g) (I : ExtendedIPS D r)
    (i : Fin (prefixGateSize g)) : CircuitNode (BaseVar n r) (prefixGateSize g) :=
  if h0 : i.val = 0 then .zero
  else if h1 : i.val = 1 then .one
  else stageNode D I
    ⟨(i.val - 2) / 32, by
      have hi := i.isLt
      dsimp [prefixGateSize] at hi
      omega⟩
    ⟨(i.val - 2) % 32, by omega⟩

def builtPrefixValue {n g r : ℕ} (D : BoolDag n g) (I : ExtendedIPS D r)
    (i : Fin (prefixGateSize g)) : BasePoly n r :=
  if h0 : i.val = 0 then 0
  else if h1 : i.val = 1 then 1
  else stageValue D I
    ⟨(i.val - 2) / 32, by
      have hi := i.isLt
      dsimp [prefixGateSize] at hi
      omega⟩
    ⟨(i.val - 2) % 32, by omega⟩

@[simp] theorem builtPrefixNode_zero {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) : builtPrefixNode D I (zeroGate g) = .zero := by
  simp [builtPrefixNode, zeroGate]

@[simp] theorem builtPrefixNode_one {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) : builtPrefixNode D I (oneGate g) = .one := by
  simp [builtPrefixNode, oneGate]

@[simp] theorem builtPrefixValue_zero {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) : builtPrefixValue D I (zeroGate g) = 0 := by
  simp [builtPrefixValue, zeroGate]

@[simp] theorem builtPrefixValue_one {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) : builtPrefixValue D I (oneGate g) = 1 := by
  simp [builtPrefixValue, oneGate]

@[simp] theorem builtPrefixNode_stage {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) (j : Fin g) (t : Fin 32) :
    builtPrefixNode D I (stageGate j t) = stageNode D I j t := by
  have hj : (2 + 32 * j.val + t.val - 2) / 32 = j.val := by have := t.isLt; omega
  have ht : (2 + 32 * j.val + t.val - 2) % 32 = t.val := by have := t.isLt; omega
  have h1 : 2 + 32 * j.val + t.val ≠ 1 := by omega
  simp [builtPrefixNode, stageGate_val, hj, ht, h1]

@[simp] theorem builtPrefixValue_stage {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) (j : Fin g) (t : Fin 32) :
    builtPrefixValue D I (stageGate j t) = stageValue D I j t := by
  have hj : (2 + 32 * j.val + t.val - 2) / 32 = j.val := by have := t.isLt; omega
  have ht : (2 + 32 * j.val + t.val - 2) % 32 = t.val := by have := t.isLt; omega
  have h1 : 2 + 32 * j.val + t.val ≠ 1 := by omega
  simp [builtPrefixValue, stageGate_val, hj, ht, h1]

def prefixOrdered {n g r : ℕ} (i : Fin (prefixGateSize g))
    (node : CircuitNode (BaseVar n r) (prefixGateSize g)) : Prop :=
  match node with
  | .add l s => l < i ∧ s < i
  | .mul l s => l < i ∧ s < i
  | _ => True

theorem childPolynomialNode_ordered {n g r : ℕ} (D : BoolDag n g) (j : Fin g)
    (w : Wire n g) (hw : w.val < n + j.val) (t : Fin 32) :
    prefixOrdered (stageGate j t) (childPolynomialNode (r := r) D j w hw) := by
  by_cases h : w.val < n
  · simp [childPolynomialNode, h, prefixOrdered]
  · simp only [childPolynomialNode, dif_neg h, prefixOrdered]
    have hprev : (⟨w.val - n, by have := w.isLt; omega⟩ : Fin g) < j := by
      apply Fin.lt_def.mpr
      change w.val - n < j.val
      omega
    exact ⟨priorStage_lt_stage _ _ _ _ hprev, zeroGate_lt_stageGate j t⟩

theorem childCorrectionNode_ordered {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) (j : Fin g) (w : Wire n g)
    (hw : w.val < n + j.val) (t : Fin 32) :
    prefixOrdered (stageGate j t) (childCorrectionNode D I j w hw) := by
  by_cases h : w.val < n
  · simp [childCorrectionNode, h, prefixOrdered]
  · simp only [childCorrectionNode, dif_neg h, prefixOrdered]
    have hprev : (⟨w.val - n, by have := w.isLt; omega⟩ : Fin g) < j := by
      apply Fin.lt_def.mpr
      change w.val - n < j.val
      omega
    exact ⟨priorStage_lt_stage _ _ _ _ hprev, zeroGate_lt_stageGate j t⟩

theorem stageNode_ordered {n g r : ℕ} (D : BoolDag n g) (I : ExtendedIPS D r)
    (j : Fin g) (t : Fin 32) : prefixOrdered (stageGate j t) (stageNode D I j t) := by
  fin_cases t
  · by_cases h : D.op j = BoolOp.constZero ∨ D.op j = BoolOp.constOne
    · simp [stageNode, h, prefixOrdered]
    · simpa [stageNode, h] using childPolynomialNode_ordered (r := r) D j (D.left j)
        (D.leftEarlier j (fun hz => h (Or.inl hz)) (fun ho => h (Or.inr ho))) 0
  · by_cases h : D.op j = BoolOp.constZero ∨ D.op j = BoolOp.constOne
    · simp [stageNode, h, prefixOrdered]
    · simpa [stageNode, h] using childCorrectionNode_ordered D I j (D.left j)
        (D.leftEarlier j (fun hz => h (Or.inl hz)) (fun ho => h (Or.inr ho))) 1
  · by_cases h : D.op j = BoolOp.and ∨ D.op j = BoolOp.or
    · simpa [stageNode, h] using childPolynomialNode_ordered (r := r) D j (D.right j)
        (D.rightEarlier j h) 2
    · simp [stageNode, h, prefixOrdered]
  · by_cases h : D.op j = BoolOp.and ∨ D.op j = BoolOp.or
    · simpa [stageNode, h] using childCorrectionNode_ordered D I j (D.right j)
        (D.rightEarlier j h) 3
    · simp [stageNode, h, prefixOrdered]
  all_goals
    cases hop : D.op j <;>
      simp [stageNode, hop, prefixOrdered, stageGate, zeroGate, oneGate, Fin.lt_def] <;>
      omega

theorem builtPrefixNode_ordered {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) (i : Fin (prefixGateSize g)) :
    prefixOrdered i (builtPrefixNode D I i) := by
  by_cases h0 : i.val = 0
  · have hi : i = zeroGate g := Fin.ext h0
    rw [hi, builtPrefixNode_zero]
    trivial
  · by_cases h1 : i.val = 1
    · have hi : i = oneGate g := Fin.ext h1
      rw [hi, builtPrefixNode_one]
      trivial
    · let j : Fin g := ⟨(i.val - 2) / 32, by
        have hi := i.isLt
        dsimp [prefixGateSize] at hi
        omega⟩
      let t : Fin 32 := ⟨(i.val - 2) % 32, by omega⟩
      have hi : stageGate j t = i := by
        apply Fin.ext
        simp only [stageGate_val]
        dsimp [j, t]
        omega
      rw [← hi, builtPrefixNode_stage]
      exact stageNode_ordered D I j t

def interpretPrefixNode {n g r : ℕ} (D : BoolDag n g) (I : ExtendedIPS D r)
    (node : CircuitNode (BaseVar n r) (prefixGateSize g)) : BasePoly n r :=
  match node with
  | .input v => MvPolynomial.X v
  | .zero => 0
  | .one => 1
  | .add l s => builtPrefixValue D I l + builtPrefixValue D I s
  | .mul l s => builtPrefixValue D I l * builtPrefixValue D I s

theorem childPolynomialNode_value {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) (j : Fin g) (w : Wire n g)
    (hw : w.val < n + j.val) :
    interpretPrefixNode D I (childPolynomialNode D j w hw) =
      inputLift (wirePolynomial D w) := by
  by_cases h : w.val < n
  · let i : Fin n := ⟨w.val, h⟩
    have hwire : w = (⟨i.val, by omega⟩ : Wire n g) := Fin.ext rfl
    have hp : wirePolynomial D w = MvPolynomial.X i := by
      rw [hwire]
      exact wirePolynomial_input_append D i
    simp [childPolynomialNode, h, interpretPrefixNode, inputLift, hp, i]
  · let k : Fin g := ⟨w.val - n, by have := w.isLt; omega⟩
    have hwire : w = (⟨n + k.val, by omega⟩ : Wire n g) := by
      apply Fin.ext
      dsimp [k]
      omega
    simp [childPolynomialNode, h, interpretPrefixNode, stageValue, ← hwire, k]

theorem childCorrectionNode_value {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) (j : Fin g) (w : Wire n g)
    (hw : w.val < n + j.val) :
    interpretPrefixNode D I (childCorrectionNode D I j w hw) =
      correctionFuel D I (n + g) w := by
  by_cases h : w.val < n
  · let i : Fin n := ⟨w.val, h⟩
    have hwire : w = (⟨i.val, by omega⟩ : Wire n g) := Fin.ext rfl
    have hc : correctionFuel D I (n + g) w = booleanWitness I i := by
      rw [hwire]
      exact correctionFuel_input_append D I _ i
    simp [childCorrectionNode, h, interpretPrefixNode, hc, booleanWitness, i]
  · let k : Fin g := ⟨w.val - n, by have := w.isLt; omega⟩
    have hwire : w = (⟨n + k.val, by omega⟩ : Wire n g) := by
      apply Fin.ext
      dsimp [k]
      omega
    simp [childCorrectionNode, h, interpretPrefixNode, stageValue, ← hwire, k]

set_option maxHeartbeats 1000000 in
theorem stageNode_value {n g r : ℕ} (D : BoolDag n g) (I : ExtendedIPS D r)
    (j : Fin g) (t : Fin 32) :
    stageValue D I j t = interpretPrefixNode D I (stageNode D I j t) := by
  fin_cases t
  · by_cases h : D.op j = BoolOp.constZero ∨ D.op j = BoolOp.constOne
    · simp [stageNode, stageValue, stagePolynomial, interpretPrefixNode, h]
    · simpa [stageNode, stageValue, stagePolynomial, h] using
        (childPolynomialNode_value D I j (D.left j)
          (D.leftEarlier j (fun hz => h (Or.inl hz)) (fun ho => h (Or.inr ho)))).symm
  · by_cases h : D.op j = BoolOp.constZero ∨ D.op j = BoolOp.constOne
    · simp [stageNode, stageValue, stageCorrection, interpretPrefixNode, h]
    · simpa [stageNode, stageValue, stageCorrection, h] using
        (childCorrectionNode_value D I j (D.left j)
          (D.leftEarlier j (fun hz => h (Or.inl hz)) (fun ho => h (Or.inr ho)))).symm
  · by_cases h : D.op j = BoolOp.and ∨ D.op j = BoolOp.or
    · simpa [stageNode, stageValue, stageRightPolynomial, h] using
        (childPolynomialNode_value D I j (D.right j) (D.rightEarlier j h)).symm
    · simp [stageNode, stageValue, stageRightPolynomial, interpretPrefixNode, h]
  · by_cases h : D.op j = BoolOp.and ∨ D.op j = BoolOp.or
    · simpa [stageNode, stageValue, stageRightCorrection, h] using
        (childCorrectionNode_value D I j (D.right j) (D.rightEarlier j h)).symm
    · simp [stageNode, stageValue, stageRightCorrection, interpretPrefixNode, h]
  all_goals
    cases hop : D.op j <;>
      simp [stageNode, stageValue, interpretPrefixNode, stagePolynomial,
        stageRightPolynomial, stageCorrection, stageRightCorrection, hop,
        wirePolynomial_gate, correctionFuel_gate, localCorrection,
        inputLift, map_add, map_mul]

theorem builtPrefixNode_value {n g r : ℕ} (D : BoolDag n g)
    (I : ExtendedIPS D r) (i : Fin (prefixGateSize g)) :
    builtPrefixValue D I i = interpretPrefixNode D I (builtPrefixNode D I i) := by
  by_cases h0 : i.val = 0
  · have hi : i = zeroGate g := Fin.ext h0
    rw [hi, builtPrefixValue_zero, builtPrefixNode_zero]
    rfl
  · by_cases h1 : i.val = 1
    · have hi : i = oneGate g := Fin.ext h1
      rw [hi, builtPrefixValue_one, builtPrefixNode_one]
      rfl
    · let j : Fin g := ⟨(i.val - 2) / 32, by
        have hi := i.isLt
        dsimp [prefixGateSize] at hi
        omega⟩
      let t : Fin 32 := ⟨(i.val - 2) % 32, by omega⟩
      have hi : stageGate j t = i := by
        apply Fin.ext
        simp only [stageGate_val]
        dsimp [j, t]
        omega
      rw [← hi, builtPrefixValue_stage, builtPrefixNode_stage]
      exact stageNode_value D I j t

def constructedPullbackPrefix {n g r : ℕ} (D : BoolDag n g) (I : ExtendedIPS D r) :
    PullbackPrefix D I where
  gateCount := prefixGateSize g
  node := builtPrefixNode D I
  value := builtPrefixValue D I
  leftEarlier := by
    intro i l s h
    have ho := builtPrefixNode_ordered D I i
    rw [h] at ho
    exact ho.1
  rightEarlier := by
    intro i l s h
    have ho := builtPrefixNode_ordered D I i
    rw [h] at ho
    exact ho.2
  mulLeftEarlier := by
    intro i l s h
    have ho := builtPrefixNode_ordered D I i
    rw [h] at ho
    exact ho.1
  mulRightEarlier := by
    intro i l s h
    have ho := builtPrefixNode_ordered D I i
    rw [h] at ho
    exact ho.2
  valueSpec := by
    intro i
    have h := builtPrefixNode_value D I i
    cases e : builtPrefixNode D I i <;>
      simp only [e, interpretPrefixNode] at h ⊢ <;> exact h
  zero := zeroGate g
  zeroSpec := builtPrefixValue_zero D I
  wire := fun j => stageGate j 14
  wireSpec := by
    intro j
    simp [stageValue]
  correction := fun j => stageGate j 15
  correctionSpec := by
    intro j
    simp [stageValue]
  clause := fun j slot => stageGate j ⟨21 + slot.val, by have := slot.isLt; omega⟩
  clauseSpec := by
    intro j slot
    fin_cases slot <;> simp [stageValue]
  sizeBound := by dsimp [prefixGateSize]; omega

theorem existsPullbackPrefix {n g r : ℕ} (D : BoolDag n g) (I : ExtendedIPS D r) :
    Nonempty (PullbackPrefix D I) :=
  ⟨constructedPullbackPrefix D I⟩

end BooleanDefinitionIPSPullbackLeafBound
end


-- ConditionalComplete.lean

noncomputable section
namespace BooleanDefinitionIPSPullbackLeafBound

/-- The shared prefix and appended source circuit establish the entire original claim. -/
theorem fullClaim : FullClaim := by
  refine ⟨34, ?_⟩
  intro n g r L S Ddeg D hOne hL I hSize hDegree
  let σ := canonicalPullbackSubstitution D I
  let P := constructedPullbackPrefix D I
  obtain ⟨C, hCircuitSize, hEval⟩ := existsAppendedCircuit D I P
  have hBound : C.size ≤ 34 * (S + g + 1) := by
    have hPrefix := P.sizeBound
    omega
  let R : PullbackResult (S := S) (Ddeg := Ddeg) (L := L) (K := 34) σ := {
    certificate := C
    sizeBound := hBound
    degreeBound := by
      rw [hEval]
      exact pulledPolynomial_degree_le D hOne hL I hDegree
    composition := hEval
    originalConstraintsPreserved := by
      intro j
      exact σ.originalConstraintImage j
    rootAssertionPreserved := rfl
    zeroIdentity := by
      rw [hEval]
      exact pulledPolynomial_zero I σ
    refutationIdentity := by
      rw [hEval]
      exact pulledPolynomial_actual I σ
  }
  exact ⟨σ, R, R.sizeBound⟩

end BooleanDefinitionIPSPullbackLeafBound

 theorem solution : BooleanDefinitionIPSPullbackLeafBound.FullClaim :=
  BooleanDefinitionIPSPullbackLeafBound.fullClaim
end
