-- Prove2me | solution 1 for star_added_block_implications_optimal_degree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T23:38:55.914246+00:00
-- url     : https://prove2.me/submissions/03af1f9f-ae3d-4832-898a-3b76085c08db

import Definitions.hex_46.hex_1f.Def_T69P06BlockImplications
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith


namespace P06StarAddedImplications
noncomputable section

open MvPolynomial

/-- Finite telescoping in characteristic two. -/
theorem block_product_telescope {n k : ℕ} (q : ℕ → Poly n) :
    1 + ∏ i ∈ Finset.range k, q i =
      ∑ j ∈ Finset.range k,
        (∏ i ∈ Finset.range j, q i) * (1 + q j) := by
  have h2 : (2 : Poly n) = 0 := by
    change ((2 : ℕ) : Poly n) = 0
    rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self, MvPolynomial.C_0]
  induction k with
  | zero => simp; ring_nf; exact h2
  | succ k ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      rw [← ih]
      ring_nf
      rw [h2]
      simp

theorem blockTailPolynomial_telescope (m r : ℕ) :
    1 + ∏ j ∈ Finset.range (blockCount m r), blockTailPolynomial m r j =
      ∑ j ∈ Finset.range (blockCount m r),
        (∏ i ∈ Finset.range j, blockTailPolynomial m r i) *
          (1 + blockTailPolynomial m r j) :=
  block_product_telescope (fun j => blockTailPolynomial m r j)

/-- The position of the unit clause in the exact `originalGenerators` list. -/
def blockUnitIndex (m r : ℕ) : ℕ := 2 * m + 1

/-- Number of truth-table prefix clauses in the prescribed source list. -/
def blockPrefixClauseCount (m r : ℕ) : ℕ :=
  ((Finset.univ.toList.flatMap (prefixBad m r)).length)

def blockGroupedPrefix (m r : ℕ) : List (Poly (2 * m + 1)) :=
  (Finset.univ.toList.map (boolAxiom (n := 2 * m + 1))) ++
    [1 + X (xVar m)] ++
    (Finset.univ.toList.map fun i : Fin m => X (xVar m) * X (yVar m i)) ++
    (Finset.univ.toList.flatMap (prefixBad m r)) ++ [globalFallback m]

/-- Index of the grouped fallback, after the global fallback in the original list. -/
def blockGroupedIndex (m r : ℕ) := (blockGroupedPrefix m r).length

/-- Index of the j-th separately retained block-violation generator. -/
def blockViolationIndex (m r j : ℕ) : ℕ :=
  blockGroupedIndex m r + 1 +
    (Finset.range (blockCount m r)).toList.idxOf j

def blockUnitInput (m r : ℕ) : jointVariables m r :=
  Sum.inr ⟨blockUnitIndex m r, by
    simp [blockUnitIndex, jointVariables, originalGenerators]
  ⟩

def blockGroupedInput (m r : ℕ) : jointVariables m r :=
  Sum.inr ⟨blockGroupedIndex m r, by
    simp [blockGroupedIndex, blockGroupedPrefix, jointVariables,
      originalGenerators]
  ⟩

def blockViolationInput (m r : ℕ)
    (j : Fin (blockCount m r)) : jointVariables m r :=
  Sum.inr ⟨blockViolationIndex m r j.val, by
    have hmem : j.val ∈ (Finset.range (blockCount m r)).toList :=
      Finset.mem_toList.mpr (Finset.mem_range.mpr j.isLt)
    have hidx : (Finset.range (blockCount m r)).toList.idxOf j.val <
        blockCount m r := by
      simpa using (List.idxOf_lt_length_iff.mpr hmem)
    simp [blockViolationIndex, blockGroupedIndex, blockGroupedPrefix,
      jointVariables, originalGenerators]
    omega
  ⟩

def blockTailJointVar (m r j : ℕ) : jointVariables m r :=
  Sum.inl (blockTail m r j)

def blockPrefixJoint (m r j : ℕ) : JointPoly m r :=
  ∏ i ∈ Finset.range j,
    (MvPolynomial.X (blockTailJointVar m r i) : JointPoly m r)

def blockUpperFormula (m r : ℕ) : JointPoly m r :=
  MvPolynomial.X (blockUnitInput m r) +
    MvPolynomial.X (blockGroupedInput m r) +
    ∑ j : Fin (blockCount m r),
      blockPrefixJoint m r j.val *
        MvPolynomial.X (blockViolationInput m r j)

theorem blockUpperFormula_zero (m r : ℕ) :
    MvPolynomial.aeval (zeroPlaceholders m r) (blockUpperFormula m r) = 0 := by
  have aeX (i : jointVariables m r) :
      MvPolynomial.aeval (zeroPlaceholders m r)
        (MvPolynomial.X i : JointPoly m r) = zeroPlaceholders m r i :=
    MvPolynomial.aeval_X (zeroPlaceholders m r) i
  simp only [blockUpperFormula, blockPrefixJoint, map_add, map_mul,
    map_sum, map_prod, aeX]
  simp [blockUnitInput, blockGroupedInput, blockViolationInput,
    zeroPlaceholders]

theorem blockPrefixJoint_degree (m r j : ℕ) :
    (blockPrefixJoint m r j).totalDegree ≤ j := by
  unfold blockPrefixJoint
  calc
    _ ≤ ∑ i ∈ Finset.range j,
        (MvPolynomial.X (blockTailJointVar m r i) : JointPoly m r).totalDegree :=
      totalDegree_finsetProd _ _
    _ = j := by simp

theorem blockUpperFormula_degree (m r : ℕ)
    (hk : 0 < blockCount m r) :
    (blockUpperFormula m r).totalDegree ≤ blockCount m r := by
  let k := blockCount m r
  have h1 : 1 ≤ k := by omega
  have hterm (j : Fin k) :
      (blockPrefixJoint m r j.val *
        (MvPolynomial.X (blockViolationInput m r j) : JointPoly m r)).totalDegree ≤ k := by
    calc
      _ ≤ (blockPrefixJoint m r j.val).totalDegree +
          (MvPolynomial.X (blockViolationInput m r j) : JointPoly m r).totalDegree :=
        totalDegree_mul _ _
      _ ≤ j.val + 1 := by
        exact Nat.add_le_add (blockPrefixJoint_degree m r j.val) (by simp)
      _ ≤ k := Nat.succ_le_of_lt j.isLt
  have hsum : (∑ j : Fin k,
      blockPrefixJoint m r j.val *
        (MvPolynomial.X (blockViolationInput m r j) : JointPoly m r)).totalDegree ≤ k := by
    apply totalDegree_finsetSum_le
    intro j hj
    exact hterm j
  unfold blockUpperFormula
  calc
    _ ≤ max (max 1 1) k := by
      exact (totalDegree_add _ _).trans
        (max_le_max ((totalDegree_add _ _).trans (by simp)) (by simpa [k] using hsum))
    _ ≤ k := by simp [Nat.max_eq_right h1]

theorem blockPrefixJoint_substituteGenerators (m r j : ℕ) :
    MvPolynomial.aeval (substituteGenerators m r) (blockPrefixJoint m r j) =
      ∏ i ∈ Finset.range j, blockTailPolynomial m r i := by
  simp only [blockPrefixJoint, map_prod, MvPolynomial.aeval_X]
  simp [substituteGenerators, blockTailJointVar, blockTailPolynomial]

theorem blockGroupedInput_substituteGenerators (m r : ℕ) :
    substituteGenerators m r (blockGroupedInput m r) =
      groupedFallback m r := by
  have hlist : originalGenerators m r =
      blockGroupedPrefix m r ++ [groupedFallback m r] ++
        (Finset.range (blockCount m r)).toList.map (blockViolation m r) := by
    simp [originalGenerators, blockGroupedPrefix, List.append_assoc]
  simp only [substituteGenerators, blockGroupedInput, blockGroupedIndex]
  change (originalGenerators m r).getD (blockGroupedPrefix m r).length 0 =
    groupedFallback m r
  rw [hlist]
  rw [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)]
  simp

theorem blockViolationInput_substituteGenerators (m r : ℕ)
    (j : Fin (blockCount m r)) :
    substituteGenerators m r (blockViolationInput m r j) =
      blockViolation m r j.val := by
  let blocks := (Finset.range (blockCount m r)).toList
  have hmem : j.val ∈ blocks := by
    simp [blocks, Finset.mem_toList, j.isLt]
  have hidx : blocks.idxOf j.val < blocks.length :=
    List.idxOf_lt_length_iff.mpr hmem
  have hlist : originalGenerators m r =
      blockGroupedPrefix m r ++ [groupedFallback m r] ++
        blocks.map (blockViolation m r) := by
    simp [originalGenerators, blockGroupedPrefix, blocks, List.append_assoc]
  simp only [substituteGenerators, blockViolationInput]
  change (originalGenerators m r).getD
      (blockViolationIndex m r j.val) 0 = blockViolation m r j.val
  rw [hlist, List.append_assoc]
  rw [List.getD_append_right _ _ _ _
    (by simp [blockViolationIndex, blockGroupedIndex]; omega)]
  simp only [blockViolationIndex, blockGroupedIndex]
  have hindex :
      (blockGroupedPrefix m r).length + 1 + blocks.idxOf j.val -
        (blockGroupedPrefix m r).length = 1 + blocks.idxOf j.val := by omega
  rw [hindex]
  change ([groupedFallback m r] ++
      blocks.map (blockViolation m r)).getD
        (1 + blocks.idxOf j.val) 0 = blockViolation m r j.val
  rw [List.getD_append_right _ _ _ _ (by
    change 1 ≤ 1 + blocks.idxOf j.val
    omega)]
  simp only [List.length_singleton, Nat.add_sub_cancel_left]
  have hblock : blocks.idxOf j.val < (blocks.map (blockViolation m r)).length := by
    simpa using hidx
  rw [List.getD_eq_getElem
    (l := blocks.map (blockViolation m r)) (d := 0) hblock]
  simp only [List.getElem_map]
  rw [List.getElem_idxOf hidx]
theorem blockUnitInput_substituteGenerators (m r : ℕ) :
    substituteGenerators m r (blockUnitInput m r) =
      1 + X (xVar m) := by
  simp [substituteGenerators, blockUnitInput, blockUnitIndex,
    originalGenerators]

theorem blockUpperFormula_substituteGenerators (m r : ℕ) :
    MvPolynomial.aeval (substituteGenerators m r) (blockUpperFormula m r) = 1 := by
  simp only [blockUpperFormula, map_add, map_sum, map_mul,
    MvPolynomial.aeval_X, blockPrefixJoint_substituteGenerators,
    blockUnitInput_substituteGenerators, blockGroupedInput_substituteGenerators,
    blockViolationInput_substituteGenerators]
  have hconvert :
      (∑ j : Fin (blockCount m r),
        (∏ i ∈ Finset.range j.val, blockTailPolynomial m r i) *
          blockViolation m r j.val) =
        ∑ j ∈ Finset.range (blockCount m r),
          (∏ i ∈ Finset.range j, blockTailPolynomial m r i) *
            blockViolation m r j := by
    simpa using
      (Fin.sum_univ_eq_sum_range
        (fun j => (∏ i ∈ Finset.range j, blockTailPolynomial m r i) *
          blockViolation m r j) (blockCount m r))
  rw [hconvert]
  simp only [blockViolation, blockTailPolynomial]
  let x : Poly (2 * m + 1) := X (xVar m)
  let q (j : ℕ) : Poly (2 * m + 1) := blockTailPolynomial m r j
  let p (j : ℕ) : Poly (2 * m + 1) := ∏ i ∈ Finset.range j, q i
  have hsum :
      ∑ j ∈ Finset.range (blockCount m r), p j * (1 + q j) =
        1 + ∏ j ∈ Finset.range (blockCount m r), q j := by
    simpa [p, q] using (blockTailPolynomial_telescope m r).symm
  simp only [p, q, x, blockTailPolynomial, groupedFallback] at *
  have hfactor :
      (∑ j ∈ Finset.range (blockCount m r),
        (∏ i ∈ Finset.range j, X (blockTail m r i)) *
          (X (xVar m) * (1 + X (blockTail m r j)))) =
        X (xVar m) *
          ∑ j ∈ Finset.range (blockCount m r),
            (∏ i ∈ Finset.range j, X (blockTail m r i)) *
              (1 + X (blockTail m r j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hfactor]
  rw [hsum]
  have h2 : (2 : Poly (2 * m + 1)) = 0 := by
    change ((2 : ℕ) : Poly (2 * m + 1)) = 0
    rw [← map_natCast (MvPolynomial.C) 2, ZMod.natCast_self, MvPolynomial.C_0]
  ring_nf
  simp [h2]
end
end P06StarAddedImplications



namespace P06StarAddedImplications

/-- A shared prefix-product/sum circuit. The two live registers after stage t
are 5t+2 (sum) and 5t+3 (prefix product). -/
def linearBlockGates {ι : Type*} (u g : ι) (tail violation : ℕ → ι) : ℕ → List (Gate ι)
  | 0 => [.input u, .input g, .add 0 1, .constant 1]
  | t + 1 => linearBlockGates u g tail violation t ++
      [.input (tail t), .input (violation t), .mul (5*t+3) (5*t+5),
       .add (5*t+2) (5*t+6), .mul (5*t+3) (5*t+4)]

theorem linearBlockGates_length {ι : Type*} (u g : ι) (tail violation : ℕ → ι) (t : ℕ) :
    (linearBlockGates u g tail violation t).length = 5*t+4 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [linearBlockGates, ih]; omega

theorem linearBlockGates_referencesEarlier {ι : Type*}
    (u g : ι) (tail violation : ℕ → ι) (t : ℕ) :
    ∀ pos, pos < (linearBlockGates u g tail violation t).length →
      match (linearBlockGates u g tail violation t)[pos]? with
      | some (.add a b) => a < pos ∧ b < pos
      | some (.mul a b) => a < pos ∧ b < pos
      | _ => True := by
  induction t with
  | zero =>
      intro pos hpos
      have hp : pos = 0 ∨ pos = 1 ∨ pos = 2 ∨ pos = 3 := by
        simp [linearBlockGates] at hpos
        omega
      rcases hp with hp | hp | hp | hp <;> subst pos <;> simp [linearBlockGates]
  | succ t ih =>
      intro pos hpos
      by_cases h : pos < (linearBlockGates u g tail violation t).length
      · rw [linearBlockGates, List.getElem?_append_left h]
        exact ih pos h
      · rw [linearBlockGates, List.getElem?_append_right (Nat.le_of_not_gt h)]
        have hlen := linearBlockGates_length u g tail violation t
        simp only [hlen] at h hpos ⊢
        have hpos' : pos < 5*t+9 := by simpa [linearBlockGates, hlen] using hpos
        have hge : 5*t+4 ≤ pos := Nat.le_of_not_gt h
        have hc : pos = 5*t+4 ∨ pos = 5*t+5 ∨ pos = 5*t+6 ∨
            pos = 5*t+7 ∨ pos = 5*t+8 := by omega
        rcases hc with hc | hc | hc | hc | hc <;> subst pos <;>
          simp [Gate.add, Gate.mul] <;> omega

theorem foldGateValues_length {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (input : ι → R) (gates : List (Gate ι)) (values : List R) :
    (gates.foldl (fun xs gate => xs ++ [evalGate input xs gate]) values).length =
      values.length + gates.length := by
  induction gates generalizing values with
  | nil => simp
  | cons gate gates ih =>
      simp only [List.foldl_cons]
      rw [ih]
      simp
      omega

def linearBlockValues {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (u g : ι) (tail violation : ℕ → ι) (t : ℕ) (input : ι → R) : List R :=
  (linearBlockGates u g tail violation t).foldl
    (fun xs gate => xs ++ [evalGate input xs gate]) []

theorem linearBlockValues_length {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (u g : ι) (tail violation : ℕ → ι) (t : ℕ) (input : ι → R) :
    (linearBlockValues u g tail violation t input).length = 5*t+4 := by
  rw [linearBlockValues, foldGateValues_length, linearBlockGates_length]
  simp

theorem linearBlockValues_succ {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (u g : ι) (tail violation : ℕ → ι) (t : ℕ) (input : ι → R) :
    linearBlockValues u g tail violation (t+1) input =
      let xs := linearBlockValues u g tail violation t input
      let prod := xs.getD (5*t+3) 0
      let sum := xs.getD (5*t+2) 0
      xs ++ [input (tail t), input (violation t), prod * input (violation t),
        sum + prod * input (violation t), prod * input (tail t)] := by
  set xs := linearBlockValues u g tail violation t input with hxs
  have hlen : xs.length = 5*t+4 := by
    rw [hxs, linearBlockValues_length]
  have holdprod (ys : List R) :
      (xs ++ ys).getD (5*t+3) 0 = xs.getD (5*t+3) 0 := by
    apply List.getD_append
    omega
  have holdsum (ys : List R) :
      (xs ++ ys).getD (5*t+2) 0 = xs.getD (5*t+2) 0 := by
    apply List.getD_append
    omega
  have htail (a : R) (ys : List R) :
      (xs ++ (a :: ys)).getD (5*t+4) 0 = a := by
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hlen]
  have hviolation (a b : R) (ys : List R) :
      (xs ++ (a :: b :: ys)).getD (5*t+5) 0 = b := by
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hlen]
  have hterm (a b c : R) (ys : List R) :
      (xs ++ (a :: b :: c :: ys)).getD (5*t+6) 0 = c := by
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hlen]
  change (linearBlockGates u g tail violation (t+1)).foldl
      (fun xs gate => xs ++ [evalGate input xs gate]) [] = _
  rw [linearBlockGates, List.foldl_append]
  change ([Gate.input (tail t), Gate.input (violation t),
      Gate.mul (5*t+3) (5*t+5), Gate.add (5*t+2) (5*t+6),
      Gate.mul (5*t+3) (5*t+4)].foldl
        (fun xs gate => xs ++ [evalGate input xs gate]) xs) = _
  simp only [List.foldl_cons, List.foldl_nil, evalGate, List.append_assoc,
    List.cons_append, List.nil_append, holdprod, holdsum, htail, hviolation, hterm]

theorem linearBlockValues_registers {ι R : Type*} [CommSemiring R]
    (u g : ι) (tail violation : ℕ → ι) (t : ℕ) (input : ι → R) :
    (linearBlockValues u g tail violation t input).getD (5*t+3) 0 =
      ∏ i ∈ Finset.range t, input (tail i) ∧
    (linearBlockValues u g tail violation t input).getD (5*t+2) 0 =
      input u + input g + ∑ j ∈ Finset.range t,
        (∏ i ∈ Finset.range j, input (tail i)) * input (violation j) := by
  induction t with
  | zero => simp [linearBlockValues, linearBlockGates, evalGate]
  | succ t ih =>
      constructor
      · rw [linearBlockValues_succ]
        rw [List.getD_append_right _ _ _ _ (by
          rw [linearBlockValues_length]
          omega)]
        have hindex : 5*(t+1)+3-(5*t+4) = 4 := by omega
        simp only [linearBlockValues_length, hindex]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [ih.1, Finset.prod_range_succ]
      · rw [linearBlockValues_succ]
        rw [List.getD_append_right _ _ _ _ (by
          rw [linearBlockValues_length]
          omega)]
        have hindex : 5*(t+1)+2-(5*t+4) = 3 := by omega
        simp only [linearBlockValues_length, hindex]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [ih.1, ih.2, Finset.sum_range_succ]
        simp only [add_assoc]

def linearBlockCircuit {ι : Type*} (u g : ι) (tail violation : ℕ → ι)
    (t : ℕ) : ArithmeticCircuit ι where
  gates := linearBlockGates u g tail violation t
  output := 5*t+2
  output_lt := by rw [linearBlockGates_length]; omega
  referencesEarlier := linearBlockGates_referencesEarlier u g tail violation t

theorem linearBlockCircuit_eval {ι R : Type*} [CommSemiring R]
    (u g : ι) (tail violation : ℕ → ι) (t : ℕ) (input : ι → R) :
    evalCircuit (linearBlockCircuit u g tail violation t) input =
      input u + input g + ∑ j ∈ Finset.range t,
        (∏ i ∈ Finset.range j, input (tail i)) * input (violation j) := by
  exact (linearBlockValues_registers u g tail violation t input).2

theorem linearBlockCircuit_size {ι : Type*}
    (u g : ι) (tail violation : ℕ → ι) (t : ℕ) :
    circuitSize (linearBlockCircuit u g tail violation t) ≤ 5*(t+1) := by
  simp [circuitSize, linearBlockCircuit, linearBlockGates_length]
  omega

end P06StarAddedImplications



namespace P06StarAddedImplications

noncomputable section

/-- The finite-list input is only observed at indices below the block count. -/
def blockViolationNatInput (m r j : ℕ) : jointVariables m r :=
  if h : j < blockCount m r then blockViolationInput m r ⟨j, h⟩
  else blockUnitInput m r

def actualBlockCircuit (m r : ℕ) : certificateCircuit m r :=
  linearBlockCircuit (blockUnitInput m r) (blockGroupedInput m r)
    (blockTailJointVar m r) (blockViolationNatInput m r) (blockCount m r)

theorem actualBlockCircuit_eval (m r : ℕ) :
    evalCircuit (actualBlockCircuit m r)
      (fun i => (MvPolynomial.X i : JointPoly m r)) = blockUpperFormula m r := by
  rw [actualBlockCircuit, linearBlockCircuit_eval]
  have hsum := Fin.sum_univ_eq_sum_range
    (fun j => blockPrefixJoint m r j *
      (MvPolynomial.X (blockViolationNatInput m r j) : JointPoly m r))
    (blockCount m r)
  unfold blockUpperFormula
  simp only [blockPrefixJoint, blockTailJointVar] at hsum
  simp only [blockTailJointVar]
  rw [← hsum]
  simp [blockViolationNatInput, blockPrefixJoint, blockTailJointVar]

theorem actualBlockCircuit_spec (m r : ℕ) (hk : 0 < blockCount m r) :
    circuitIsIPSCertificate m r (actualBlockCircuit m r) ∧
    (evalCircuit (actualBlockCircuit m r)
      (fun i => (MvPolynomial.X i : JointPoly m r))).totalDegree ≤ blockCount m r ∧
    circuitSize (actualBlockCircuit m r) ≤ 5 * (blockCount m r + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold circuitIsIPSCertificate
    rw [actualBlockCircuit_eval]
    exact ⟨blockUpperFormula_zero m r, blockUpperFormula_substituteGenerators m r⟩
  · rw [actualBlockCircuit_eval]
    exact blockUpperFormula_degree m r hk
  · exact linearBlockCircuit_size _ _ _ _ _

end
end P06StarAddedImplications



namespace P06StarAddedImplications

open MvPolynomial

/-- A monomial of total degree below the number of coordinates omits one. -/
theorem cube_monomial_missing {k : ℕ} (P : Poly k)
    (e : Fin k →₀ ℕ) (he : e ∈ P.support) (hd : P.totalDegree < k) :
    ∃ i : Fin k, e i = 0 := by
  classical
  by_contra h
  push_neg at h
  have hsum : k ≤ ∑ i : Fin k, e i := by
    calc
      k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, e i := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.one_le_iff_ne_zero.mpr (h i)
  have htotal : e.sum (fun _ a => a) ≤ P.totalDegree := MvPolynomial.le_totalDegree he
  have heq : (∑ i : Fin k, e i) = e.sum (fun _ a => a) := by
    symm
    exact Finsupp.sum_fintype e (fun _ a => a) (by intro _; rfl)
  omega

/-- Summing a monomial over a Boolean cube cancels in an unused coordinate. -/
theorem cube_monomial_sum_zero {k : ℕ} (i : Fin k)
    (e : Fin k →₀ ℕ) (c : F2) (hi : e i = 0) :
    (∑ y : Fin k → F2,
      MvPolynomial.eval₂ (RingHom.id F2) y (MvPolynomial.monomial e c)) = 0 := by
  classical
  let flip (y : Fin k → F2) := Function.update y i (y i + 1)
  have hinvol (y : Fin k → F2) : flip (flip y) = y := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [flip]
      calc
        (y i + 1) + 1 = y i + (1 + 1) := by ac_rfl
        _ = y i := by rw [ZModModule.add_self 1]; simp
    · simp [flip, hji]
  have hne (y : Fin k → F2) : flip y ≠ y := by
    intro h
    have hv := congrArg (fun f : Fin k → F2 => f i) h
    have hone : (1 : F2) = 0 := by
      have hv' : y i + 1 = y i + 0 := by simpa [flip] using hv
      exact add_left_cancel hv'
    exact one_ne_zero hone
  have hmon (y : Fin k → F2) :
      MvPolynomial.eval₂ (RingHom.id F2) (flip y) (MvPolynomial.monomial e c) =
      MvPolynomial.eval₂ (RingHom.id F2) y (MvPolynomial.monomial e c) := by
    rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial]
    congr 1
    apply Finsupp.prod_congr
    intro v hv
    by_cases hvi : v = i
    · subst v
      have hne' := Finsupp.mem_support_iff.mp hv
      rw [hi] at hne'
      exact (hne' rfl).elim
    · simp [flip, hvi]
  apply Finset.sum_ninvolution (g := flip)
  · intro y
    rw [hmon]
    exact ZModModule.add_self _
  · intro y _ hnot
    exact hne y hnot
  · intro y
    exact Finset.mem_univ _
  · intro y
    exact hinvol y

/-- A polynomial of degree below the dimension has zero Boolean-cube sum in F₂. -/
theorem cube_sum_zero_of_totalDegree_lt {k : ℕ} (P : Poly k)
    (hdeg : P.totalDegree < k) :
    (∑ y : Fin k → F2, MvPolynomial.eval₂ (RingHom.id F2) y P) = 0 := by
  classical
  rw [MvPolynomial.as_sum P]
  simp only [MvPolynomial.eval₂_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨i, hi⟩ := cube_monomial_missing P e he hdeg
  exact cube_monomial_sum_zero i e (MvPolynomial.coeff e P) hi

/-- On a nonempty Boolean cube, the indicator of every point except the all-one
point has sum one in F₂. -/
theorem cube_sum_except_one (k : ℕ) (hk : 1 ≤ k) :
    (∑ y : Fin k → F2, if ∀ i, y i = 1 then (0 : F2) else 1) = 1 := by
  classical
  have hone (y : Fin k → F2) : (∀ i, y i = 1) ↔ y = 1 := by
    constructor
    · intro hy
      funext i
      exact hy i
    · intro hy i
      rw [hy]
      simp
  have hcardNat :
      (Finset.univ.filter fun y : Fin k → F2 => y ≠ 1).card =
        ∑ y : Fin k → F2, if y ≠ 1 then 1 else 0 := by
    simpa using (Finset.card_filter (fun y : Fin k → F2 => y ≠ 1) Finset.univ)
  have hcard :
      (∑ y : Fin k → F2, if y ≠ 1 then (1 : F2) else 0) =
        ((Finset.univ.filter fun y : Fin k → F2 => y ≠ 1).card : F2) := by
    rw [hcardNat, Nat.cast_sum]
    simp
  have hcount : (Finset.univ.filter fun y : Fin k → F2 => y ≠ 1).card = 2 ^ k - 1 := by
    rw [Finset.filter_ne' Finset.univ 1]
    simp [Fintype.card_fun, F2]
  have hcast : ((2 ^ k - 1 : ℕ) : F2) = 1 := by
    have hle : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    rw [Nat.cast_sub hle, Nat.cast_pow, ZMod.natCast_self]
    simp [show k ≠ 0 by omega, ZModModule.neg_eq_self]
  have hsum :
      (∑ y : Fin k → F2, if ∀ i, y i = 1 then (0 : F2) else 1) =
        ∑ y : Fin k → F2, if y ≠ 1 then (1 : F2) else 0 := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y = 1
    · simp [hy]
    · have hnot : ¬∀ i, y i = 1 := fun hall => hy ((hone y).mp hall)
      simp [hy, hnot]
  calc
    _ = ∑ y : Fin k → F2, if y ≠ 1 then (1 : F2) else 0 := hsum
    _ = ((Finset.univ.filter fun y : Fin k → F2 => y ≠ 1).card : F2) := hcard
    _ = ((2 ^ k - 1 : ℕ) : F2) := by rw [hcount]
    _ = 1 := hcast

end P06StarAddedImplications



namespace P06StarAddedImplications

/-- Substituting polynomials of total degree at most one cannot increase the
semantic total degree of a multivariate polynomial. -/
theorem totalDegree_aeval_le_of_degree_one
    {ι κ : Type*} [Fintype ι]
    (f : ι → MvPolynomial κ F2)
    (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial ι F2) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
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
    _ ≤ ∑ i : ι, e i := by
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
      calc
        (∏ i : ι, f i ^ e i).totalDegree ≤
            ∑ i : ι, (f i ^ e i).totalDegree :=
              MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ i : ι, e i := by
          apply Finset.sum_le_sum
          intro i _
          calc
            (f i ^ e i).totalDegree ≤ e i * (f i).totalDegree :=
              MvPolynomial.totalDegree_pow _ _
            _ ≤ e i * 1 := Nat.mul_le_mul_left (e i) (hf i)
            _ = e i := Nat.mul_one _
    _ = e.sum (fun _ a => a) := by
      symm
      exact Finsupp.sum_fintype e (fun _ a => a) (by intro _; rfl)
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree he

end P06StarAddedImplications



namespace P06StarAddedImplications

/-- The target lower bound is immediate in the zero-block case.  The nonempty
block case requires the Boolean-cube restriction argument described below. -/
theorem ipsDegreeAtLeast_zero (m r : ℕ) : IPSDegreeAtLeast m r 0 := by
  intro C hC
  exact Nat.zero_le _

private theorem blockCube_index_lt {m r : ℕ} (hr : 0 < r) (hm : 0 < m)
    (i : Fin m) : i.val / r < blockCount m r := by
  unfold blockCount
  apply Nat.div_lt_iff_lt_mul hr |>.2
  have hmod := Nat.mod_lt (m + r - 1) hr
  have hdecomp := Nat.mod_add_div (m + r - 1) r
  rw [Nat.mul_comm] at hdecomp
  omega

/-- The source-variable restriction, with one Boolean coordinate per block. -/
def blockCubeSource {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2) : Fin (2 * m + 1) → F2 :=
  fun v =>
    if hv : v.val = 0 then 1
    else if hy : v.val ≤ m then
      let i : Fin m := ⟨v.val - 1, by omega⟩
      if i.val % r = 0 then 1 + q ⟨i.val / r, blockCube_index_lt hr (by omega) i⟩
      else 0
    else
      let i : Fin m := ⟨v.val - (m + 1), by omega⟩
      q ⟨i.val / r, blockCube_index_lt hr (by omega) i⟩

/-- Placeholder restriction: use each generator's value except for the two
fallback slots, which are kept at zero. -/
noncomputable def blockCubePlaceholder {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2) :
    Fin (originalGenerators m r).length → F2 :=
  fun j =>
    if j.val + blockCount m r + 2 = (originalGenerators m r).length then 0
    else if j.val + blockCount m r + 1 = (originalGenerators m r).length then 0
    else MvPolynomial.eval (blockCubeSource hr q)
      ((originalGenerators m r).getD j.val 0)

/-- The first/other `y` values on the restriction. -/
theorem blockCube_y_value {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2) (i : Fin m) :
    blockCubeSource hr q (yVar m i) =
      if i.val % r = 0 then 1 + q ⟨i.val / r,
        blockCube_index_lt hr (Nat.zero_lt_of_lt i.isLt) i⟩
      else 0 := by
  simp [blockCubeSource, yVar]

/-- Every prefix variable `pᵢ` receives its block coordinate. -/
theorem blockCube_p_value {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2) (i : Fin m) :
    blockCubeSource hr q (pVar m i) =
      q ⟨i.val / r, blockCube_index_lt hr (Nat.zero_lt_of_lt i.isLt) i⟩ := by
  simp [blockCubeSource, pVar]

/-- The branch generator is nonzero only at the first position of a block. -/
theorem blockCube_branch_eval {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2) (i : Fin m) :
    MvPolynomial.eval (blockCubeSource hr q)
      (X (xVar m) * X (yVar m i)) =
        if i.val % r = 0 then
          1 + q ⟨i.val / r, blockCube_index_lt hr (Nat.zero_lt_of_lt i.isLt) i⟩
        else 0 := by
  rw [MvPolynomial.eval_mul]
  simp only [X, MvPolynomial.eval_X]
  rw [blockCube_y_value]
  simp [blockCubeSource, xVar]

/-- At a block start, the first truth-table relation holds. -/
private theorem blockCube_prev_div_eq {m r : ℕ} (hr : 0 < r)
    (i : Fin m) (hi : 0 < i.val) (hlater : i.val % r ≠ 0) :
    (i.val - 1) / r = i.val / r := by
  have hrem : 0 < i.val % r := Nat.pos_of_ne_zero hlater
  have hrem_lt := Nat.mod_lt i.val hr
  have hdiv := Nat.div_add_mod i.val r
  rw [Nat.mul_comm] at hdiv
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, Nat.one_mul]
    omega

theorem blockCube_firstPrefix_relation {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2) (i : Fin m) (hfirst : i.val % r = 0) :
    blockCubeSource hr q (pVar m i) +
      blockCubeSource hr q (yVar m i) = 1 := by
  rw [blockCube_p_value, blockCube_y_value, if_pos hfirst]
  calc
    _ = (q ⟨i.val / r, blockCube_index_lt hr (Nat.zero_lt_of_lt i.isLt) i⟩ +
        q ⟨i.val / r, blockCube_index_lt hr (Nat.zero_lt_of_lt i.isLt) i⟩) + 1 := by ac_rfl
    _ = 1 := by rw [ZModModule.add_self]; simp
/-- Inside a block, a noninitial position has zero `y`. -/
theorem blockCube_laterY_zero {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2) (i : Fin m) (hlater : i.val % r ≠ 0) :
    blockCubeSource hr q (yVar m i) = 0 := by
  rw [blockCube_y_value]
  simp [hlater]

/-- Adjacent prefix states agree whenever the two indices have the same
quotient block. -/
theorem blockCube_adjacentP_equal {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2) (i : Fin m) (hi : 0 < i.val)
    (hsame : (i.val - 1) / r = i.val / r) :
    blockCubeSource hr q (pVar m ⟨i.val - 1, by omega⟩) =
      blockCubeSource hr q (pVar m i) := by
  rw [blockCube_p_value, blockCube_p_value]
  congr 1
  exact Fin.ext hsame

/-- The later-prefix recurrence holds at every noninitial position within a
block. -/
theorem blockCube_laterPrefix_relation {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2) (i : Fin m)
    (hlater : i.val % r ≠ 0) :
    blockCubeSource hr q (pVar m ⟨i.val - 1, by
      have hi : 0 < i.val := by
        by_contra h
        simp [Nat.eq_zero_of_not_pos h] at hlater
      omega⟩) *
        (1 + blockCubeSource hr q (yVar m i)) =
      blockCubeSource hr q (pVar m i) := by
  have hi : 0 < i.val := by
    by_contra h
    simp [Nat.eq_zero_of_not_pos h] at hlater
  rw [blockCube_laterY_zero hr q i hlater,
    blockCube_adjacentP_equal hr q i hi
      (blockCube_prev_div_eq hr i hi hlater)]
  simp
/-- A Boolean point indicator evaluates nonzero exactly when every coordinate
matches the tested point. -/
theorem blockCube_pointIndicator_ne_zero_iff {n t : ℕ}
    (f : Fin n → F2) (vars : Fin t → Fin n) (a : Fin t → Bool) :
    MvPolynomial.eval f (pointIndicator vars a) ≠ 0 ↔
      ∀ j, (if a j then f (vars j) else 1 + f (vars j)) ≠ 0 := by
  letI : NoZeroDivisors F2 := ⟨by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim ((by decide : (1 : F2) * 1 ≠ 0) hab)⟩
  simp only [pointIndicator, MvPolynomial.eval_prod, falseAt]
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h j
    specialize h j
    by_cases hj : a j <;> simpa [hj, X] using h
  · intro h j
    specialize h j
    by_cases hj : a j <;> simpa [hj, X] using h
/-- A nonzero indicator factor forces the corresponding source value. -/
private theorem blockCube_factor_nezero {a : F2} {b : Bool}
    (h : (if b then a else 1 + a) ≠ 0) :
    a = if b then 1 else 0 := by
  cases b with
  | false =>
    fin_cases a
    · rfl
    · have hh : (1 : F2) + 1 = 0 := by decide
      exact False.elim (h hh)
  | true =>
    fin_cases a
    · exact False.elim (h (by decide))
    · rfl

/-- Every forbidden first-prefix truth-table point has zero indicator value. -/
theorem blockCube_firstBadPoint_eval {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2) (i : Fin m) (hfirst : i.val % r = 0)
    (a : Fin 2 → Bool)
    (ha : a ∈ Finset.univ.filter fun a : Fin 2 → Bool => a 1 != !a 0) :
    MvPolynomial.eval (blockCubeSource hr q)
      (pointIndicator (fun j => if j.val = 0 then yVar m i else pVar m i) a) = 0 := by
  by_contra hne
  have hmatch := (blockCube_pointIndicator_ne_zero_iff
    (blockCubeSource hr q) (fun j => if j.val = 0 then yVar m i else pVar m i) a).mp hne
  have h0 : blockCubeSource hr q (yVar m i) = if a 0 then 1 else 0 := by
    simpa using blockCube_factor_nezero (hmatch 0)
  have h1 : blockCubeSource hr q (pVar m i) = if a 1 then 1 else 0 := by
    simpa using blockCube_factor_nezero (hmatch 1)
  have hrel := blockCube_firstPrefix_relation hr q i hfirst
  rw [h0, h1] at hrel
  have hgood : a 1 = !a 0 := by
    cases hzero : a 0 <;> cases hone : a 1 <;> simp_all [ZModModule.add_self]
  have hbad : a 1 ≠ !a 0 := by
    simpa using (Finset.mem_filter.mp ha).2
  exact hbad hgood

/-- Every forbidden later-prefix truth-table point has zero indicator value. -/
theorem blockCube_laterBadPoint_eval {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2) (i : Fin m) (hi : 0 < i.val)
    (hlater : i.val % r ≠ 0) (a : Fin 3 → Bool)
    (ha : a ∈ Finset.univ.filter fun a : Fin 3 → Bool =>
      !prefixOK (a 0) (a 1) (a 2)) :
    MvPolynomial.eval (blockCubeSource hr q)
      (pointIndicator (fun j =>
        if j.val = 0 then pVar m ⟨i.val - 1, by omega⟩
        else if j.val = 1 then yVar m i else pVar m i) a) = 0 := by
  by_contra hne
  have hmatch := (blockCube_pointIndicator_ne_zero_iff
    (blockCubeSource hr q) (fun j =>
      if j.val = 0 then pVar m ⟨i.val - 1, by omega⟩
      else if j.val = 1 then yVar m i else pVar m i) a).mp hne
  have h0 : blockCubeSource hr q (pVar m ⟨i.val - 1, by omega⟩) =
      if a 0 then 1 else 0 := by
    simpa using blockCube_factor_nezero (hmatch 0)
  have h1 : blockCubeSource hr q (yVar m i) = if a 1 then 1 else 0 := by
    simpa using blockCube_factor_nezero (hmatch 1)
  have h2 : blockCubeSource hr q (pVar m i) = if a 2 then 1 else 0 := by
    simpa using blockCube_factor_nezero (hmatch 2)
  have hrel := blockCube_laterPrefix_relation hr q i hlater
  rw [h0, h1, h2] at hrel
  have hgood : prefixOK (a 0) (a 1) (a 2) := by
    cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases ha2 : a 2 <;>
      simp_all [prefixOK, ZModModule.add_self]
  have hbad := (Finset.mem_filter.mp ha).2
  simp [hgood] at hbad

/-- Every member of the first-position prefix clause list vanishes. -/
theorem blockCube_firstPrefixBad_eval {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2) (i : Fin m) (hfirst : i.val % r = 0)
    (g : Poly (2 * m + 1)) (hg : g ∈ firstPrefixBad m i) :
    MvPolynomial.eval (blockCubeSource hr q) g = 0 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  apply blockCube_firstBadPoint_eval hr q i hfirst a
  simpa using ha
/-- Every member of the later-position prefix clause list vanishes. -/
theorem blockCube_laterPrefixBad_eval {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2) (i : Fin m) (hi : 0 < i.val)
    (hlater : i.val % r ≠ 0) (g : Poly (2 * m + 1))
    (hg : g ∈ laterPrefixBad m i hi) :
    MvPolynomial.eval (blockCubeSource hr q) g = 0 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  apply blockCube_laterBadPoint_eval hr q i hi hlater a
  simpa using ha

/-- Formal affine substitution of the source variables into the block cube. -/
noncomputable def blockCubeSourcePoly {m r : ℕ} (hr : 0 < r) (hm : 0 < m) :
    Fin (2 * m + 1) → Poly (blockCount m r) :=
  fun v =>
    if hv : v.val = 0 then 1
    else if hy : v.val ≤ m then
      let i : Fin m := ⟨v.val - 1, by omega⟩
      if i.val % r = 0 then
        1 + X ⟨i.val / r, blockCube_index_lt hr hm i⟩
      else 0
    else
      let i : Fin m := ⟨v.val - (m + 1), by omega⟩
      X ⟨i.val / r, blockCube_index_lt hr hm i⟩

/-- Evaluation of the formal source substitution is the previously defined
pointwise cube assignment. -/
theorem blockCubeSourcePoly_eval {m r : ℕ} (hr : 0 < r) (hm : 0 < m)
    (q : Fin (blockCount m r) → F2) (v : Fin (2 * m + 1)) :
    MvPolynomial.eval q (blockCubeSourcePoly hr hm v) =
      blockCubeSource hr q v := by
  by_cases hv : v.val = 0
  · simp [blockCubeSourcePoly, blockCubeSource, hv]
  · by_cases hy : v.val ≤ m
    · let i : Fin m := ⟨v.val - 1, by omega⟩
      by_cases hfirst : i.val % r = 0
      · simp [blockCubeSourcePoly, blockCubeSource, hv, hy, i, hfirst, X]
      · simp [blockCubeSourcePoly, blockCubeSource, hv, hy, i, hfirst, X]
    · simp [blockCubeSourcePoly, blockCubeSource, hv, hy, X]
/-- Branch placeholders follow the exact order of `Finset.univ.toList`. -/
noncomputable def blockCubeBranchListIndex {m : ℕ} (hm : 0 < m)
    (j : ℕ) : Fin m :=
  Finset.univ.toList.getD j ⟨0, by omega⟩
private theorem blockCube_blockCount_pos {m r : ℕ} (hr : 0 < r) (hm : 0 < m) :
    0 < blockCount m r := by
  unfold blockCount
  apply Nat.div_pos
  · omega
  · exact hr

/-- Added-block placeholders follow the exact order of
`(Finset.range K).toList`. -/
noncomputable def blockCubeAddedListIndex {m r : ℕ} (hr : 0 < r) (hm : 0 < m)
    (j : ℕ) : Fin (blockCount m r) :=
  ⟨(Finset.range (blockCount m r)).toList.getD j 0 % blockCount m r,
    Nat.mod_lt _ (blockCube_blockCount_pos hr hm)⟩


/-- Formal placeholder substitution: branch-first and added-block slots are
`1 + X_j`; Boolean, unit, prefix, and fallback slots are zero. -/
noncomputable def blockCubePlaceholderPoly {m r : ℕ} (hr : 0 < r)
    (hm : 0 < m) (j : Fin (originalGenerators m r).length) :
    Poly (blockCount m r) :=
  if hadd : j.val + blockCount m r ≥ (originalGenerators m r).length then
    let b := blockCubeAddedListIndex hr hm
      (j.val + blockCount m r - (originalGenerators m r).length)
    1 + X b
  else if hbranch : 2 * m + 2 ≤ j.val ∧ j.val < 3 * m + 2 then
    let i : Fin m := blockCubeBranchListIndex hm (j.val - (2 * m + 2))
    if i.val % r = 0 then
      1 + X ⟨i.val / r, blockCube_index_lt hr hm i⟩
    else 0
  else 0

/-- The formal substitution on all joint variables. -/
noncomputable def blockCubeFormalSubstitution {m r : ℕ} (hr : 0 < r)
    (hm : 0 < m) : jointVariables m r → Poly (blockCount m r)
  | Sum.inl i => blockCubeSourcePoly hr hm i
  | Sum.inr j => blockCubePlaceholderPoly hr hm j

private theorem blockCube_one_add_X_degree {k : ℕ} (j : Fin k) :
    (1 + X j : Poly k).totalDegree ≤ 1 := by
  have hx : (X j : Poly k).totalDegree = 1 := MvPolynomial.totalDegree_X j
  calc
    _ ≤ max (MvPolynomial.totalDegree (1 : Poly k))
        (MvPolynomial.totalDegree (X j)) := MvPolynomial.totalDegree_add _ _
    _ ≤ 1 := by simp [hx]

/-- Every source-variable image in the formal substitution is affine. -/
theorem blockCubeSourcePoly_degree {m r : ℕ} (hr : 0 < r) (hm : 0 < m)
    (v : Fin (2 * m + 1)) :
    (blockCubeSourcePoly hr hm v).totalDegree ≤ 1 := by
  unfold blockCubeSourcePoly
  split_ifs with hv hy
  · simp
  · dsimp
    split_ifs
    · exact blockCube_one_add_X_degree _
    · simp
  · exact le_of_eq (MvPolynomial.totalDegree_X _)
/-- Every placeholder image in the formal substitution is affine. -/
theorem blockCubePlaceholderPoly_degree {m r : ℕ} (hr : 0 < r) (hm : 0 < m)
    (j : Fin (originalGenerators m r).length) :
    (blockCubePlaceholderPoly hr hm j).totalDegree ≤ 1 := by
  unfold blockCubePlaceholderPoly
  split_ifs with hadd hbranch
  · exact blockCube_one_add_X_degree _
  · dsimp
    split_ifs
    · exact blockCube_one_add_X_degree _
    · simp
  · simp

/-- Every joint-variable image in the formal substitution has degree at most
one. -/
theorem blockCubeFormalSubstitution_degree {m r : ℕ} (hr : 0 < r) (hm : 0 < m)
    (v : jointVariables m r) :
    (blockCubeFormalSubstitution hr hm v).totalDegree ≤ 1 := by
  cases v with
  | inl i => exact blockCubeSourcePoly_degree hr hm i
  | inr j => exact blockCubePlaceholderPoly_degree hr hm j
/-- Evaluating the substituted certificate on the Boolean cube is the same as
evaluating its joint variables at the pointwise values of the affine map. -/
theorem blockCubeFormalSubstitution_eval {m r : ℕ} (hr : 0 < r) (hm : 0 < m)
    (q : Fin (blockCount m r) → F2) (C : JointPoly m r) :
    MvPolynomial.eval q
        (MvPolynomial.aeval (blockCubeFormalSubstitution hr hm) C) =
      MvPolynomial.eval₂ (RingHom.id F2)
        (fun v => MvPolynomial.eval q (blockCubeFormalSubstitution hr hm v)) C := by
  change MvPolynomial.eval q
      (MvPolynomial.eval₂ MvPolynomial.C
        (blockCubeFormalSubstitution hr hm) C) = _
  rw [MvPolynomial.eval₂_comp_left]
  have hcoeff :
      (MvPolynomial.eval q).comp MvPolynomial.C = RingHom.id F2 := by
    ext a
    simp
  have hvars :
      (MvPolynomial.eval q) ∘ blockCubeFormalSubstitution hr hm =
        fun v => MvPolynomial.eval q (blockCubeFormalSubstitution hr hm v) := rfl
  rw [hcoeff, hvars]
/-- Number of prefix-clause placeholders in the prescribed generator list. -/
noncomputable def blockCubePrefixClauseCount (m r : ℕ) : ℕ :=
  (Finset.univ.toList.flatMap (prefixBad m r)).length

/-- Exact length decomposition of the original generator list. -/
theorem originalGenerators_length_decomposition (m r : ℕ) :
    (originalGenerators m r).length =
      (2 * m + 1) + 1 + m + blockCubePrefixClauseCount m r + 2 + blockCount m r := by
  simp [originalGenerators, blockCubePrefixClauseCount]
  omega
/-- List position of the branch placeholder corresponding to source index i. -/
def blockBranchPlaceholderIndex {m r : ℕ} (i : Fin m) :
    Fin (originalGenerators m r).length :=
  ⟨2 * m + 2 + i.val, by
    rw [originalGenerators_length_decomposition]
    have hp : 0 ≤ blockCubePrefixClauseCount m r := Nat.zero_le _
    omega⟩
/-- The formal placeholder image at a branch slot is the matching affine
branch value. -/
theorem blockCube_branchPlaceholderPoly_eval {m r : ℕ} (hr : 0 < r)
    (hm : 0 < m) (q : Fin (blockCount m r) → F2) (i : Fin m) :
    MvPolynomial.eval q
        (blockCubePlaceholderPoly hr hm (blockBranchPlaceholderIndex (r := r) i)) =
      let b := blockCubeBranchListIndex hm i.val
      if b.val % r = 0 then
        1 + q ⟨b.val / r, blockCube_index_lt hr hm b⟩
      else 0 := by
  have hidx : (blockBranchPlaceholderIndex (r := r) i).val =
      2 * m + 2 + i.val := rfl
  have hnotadded :
      ¬(originalGenerators m r).length ≤ 2 * m + 2 + i.val + blockCount m r := by
    rw [originalGenerators_length_decomposition]
    omega
  have hbranch : 2 * m + 2 ≤ 2 * m + 2 + i.val ∧
      2 * m + 2 + i.val < 3 * m + 2 := by omega
  have hidxFin : blockBranchPlaceholderIndex (r := r) i =
      ⟨2 * m + 2 + i.val, by
        rw [originalGenerators_length_decomposition]
        omega⟩ := Fin.ext rfl
  rw [hidxFin]
  let b := blockCubeBranchListIndex hm i.val
  by_cases hfirst : b.val % r = 0
  · simp [blockCubePlaceholderPoly, hnotadded, hbranch, b, hfirst, X]
  · simp [blockCubePlaceholderPoly, hnotadded, hbranch, b, hfirst, X]





/-- At each Boolean point, the formal placeholder image has the value chosen
by its block/branch slot. -/
theorem blockCubePlaceholderPoly_eval {m r : ℕ} (hr : 0 < r) (hm : 0 < m)
    (q : Fin (blockCount m r) → F2)
    (j : Fin (originalGenerators m r).length) :
    MvPolynomial.eval q (blockCubePlaceholderPoly hr hm j) =
      if hadd : j.val + blockCount m r ≥ (originalGenerators m r).length then
        let b := blockCubeAddedListIndex hr hm
          (j.val + blockCount m r - (originalGenerators m r).length)
        1 + q b
      else if hbranch : 2 * m + 2 ≤ j.val ∧ j.val < 3 * m + 2 then
        let i : Fin m := blockCubeBranchListIndex hm (j.val - (2 * m + 2))
        if i.val % r = 0 then
          1 + q ⟨i.val / r, blockCube_index_lt hr hm i⟩
        else 0
      else 0 := by
  by_cases hadd : j.val + blockCount m r ≥ (originalGenerators m r).length
  · simp [blockCubePlaceholderPoly, hadd, X]
  · by_cases hbranch : 2 * m + 2 ≤ j.val ∧ j.val < 3 * m + 2
    · let i : Fin m := blockCubeBranchListIndex hm (j.val - (2 * m + 2))
      by_cases hfirst : i.val % r = 0
      · simp [blockCubePlaceholderPoly, hadd, hbranch, i, hfirst, X]
      · simp [blockCubePlaceholderPoly, hadd, hbranch, i, hfirst, X]
    · simp [blockCubePlaceholderPoly, hadd, hbranch, X]



theorem blockCube_boolAxiom_eval {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2) (i : Fin (2 * m + 1)) :
    MvPolynomial.eval (blockCubeSource hr q) (boolAxiom i) = 0 := by
  have hbool (a : F2) : a * a + a = 0 := by
    fin_cases a <;> decide
  simp only [boolAxiom, MvPolynomial.eval_add, MvPolynomial.eval_mul]
  exact hbool _

/-- The unit generator vanishes on the source cube. -/
theorem blockCube_unit_eval {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2) :
    MvPolynomial.eval (blockCubeSource hr q) (1 + X (xVar m)) = 0 := by
  simp [X, blockCubeSource, xVar, ZModModule.add_self]


end P06StarAddedImplications



namespace P06StarAddedImplications

/-- Every declared block starts at a genuine source position. -/
theorem block_start_lt {m r j : ℕ} (hr : 0 < r)
    (hj : j < blockCount m r) : j * r < m := by
  have hj' := (Nat.lt_div_iff_mul_lt hr).mp hj
  have heq : m + r - 1 - (r - 1) = m := by omega
  simpa [blockCount, heq] using hj'

/-- The final prefix bit of each block receives exactly that cube coordinate. -/
theorem blockCube_blockTail_value {m r : ℕ} (hr : 0 < r) (hm : 0 < m)
    (q : Fin (blockCount m r) → F2) (j : Fin (blockCount m r)) :
    blockCubeSource hr q (blockTail m r j.val) = q j := by
  have hstart : j.val * r < m := block_start_lt hr j.isLt
  let t := min ((j.val + 1) * r) m
  have htpos : 0 < t := by
    dsimp [t]
    apply lt_min <;> nlinarith
  have htbound : t ≤ m := min_le_right _ _
  have hlow : j.val * r < t := by
    dsimp [t]
    apply lt_min
    · nlinarith
    · exact hstart
  have hupp : t ≤ (j.val + 1) * r := min_le_left _ _
  let i : Fin m := ⟨t - 1, by omega⟩
  have htail : blockTail m r j.val = pVar m i := by
    apply Fin.ext
    simp [blockTail, pVar, i, t]
    omega
  rw [htail, blockCube_p_value]
  have hdiv : (t - 1) / r = j.val := by
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  apply congrArg q
  apply Fin.ext
  simpa [i] using hdiv

/-- At any point with a zero block bit, the grouped fallback vanishes. -/
theorem blockCube_groupedFallback_zero {m r : ℕ} (hr : 0 < r) (hm : 0 < m)
    (q : Fin (blockCount m r) → F2) (j : Fin (blockCount m r)) (hj : q j = 0) :
    MvPolynomial.eval (blockCubeSource hr q) (groupedFallback m r) = 0 := by
  simp only [groupedFallback, MvPolynomial.eval_mul, MvPolynomial.eval_prod]
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finset.mem_range.mpr j.isLt)
  simp only [blockTailPolynomial, X, MvPolynomial.eval_X]
  exact (blockCube_blockTail_value hr hm q j).trans hj

/-- The same point also annihilates the original all-branch fallback. -/
theorem blockCube_globalFallback_zero {m r : ℕ} (hr : 0 < r) (hm : 0 < m)
    (q : Fin (blockCount m r) → F2) (j : Fin (blockCount m r)) (hj : q j = 0) :
    MvPolynomial.eval (blockCubeSource hr q) (globalFallback m) = 0 := by
  let i : Fin m := ⟨j.val * r, block_start_lt hr j.isLt⟩
  have hfirst : i.val % r = 0 := by simp [i, Nat.mul_mod_left]
  have hdiv : i.val / r = j.val := by
    simp [i, Nat.mul_comm, Nat.mul_div_cancel_left _ hr]
  have hy : blockCubeSource hr q (yVar m i) = 1 := by
    rw [blockCube_y_value, if_pos hfirst]
    have hilt : i.val / r < blockCount m r := by rw [hdiv]; exact j.isLt
    have heq : (⟨i.val / r, hilt⟩ : Fin (blockCount m r)) = j := Fin.ext hdiv
    rw [heq, hj]
    simp
  simp only [globalFallback, MvPolynomial.eval_mul, MvPolynomial.eval_prod]
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [map_add, map_one, X, MvPolynomial.eval_X, hy]
  decide

end P06StarAddedImplications



namespace P06StarAddedImplications

/-- Reading the branch segment at its actual list position returns the branch
corresponding to the same position in `Finset.univ.toList`. -/
theorem originalGenerators_getD_branchSlot {m r : ℕ} (hm : 0 < m)
    (j : Fin m) :
    (originalGenerators m r).getD (2 * m + 2 + j.val) 0 =
      X (xVar m) * X (yVar m (blockCubeBranchListIndex hm j.val)) := by
  let pre : List (Poly (2 * m + 1)) :=
    (Finset.univ.toList.map (boolAxiom (n := 2 * m + 1))) ++
      [1 + X (xVar m)]
  let branches : List (Poly (2 * m + 1)) :=
    Finset.univ.toList.map fun i : Fin m => X (xVar m) * X (yVar m i)
  have hlist : originalGenerators m r = pre ++ branches ++
      ((Finset.univ.toList.flatMap (prefixBad m r)) ++
        [globalFallback m, groupedFallback m r] ++
        (Finset.range (blockCount m r)).toList.map (blockViolation m r)) := by
    simp [originalGenerators, pre, branches, List.append_assoc]
  have hpre : pre.length = 2 * m + 2 := by
    simp [pre]
  have hbranch : j.val < branches.length := by
    simp [branches]
  rw [hlist, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by omega)]
  rw [hpre, Nat.add_sub_cancel_left]
  rw [List.getD_append _ _ _ _ hbranch]
  rw [List.getD_eq_getElem (l := branches) (d := 0) hbranch]
  simp [branches, blockCubeBranchListIndex]

/-- The Boolean-axiom segment is read in the exact order of its source list. -/
theorem originalGenerators_getD_boolSlot {m r : ℕ}
    (j : Fin (2 * m + 1)) :
    (originalGenerators m r).getD j.val 0 =
      boolAxiom ((Finset.univ.toList : List (Fin (2 * m + 1))).getD
        j.val ⟨0, by omega⟩) := by
  let indices : List (Fin (2 * m + 1)) := Finset.univ.toList
  let bools := indices.map (boolAxiom (n := 2 * m + 1))
  have hlist : originalGenerators m r =
      bools ++
        ([1 + X (xVar m)] ++
          (Finset.univ.toList.map fun i : Fin m =>
            X (xVar m) * X (yVar m i)) ++
          (Finset.univ.toList.flatMap (prefixBad m r)) ++
          [globalFallback m, groupedFallback m r] ++
          (Finset.range (blockCount m r)).toList.map (blockViolation m r)) := by
    simp [originalGenerators, bools, indices, List.append_assoc]
  have hj : j.val < bools.length := by
    simp [bools, indices]
    omega
  have hji : j.val < indices.length := by
    simp [indices]
    omega
  rw [hlist, List.getD_append _ _ _ _ hj]
  rw [List.getD_eq_getElem (l := bools) (d := 0) hj]
  rw [List.getD_eq_getElem (l := indices) (d := ⟨0, by omega⟩) hji]
  simp [bools, indices]

/-- The unit generator occupies the single slot immediately after the
Boolean-axiom segment. -/
theorem originalGenerators_getD_unitSlot (m r : ℕ) :
    (originalGenerators m r).getD (2 * m + 1) 0 =
      1 + X (xVar m) := by
  simp [originalGenerators, List.append_assoc, List.getD_append_right]

/-- Prefix clauses occupy exactly the flatMap segment, retaining its actual
list order. -/
theorem originalGenerators_getD_prefixSlot {m r : ℕ}
    (j : Fin (blockCubePrefixClauseCount m r)) :
    (originalGenerators m r).getD (3 * m + 2 + j.val) 0 =
      (Finset.univ.toList.flatMap (prefixBad m r)).getD j.val 0 := by
  let prefList := Finset.univ.toList.flatMap (prefixBad m r)
  let pre := ((Finset.univ.toList.map (boolAxiom (n := 2 * m + 1))) ++
      [1 + X (xVar m)]) ++
      (Finset.univ.toList.map fun i : Fin m => X (xVar m) * X (yVar m i))
  have hlist : originalGenerators m r =
      pre ++ prefList ++
        ([globalFallback m, groupedFallback m r] ++
          (Finset.range (blockCount m r)).toList.map (blockViolation m r)) := by
    simp [originalGenerators, pre, prefList, List.append_assoc]
  have hpre : pre.length = 3 * m + 2 := by
    simp [pre]
    omega
  have hj : j.val < prefList.length := by
    simpa [prefList, blockCubePrefixClauseCount] using j.isLt
  rw [hlist, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by omega)]
  rw [hpre, Nat.add_sub_cancel_left]
  rw [List.getD_append _ _ _ _ hj]

/-- Every clause in the actual flattened prefix segment vanishes on the cube. -/
theorem blockCube_prefixBad_eval {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2) (i : Fin m)
    (g : Poly (2 * m + 1)) (hg : g ∈ prefixBad m r i) :
    MvPolynomial.eval (blockCubeSource hr q) g = 0 := by
  by_cases hfirst : i.val % r = 0
  · have hmem : g ∈ firstPrefixBad m i := by
      simpa [prefixBad, hfirst] using hg
    exact blockCube_firstPrefixBad_eval hr q i hfirst g hmem
  · have hi : 0 < i.val := by
      by_contra h
      have : i.val = 0 := Nat.eq_zero_of_not_pos h
      simp [prefixBad, this] at hfirst
    have hmem : g ∈ laterPrefixBad m i hi := by
      simpa [prefixBad, hfirst] using hg
    exact blockCube_laterPrefixBad_eval hr q i hi hfirst g hmem

theorem blockCube_flatMapPrefix_getD_eval {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2)
    (j : Fin (blockCubePrefixClauseCount m r)) :
    MvPolynomial.eval (blockCubeSource hr q)
      ((Finset.univ.toList.flatMap (prefixBad m r)).getD j.val 0) = 0 := by
  have hj : j.val <
      (Finset.univ.toList.flatMap (prefixBad m r)).length := by
    simpa [blockCubePrefixClauseCount] using j.isLt
  rw [List.getD_eq_getElem _ _ hj]
  have hmem := List.getElem_mem hj
  obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hmem
  exact blockCube_prefixBad_eval hr q i _ hg
theorem blockCubePlaceholder_boolSlot_eval {m r : ℕ} (hr : 0 < r)
    (hm : 0 < m) (q : Fin (blockCount m r) → F2)
    (j : Fin (2 * m + 1)) :
    MvPolynomial.eval q
        (blockCubePlaceholderPoly hr hm
          ⟨j.val, by rw [originalGenerators_length_decomposition]; omega⟩) =
      MvPolynomial.eval (blockCubeSource hr q)
        ((originalGenerators m r).getD j.val 0) := by
  have hnotadded :
      ¬ j.val + blockCount m r ≥ (originalGenerators m r).length := by
    rw [originalGenerators_length_decomposition]
    omega
  have hnotbranch :
      ¬(2 * m + 2 ≤ j.val ∧ j.val < 3 * m + 2) := by omega
  rw [blockCubePlaceholderPoly_eval]
  simp only [dif_neg hnotadded, dif_neg hnotbranch]
  rw [originalGenerators_getD_boolSlot]
  exact (blockCube_boolAxiom_eval hr q
    (Finset.univ.toList.getD j.val ⟨0, by omega⟩)).symm

theorem blockCubePlaceholder_unitSlot_eval {m r : ℕ} (hr : 0 < r)
    (hm : 0 < m) (q : Fin (blockCount m r) → F2) :
    MvPolynomial.eval q
        (blockCubePlaceholderPoly hr hm
          ⟨2 * m + 1, by rw [originalGenerators_length_decomposition]; omega⟩) =
      MvPolynomial.eval (blockCubeSource hr q)
        ((originalGenerators m r).getD (2 * m + 1) 0) := by
  have hnotadded :
      ¬ 2 * m + 1 + blockCount m r ≥ (originalGenerators m r).length := by
    rw [originalGenerators_length_decomposition]
    omega
  have hnotbranch :
      ¬(2 * m + 2 ≤ 2 * m + 1 ∧ 2 * m + 1 < 3 * m + 2) := by omega
  rw [blockCubePlaceholderPoly_eval]
  simp only [dif_neg hnotadded, dif_neg hnotbranch]
  rw [originalGenerators_getD_unitSlot]
  exact (blockCube_unit_eval hr q).symm

theorem blockCubePlaceholder_prefixSlot_eval {m r : ℕ} (hr : 0 < r)
    (hm : 0 < m) (q : Fin (blockCount m r) → F2)
    (j : Fin (blockCubePrefixClauseCount m r)) :
    MvPolynomial.eval q
        (blockCubePlaceholderPoly hr hm
          ⟨3 * m + 2 + j.val,
            by rw [originalGenerators_length_decomposition]; omega⟩) =
      MvPolynomial.eval (blockCubeSource hr q)
        ((originalGenerators m r).getD (3 * m + 2 + j.val) 0) := by
  have hnotadded :
      ¬ 3 * m + 2 + j.val + blockCount m r ≥ (originalGenerators m r).length := by
    rw [originalGenerators_length_decomposition]
    omega
  have hnotbranch :
      ¬(2 * m + 2 ≤ 3 * m + 2 + j.val ∧
        3 * m + 2 + j.val < 3 * m + 2) := by omega
  rw [blockCubePlaceholderPoly_eval]
  simp only [dif_neg hnotadded, dif_neg hnotbranch]
  rw [originalGenerators_getD_prefixSlot]
  exact (blockCube_flatMapPrefix_getD_eval hr q j).symm


theorem blockCubePlaceholder_branchSlot_eval {m r : ℕ} (hr : 0 < r)
    (hm : 0 < m) (q : Fin (blockCount m r) → F2) (j : Fin m) :
    MvPolynomial.eval q
        (blockCubePlaceholderPoly hr hm
          ⟨2 * m + 2 + j.val,
            by rw [originalGenerators_length_decomposition]; omega⟩) =
      MvPolynomial.eval (blockCubeSource hr q)
        ((originalGenerators m r).getD (2 * m + 2 + j.val) 0) := by
  have hidx :
      (⟨2 * m + 2 + j.val,
        by rw [originalGenerators_length_decomposition]; omega⟩ :
          Fin (originalGenerators m r).length) =
        blockBranchPlaceholderIndex (r := r) j := by
    apply Fin.ext
    rfl
  rw [hidx, blockCube_branchPlaceholderPoly_eval hr hm q j]
  rw [originalGenerators_getD_branchSlot hm j]
  exact (blockCube_branch_eval hr q
    (blockCubeBranchListIndex hm j.val)).symm

theorem originalGenerators_getD_addedSlot {m r : ℕ} (hr : 0 < r)
    (hm : 0 < m) (j : Fin (blockCount m r)) :
    (originalGenerators m r).getD
        ((originalGenerators m r).length - blockCount m r + j.val) 0 =
      blockViolation m r (blockCubeAddedListIndex hr hm j.val).val := by
  let blocks := (Finset.range (blockCount m r)).toList
  have hblocks : j.val < blocks.length := by
    simp [blocks]
  have hval : blocks.getD j.val 0 < blockCount m r := by
    rw [List.getD_eq_getElem (l := blocks) (d := 0) hblocks]
    exact Finset.mem_range.mp
      (Finset.mem_toList.mp (List.getElem_mem hblocks))
  have hlist : originalGenerators m r =
      blockGroupedPrefix m r ++ [groupedFallback m r] ++
        blocks.map (blockViolation m r) := by
    simp [originalGenerators, blockGroupedPrefix, blocks, List.append_assoc]
  have hlen : (blockGroupedPrefix m r).length + 1 =
      (originalGenerators m r).length - blockCount m r := by
    rw [originalGenerators_length_decomposition]
    simp [blockGroupedPrefix, blockCubePrefixClauseCount,
      blockPrefixClauseCount]
    omega
  have hfull :
      (blockGroupedPrefix m r ++ [groupedFallback m r] ++
        blocks.map (blockViolation m r)).length =
          (originalGenerators m r).length := by
    rw [← hlist]
  have hbound : (blockGroupedPrefix m r).length ≤
      (originalGenerators m r).length - blockCount m r + j.val := by
    omega
  have hindex :
      (originalGenerators m r).length - blockCount m r + j.val -
        (blockGroupedPrefix m r).length = 1 + j.val := by omega
  rw [hlist]
  rw [hfull]
  rw [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ hbound]
  rw [hindex]
  rw [List.getD_append_right _ _ _ _ (by
    change 1 ≤ 1 + j.val
    omega)]
  simp only [List.length_singleton, Nat.add_sub_cancel_left]
  have hblock : j.val < (blocks.map (blockViolation m r)).length := by
    simpa using hblocks
  have hElem : blocks[j.val] < blockCount m r := by
    rw [List.getD_eq_getElem (l := blocks) (d := 0) hblocks] at hval
    exact hval
  rw [List.getD_eq_getElem
    (l := blocks.map (blockViolation m r)) (d := 0) hblock]
  simp only [List.getElem_map]
  simp [blockCubeAddedListIndex, blocks,
    List.getD_eq_getElem (l := blocks) (d := 0) hblocks,
    Nat.mod_eq_of_lt hElem]
theorem originalGenerators_getD_globalFallbackSlot (m r : ℕ) :
    (originalGenerators m r).getD
        (3 * m + 2 + blockCubePrefixClauseCount m r) 0 =
      globalFallback m := by
  let pre := ((Finset.univ.toList.map (boolAxiom (n := 2 * m + 1))) ++
      [1 + X (xVar m)]) ++
      (Finset.univ.toList.map fun i : Fin m => X (xVar m) * X (yVar m i)) ++
      (Finset.univ.toList.flatMap (prefixBad m r))
  have hgroup : blockGroupedPrefix m r = pre ++ [globalFallback m] := by
    simp [blockGroupedPrefix, pre, List.append_assoc]
  have hlen : pre.length = 3 * m + 2 + blockCubePrefixClauseCount m r := by
    simp [pre, blockCubePrefixClauseCount]
    omega
  have hlist : originalGenerators m r =
      blockGroupedPrefix m r ++ [groupedFallback m r] ++
        (Finset.range (blockCount m r)).toList.map (blockViolation m r) := by
    simp [originalGenerators, blockGroupedPrefix, List.append_assoc]
  rw [hlist, hgroup]
  rw [List.append_assoc, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by rw [hlen])]
  rw [hlen, Nat.sub_self]
  simp

theorem originalGenerators_getD_groupedFallbackSlot (m r : ℕ) :
    (originalGenerators m r).getD
        (3 * m + 3 + blockCubePrefixClauseCount m r) 0 =
      groupedFallback m r := by
  have hprefix :
      (blockGroupedPrefix m r).length =
        3 * m + 3 + blockCubePrefixClauseCount m r := by
    simp [blockGroupedPrefix, blockCubePrefixClauseCount]
    omega
  have hlist : originalGenerators m r =
      blockGroupedPrefix m r ++ [groupedFallback m r] ++
        (Finset.range (blockCount m r)).toList.map (blockViolation m r) := by
    simp [originalGenerators, blockGroupedPrefix, List.append_assoc]
  rw [hlist, List.append_assoc]
  rw [← hprefix]
  rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)]
  simp


theorem blockCube_blockViolation_eval {m r : ℕ} (hr : 0 < r)
    (hm : 0 < m) (q : Fin (blockCount m r) → F2)
    (j : Fin (blockCount m r)) :
    MvPolynomial.eval (blockCubeSource hr q)
        (blockViolation m r j.val) = 1 + q j := by
  have hx : blockCubeSource hr q (xVar m) = 1 := by
    simp [blockCubeSource, xVar]
  simp only [blockViolation]
  rw [MvPolynomial.eval_mul]
  simp only [X, MvPolynomial.eval_add, map_one,
    MvPolynomial.eval_X, blockTailPolynomial]
  rw [hx, blockCube_blockTail_value hr hm q j]
  ring

theorem blockCubePlaceholder_addedSlot_eval {m r : ℕ} (hr : 0 < r)
    (hm : 0 < m) (q : Fin (blockCount m r) → F2)
    (j : Fin (blockCount m r)) :
    MvPolynomial.eval q
        (blockCubePlaceholderPoly hr hm
          ⟨(originalGenerators m r).length - blockCount m r + j.val,
            by rw [originalGenerators_length_decomposition]; omega⟩) =
      MvPolynomial.eval (blockCubeSource hr q)
        ((originalGenerators m r).getD
          ((originalGenerators m r).length - blockCount m r + j.val) 0) := by
  let n := (originalGenerators m r).length - blockCount m r + j.val
  have hK : blockCount m r ≤ (originalGenerators m r).length := by
    rw [originalGenerators_length_decomposition]
    omega
  have hadd : n + blockCount m r ≥ (originalGenerators m r).length := by
    dsimp [n]
    omega
  have hbranch : ¬(2 * m + 2 ≤ n ∧ n < 3 * m + 2) := by
    dsimp [n]
    rw [originalGenerators_length_decomposition]
    omega
  have hslot :
      (originalGenerators m r).length - blockCount m r + j.val +
        blockCount m r - (originalGenerators m r).length = j.val := by
    rw [originalGenerators_length_decomposition]
    omega
  rw [blockCubePlaceholderPoly_eval, dif_pos hadd, hslot]
  rw [originalGenerators_getD_addedSlot hr hm j]
  exact (blockCube_blockViolation_eval hr hm q
    (blockCubeAddedListIndex hr hm j.val)).symm

theorem blockCubePlaceholder_alignment_notAllOne {m r : ℕ}
    (hr : 0 < r) (hm : 0 < m) (q : Fin (blockCount m r) → F2)
    (hnotall : ¬ ∀ i, q i = 1)
    (j : Fin (originalGenerators m r).length) :
    MvPolynomial.eval q (blockCubePlaceholderPoly hr hm j) =
      MvPolynomial.eval (blockCubeSource hr q)
        ((originalGenerators m r).getD j.val 0) := by
  classical
  have hzero : ∃ i : Fin (blockCount m r), q i = 0 := by
    by_contra hn
    have hall0 : ∀ i, q i ≠ 0 := by
      intro i hi
      exact hn ⟨i, hi⟩
    apply hnotall
    intro i
    have h01 (a : F2) : a = 0 ∨ a = 1 := by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h01 (q i) with h0 | h1
    · exact False.elim (hall0 i h0)
    · exact h1
  obtain ⟨i0, hi0⟩ := hzero
  by_cases hadd : j.val + blockCount m r ≥ (originalGenerators m r).length
  · have hK : blockCount m r ≤ (originalGenerators m r).length := by
      rw [originalGenerators_length_decomposition]
      omega
    have hj : j.val + blockCount m r -
        (originalGenerators m r).length < blockCount m r := by omega
    let a : Fin (blockCount m r) :=
      ⟨j.val + blockCount m r - (originalGenerators m r).length, hj⟩
    have hidx :
        j = ⟨(originalGenerators m r).length - blockCount m r + a.val,
          by rw [originalGenerators_length_decomposition]; omega⟩ := by
      apply Fin.ext
      dsimp [a]
      omega
    rw [hidx]
    exact blockCubePlaceholder_addedSlot_eval hr hm q a
  · have hnotadded :
        ¬ j.val + blockCount m r ≥ (originalGenerators m r).length := hadd
    by_cases hbranch :
        2 * m + 2 ≤ j.val ∧ j.val < 3 * m + 2
    · let b : Fin m := ⟨j.val - (2 * m + 2), by omega⟩
      have hidx :
          j = ⟨2 * m + 2 + b.val,
            by rw [originalGenerators_length_decomposition]; omega⟩ := by
        apply Fin.ext
        dsimp [b]
        omega
      rw [hidx]
      exact blockCubePlaceholder_branchSlot_eval hr hm q b
    · have hnotbranch :
          ¬(2 * m + 2 ≤ j.val ∧ j.val < 3 * m + 2) := hbranch
      have hformalzero :
          MvPolynomial.eval q (blockCubePlaceholderPoly hr hm j) = 0 := by
        rw [blockCubePlaceholderPoly_eval]
        simp only [dif_neg hnotadded, dif_neg hnotbranch]
      by_cases hbool : j.val < 2 * m + 1
      · let b : Fin (2 * m + 1) := ⟨j.val, hbool⟩
        have hidx :
            j = ⟨b.val, by
              rw [originalGenerators_length_decomposition]
              omega⟩ := by
          apply Fin.ext
          rfl
        rw [hidx]
        exact blockCubePlaceholder_boolSlot_eval hr hm q b
      · by_cases hunit : j.val = 2 * m + 1
        · have hidx :
              j = ⟨2 * m + 1, by
                rw [originalGenerators_length_decomposition]
                omega⟩ := by
            apply Fin.ext
            exact hunit
          rw [hidx]
          exact blockCubePlaceholder_unitSlot_eval hr hm q
        · have hprefixStart : 3 * m + 2 ≤ j.val := by omega
          by_cases hpref :
              j.val < 3 * m + 2 + blockCubePrefixClauseCount m r
          · let b : Fin (blockCubePrefixClauseCount m r) :=
              ⟨j.val - (3 * m + 2), by omega⟩
            have hidx :
                j = ⟨3 * m + 2 + b.val, by
                  rw [originalGenerators_length_decomposition]
                  omega⟩ := by
              apply Fin.ext
              dsimp [b]
              omega
            rw [hidx]
            exact blockCubePlaceholder_prefixSlot_eval hr hm q b
          · have hlast :
                j.val = 3 * m + 2 + blockCubePrefixClauseCount m r ∨
                  j.val = 3 * m + 3 + blockCubePrefixClauseCount m r := by
              have hfin : j.val < (originalGenerators m r).length := j.isLt
              have hnotadded' :
                  j.val + blockCount m r < (originalGenerators m r).length := by
                omega
              have hlength := originalGenerators_length_decomposition m r
              omega
            rcases hlast with hglobal | hgroup
            · rw [hformalzero, hglobal,
                originalGenerators_getD_globalFallbackSlot]
              exact (blockCube_globalFallback_zero hr hm q i0 hi0).symm
            · rw [hformalzero, hgroup,
                originalGenerators_getD_groupedFallbackSlot]
              exact (blockCube_groupedFallback_zero hr hm q i0 hi0).symm
end P06StarAddedImplications



namespace P06StarAddedImplications

/-- Every formal placeholder vanishes on the all-one block assignment. -/
theorem blockCubePlaceholder_allOne {m r : ℕ} (hr : 0 < r) (hm : 0 < m)
    (q : Fin (blockCount m r) → F2) (hall : ∀ i, q i = 1)
    (j : Fin (originalGenerators m r).length) :
    MvPolynomial.eval q (blockCubePlaceholderPoly hr hm j) = 0 := by
  classical
  rw [blockCubePlaceholderPoly_eval]
  split_ifs <;> simp [hall, ZModModule.add_self]

end P06StarAddedImplications



namespace P06StarAddedImplications

/-- Evaluation after substituting source polynomials equals direct joint-variable
point evaluation. -/
theorem blockCube_eval_aeval {m r : ℕ} (hr : 0 < r)
    (q : Fin (blockCount m r) → F2)
    (f : jointVariables m r → Poly (2*m+1)) (C : JointPoly m r) :
    MvPolynomial.eval (blockCubeSource hr q) (MvPolynomial.aeval f C) =
      MvPolynomial.eval₂ (RingHom.id F2)
        (fun v => MvPolynomial.eval (blockCubeSource hr q) (f v)) C := by
  change MvPolynomial.eval (blockCubeSource hr q) (MvPolynomial.eval₂ MvPolynomial.C f C) = _
  rw [MvPolynomial.eval₂_comp_left]
  have hcoeff : (MvPolynomial.eval (blockCubeSource hr q)).comp MvPolynomial.C =
      RingHom.id F2 := by ext a; simp
  have hvars : (MvPolynomial.eval (blockCubeSource hr q)) ∘ f =
      fun v => MvPolynomial.eval (blockCubeSource hr q) (f v) := rfl
  rw [hcoeff, hvars]

/-- If the affine placeholder map agrees with the true generators away from
all-one and vanishes at all-one, the IPS identities determine every cube value. -/
theorem blockCube_certificate_values_of_alignment {m r : ℕ}
    (hr : 0 < r) (hm : 0 < m)
    (halign : ∀ (q : Fin (blockCount m r) → F2)
      (j : Fin (originalGenerators m r).length),
      MvPolynomial.eval q (blockCubePlaceholderPoly hr hm j) =
        if ∀ i, q i = 1 then 0 else
          MvPolynomial.eval (blockCubeSource hr q)
            ((originalGenerators m r).getD j.val 0))
    (C : JointPoly m r) (hC : isIPSCertificate m r C)
    (q : Fin (blockCount m r) → F2) :
    MvPolynomial.eval₂ (RingHom.id F2) q
      (MvPolynomial.aeval (blockCubeFormalSubstitution hr hm) C) =
        if ∀ i, q i = 1 then 0 else 1 := by
  classical
  change MvPolynomial.eval q (MvPolynomial.aeval (blockCubeFormalSubstitution hr hm) C) = _
  rw [blockCubeFormalSubstitution_eval]
  by_cases hall : ∀ i, q i = 1
  · have hvars : (fun v => MvPolynomial.eval q (blockCubeFormalSubstitution hr hm v)) =
        (fun v => MvPolynomial.eval (blockCubeSource hr q) (zeroPlaceholders m r v)) := by
      funext v
      cases v with
      | inl i => simpa [blockCubeFormalSubstitution, zeroPlaceholders, X] using
          blockCubeSourcePoly_eval hr hm q i
      | inr j => simpa [blockCubeFormalSubstitution, zeroPlaceholders, hall] using halign q j
    rw [hvars, ← blockCube_eval_aeval hr q (zeroPlaceholders m r), hC.1]
    simp [hall]
  · have hvars : (fun v => MvPolynomial.eval q (blockCubeFormalSubstitution hr hm v)) =
        (fun v => MvPolynomial.eval (blockCubeSource hr q) (substituteGenerators m r v)) := by
      funext v
      cases v with
      | inl i => simpa [blockCubeFormalSubstitution, substituteGenerators, X] using
          blockCubeSourcePoly_eval hr hm q i
      | inr j => simpa [blockCubeFormalSubstitution, substituteGenerators, hall] using halign q j
    rw [hvars, ← blockCube_eval_aeval hr q (substituteGenerators m r), hC.2]
    simp [hall]

end P06StarAddedImplications



namespace P06StarAddedImplications

/-- Once the cube restriction has the stated values, a degree below the
number of blocks contradicts the parity of its Boolean-cube sum. -/
theorem ipsDegreeAtLeast_of_cube_values {m r : ℕ}
    (hr : 0 < r) (hm : 0 < m) (hk : 1 ≤ blockCount m r)
    (hvalues : ∀ C : JointPoly m r, isIPSCertificate m r C →
      ∀ q : Fin (blockCount m r) → F2,
        MvPolynomial.eval₂ (RingHom.id F2) q
          (MvPolynomial.aeval (blockCubeFormalSubstitution hr hm) C) =
            if ∀ i, q i = 1 then 0 else 1) :
    IPSDegreeAtLeast m r (blockCount m r) := by
  intro C hC
  classical
  letI : Fintype (jointVariables m r) := by
    unfold jointVariables
    infer_instance
  by_contra hnot
  have hlt : C.totalDegree < blockCount m r := Nat.lt_of_not_ge hnot
  let P := MvPolynomial.aeval (blockCubeFormalSubstitution hr hm) C
  have hP : P.totalDegree ≤ C.totalDegree :=
    totalDegree_aeval_le_of_degree_one (blockCubeFormalSubstitution hr hm)
      (blockCubeFormalSubstitution_degree hr hm) C
  have hzero := cube_sum_zero_of_totalDegree_lt P (lt_of_le_of_lt hP hlt)
  have hone := cube_sum_except_one (blockCount m r) hk
  have heq : (∑ q : Fin (blockCount m r) → F2,
        MvPolynomial.eval₂ (RingHom.id F2) q P) =
      ∑ q : Fin (blockCount m r) → F2, if ∀ i, q i = 1 then (0 : F2) else 1 := by
    apply Finset.sum_congr rfl
    intro q _
    exact hvalues C hC q
  rw [heq] at hzero
  rw [hone] at hzero
  exact one_ne_zero hzero

end P06StarAddedImplications



namespace P06StarAddedImplications

/-- The actual linear-size circuit gives the upper bound, while the cube
restriction gives the lower bound for arbitrary nonlinear IPS certificates. -/
theorem starAddedTarget_of_alignment
    (halign : ∀ (m r : ℕ) (hr : 0 < r) (hm : 0 < m)
      (q : Fin (blockCount m r) → F2)
      (j : Fin (originalGenerators m r).length),
      MvPolynomial.eval q (blockCubePlaceholderPoly hr hm j) =
        if ∀ i, q i = 1 then 0 else
          MvPolynomial.eval (blockCubeSource hr q)
            ((originalGenerators m r).getD j.val 0)) : StarAddedOpenTarget := by
  refine ⟨5, ?_⟩
  intro m r hshape
  have hm : 0 < m := hshape.1
  have hr : 0 < r := hshape.2.1
  have hk : 0 < blockCount m r := by
    unfold blockCount
    apply Nat.div_pos
    · omega
    · exact hr
  have hcircuit := actualBlockCircuit_spec m r hk
  have hvalues := blockCube_certificate_values_of_alignment hr hm (halign m r hr hm)
  refine ⟨?_, ipsDegreeAtLeast_of_cube_values hr hm hk hvalues,
    actualBlockCircuit m r, hcircuit.1, hcircuit.2.1, hcircuit.2.2⟩
  exact ⟨evalCircuit (actualBlockCircuit m r)
      (fun i => (MvPolynomial.X i : JointPoly m r)), hcircuit.1, hcircuit.2.1⟩

end P06StarAddedImplications



namespace P06StarAddedImplications

/-- It remains only to match the true generators away from the all-one point. -/
theorem starAddedTarget_of_nonAll_alignment
    (halign : ∀ (m r : ℕ) (hr : 0 < r) (hm : 0 < m)
      (q : Fin (blockCount m r) → F2), (¬ ∀ i, q i = 1) →
      ∀ (j : Fin (originalGenerators m r).length),
      MvPolynomial.eval q (blockCubePlaceholderPoly hr hm j) =
        MvPolynomial.eval (blockCubeSource hr q)
          ((originalGenerators m r).getD j.val 0)) : StarAddedOpenTarget := by
  apply starAddedTarget_of_alignment
  intro m r hr hm q j
  classical
  by_cases hall : ∀ i, q i = 1
  · rw [if_pos hall]
    exact blockCubePlaceholder_allOne hr hm q hall j
  · rw [if_neg hall]
    exact halign m r hr hm q hall j

end P06StarAddedImplications



/-- Exact source degree and a linear-size shared circuit in the original
star-plus-block-implications encoding. -/
theorem provedStarAddedOpenTarget : P06StarAddedImplications.StarAddedOpenTarget := by
  apply P06StarAddedImplications.starAddedTarget_of_nonAll_alignment
  intro m r hr hm q hnotall j
  exact P06StarAddedImplications.blockCubePlaceholder_alignment_notAllOne hr hm q hnotall j


theorem solution : P06StarAddedImplications.StarAddedOpenTarget := provedStarAddedOpenTarget
