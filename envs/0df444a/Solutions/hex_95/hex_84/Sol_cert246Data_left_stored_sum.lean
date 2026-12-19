-- Prove2me | solution 1 for cert246Data.left_stored_sum
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:01:00.312153+00:00
-- url     : https://prove2.me/submissions/f8505ae7-e4a5-4d2b-8f93-f1f6f18dbcec

import Definitions.hex_62.hex_a3.Def_PG246_QuadraticForms
import Definitions.hex_60.hex_6c.Def_PG246_LeftSparse
import Theorems.hex_50.hex_90.Thm_cert246Data_lhs_scalar_rows_50
import Theorems.hex_c0.hex_8e.Thm_cert246Data_left_keys_checked
import Theorems.hex_47.hex_74.Thm_cert246Data_left_locations_checked
import Theorems.hex_b5.hex_8b.Thm_cert246Data_left_transforms_checked
import Theorems.hex_2b.hex_98.Thm_cert246Data_left_rows_checked
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity.Finset

set_option maxHeartbeats 700000
set_option exponentiation.threshold 3000
set_option maxRecDepth 8192
namespace PrimeGaps.Gap246
theorem prePairValue_comm (left right : Fin 272) :
    preEpsWitnessInt.pairValue (signaturePairIndex left right) =
      preEpsWitnessInt.pairValue (signaturePairIndex right left) := by
  simp only [preEpsWitnessInt, certPairValue, signaturePairIndex_divNat,
    signaturePairIndex_modNat, triIdx_comm]

/-- The high packed moment lane is symmetric by its triangular storage. -/
theorem preMomentTop_comm (left right : Fin 272) :
    preEpsWitnessInt.momentTop left right = preEpsWitnessInt.momentTop right left := by
  simp only [PreEpsCertificateExplicitDagInt.momentTop, prePairValue_comm]

/-- The low packed moment lane is symmetric by its triangular storage. -/
theorem preMomentPred_comm (left right : Fin 272) :
    preEpsWitnessInt.momentPred left right = preEpsWitnessInt.momentPred right left := by
  simp only [PreEpsCertificateExplicitDagInt.momentPred, prePairValue_comm]

end PrimeGaps.Gap246

/- PrimeGapsCert.Gap246.Sparse.AccessorBridge -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Range facts about the packed label accessors and the factorial folds -/


open scoped Nat

namespace PrimeGaps.Gap246

/-- The packed coefficient-sign field is one bit. -/
theorem labelSign_lt_two (field : ℕ) : cert246Data.labelSign field < 2 := by
  unfold cert246Data.labelSign
  exact Nat.lt_of_le_of_lt Nat.and_le_right (Nat.lt_succ_self 1)

/-- The dependency-free factorial fold agrees with the mathematical factorial. -/
theorem factorialFold_eq_factorial (n : ℕ) : cert246Data.factorialFold n = n ! := by
  induction n with
  | zero => rfl
  | succ n inductionHypothesis =>
      have hstep : cert246Data.factorialFold (n + 1) =
        Nat.mul (Nat.succ n) (cert246Data.factorialFold n) := rfl
      rw [hstep, inductionHypothesis, Nat.mul_eq, Nat.factorial_succ]

/-- The dependency-free descending-factorial fold agrees with the mathematical one. -/
theorem descFactorialFold_eq_descFactorial (n k : ℕ) :
    cert246Data.descFactorialFold n k = Nat.descFactorial n k := by
  induction k with
  | zero => rfl
  | succ k inductionHypothesis =>
      have hstep : cert246Data.descFactorialFold n (k + 1) =
        Nat.mul (Nat.sub n k) (cert246Data.descFactorialFold n k) := rfl
      rw [hstep, inductionHypothesis, Nat.mul_eq, Nat.sub_eq, Nat.descFactorial_succ]

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Sparse.SignedSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/







/-! # Soundness of the two-lane signed-natural representation -/


namespace PrimeGaps.Gap246

open Finset

theorem signedSign_eq_mod (value : ℕ) :
    cert246Data.signedSign value = value % 2 := by
  unfold cert246Data.signedSign
  convert Nat.and_two_pow_sub_one_eq_mod value 1 using 1
  all_goals norm_num

/-- The stored sign bit is a single bit. -/
theorem signedSign_lt_two (value : ℕ) : cert246Data.signedSign value < 2 := by
  rw [signedSign_eq_mod]
  exact Nat.mod_lt _ (by norm_num)

private theorem signedMagnitude_eq_div (value : ℕ) :
    cert246Data.signedMagnitude value = value / 2 := by
  unfold cert246Data.signedMagnitude
  convert Nat.shiftRight_eq_div_pow value 1 using 1
  all_goals norm_num

/-- Normalizing two natural lanes represents their integer difference. -/
theorem signedValue_encode (positive negative : ℕ) :
    signedValue (cert246Data.signedEncode positive negative) =
      (positive : ℤ) - negative := by
  rw [cert246Data.signedEncode]
  by_cases h : negative ≤ positive
  · have hbool : Nat.ble negative positive = true := Nat.ble_eq.mpr h
    rw [hbool]
    simp [signedValue, signedSign_eq_mod, signedMagnitude_eq_div, Nat.shiftLeft_eq]
    omega
  · have hbool : Nat.ble negative positive = false :=
      Bool.eq_false_of_not_eq_true fun htrue ↦ h (Nat.ble_eq.mp htrue)
    rw [hbool]
    simp [signedValue, signedSign_eq_mod, signedMagnitude_eq_div, Nat.shiftLeft_eq]
    omega

/-- A first-order two-lane scan represents the corresponding signed integer sum. -/
theorem signedRec_sound (positive : ℕ → Bool) (term : ℕ → ℕ) :
    ∀ count cursor initialPositive initialNegative,
      signedValue
          (Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ)
            (fun _ positiveLane negativeLane ↦
              cert246Data.signedEncode positiveLane negativeLane)
            (fun _ inductionHypothesis cursor' positiveLane negativeLane ↦
              Bool.rec
                (inductionHypothesis cursor'.succ positiveLane
                  (negativeLane + term cursor'))
                (inductionHypothesis cursor'.succ
                  (positiveLane + term cursor') negativeLane)
                (positive cursor'))
            count cursor initialPositive initialNegative) =
        (initialPositive : ℤ) - initialNegative +
          ∑ offset ∈ Finset.range count,
            if positive (cursor + offset) = true then (term (cursor + offset) : ℤ)
            else -(term (cursor + offset) : ℤ) := by
  intro count
  induction count with
  | zero =>
      intro cursor initialPositive initialNegative
      rw [Nat.rec_zero, signedValue_encode]
      simp
  | succ count inductionHypothesis =>
      intro cursor initialPositive initialNegative
      dsimp only
      rw [sum_range_head
        (fun index ↦ if positive index = true then (term index : ℤ) else -(term index : ℤ))
        cursor count]
      rcases hpositive : positive cursor with _ | _ <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;>
          rw [inductionHypothesis] <;> push_cast <;> ring

/-- A successful first-order Boolean scan certifies every index in its interval. -/
theorem boolRec_sound (check : ℕ → Bool) : ∀ count cursor,
    Nat.rec (motive := fun _ ↦ ℕ → Bool)
        (fun _ ↦ true)
        (fun _ inductionHypothesis index ↦
          Bool.rec false (inductionHypothesis index.succ) (check index))
        count cursor = true →
      ∀ index, cursor ≤ index → index < cursor + count → check index = true := by
  intro count
  induction count with
  | zero =>
      intro cursor _ index _ hupper
      omega
  | succ count inductionHypothesis =>
      intro cursor hscan index hlower hupper
      dsimp only at hscan
      rcases hcheck : check cursor with _ | _
      · simp [hcheck] at hscan
      · rw [hcheck] at hscan
        rcases Nat.eq_or_lt_of_le hlower with rfl | hlower
        · exact hcheck
        · exact inductionHypothesis cursor.succ hscan index (by omega) (by omega)

/-- Multiplying one packed signed value by a natural respects its sign and magnitude. -/
theorem signedScaleTerm (value factor : ℕ) :
    (if cert246Data.signedSign value = 0 then
        (cert246Data.signedMagnitude value * factor : ℤ)
      else -(cert246Data.signedMagnitude value * factor : ℤ)) =
      signedValue value * factor := by
  unfold signedValue
  split <;> ring

/-- Natural multiplication before casting gives the same signed scaling. -/
theorem signedScaleTermNat (value factor : ℕ) :
    (if cert246Data.signedSign value = 0 then
        ((cert246Data.signedMagnitude value * factor : ℕ) : ℤ)
      else -((cert246Data.signedMagnitude value * factor : ℕ) : ℤ)) =
      signedValue value * Int.ofNat factor := by
  push_cast
  exact signedScaleTerm value factor

/-- The equality of two packed sign bits determines the sign of their magnitude product. -/
theorem signedProductTerm (left right : ℕ) :
    (if cert246Data.signedSign left = cert246Data.signedSign right then
        (cert246Data.signedMagnitude left * cert246Data.signedMagnitude right : ℤ)
      else
        -(cert246Data.signedMagnitude left * cert246Data.signedMagnitude right : ℤ)) =
      signedValue left * signedValue right := by
  have hleft := signedSign_lt_two left
  have hright := signedSign_lt_two right
  interval_cases hleftSign : cert246Data.signedSign left <;>
    interval_cases hrightSign : cert246Data.signedSign right <;>
      simp [signedValue, hleftSign, hrightSign]

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Sparse.LhsSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/








/-! # Soundness of the first-order sparse LHS kernel -/


namespace PrimeGaps.Gap246

open Finset

/-- Integer coefficient represented by one position of the flattened LHS permutation. -/
noncomputable def lhsLabelValue
    (memberEnc labelEnc coefficientCs coefficientPmask coefficientWidth coefficientMask : ℕ)
    (coefficientTree : Lean.RArray ℕ) (position : ℕ) : ℤ :=
  let label := cert246Data.lhsMember memberEnc position
  let labelField := cert246Data.labelField labelEnc label
  let magnitude := cert246Data.treeAt coefficientCs coefficientPmask coefficientWidth
    coefficientMask coefficientTree label
  if cert246Data.labelSign labelField = 0 then magnitude else -magnitude

/-- Mathematical integer sum represented by one raw LHS transform. -/
noncomputable def lhsTransformSpec
    (memberEnc labelEnc groupEnc coefficientCs coefficientPmask coefficientWidth coefficientMask
      pairCs pairPmask pairWidth pairMask outWidth : ℕ)
    (coefficientTree pairTree : Lean.RArray ℕ) (group target : ℕ) : ℤ :=
  let groupField := cert246Data.groupField groupEnc group
  ∑ offset ∈ Finset.range (cert246Data.groupSize groupField),
    lhsLabelValue memberEnc labelEnc coefficientCs coefficientPmask coefficientWidth
        coefficientMask coefficientTree (cert246Data.groupStart groupField + offset) *
      cert246Data.lhsMomentTop pairCs pairPmask pairWidth pairMask outWidth pairTree target
        (cert246Data.labelSignature (cert246Data.labelField labelEnc
          (cert246Data.lhsMember memberEnc
            (cert246Data.groupStart groupField + offset))))

/-- The raw two-lane LHS transform denotes its integer finite sum. -/
theorem lhsTransformValue_sound
    (memberEnc labelEnc groupEnc coefficientCs coefficientPmask coefficientWidth coefficientMask
      pairCs pairPmask pairWidth pairMask outWidth : ℕ)
    (coefficientTree pairTree : Lean.RArray ℕ) (group target : ℕ) :
    signedValue
        (cert246Data.lhsTransformValue memberEnc labelEnc groupEnc coefficientCs
          coefficientPmask coefficientWidth coefficientMask pairCs pairPmask pairWidth pairMask
          outWidth coefficientTree pairTree group target) =
      lhsTransformSpec memberEnc labelEnc groupEnc coefficientCs coefficientPmask coefficientWidth
        coefficientMask pairCs pairPmask pairWidth pairMask outWidth coefficientTree pairTree group
        target := by
  unfold cert246Data.lhsTransformValue lhsTransformSpec
  let groupField := cert246Data.groupField groupEnc group
  let positive : ℕ → Bool := fun cursor ↦
    Nat.beq (cert246Data.labelSign
      (cert246Data.labelField labelEnc (cert246Data.lhsMember memberEnc cursor))) 0
  let term : ℕ → ℕ := fun cursor ↦
    cert246Data.treeAt coefficientCs coefficientPmask coefficientWidth coefficientMask
        coefficientTree (cert246Data.lhsMember memberEnc cursor) *
      cert246Data.lhsMomentTop pairCs pairPmask pairWidth pairMask outWidth pairTree target
        (cert246Data.labelSignature
          (cert246Data.labelField labelEnc (cert246Data.lhsMember memberEnc cursor)))
  simp only [Nat.add_eq, Nat.mul_eq]
  rw [signedRec_sound positive term]
  simp only [Int.ofNat_zero, sub_self, zero_add]
  apply Finset.sum_congr rfl
  intro offset _
  unfold positive term lhsLabelValue
  simp only [Nat.beq_eq]
  split <;> push_cast <;> ring

/-- A successful raw transform-range check yields every stored equality in that range. -/
theorem lhsTransformCheck_sound
    {transformCs transformPmask transformWidth transformMask memberEnc labelEnc groupEnc keyEnc
      coefficientCs coefficientPmask coefficientWidth coefficientMask pairCs pairPmask pairWidth
      pairMask outWidth lower upper : ℕ}
    {transformTree coefficientTree pairTree : Lean.RArray ℕ}
    (hcheck : cert246Data.lhsTransformCheck transformCs transformPmask transformWidth
      transformMask memberEnc labelEnc groupEnc keyEnc coefficientCs coefficientPmask
      coefficientWidth coefficientMask pairCs pairPmask pairWidth pairMask outWidth transformTree
      coefficientTree pairTree lower upper = true) :
    ∀ entry, lower ≤ entry → entry < upper →
      cert246Data.treeAt transformCs transformPmask transformWidth transformMask transformTree
          entry =
        let key := cert246Data.keyField keyEnc entry
        cert246Data.lhsTransformValue memberEnc labelEnc groupEnc coefficientCs coefficientPmask
          coefficientWidth coefficientMask pairCs pairPmask pairWidth pairMask outWidth
          coefficientTree pairTree (cert246Data.keyGroup key)
          (cert246Data.keyTarget key) := by
  intro entry hlower hupper
  unfold cert246Data.lhsTransformCheck at hcheck
  have hentry := boolRec_sound
    (fun entry ↦
      let key := cert246Data.keyField keyEnc entry
      Nat.beq
        (cert246Data.treeAt transformCs transformPmask transformWidth transformMask
          transformTree entry)
        (cert246Data.lhsTransformValue memberEnc labelEnc groupEnc coefficientCs
          coefficientPmask coefficientWidth coefficientMask pairCs pairPmask pairWidth pairMask
          outWidth coefficientTree pairTree (cert246Data.keyGroup key)
          (cert246Data.keyTarget key)))
    (upper - lower) lower hcheck entry hlower (by omega)
  simpa only [Nat.beq_eq] using hentry

/-- A successful ranged packed-key check bounds every entry in that range. -/
theorem lhsKeysRangeCheck_sound
    {groupCount signatureCount keyEnc lower upper : ℕ}
    (hcheck : cert246Data.lhsKeysRangeCheck groupCount signatureCount keyEnc lower upper = true) :
    ∀ entry, lower ≤ entry → entry < upper →
      let field := cert246Data.keyField keyEnc entry
      cert246Data.keyGroup field < groupCount ∧
        cert246Data.keyTarget field < signatureCount := by
  intro entry hlower hupper
  unfold cert246Data.lhsKeysRangeCheck at hcheck
  have h := boolRec_sound
    (fun entry ↦
      let field := cert246Data.keyField keyEnc entry
      Bool.and' (Nat.blt (cert246Data.keyGroup field) groupCount)
        (Nat.blt (cert246Data.keyTarget field) signatureCount))
    (upper - lower) lower hcheck entry (by omega) (by omega)
  simpa only [Bool.and'_eq_and, Bool.and_eq_true, Nat.blt_eq] using h

/-- A successful ranged sparse-location check decodes every group row in that range. -/
theorem lhsLocationIndexRangeCheck_sound
    {signatureCount entryCount locationCs locationPmask keyEnc lower upper : ℕ}
    {locationTree : Lean.RArray ℕ}
    (hcheck : cert246Data.lhsLocationIndexRangeCheck signatureCount entryCount
      locationCs locationPmask keyEnc locationTree lower upper = true) :
    ∀ group, lower ≤ group → group < upper → ∀ target < signatureCount,
      let location := cert246Data.treeAt locationCs locationPmask 16 65535 locationTree
        (group * signatureCount + target)
      location = 0 ∨
        (0 < location ∧ location ≤ entryCount ∧
          cert246Data.keyGroup
              (cert246Data.keyField keyEnc (location - 1)) = group ∧
            cert246Data.keyTarget
              (cert246Data.keyField keyEnc (location - 1)) = target) := by
  intro group hlower hupper target htarget
  unfold cert246Data.lhsLocationIndexRangeCheck at hcheck
  have hgroupCheck := boolRec_sound
    (fun group ↦
      Nat.rec (motive := fun _ ↦ ℕ → Bool)
        (fun _ ↦ true)
        (fun _ targetHypothesis target ↦
          let location := cert246Data.treeAt locationCs locationPmask 16 65535 locationTree
            (group * signatureCount + target)
          let key := cert246Data.keyField keyEnc (location - 1)
          let valid := Bool.rec
            (Bool.and' (Nat.ble location entryCount)
              (Bool.and' (Nat.beq (cert246Data.keyGroup key) group)
                (Nat.beq (cert246Data.keyTarget key) target)))
            true (Nat.beq location 0)
          Bool.rec false (targetHypothesis target.succ) valid)
        signatureCount 0)
    (upper - lower) lower hcheck group (by omega) (by omega)
  have hentry := boolRec_sound
    (fun target ↦
      let location := cert246Data.treeAt locationCs locationPmask 16 65535 locationTree
        (group * signatureCount + target)
      let key := cert246Data.keyField keyEnc (location - 1)
      Bool.rec
        (Bool.and' (Nat.ble location entryCount)
          (Bool.and' (Nat.beq (cert246Data.keyGroup key) group)
            (Nat.beq (cert246Data.keyTarget key) target)))
        true (Nat.beq location 0))
    signatureCount 0 hgroupCheck target (by omega) (by omega)
  let location := cert246Data.treeAt locationCs locationPmask 16 65535 locationTree
    (group * signatureCount + target)
  by_cases hzero : location = 0
  · exact Or.inl hzero
  · have hfalse : Nat.beq location 0 = false :=
      Bool.eq_false_of_not_eq_true fun h ↦ hzero (Nat.beq_eq.mp h)
    change Bool.rec
      (Bool.and' (Nat.ble location entryCount)
        (Bool.and' (Nat.beq (cert246Data.keyGroup
            (cert246Data.keyField keyEnc (location - 1))) group)
          (Nat.beq (cert246Data.keyTarget
            (cert246Data.keyField keyEnc (location - 1))) target)))
      true (Nat.beq location 0) = true at hentry
    rw [hfalse] at hentry
    exact Or.inr ⟨Nat.pos_of_ne_zero hzero, by
      simpa only [Bool.and'_eq_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] using hentry⟩

/-- A successful pair-support check makes every smaller-side transform location positive. -/
theorem lhsSupportPairCheck_sound
    {signatureCount memberEnc labelEnc groupEnc locationCs locationPmask left right : ℕ}
    {locationTree : Lean.RArray ℕ}
    (hcheck : cert246Data.lhsSupportPairCheck signatureCount memberEnc labelEnc groupEnc
      locationCs locationPmask locationTree left right = true) :
    let leftField := cert246Data.groupField groupEnc left
    let rightField := cert246Data.groupField groupEnc right
    let useLeft := Nat.ble (cert246Data.groupSize leftField)
      (cert246Data.groupSize rightField)
    let sourceField : ℕ := Bool.rec rightField leftField useLeft
    let transformGroup : ℕ := Bool.rec left right useLeft
    ∀ offset < cert246Data.groupSize sourceField,
      let label := cert246Data.lhsMember memberEnc
        (cert246Data.groupStart sourceField + offset)
      let target := cert246Data.labelSignature (cert246Data.labelField labelEnc label)
      0 < cert246Data.treeAt locationCs locationPmask 16 65535 locationTree
        (transformGroup * signatureCount + target) := by
  dsimp only
  intro offset hoffset
  let leftField := cert246Data.groupField groupEnc left
  let rightField := cert246Data.groupField groupEnc right
  let useLeft := Nat.ble (cert246Data.groupSize leftField)
    (cert246Data.groupSize rightField)
  let sourceField : ℕ := Bool.rec rightField leftField useLeft
  let transformGroup : ℕ := Bool.rec left right useLeft
  have hoffset' : offset < cert246Data.groupSize sourceField := by
    simpa only [leftField, rightField, useLeft, sourceField] using hoffset
  have hscan :
      Nat.rec (motive := fun _ ↦ ℕ → Bool)
          (fun _ ↦ true)
          (fun _ inductionHypothesis cursor ↦
            let label := cert246Data.lhsMember memberEnc cursor
            let target := cert246Data.labelSignature (cert246Data.labelField labelEnc label)
            Bool.rec false (inductionHypothesis cursor.succ)
              (Nat.blt 0 (cert246Data.treeAt locationCs locationPmask 16 65535 locationTree
                (transformGroup * signatureCount + target))))
          (cert246Data.groupSize sourceField)
          (cert246Data.groupStart sourceField) = true := by
    simpa only [cert246Data.lhsSupportPairCheck, leftField, rightField, useLeft,
      sourceField, transformGroup, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] using hcheck
  have h := boolRec_sound
    (fun cursor ↦
      let label := cert246Data.lhsMember memberEnc cursor
      let target := cert246Data.labelSignature (cert246Data.labelField labelEnc label)
      Nat.blt 0 (cert246Data.treeAt locationCs locationPmask 16 65535 locationTree
        (transformGroup * signatureCount + target)))
    (cert246Data.groupSize sourceField)
    (cert246Data.groupStart sourceField) hscan
    (cert246Data.groupStart sourceField + offset)
    (by omega) (by omega)
  simpa only [Nat.blt_eq, leftField, rightField, useLeft, sourceField,
    transformGroup] using h

/-- A successful row-support check covers every contraction query in that upper row. -/
theorem lhsSupportRowCheck_sound
    {groupCount signatureCount memberEnc labelEnc groupEnc locationCs locationPmask : ℕ}
    {locationTree : Lean.RArray ℕ} {left : ℕ}
    (hcheck : cert246Data.lhsSupportRowCheck groupCount signatureCount memberEnc labelEnc groupEnc
      locationCs locationPmask locationTree left = true) :
    ∀ right, left ≤ right → right < groupCount →
      let leftField := cert246Data.groupField groupEnc left
      let rightField := cert246Data.groupField groupEnc right
      let useLeft := Nat.ble (cert246Data.groupSize leftField)
        (cert246Data.groupSize rightField)
      let sourceField : ℕ := Bool.rec rightField leftField useLeft
      let transformGroup : ℕ := Bool.rec left right useLeft
      ∀ offset < cert246Data.groupSize sourceField,
        let label := cert246Data.lhsMember memberEnc
          (cert246Data.groupStart sourceField + offset)
        let target := cert246Data.labelSignature (cert246Data.labelField labelEnc label)
        0 < cert246Data.treeAt locationCs locationPmask 16 65535 locationTree
          (transformGroup * signatureCount + target) := by
  intro right hright hrightBound
  unfold cert246Data.lhsSupportRowCheck at hcheck
  have hpair := boolRec_sound
    (fun right ↦ cert246Data.lhsSupportPairCheck signatureCount memberEnc labelEnc groupEnc
      locationCs locationPmask locationTree left right)
    (groupCount - left) left hcheck right hright (by omega)
  exact lhsSupportPairCheck_sound hpair

/-- A successful scalar-row check identifies every entry in that row. -/
theorem lhsScalarRowCheck_sound
    {dimension epsilonDenominator degreeBound scalarDimension scalarCs scalarPmask scalarWidth
      scalarMask d : ℕ} {scalarTree : Lean.RArray ℕ}
    (hcheck : cert246Data.lhsScalarRowCheck dimension epsilonDenominator degreeBound
      scalarDimension scalarCs scalarPmask scalarWidth scalarMask scalarTree d = true) :
    d ≤ dimension → ∀ aSum < scalarDimension, aSum ≤ d →
      cert246Data.treeAt scalarCs scalarPmask scalarWidth scalarMask scalarTree
          (d * scalarDimension + aSum) =
        cert246Data.lhsScalarFormula dimension epsilonDenominator degreeBound d aSum := by
  intro hd aSum ha haD
  unfold cert246Data.lhsScalarRowCheck at hcheck
  have h := boolRec_sound
    (fun aSum ↦ Nat.beq
      (cert246Data.treeAt scalarCs scalarPmask scalarWidth scalarMask scalarTree
        (d * scalarDimension + aSum))
      (Bool.rec 0 (cert246Data.lhsScalarFormula dimension epsilonDenominator degreeBound d aSum)
        (Bool.and' (Nat.ble d dimension) (Nat.ble aSum d))))
    scalarDimension 0 hcheck aSum (by omega) (by omega)
  have hvalid : Bool.and' (Nat.ble d dimension) (Nat.ble aSum d) = true := by
    simp only [Bool.and'_eq_and, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨hd, haD⟩
  rw [hvalid] at h
  simpa only [Nat.beq_eq] using h

private theorem lhsLabelProductTerm
    (memberEnc labelEnc coefficientCs coefficientPmask coefficientWidth coefficientMask : ℕ)
    (coefficientTree : Lean.RArray ℕ) (position transform : ℕ) :
    let label := cert246Data.lhsMember memberEnc position
    let labelField := cert246Data.labelField labelEnc label
    let magnitude := cert246Data.treeAt coefficientCs coefficientPmask coefficientWidth
      coefficientMask coefficientTree label
    (if cert246Data.labelSign labelField = cert246Data.signedSign transform then
        (magnitude * cert246Data.signedMagnitude transform : ℤ)
      else -(magnitude * cert246Data.signedMagnitude transform : ℤ)) =
      lhsLabelValue memberEnc labelEnc coefficientCs coefficientPmask coefficientWidth
        coefficientMask coefficientTree position * signedValue transform := by
  dsimp only
  have hlabel := labelSign_lt_two (cert246Data.labelField labelEnc
    (cert246Data.lhsMember memberEnc position))
  have htransform := signedSign_lt_two transform
  interval_cases hlabelSign : cert246Data.labelSign
      (cert246Data.labelField labelEnc (cert246Data.lhsMember memberEnc position)) <;>
    interval_cases htransformSign : cert246Data.signedSign transform <;>
      simp [lhsLabelValue, signedValue, hlabelSign, htransformSign]

/-- Mathematical integer sum represented by one raw LHS group contraction. -/
noncomputable def lhsContractionSpec
    (signatureCount memberEnc labelEnc groupEnc locationCs locationPmask transformCs
      transformPmask transformWidth transformMask coefficientCs coefficientPmask coefficientWidth
      coefficientMask : ℕ)
    (locationTree transformTree coefficientTree : Lean.RArray ℕ) (left right : ℕ) : ℤ :=
  let leftField := cert246Data.groupField groupEnc left
  let rightField := cert246Data.groupField groupEnc right
  let useLeft := Nat.ble (cert246Data.groupSize leftField)
    (cert246Data.groupSize rightField)
  let sourceField : ℕ := Bool.rec rightField leftField useLeft
  let transformGroup : ℕ := Bool.rec left right useLeft
  ∑ offset ∈ Finset.range (cert246Data.groupSize sourceField),
    let position := cert246Data.groupStart sourceField + offset
    let label := cert246Data.lhsMember memberEnc position
    let labelField := cert246Data.labelField labelEnc label
    lhsLabelValue memberEnc labelEnc coefficientCs coefficientPmask coefficientWidth
        coefficientMask coefficientTree position *
      signedValue (cert246Data.lhsTransformAt signatureCount locationCs locationPmask transformCs
        transformPmask transformWidth transformMask locationTree transformTree transformGroup
        (cert246Data.labelSignature labelField))

/-- The raw two-lane LHS contraction denotes its integer finite sum. -/
theorem lhsContractionValue_sound
    (signatureCount memberEnc labelEnc groupEnc locationCs locationPmask transformCs
      transformPmask transformWidth transformMask coefficientCs coefficientPmask coefficientWidth
      coefficientMask : ℕ)
    (locationTree transformTree coefficientTree : Lean.RArray ℕ) (left right : ℕ) :
    signedValue
        (cert246Data.lhsContractionValue signatureCount memberEnc labelEnc groupEnc locationCs
          locationPmask transformCs transformPmask transformWidth transformMask coefficientCs
          coefficientPmask coefficientWidth coefficientMask locationTree transformTree
          coefficientTree left right) =
      lhsContractionSpec signatureCount memberEnc labelEnc groupEnc locationCs locationPmask
        transformCs transformPmask transformWidth transformMask coefficientCs coefficientPmask
        coefficientWidth coefficientMask locationTree transformTree coefficientTree left right := by
  unfold cert246Data.lhsContractionValue lhsContractionSpec
  let leftField := cert246Data.groupField groupEnc left
  let rightField := cert246Data.groupField groupEnc right
  let useLeft := Nat.ble (cert246Data.groupSize leftField)
    (cert246Data.groupSize rightField)
  let sourceField : ℕ := Bool.rec rightField leftField useLeft
  let transformGroup : ℕ := Bool.rec left right useLeft
  let transform : ℕ → ℕ := fun cursor ↦
    let label := cert246Data.lhsMember memberEnc cursor
    cert246Data.lhsTransformAt signatureCount locationCs locationPmask transformCs
      transformPmask transformWidth transformMask locationTree transformTree transformGroup
      (cert246Data.labelSignature (cert246Data.labelField labelEnc label))
  let positive : ℕ → Bool := fun cursor ↦
    Nat.beq
      (cert246Data.labelSign
        (cert246Data.labelField labelEnc (cert246Data.lhsMember memberEnc cursor)))
      (cert246Data.signedSign (transform cursor))
  let term : ℕ → ℕ := fun cursor ↦
    cert246Data.treeAt coefficientCs coefficientPmask coefficientWidth coefficientMask
        coefficientTree (cert246Data.lhsMember memberEnc cursor) *
      cert246Data.signedMagnitude (transform cursor)
  simp only [Nat.add_eq, Nat.mul_eq]
  rw [signedRec_sound positive term]
  simp only [Int.ofNat_zero, sub_self, zero_add]
  apply Finset.sum_congr rfl
  intro offset _
  unfold positive term transform
  simp only [Nat.beq_eq]
  exact lhsLabelProductTerm memberEnc labelEnc coefficientCs coefficientPmask coefficientWidth
    coefficientMask coefficientTree (cert246Data.groupStart sourceField + offset) _

/-- Mathematical integer sum represented by one raw LHS row. -/
noncomputable def lhsRowSpec
    (groupCount signatureCount scalarDimension memberEnc labelEnc groupEnc locationCs locationPmask
      transformCs transformPmask transformWidth transformMask coefficientCs coefficientPmask
      coefficientWidth coefficientMask scalarCs scalarPmask scalarWidth scalarMask : ℕ)
    (locationTree transformTree coefficientTree scalarTree : Lean.RArray ℕ)
    (left : ℕ) : ℤ :=
  let leftField := cert246Data.groupField groupEnc left
  ∑ offset ∈ Finset.range (groupCount - left),
    let right := left + offset
    let rightField := cert246Data.groupField groupEnc right
    let d := cert246Data.groupLowDegree leftField + cert246Data.groupLowDegree rightField +
      cert246Data.groupHighDegree leftField + cert246Data.groupHighDegree rightField
    let aSum := cert246Data.groupLowDegree leftField + cert246Data.groupLowDegree rightField
    let scalar := cert246Data.treeAt scalarCs scalarPmask scalarWidth scalarMask scalarTree
      (d * scalarDimension + aSum)
    let factor := Bool.rec scalar (2 * scalar) (Nat.blt left right)
    factor * lhsContractionSpec signatureCount memberEnc labelEnc groupEnc locationCs locationPmask
      transformCs transformPmask transformWidth transformMask coefficientCs coefficientPmask
      coefficientWidth coefficientMask locationTree transformTree coefficientTree left right

/-- The raw two-lane LHS row denotes its integer finite sum. -/
theorem lhsRowValue_sound
    (groupCount signatureCount scalarDimension memberEnc labelEnc groupEnc locationCs locationPmask
      transformCs transformPmask transformWidth transformMask coefficientCs coefficientPmask
      coefficientWidth coefficientMask scalarCs scalarPmask scalarWidth scalarMask : ℕ)
    (locationTree transformTree coefficientTree scalarTree : Lean.RArray ℕ) (left : ℕ) :
    signedValue
        (cert246Data.lhsRowValue groupCount signatureCount scalarDimension memberEnc labelEnc
          groupEnc locationCs locationPmask transformCs transformPmask transformWidth transformMask
          coefficientCs coefficientPmask coefficientWidth coefficientMask scalarCs scalarPmask
          scalarWidth scalarMask locationTree transformTree coefficientTree scalarTree left) =
      lhsRowSpec groupCount signatureCount scalarDimension memberEnc labelEnc groupEnc locationCs
        locationPmask transformCs transformPmask transformWidth transformMask coefficientCs
        coefficientPmask coefficientWidth coefficientMask scalarCs scalarPmask scalarWidth
        scalarMask locationTree transformTree coefficientTree scalarTree left := by
  unfold cert246Data.lhsRowValue lhsRowSpec
  let leftField := cert246Data.groupField groupEnc left
  let contraction : ℕ → ℕ := fun right ↦
    cert246Data.lhsContractionValue signatureCount memberEnc labelEnc groupEnc locationCs
      locationPmask transformCs transformPmask transformWidth transformMask coefficientCs
      coefficientPmask coefficientWidth coefficientMask locationTree transformTree coefficientTree
      left right
  let factor : ℕ → ℕ := fun right ↦
    let rightField := cert246Data.groupField groupEnc right
    let d := cert246Data.groupLowDegree leftField + cert246Data.groupLowDegree rightField +
      cert246Data.groupHighDegree leftField + cert246Data.groupHighDegree rightField
    let aSum := cert246Data.groupLowDegree leftField + cert246Data.groupLowDegree rightField
    let scalar := cert246Data.treeAt scalarCs scalarPmask scalarWidth scalarMask scalarTree
      (d * scalarDimension + aSum)
    Bool.rec scalar (2 * scalar) (Nat.blt left right)
  let positive : ℕ → Bool := fun right ↦
    Nat.beq (cert246Data.signedSign (contraction right)) 0
  let term : ℕ → ℕ := fun right ↦
    factor right * cert246Data.signedMagnitude (contraction right)
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  rw [signedRec_sound positive term]
  simp only [Int.ofNat_zero, sub_self, zero_add]
  apply Finset.sum_congr rfl
  intro offset _
  unfold positive term
  simp only [Nat.beq_eq]
  let value := contraction (left + offset)
  have hterm :
      (if cert246Data.signedSign value = 0 then
          ((factor (left + offset) * cert246Data.signedMagnitude value : ℕ) : ℤ)
        else -((factor (left + offset) * cert246Data.signedMagnitude value : ℕ) : ℤ)) =
        Int.ofNat (factor (left + offset)) * signedValue value :=
    calc
      _ = if cert246Data.signedSign value = 0 then
            ((cert246Data.signedMagnitude value * factor (left + offset) : ℕ) : ℤ)
          else
            -((cert246Data.signedMagnitude value * factor (left + offset) : ℕ) : ℤ) := by
        split <;> rw [Nat.mul_comm]
      _ = signedValue value * Int.ofNat (factor (left + offset)) :=
        signedScaleTermNat value (factor (left + offset))
      _ = _ := by ring
  rw [hterm]
  have hcontraction := lhsContractionValue_sound signatureCount memberEnc labelEnc groupEnc
    locationCs locationPmask transformCs transformPmask transformWidth transformMask coefficientCs
    coefficientPmask coefficientWidth coefficientMask locationTree transformTree coefficientTree
    left (left + offset)
  change signedValue value = _ at hcontraction
  rw [hcontraction]
  unfold factor
  rcases hfactor : Nat.blt left (left + offset) with _ | _ <;> norm_num [leftField]

private theorem lhsRowCheck_entry
    {groupCount signatureCount scalarDimension memberEnc labelEnc groupEnc locationCs locationPmask
      transformCs transformPmask transformWidth transformMask rowCs rowPmask rowWidth rowMask
      coefficientCs coefficientPmask coefficientWidth coefficientMask scalarCs scalarPmask
      scalarWidth scalarMask lower upper : ℕ}
    {locationTree transformTree rowTree coefficientTree scalarTree : Lean.RArray ℕ}
    (hcheck : cert246Data.lhsRowCheck groupCount signatureCount scalarDimension memberEnc
      labelEnc groupEnc locationCs locationPmask transformCs transformPmask transformWidth
      transformMask rowCs rowPmask rowWidth rowMask coefficientCs coefficientPmask coefficientWidth
      coefficientMask scalarCs scalarPmask scalarWidth scalarMask locationTree transformTree rowTree
      coefficientTree scalarTree lower upper = true) :
    ∀ left, lower ≤ left → left < upper →
      ((Nat.beq (cert246Data.treeAt rowCs rowPmask rowWidth rowMask rowTree left)
            (cert246Data.lhsRowValue groupCount signatureCount scalarDimension memberEnc labelEnc
              groupEnc locationCs locationPmask transformCs transformPmask transformWidth
              transformMask coefficientCs coefficientPmask coefficientWidth coefficientMask
              scalarCs scalarPmask scalarWidth scalarMask locationTree transformTree coefficientTree
              scalarTree left))
          && (cert246Data.lhsSupportRowCheck groupCount signatureCount memberEnc labelEnc groupEnc
            locationCs locationPmask locationTree left)) = true := by
  intro left hlower hupper
  unfold cert246Data.lhsRowCheck at hcheck
  exact boolRec_sound
    (fun left ↦ (Nat.beq (cert246Data.treeAt rowCs rowPmask rowWidth rowMask rowTree left)
        (cert246Data.lhsRowValue groupCount signatureCount scalarDimension memberEnc labelEnc
          groupEnc locationCs locationPmask transformCs transformPmask transformWidth transformMask
          coefficientCs coefficientPmask coefficientWidth coefficientMask scalarCs scalarPmask
          scalarWidth scalarMask locationTree transformTree coefficientTree scalarTree left))
      && (cert246Data.lhsSupportRowCheck groupCount signatureCount memberEnc labelEnc groupEnc
        locationCs locationPmask locationTree left))
    (upper - lower) lower hcheck left hlower (by omega)

/-- A successful raw row-range check yields every stored equality in that range. -/
theorem lhsRowCheck_sound
    {groupCount signatureCount scalarDimension memberEnc labelEnc groupEnc locationCs locationPmask
      transformCs transformPmask transformWidth transformMask rowCs rowPmask rowWidth rowMask
      coefficientCs coefficientPmask coefficientWidth coefficientMask scalarCs scalarPmask
      scalarWidth scalarMask lower upper : ℕ}
    {locationTree transformTree rowTree coefficientTree scalarTree : Lean.RArray ℕ}
    (hcheck : cert246Data.lhsRowCheck groupCount signatureCount scalarDimension memberEnc
      labelEnc groupEnc locationCs locationPmask transformCs transformPmask transformWidth
      transformMask rowCs rowPmask rowWidth rowMask coefficientCs coefficientPmask coefficientWidth
      coefficientMask scalarCs scalarPmask scalarWidth scalarMask locationTree transformTree rowTree
      coefficientTree scalarTree lower upper = true) :
    ∀ left, lower ≤ left → left < upper →
      cert246Data.treeAt rowCs rowPmask rowWidth rowMask rowTree left =
        cert246Data.lhsRowValue groupCount signatureCount scalarDimension memberEnc labelEnc
          groupEnc locationCs locationPmask transformCs transformPmask transformWidth transformMask
          coefficientCs coefficientPmask coefficientWidth coefficientMask scalarCs scalarPmask
          scalarWidth scalarMask locationTree transformTree coefficientTree scalarTree left :=
  fun left hlower hupper ↦
    Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (lhsRowCheck_entry hcheck left hlower hupper)).1

/-- A successful raw row-range check also validates every sparse query made by those rows. -/
theorem lhsRowCheck_support_sound
    {groupCount signatureCount scalarDimension memberEnc labelEnc groupEnc locationCs locationPmask
      transformCs transformPmask transformWidth transformMask rowCs rowPmask rowWidth rowMask
      coefficientCs coefficientPmask coefficientWidth coefficientMask scalarCs scalarPmask
      scalarWidth scalarMask lower upper : ℕ}
    {locationTree transformTree rowTree coefficientTree scalarTree : Lean.RArray ℕ}
    (hcheck : cert246Data.lhsRowCheck groupCount signatureCount scalarDimension memberEnc
      labelEnc groupEnc locationCs locationPmask transformCs transformPmask transformWidth
      transformMask rowCs rowPmask rowWidth rowMask coefficientCs coefficientPmask coefficientWidth
      coefficientMask scalarCs scalarPmask scalarWidth scalarMask locationTree transformTree rowTree
      coefficientTree scalarTree lower upper = true) :
    ∀ left, lower ≤ left → left < upper →
      cert246Data.lhsSupportRowCheck groupCount signatureCount memberEnc labelEnc groupEnc
        locationCs locationPmask locationTree left = true := fun left hlower hupper ↦
  (Bool.and_eq_true_iff.mp (lhsRowCheck_entry hcheck left hlower hupper)).2

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.LHS.HighLevel -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/







/-! # Mathematical interface to the packed sparse LHS data -/

set_option maxRecDepth 100000


namespace PrimeGaps.Gap246

/-- The consecutive partition of basis labels into fixed-degree classes. -/
noncomputable def certLhsPartition : LhsDegreePartition 1295 138 :=
  {
    group := fun group ↦
      let field := cert246Data.groupField cert246Data.lhsGroupEnc group
      {
        start := cert246Data.groupStart field
        size := cert246Data.groupSize field
        distinguishedDegree := cert246Data.groupLowDegree field
        signatureDegree := cert246Data.groupHighDegree field
      }
    memberIndex := fun position ↦
      ⟨cert246Data.lhsMember cert246Data.lhsMemberEnc position % 1295, by omega⟩
    locateGroup := fun label ↦
      let field := cert246Data.inverseField cert246Data.lhsInverseEnc label
      ⟨cert246Data.inverseGroup field % 138, by omega⟩
    locateOffset := fun label ↦
      cert246Data.inverseOffset
        (cert246Data.inverseField cert246Data.lhsInverseEnc label)
  }

/-- Every packed LHS group lies inside the flattened member permutation. -/
theorem certLhsPartition_bound : ∀ group,
    (certLhsPartition.group group).start + (certLhsPartition.group group).size ≤ 1295 := by
  decide +kernel

/-- Every flattened LHS member is an in-range basis label. -/
theorem certLhsMembers_lt : ∀ position < 1295,
    cert246Data.lhsMember cert246Data.lhsMemberEnc position < 1295 := by
  decide +kernel

/-- The generated LHS degree classes form a degree-preserving permutation of the basis. -/
theorem certLhsPartition_valid : certLhsPartition.Valid preEpsWitnessInt := by
  have hkey : ∀ group (offset : Fin (certLhsPartition.group group).size),
      let member := certLhsPartition.member certLhsPartition_bound group offset
      certLabelA member = (certLhsPartition.group group).distinguishedDegree ∧
        cert246Data.labelDegree (certLabelField member) =
          (certLhsPartition.group group).signatureDegree := by
    decide +kernel
  refine { bound := ?_, locateOffset_lt := ?_, right_inv := ?_, left_inv := ?_, key := ?_ }
  · exact certLhsPartition_bound
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro group offset
    have h := hkey group offset
    dsimp only at h
    refine ⟨h.1, ?_⟩
    let member := certLhsPartition.member certLhsPartition_bound group offset
    change (certSig (cert246Data.labelSignature (certLabelField member))).sum = _
    calc
      (certSig (cert246Data.labelSignature (certLabelField member))).sum =
          cert246Data.labelDegree (certLabelField member) := by
        rw [certSig_sum]
        simpa only [certLabelField] using (certLabels member member.isLt).2.1.symm
      _ = (certLhsPartition.group group).signatureDegree := h.2

/-- Each LHS group's two recorded degree coordinates fit the certificate degree bound. -/
theorem certLhsGroupDegree_bound : ∀ group < 138,
    let field := cert246Data.groupField cert246Data.lhsGroupEnc group
    cert246Data.groupLowDegree field + cert246Data.groupHighDegree field ≤ 25 := by
  decide +kernel

/-- One externally stored sparse LHS-transform value. -/
noncomputable def certLhsTransformValue (entry : Fin 5533) : ℤ :=
  signedValue (cert246Data.treeAt 7 127 320 (2 ^ 320 - 1)
    cert246Data.lhsTransformT entry)

/-- Sparse locations and keys for the LHS transform. -/
noncomputable def certLhsTransformIndex : LhsSparseTransformIndex 138 272 5533 :=
  {
    location := fun group target ↦
      ⟨cert246Data.treeAt 12 4095 16 65535 cert246Data.lhsLocationT
        (group * 272 + target) % 5534, by omega⟩
    entryGroup := fun entry ↦
      ⟨cert246Data.keyGroup
        (cert246Data.keyField cert246Data.lhsKeyEnc entry) % 138, by omega⟩
    entryTarget := fun entry ↦
      ⟨cert246Data.keyTarget
        (cert246Data.keyField cert246Data.lhsKeyEnc entry) % 272, by omega⟩
  }

/-- Every nonzero sparse LHS location is bounded and decodes to its queried key. -/
theorem certLhsLocationIndex : ∀ group < 138, ∀ target < 272,
    let location := cert246Data.treeAt 12 4095 16 65535 cert246Data.lhsLocationT
      (group * 272 + target)
    location = 0 ∨
      (0 < location ∧ location ≤ 5533 ∧
        cert246Data.keyGroup
            (cert246Data.keyField cert246Data.lhsKeyEnc (location - 1)) = group ∧
          cert246Data.keyTarget
            (cert246Data.keyField cert246Data.lhsKeyEnc (location - 1)) = target) := by
  have hblocks : ∀ block : Fin 18, CertLhsLocationBlockCorrect block :=
    fun b => cert246Data.left_locations_checked b b.isLt
  intro group hgroup target htarget
  let block : Fin 18 := ⟨group / 8, by omega⟩
  apply lhsLocationIndexRangeCheck_sound (hblocks block) group
  · dsimp only [block]
    exact Nat.div_mul_le_self group 8
  · dsimp only [block]
    omega
  · exact htarget

/-- Every positive sparse LHS location points back to its group and target. -/
theorem certLhsTransformIndex_valid : certLhsTransformIndex.Valid := by
  refine { right_inv := ?_ }
  intro group target
  let location := cert246Data.treeAt 12 4095 16 65535 cert246Data.lhsLocationT
    (group * 272 + target)
  have hindex := certLhsLocationIndex group group.isLt target target.isLt
  change location = 0 ∨
    (0 < location ∧ location ≤ 5533 ∧
      cert246Data.keyGroup
          (cert246Data.keyField cert246Data.lhsKeyEnc (location - 1)) = group ∧
        cert246Data.keyTarget
          (cert246Data.keyField cert246Data.lhsKeyEnc (location - 1)) = target) at hindex
  change if h : location % 5534 = 0 then True else
    (⟨cert246Data.keyGroup
        (cert246Data.keyField cert246Data.lhsKeyEnc (location % 5534 - 1)) % 138,
        by omega⟩ : Fin 138) = group ∧
      (⟨cert246Data.keyTarget
        (cert246Data.keyField cert246Data.lhsKeyEnc (location % 5534 - 1)) % 272,
        by omega⟩ : Fin 272) = target
  rcases hindex with hzero | hpositive
  · simp only [hzero, Nat.zero_mod, ↓reduceDIte]
  · have hlt : location < 5534 := by omega
    have hmod : location % 5534 = location := Nat.mod_eq_of_lt hlt
    have hnonzero : location ≠ 0 := Nat.ne_of_gt hpositive.1
    simp only [hmod, hnonzero, ↓reduceDIte]
    apply And.intro <;> apply Fin.ext
    · change cert246Data.keyGroup
          (cert246Data.keyField cert246Data.lhsKeyEnc (location - 1)) % 138 = group
      rw [hpositive.2.2.1, Nat.mod_eq_of_lt group.isLt]
    · change cert246Data.keyTarget
          (cert246Data.keyField cert246Data.lhsKeyEnc (location - 1)) % 272 = target
      rw [hpositive.2.2.2, Nat.mod_eq_of_lt target.isLt]

/-- Every packed LHS transform key has in-range group and target components. -/
theorem certLhsKeys_bound : ∀ entry < 5533,
    let field := cert246Data.keyField cert246Data.lhsKeyEnc entry
    cert246Data.keyGroup field < 138 ∧ cert246Data.keyTarget field < 272 := by
  have hblocks : ∀ block : Fin 22, CertLhsKeysBlockCorrect block :=
    fun b => cert246Data.left_keys_checked b b.isLt
  intro entry hentry
  let block : Fin 22 := ⟨entry / 256, by omega⟩
  apply lhsKeysRangeCheck_sound (hblocks block) entry
  · dsimp only [block]
    exact Nat.div_mul_le_self entry 256
  · dsimp only [block]
    omega

/-- Every packed LHS location is zero or a valid one-based transform index. -/
theorem certLhsLocations_bound : ∀ group < 138, ∀ target < 272,
    cert246Data.treeAt 12 4095 16 65535 cert246Data.lhsLocationT
      (group * 272 + target) ≤ 5533 := by
  intro group hgroup target htarget
  rcases certLhsLocationIndex group hgroup target htarget with hzero | hpositive
  · rw [hzero]
    omega
  · exact hpositive.2.1

/-- Sparse LHS transform with direct evaluation outside its stored support. -/
noncomputable def certLhsTransform : Fin 138 → Fin 272 → ℤ :=
  preEpsWitnessInt.lhsSparseTransformGet certLhsPartition certLhsPartition_valid
    certLhsTransformValue certLhsTransformIndex

/-- One mathematical upper-triangular LHS degree row. -/
noncomputable def certLhsRow (group : Fin 138) : ℤ :=
  preEpsWitnessInt.lhsDegreeSymmetricRow certFactorTables certLhsPartition
    certLhsPartition_valid certLhsTransform group

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.LHS.ConcreteSound.Transform -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # Concrete soundness for the packed sparse LHS transform -/


namespace PrimeGaps.Gap246

open Finset

/-- The packed member at a valid group offset is the corresponding mathematical member. -/
theorem certLhsMember (group : Fin 138) (offset : Fin (certLhsPartition.group group).size) :
    certLhsPartition.member certLhsPartition_bound group offset =
      let position := (certLhsPartition.group group).start + offset
      ⟨cert246Data.lhsMember cert246Data.lhsMemberEnc position,
        certLhsMembers_lt position
          (lt_of_lt_of_le (Nat.add_lt_add_left offset.isLt _)
            (certLhsPartition_bound group))⟩ := by
  exact Fin.ext (Nat.mod_eq_of_lt (certLhsMembers_lt
    ((certLhsPartition.group group).start + offset)
    (lt_of_lt_of_le (Nat.add_lt_add_left offset.isLt _) (certLhsPartition_bound group))))

/-- The raw coefficient at a group offset is the coefficient in the mathematical certificate. -/
theorem certLhsLabelValue (group : Fin 138)
    (offset : Fin (certLhsPartition.group group).size) :
    lhsLabelValue cert246Data.lhsMemberEnc cert246Data.labelEnc 9 511 128
        (2 ^ 128 - 1) cert246Data.coeffMag
        ((certLhsPartition.group group).start + offset) =
      certLabelCoefficient
        (certLhsPartition.member certLhsPartition_bound group offset) := by
  rw [certLhsMember]
  unfold lhsLabelValue certLabelCoefficient certLabelField
  dsimp only
  have hsign := labelSign_lt_two (cert246Data.labelField cert246Data.labelEnc
    (cert246Data.lhsMember cert246Data.lhsMemberEnc
      ((certLhsPartition.group group).start + offset)))
  by_cases hzero : cert246Data.labelSign (cert246Data.labelField cert246Data.labelEnc
      (cert246Data.lhsMember cert246Data.lhsMemberEnc
        ((certLhsPartition.group group).start + offset))) = 0
  · rw [if_pos hzero, if_neg (by omega)]
  · have hone : cert246Data.labelSign (cert246Data.labelField cert246Data.labelEnc
        (cert246Data.lhsMember cert246Data.lhsMemberEnc
          ((certLhsPartition.group group).start + offset))) = 1 := by omega
    rw [if_neg hzero, if_pos hone]

/-- The raw high-lane lookup is the mathematical top moment lookup. -/
theorem certLhsMomentTop (target signature : Fin 272) :
    cert246Data.lhsMomentTop 7 127 512 (2 ^ 512 - 1) 256 cert246Data.pairT
        target signature =
      certPairValue (signaturePairIndex target signature) / 2 ^ 256 := by
  simp only [cert246Data.lhsMomentTop, certPairValue, signaturePairIndex_divNat,
    signaturePairIndex_modNat]
  exact Nat.shiftRight_eq_div_pow _ _

/-- Concrete direct LHS transform with no dependent certificate fields in its type. -/
noncomputable def certLhsDirectTransform (group : Fin 138) (target : Fin 272) : ℤ :=
  ∑ offset : Fin (certLhsPartition.group group).size,
    certLabelCoefficient (certLhsPartition.member certLhsPartition_bound group offset) *
      ((certPairValue (signaturePairIndex target
        (certLabelSignature
          (certLhsPartition.member certLhsPartition_bound group offset))) / 2 ^ 256 : ℕ) : ℤ)

/-- The mathematical specification of a raw transform is the direct sparse-transform sum. -/
theorem certLhsTransformSpec_eq (group : Fin 138) (target : Fin 272) :
    lhsTransformSpec cert246Data.lhsMemberEnc cert246Data.labelEnc
        cert246Data.lhsGroupEnc 9 511 128 (2 ^ 128 - 1) 7 127 512
        (2 ^ 512 - 1) 256 cert246Data.coeffMag cert246Data.pairT group target =
      certLhsDirectTransform group target := by
  change lhsTransformSpec cert246Data.lhsMemberEnc cert246Data.labelEnc
      cert246Data.lhsGroupEnc 9 511 128 (2 ^ 128 - 1) 7 127 512
        (2 ^ 512 - 1) 256 cert246Data.coeffMag cert246Data.pairT group target =
    ∑ offset : Fin (certLhsPartition.group group).size,
      certLabelCoefficient
          (certLhsPartition.member certLhsPartition_bound group offset) *
        ((certPairValue (signaturePairIndex target
          (certLabelSignature
            (certLhsPartition.member certLhsPartition_bound group offset))) / 2 ^ 256 : ℕ) : ℤ)
  unfold lhsTransformSpec
  change (∑ offset ∈ Finset.range (certLhsPartition.group group).size,
      lhsLabelValue cert246Data.lhsMemberEnc cert246Data.labelEnc 9 511 128
          (2 ^ 128 - 1) cert246Data.coeffMag
          ((certLhsPartition.group group).start + offset) *
        cert246Data.lhsMomentTop 7 127 512 (2 ^ 512 - 1) 256 cert246Data.pairT
          target (cert246Data.labelSignature (cert246Data.labelField cert246Data.labelEnc
            (cert246Data.lhsMember cert246Data.lhsMemberEnc
              ((certLhsPartition.group group).start + offset)))) = _)
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro offset _
  rw [certLhsLabelValue group offset]
  have hsignature : cert246Data.labelSignature (cert246Data.labelField cert246Data.labelEnc
      (cert246Data.lhsMember cert246Data.lhsMemberEnc
        ((certLhsPartition.group group).start + offset))) =
      (certLabelSignature
        (certLhsPartition.member certLhsPartition_bound group offset)).val := by
    rw [certLhsMember]
    rfl
  rw [hsignature]
  rw [certLhsMomentTop]

/-- Pointwise raw equalities for all stored LHS transform entries. -/
def CertLhsTransformChecks : Prop :=
  ∀ entry < 5533,
    let key := cert246Data.keyField cert246Data.lhsKeyEnc entry
    cert246Data.treeAt 7 127 320 (2 ^ 320 - 1) cert246Data.lhsTransformT entry =
      cert246Data.lhsTransformValue cert246Data.lhsMemberEnc cert246Data.labelEnc
        cert246Data.lhsGroupEnc 9 511 128 (2 ^ 128 - 1) 7 127 512
        (2 ^ 512 - 1) 256 cert246Data.coeffMag cert246Data.pairT
        (cert246Data.keyGroup key) (cert246Data.keyTarget key)

/-- Raw transform checks certify every stored mathematical sparse-transform value. -/
theorem certLhsTransformValues_correct (hchecks : CertLhsTransformChecks) :
    ∀ entry, LhsSparseTransformValueCorrectAt preEpsWitnessInt certLhsPartition
      certLhsPartition_valid certLhsTransformValue certLhsTransformIndex entry := by
  intro entry
  let field := cert246Data.keyField cert246Data.lhsKeyEnc entry
  have hbound := certLhsKeys_bound entry entry.isLt
  let rawGroup : Fin 138 := ⟨cert246Data.keyGroup field, hbound.1⟩
  let rawTarget : Fin 272 := ⟨cert246Data.keyTarget field, hbound.2⟩
  let modGroup : Fin 138 := ⟨cert246Data.keyGroup field % 138, by omega⟩
  let modTarget : Fin 272 := ⟨cert246Data.keyTarget field % 272, by omega⟩
  change signedValue
      (cert246Data.treeAt 7 127 320 (2 ^ 320 - 1) cert246Data.lhsTransformT entry) =
    certLhsDirectTransform modGroup modTarget
  have hgroup : modGroup = rawGroup := by
    exact Fin.ext (Nat.mod_eq_of_lt hbound.1)
  have htarget : modTarget = rawTarget := by
    exact Fin.ext (Nat.mod_eq_of_lt hbound.2)
  rw [hgroup, htarget]
  rw [hchecks entry entry.isLt]
  rw [lhsTransformValue_sound]
  exact certLhsTransformSpec_eq rawGroup rawTarget

/-- All sparse LHS transform lookups are exact once the stored entries are checked. -/
theorem certLhsTransform_correct (hchecks : CertLhsTransformChecks) :
    ∀ group target, LhsDegreeTransformCorrectAt preEpsWitnessInt certLhsPartition
      certLhsPartition_valid certLhsTransform group target := by
  simpa only [certLhsTransform] using
    preEpsWitnessInt.lhsSparseTransformGet_correct certLhsPartition certLhsPartition_valid
      certLhsTransformValue certLhsTransformIndex certLhsTransformIndex_valid
      (certLhsTransformValues_correct hchecks)

/-- A positive raw location reads the same stored value as the mathematical sparse interface. -/
theorem certLhsTransformAt_eq (group target : ℕ) (hgroup : group < 138)
    (htarget : target < 272)
    (hpositive : 0 < cert246Data.treeAt 12 4095 16 65535 cert246Data.lhsLocationT
      (group * 272 + target)) :
    signedValue (cert246Data.lhsTransformAt 272 12 4095 7 127 320 (2 ^ 320 - 1)
      cert246Data.lhsLocationT cert246Data.lhsTransformT group target) =
      certLhsTransform ⟨group, hgroup⟩ ⟨target, htarget⟩ := by
  let location := cert246Data.treeAt 12 4095 16 65535 cert246Data.lhsLocationT
    (group * 272 + target)
  have hlocation : location < 5534 := by
    have := certLhsLocations_bound group hgroup target htarget
    omega
  have hne : location ≠ 0 := by omega
  unfold certLhsTransform PreEpsCertificateExplicitDagInt.lhsSparseTransformGet
  change signedValue (cert246Data.treeAt 7 127 320 (2 ^ 320 - 1)
      cert246Data.lhsTransformT (location - 1)) = _
  simp only [certLhsTransformIndex, Fin.val_mk, Nat.mod_eq_of_lt hlocation, hne,
    ↓reduceDIte, LhsSparseTransformIndex.entryOf, certLhsTransformValue, location]

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.LHS.ConcreteSound.Contraction -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/






/-! # Concrete soundness for packed sparse LHS contractions -/


namespace PrimeGaps.Gap246

open Finset

/-- One oriented smaller-side contraction in the concrete mathematical interface. -/
noncomputable def certLhsContractionSide (source transformGroup : Fin 138) : ℤ :=
  ∑ offset : Fin (certLhsPartition.group source).size,
    let member := certLhsPartition.member certLhsPartition_bound source offset
    certLabelCoefficient member * certLhsTransform transformGroup (certLabelSignature member)

/-- The raw oriented contraction is the corresponding mathematical finite sum. -/
theorem certLhsContractionSide_sound (source transformGroup : Fin 138)
    (hsupport : ∀ offset < (certLhsPartition.group source).size,
      let label := cert246Data.lhsMember cert246Data.lhsMemberEnc
        ((certLhsPartition.group source).start + offset)
      let target := cert246Data.labelSignature (cert246Data.labelField cert246Data.labelEnc label)
      0 < cert246Data.treeAt 12 4095 16 65535 cert246Data.lhsLocationT
        (transformGroup * 272 + target)) :
    (∑ offset ∈ Finset.range (certLhsPartition.group source).size,
      let position := (certLhsPartition.group source).start + offset
      let label := cert246Data.lhsMember cert246Data.lhsMemberEnc position
      let target := cert246Data.labelSignature (cert246Data.labelField cert246Data.labelEnc label)
      lhsLabelValue cert246Data.lhsMemberEnc cert246Data.labelEnc 9 511 128
          (2 ^ 128 - 1) cert246Data.coeffMag position *
        signedValue (cert246Data.lhsTransformAt 272 12 4095 7 127 320
          (2 ^ 320 - 1) cert246Data.lhsLocationT cert246Data.lhsTransformT
          transformGroup target)) = certLhsContractionSide source transformGroup := by
  unfold certLhsContractionSide
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro offset _
  dsimp only
  rw [certLhsLabelValue source offset]
  let member := certLhsPartition.member certLhsPartition_bound source offset
  let rawTarget := cert246Data.labelSignature (cert246Data.labelField cert246Data.labelEnc
    (cert246Data.lhsMember cert246Data.lhsMemberEnc
      ((certLhsPartition.group source).start + offset)))
  have htarget : rawTarget < 272 := by
    let position := (certLhsPartition.group source).start + offset
    have hposition : position < 1295 :=
      lt_of_lt_of_le (Nat.add_lt_add_left offset.isLt _) (certLhsPartition_bound source)
    exact (certLabels _ (certLhsMembers_lt position hposition)).1
  have hpositive : 0 < cert246Data.treeAt 12 4095 16 65535
      cert246Data.lhsLocationT (transformGroup * 272 + rawTarget) :=
    hsupport offset offset.isLt
  rw [certLhsTransformAt_eq transformGroup rawTarget transformGroup.isLt htarget hpositive]
  have hsignature : (⟨rawTarget, htarget⟩ : Fin 272) = certLabelSignature member := by
    apply Fin.ext
    unfold rawTarget member certLabelSignature certLabelField
    rw [certLhsMember]
  rw [hsignature]

/-- Concrete smaller-side contraction, stated without dependent certificate fields. -/
noncomputable def certLhsContraction (left right : Fin 138) : ℤ :=
  Bool.rec (certLhsContractionSide right left) (certLhsContractionSide left right)
    (Nat.ble (certLhsPartition.group left).size (certLhsPartition.group right).size)

/-- The concrete contraction is the abstract certificate contraction. -/
theorem certLhsContraction_eq (left right : Fin 138) :
    certLhsContraction left right =
      preEpsWitnessInt.lhsDegreeContraction certLhsPartition certLhsPartition_valid
        certLhsTransform left right := by
  unfold certLhsContraction PreEpsCertificateExplicitDagInt.lhsDegreeContraction
  by_cases hsize : (certLhsPartition.group left).size ≤
      (certLhsPartition.group right).size
  · rw [if_pos hsize, show Nat.ble (certLhsPartition.group left).size
      (certLhsPartition.group right).size = true from Nat.ble_eq.mpr hsize]
    rfl
  · have hble : Nat.ble (certLhsPartition.group left).size
        (certLhsPartition.group right).size = false :=
      Bool.eq_false_of_not_eq_true fun htrue ↦ hsize (Nat.ble_eq.mp htrue)
    rw [if_neg hsize, hble]
    rfl

/-- Raw contraction soundness from pointwise positivity of all queried sparse locations. -/
theorem certLhsContractionSpec_eq_of_support (left right : Fin 138)
    (hqueries :
      let leftField := cert246Data.groupField cert246Data.lhsGroupEnc left
      let rightField := cert246Data.groupField cert246Data.lhsGroupEnc right
      let useLeft := Nat.ble (cert246Data.groupSize leftField)
        (cert246Data.groupSize rightField)
      let sourceField : ℕ := Bool.rec rightField leftField useLeft
      let transformGroup : ℕ := Bool.rec left right useLeft
      ∀ offset < cert246Data.groupSize sourceField,
        let label := cert246Data.lhsMember cert246Data.lhsMemberEnc
          (cert246Data.groupStart sourceField + offset)
        let target := cert246Data.labelSignature (cert246Data.labelField cert246Data.labelEnc label)
        0 < cert246Data.treeAt 12 4095 16 65535 cert246Data.lhsLocationT
          (transformGroup * 272 + target)) :
    lhsContractionSpec 272 cert246Data.lhsMemberEnc cert246Data.labelEnc
        cert246Data.lhsGroupEnc 12 4095 7 127 320 (2 ^ 320 - 1) 9 511 128
        (2 ^ 128 - 1) cert246Data.lhsLocationT cert246Data.lhsTransformT
        cert246Data.coeffMag left right =
      certLhsContraction left right := by
  rcases hble : Nat.ble
      (cert246Data.groupSize
        (cert246Data.groupField cert246Data.lhsGroupEnc left))
      (cert246Data.groupSize
        (cert246Data.groupField cert246Data.lhsGroupEnc right)) with _ | _
  · have hside := certLhsContractionSide_sound right left (by
      simpa only [hble, certLhsPartition] using hqueries)
    simpa only [lhsContractionSpec, certLhsContraction, certLhsPartition, hble] using hside
  · have hside := certLhsContractionSide_sound left right (by
      simpa only [hble, certLhsPartition] using hqueries)
    simpa only [lhsContractionSpec, certLhsContraction, certLhsPartition, hble] using hside

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.LHS.ConcreteSound.Scalar -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/






/-! # Concrete soundness for the packed sparse LHS scalar table -/


namespace PrimeGaps.Gap246

open Finset

/-- Every stored LHS scalar is its direct enlarged-simplex arithmetic value. -/
theorem certLhsScalar_correct (d aSum : ℕ) (hd : d ≤ 50) (haSum : aSum ≤ d) :
    cert246Data.treeAt 6 63 1024 cert246Data.lhsScalarMask cert246Data.lhsScalarT
        (d * 51 + aSum) = certFactorTables.iScalar d aSum := by
  have hrow : cert246Data.lhsScalarRowCheck 50 25 25 51 6 63 1024
      cert246Data.lhsScalarMask cert246Data.lhsScalarT d = true := by
    exact cert246Data.lhs_scalar_rows_50 d hd
  rw [lhsScalarRowCheck_sound hrow hd aSum (by omega) haSum]
  simp only [cert246Data.lhsScalarFormula, factorialFold_eq_factorial,
    descFactorialFold_eq_descFactorial, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.pow_eq]
  rfl

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.LHS.ConcreteSound.Rows -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Concrete soundness for packed sparse LHS rows -/


namespace PrimeGaps.Gap246

open Finset

/-- One concrete pair of LHS degree groups. -/
noncomputable def certLhsPair (left right : Fin 138) : ℤ :=
  let leftGroup := certLhsPartition.group left
  let rightGroup := certLhsPartition.group right
  certFactorTables.iScalar
      (leftGroup.distinguishedDegree + rightGroup.distinguishedDegree +
        leftGroup.signatureDegree + rightGroup.signatureDegree)
      (leftGroup.distinguishedDegree + rightGroup.distinguishedDegree) *
    certLhsContraction left right

/-- The concrete LHS group pair is the corresponding abstract group pair. -/
theorem certLhsPair_eq (left right : Fin 138) :
    certLhsPair left right =
      preEpsWitnessInt.lhsDegreePair certFactorTables certLhsPartition
        certLhsPartition_valid certLhsTransform left right := by
  unfold certLhsPair PreEpsCertificateExplicitDagInt.lhsDegreePair
  rw [certLhsContraction_eq]
  simp only [Nat.add_assoc]

/-- A concrete LHS pair addressed by a natural group index, or zero out of range. -/
noncomputable def certLhsPairNat (left : Fin 138) (right : ℕ) : ℤ :=
  if hright : right < 138 then certLhsPair left ⟨right, hright⟩ else 0

/-- An in-range natural group index reads the corresponding concrete pair. -/
theorem certLhsPairNat_eq (left : Fin 138) (right : ℕ) (hright : right < 138) :
    certLhsPairNat left right = certLhsPair left ⟨right, hright⟩ := by
  simp only [certLhsPairNat, dif_pos hright]

/-- Concrete upper-triangular LHS row indexed by offsets from its diagonal. -/
noncomputable def certLhsDirectRow (left : Fin 138) : ℤ :=
  ∑ offset ∈ Finset.range (138 - left),
    if left.val < left.val + offset then
      2 * certLhsPairNat left (left + offset)
    else certLhsPairNat left (left + offset)

/-- The same concrete row written as a sum over all finite group indices. -/
noncomputable def certLhsFullRow (left : Fin 138) : ℤ :=
  ∑ right : Fin 138, if left < right then 2 * certLhsPair left right
    else if left = right then certLhsPair left right else 0

/-- The full concrete row is the standard abstract mathematical row. -/
theorem certLhsFullRow_eq (left : Fin 138) : certLhsFullRow left = certLhsRow left := by
  unfold certLhsFullRow certLhsRow PreEpsCertificateExplicitDagInt.lhsDegreeSymmetricRow
  apply Finset.sum_congr rfl
  intro right _
  rw [certLhsPair_eq]

/-- The full finite row is its natural-index range sum. -/
theorem certLhsFullRow_eq_range (left : Fin 138) :
    certLhsFullRow left =
      ∑ right ∈ Finset.range 138,
        if left.val < right then 2 * certLhsPairNat left right
        else if left.val = right then certLhsPairNat left right else 0 := by
  let f : ℕ → ℤ := fun right ↦
    if left.val < right then 2 * certLhsPairNat left right
    else if left.val = right then certLhsPairNat left right else 0
  change certLhsFullRow left = ∑ right ∈ Finset.range 138, f right
  calc
    certLhsFullRow left = ∑ right : Fin 138, f right.val := by
      unfold certLhsFullRow
      apply Finset.sum_congr rfl
      intro right _
      unfold f
      rw [certLhsPairNat_eq left right.val right.isLt]
      have hright : (⟨right.val, right.isLt⟩ : Fin 138) = right := Fin.ext rfl
      rw [hright]
      simp only [Fin.ext_iff]
      by_cases hlt : left < right
      · have hltNat : left.val < right.val := Fin.lt_def.mp hlt
        rw [if_pos hlt, if_pos hltNat]
      · have hltNat : ¬left.val < right.val :=
          fun h ↦ hlt (Fin.lt_def.mpr h)
        rw [if_neg hlt, if_neg hltNat]
    _ = ∑ right ∈ Finset.range 138, f right := Fin.sum_univ_eq_sum_range f 138

/-- The diagonal-offset row equals the same row over all finite group indices. -/
theorem certLhsDirectRow_eq_full (left : Fin 138) :
    certLhsDirectRow left = certLhsFullRow left := by
  rw [certLhsFullRow_eq_range]
  unfold certLhsDirectRow
  let f : ℕ → ℤ := fun right ↦
    if left.val < right then 2 * certLhsPairNat left right
    else if left.val = right then certLhsPairNat left right else 0
  change (∑ offset ∈ Finset.range (138 - left),
      if left.val < left.val + offset then 2 * certLhsPairNat left (left + offset)
      else certLhsPairNat left (left + offset)) = ∑ right ∈ Finset.range 138, f right
  have hsplit : (∑ right ∈ Finset.range 138, f right) =
      (∑ right ∈ Finset.range left, f right) +
        ∑ offset ∈ Finset.range (138 - left), f (left + offset) := by
    have h := Finset.sum_range_add f left (138 - left)
    rwa [Nat.add_sub_of_le (Nat.le_of_lt left.isLt)] at h
  rw [hsplit]
  have hbelow : (∑ right ∈ Finset.range left, f right) = 0 := by
    apply Finset.sum_eq_zero
    intro right hright
    have hlt := Finset.mem_range.mp hright
    simp only [f, not_lt.mpr (Nat.le_of_lt hlt), ne_of_gt hlt, if_false]
  rw [hbelow, zero_add]
  apply Finset.sum_congr rfl
  intro offset _
  unfold f
  by_cases hlt : left.val < left.val + offset
  · rw [if_pos hlt, if_pos hlt]
  · have heq : left.val = left.val + offset := by omega
    rw [if_neg hlt, if_neg hlt, if_pos heq]

/-- The offset-indexed concrete row is the standard mathematical symmetric row. -/
theorem certLhsDirectRow_eq (left : Fin 138) : certLhsDirectRow left = certLhsRow left :=
  (certLhsDirectRow_eq_full left).trans (certLhsFullRow_eq left)

/-- One raw LHS row specification is the concrete offset-indexed mathematical row. -/
theorem certLhsRowSpec_eq (left : Fin 138)
    (hsupport : cert246Data.lhsSupportRowCheck 138 272 cert246Data.lhsMemberEnc
      cert246Data.labelEnc cert246Data.lhsGroupEnc 12 4095
      cert246Data.lhsLocationT left = true) :
    lhsRowSpec 138 272 51 cert246Data.lhsMemberEnc cert246Data.labelEnc
        cert246Data.lhsGroupEnc 12 4095 7 127 320 (2 ^ 320 - 1) 9 511 128
        (2 ^ 128 - 1) 6 63 1024 cert246Data.lhsScalarMask
        cert246Data.lhsLocationT cert246Data.lhsTransformT cert246Data.coeffMag
        cert246Data.lhsScalarT left = certLhsDirectRow left := by
  unfold lhsRowSpec certLhsDirectRow
  apply Finset.sum_congr rfl
  intro offset hoffset
  have hoffsetLt := Finset.mem_range.mp hoffset
  let rightNat := left.val + offset
  have hright : rightNat < 138 := by
    dsimp only [rightNat]
    omega
  let right : Fin 138 := ⟨rightNat, hright⟩
  let leftField := cert246Data.groupField cert246Data.lhsGroupEnc left.val
  let rightField := cert246Data.groupField cert246Data.lhsGroupEnc rightNat
  let d := cert246Data.groupLowDegree leftField + cert246Data.groupLowDegree rightField +
    cert246Data.groupHighDegree leftField + cert246Data.groupHighDegree rightField
  let aSum := cert246Data.groupLowDegree leftField + cert246Data.groupLowDegree rightField
  have hleftDegree := certLhsGroupDegree_bound left left.isLt
  have hrightDegree := certLhsGroupDegree_bound right right.isLt
  have hleftDegreeRaw : cert246Data.groupLowDegree leftField +
      cert246Data.groupHighDegree leftField ≤ 25 := by
    simpa only [leftField] using hleftDegree
  have hrightDegreeRaw : cert246Data.groupLowDegree rightField +
      cert246Data.groupHighDegree rightField ≤ 25 := by
    simpa only [rightField, right, Fin.val_mk] using hrightDegree
  have hd : d ≤ 50 := by
    dsimp only [d]
    omega
  have haSum : aSum ≤ d := by
    dsimp only [aSum, d]
    omega
  have hleftRight : left.val ≤ right.val := by
    dsimp only [right]
    omega
  have hqueries := lhsSupportRowCheck_sound hsupport right hleftRight right.isLt
  rw [certLhsPairNat_eq left rightNat hright]
  change Bool.rec
      (cert246Data.treeAt 6 63 1024 cert246Data.lhsScalarMask
        cert246Data.lhsScalarT (d * 51 + aSum) : ℤ)
      (2 * (cert246Data.treeAt 6 63 1024 cert246Data.lhsScalarMask
        cert246Data.lhsScalarT (d * 51 + aSum) : ℤ))
      (Nat.blt left.val rightNat) *
        lhsContractionSpec 272 cert246Data.lhsMemberEnc cert246Data.labelEnc
          cert246Data.lhsGroupEnc 12 4095 7 127 320 (2 ^ 320 - 1) 9 511 128
          (2 ^ 128 - 1) cert246Data.lhsLocationT cert246Data.lhsTransformT
          cert246Data.coeffMag left.val rightNat =
    if left.val < rightNat then 2 * certLhsPair left right
    else certLhsPair left right
  rw [certLhsScalar_correct d aSum hd haSum]
  rw [certLhsContractionSpec_eq_of_support left right hqueries]
  unfold certLhsPair
  change Bool.rec (certFactorTables.iScalar d aSum : ℤ)
      (2 * (certFactorTables.iScalar d aSum : ℤ)) (Nat.blt left.val rightNat) *
        certLhsContraction left right =
      if left.val < rightNat then
        2 * ((certFactorTables.iScalar d aSum : ℤ) * certLhsContraction left right)
      else (certFactorTables.iScalar d aSum : ℤ) * certLhsContraction left right
  by_cases hlt : left.val < rightNat
  · have hblt : Nat.blt left.val rightNat = true := Nat.blt_eq.mpr hlt
    simp only [hblt, hlt, if_true]
    ring
  · have hblt : Nat.blt left.val rightNat = false :=
      Bool.eq_false_of_not_eq_true fun htrue ↦ hlt (Nat.blt_eq.mp htrue)
    simp only [hblt, hlt, if_false]

/-- One complete raw LHS row check implies equality with the mathematical row. -/
theorem certLhsRowCheck_correct (left : Fin 138)
    (hcheck : cert246Data.lhsRowCheck 138 272 51 cert246Data.lhsMemberEnc
      cert246Data.labelEnc cert246Data.lhsGroupEnc 12 4095 7 127 320
      (2 ^ 320 - 1) 5 31 1088 (2 ^ 1088 - 1) 9 511 128 (2 ^ 128 - 1)
      6 63 1024 cert246Data.lhsScalarMask cert246Data.lhsLocationT
      cert246Data.lhsTransformT cert246Data.lhsRowT cert246Data.coeffMag
      cert246Data.lhsScalarT left (left + 1) = true) :
    certLhsStoredRow left = certLhsRow left := by
  have hstored := lhsRowCheck_sound hcheck left (by omega) (by omega)
  have hsupport := lhsRowCheck_support_sound hcheck left (by omega) (by omega)
  unfold certLhsStoredRow
  rw [hstored]
  rw [lhsRowValue_sound]
  rw [certLhsRowSpec_eq left hsupport]
  exact certLhsDirectRow_eq left

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.LHS.Assembly.Transform -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/






/-! # Assembly of the complete packed sparse LHS transform -/


namespace PrimeGaps.Gap246

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 3000 in
/-- Every stored sparse-transform entry passes its direct numerical check. -/
theorem certLhsTransformChecks_complete : CertLhsTransformChecks := by
  have hblocks : ∀ block : Fin 173, CertLhsTransformBlockCorrect block :=
    fun b => cert246Data.left_transforms_checked b b.isLt
  intro entry hentry
  let block : Fin 173 := ⟨entry / 32, by
    apply Nat.div_lt_of_lt_mul
    exact lt_of_lt_of_le hentry (by norm_num)⟩
  have hraw := hblocks block
  unfold CertLhsTransformBlockCorrect at hraw
  apply lhsTransformCheck_sound hraw entry
  · dsimp only [block]
    exact Nat.div_mul_le_self entry 32
  · have hmod := Nat.mod_lt entry (by norm_num : 0 < 32)
    have hdecompose := Nat.mod_add_div' entry 32
    have hstop : entry < (entry / 32 + 1) * 32 := by omega
    dsimp only [block]
    exact lt_min hentry hstop

/-- Every lookup in the complete checked sparse LHS transform is mathematically exact. -/
theorem certLhsTransform_complete : ∀ group target,
    LhsDegreeTransformCorrectAt preEpsWitnessInt certLhsPartition
      certLhsPartition_valid certLhsTransform group target :=
  certLhsTransform_correct certLhsTransformChecks_complete

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.LHS.Assembly.RowsComplete -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # Completion of the packed sparse LHS rows -/


namespace PrimeGaps.Gap246

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 3000 in
/-- Every stored LHS row equals its mathematical upper-triangular degree row. -/
theorem certLhsRows_complete : ∀ row : Fin 138, certLhsStoredRow row = certLhsRow row := by
  have hrows : ∀ row : Fin 138, CertLhsRowCorrect row :=
    fun b => cert246Data.left_rows_checked b b.isLt
  intro row
  exact certLhsRowCheck_correct row (hrows row)

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.LHS.Assembly.RowSum -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Sum of the complete packed sparse LHS rows -/


namespace PrimeGaps.Gap246

/-- The checked LHS rows cover the complete symmetric LHS quadratic form. -/
theorem certLhsRowSum :
    (∑ row : Fin 138, certLhsRow row) =
      preEpsWitnessInt.lhsPairWithTablesSumSymmetric certFactorTables := by
  simpa only [certLhsRow] using
    preEpsWitnessInt.sum_lhsDegreeSymmetricRow certFactorTables certLhsPartition
      certLhsPartition_valid certLhsTransform certLhsTransform_complete preMomentTop_comm

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.LHS.Assembly.StoredRowSum -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Sum of the stored packed sparse LHS rows -/


namespace PrimeGaps.Gap246

/-- The stored LHS row totals sum to the complete symmetric LHS quadratic form. -/
theorem certLhsStoredRowSum :
    (∑ row : Fin 138, certLhsStoredRow row) =
      preEpsWitnessInt.lhsPairWithTablesSumSymmetric certFactorTables := by
  simpa only [certLhsRows_complete] using certLhsRowSum

end PrimeGaps.Gap246
end

open PrimeGaps PrimeGaps.Gap246
theorem solution :
    (∑ row : Fin 138, certLhsStoredRow row) =
      ∑ i, ∑ j, preEpsWitnessInt.lhsPairTerm i j := by
  rw [certLhsStoredRowSum]
  exact preEpsWitnessInt.lhsPairWithTablesSumSymmetric_eq certFactorTables
    certFactorTables_correct preMomentTop_comm
