-- Prove2me | solution 1 for cert246Data.right_stored_sum
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:28:27.574358+00:00
-- url     : https://prove2.me/submissions/8d767f97-a7e2-414b-99ff-58343214a394

import Definitions.hex_62.hex_a3.Def_PG246_QuadraticForms
import Definitions.hex_6b.hex_e3.Def_PG246_RightSparse
import Theorems.hex_3f.hex_7a.Thm_cert246Data_shared_checks
import Theorems.hex_f8.hex_07.Thm_cert246Data_right_weight_balance
import Theorems.hex_77.hex_10.Thm_cert246Data_right_keys_checked
import Theorems.hex_cd.hex_9e.Thm_cert246Data_right_locations_checked
import Theorems.hex_57.hex_0c.Thm_cert246Data_right_signatures_checked
import Theorems.hex_c1.hex_84.Thm_cert246Data_right_transforms_checked
import Theorems.hex_f8.hex_35.Thm_cert246Data_right_rows_checked
import Theorems.hex_80.hex_a1.Thm_cert246Data_right_sources_checked
import Theorems.hex_a7.hex_fa.Thm_cert246Data_right_radial_checked
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Data.List.Indexes
import Mathlib.Data.Nat.Digits.Lemmas

set_option maxHeartbeats 850000
set_option exponentiation.threshold 3000
set_option maxRecDepth 8192
namespace PrimeGaps.Gap246
theorem prePairValue_comm_rhs6 (left right : Fin 272) :
    preEpsWitnessInt.pairValue (signaturePairIndex left right) =
      preEpsWitnessInt.pairValue (signaturePairIndex right left) := by
  simp only [preEpsWitnessInt, certPairValue, signaturePairIndex_divNat,
    signaturePairIndex_modNat, triIdx_comm]

/-- The high packed moment lane is symmetric by its triangular storage. -/
theorem preMomentTop_comm_rhs6 (left right : Fin 272) :
    preEpsWitnessInt.momentTop left right = preEpsWitnessInt.momentTop right left := by
  simp only [PreEpsCertificateExplicitDagInt.momentTop, prePairValue_comm_rhs6]

/-- The low packed moment lane is symmetric by its triangular storage. -/
theorem preMomentPred_comm_rhs6 (left right : Fin 272) :
    preEpsWitnessInt.momentPred left right = preEpsWitnessInt.momentPred right left := by
  simp only [PreEpsCertificateExplicitDagInt.momentPred, prePairValue_comm_rhs6]

end PrimeGaps.Gap246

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

theorem signedSign_eq_mod_rhs6 (value : ℕ) :
    cert246Data.signedSign value = value % 2 := by
  unfold cert246Data.signedSign
  convert Nat.and_two_pow_sub_one_eq_mod value 1 using 1
  all_goals norm_num

/-- The stored sign bit is a single bit. -/
theorem signedSign_lt_two_rhs6 (value : ℕ) : cert246Data.signedSign value < 2 := by
  rw [signedSign_eq_mod_rhs6]
  exact Nat.mod_lt _ (by norm_num)

private theorem signedMagnitude_eq_div_rhs6 (value : ℕ) :
    cert246Data.signedMagnitude value = value / 2 := by
  unfold cert246Data.signedMagnitude
  convert Nat.shiftRight_eq_div_pow value 1 using 1
  all_goals norm_num

/-- Normalizing two natural lanes represents their integer difference. -/
theorem signedValue_encode_rhs6 (positive negative : ℕ) :
    signedValue (cert246Data.signedEncode positive negative) =
      (positive : ℤ) - negative := by
  rw [cert246Data.signedEncode]
  by_cases h : negative ≤ positive
  · have hbool : Nat.ble negative positive = true := Nat.ble_eq.mpr h
    rw [hbool]
    simp [signedValue, signedSign_eq_mod_rhs6, signedMagnitude_eq_div_rhs6, Nat.shiftLeft_eq]
    omega
  · have hbool : Nat.ble negative positive = false :=
      Bool.eq_false_of_not_eq_true fun htrue ↦ h (Nat.ble_eq.mp htrue)
    rw [hbool]
    simp [signedValue, signedSign_eq_mod_rhs6, signedMagnitude_eq_div_rhs6, Nat.shiftLeft_eq]
    omega

/-- A first-order two-lane scan represents the corresponding signed integer sum. -/
theorem signedRec_sound_rhs6 (positive : ℕ → Bool) (term : ℕ → ℕ) :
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
      rw [Nat.rec_zero, signedValue_encode_rhs6]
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
theorem boolRec_sound_rhs6 (check : ℕ → Bool) : ∀ count cursor,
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
theorem signedScaleTerm_rhs6 (value factor : ℕ) :
    (if cert246Data.signedSign value = 0 then
        (cert246Data.signedMagnitude value * factor : ℤ)
      else -(cert246Data.signedMagnitude value * factor : ℤ)) =
      signedValue value * factor := by
  unfold signedValue
  split <;> ring

/-- Natural multiplication before casting gives the same signed scaling. -/
theorem signedScaleTermNat_rhs6 (value factor : ℕ) :
    (if cert246Data.signedSign value = 0 then
        ((cert246Data.signedMagnitude value * factor : ℕ) : ℤ)
      else -((cert246Data.signedMagnitude value * factor : ℕ) : ℤ)) =
      signedValue value * Int.ofNat factor := by
  push_cast
  exact signedScaleTerm_rhs6 value factor

/-- The equality of two packed sign bits determines the sign of their magnitude product. -/
theorem signedProductTerm_rhs6 (left right : ℕ) :
    (if cert246Data.signedSign left = cert246Data.signedSign right then
        (cert246Data.signedMagnitude left * cert246Data.signedMagnitude right : ℤ)
      else
        -(cert246Data.signedMagnitude left * cert246Data.signedMagnitude right : ℤ)) =
      signedValue left * signedValue right := by
  have hleft := signedSign_lt_two_rhs6 left
  have hright := signedSign_lt_two_rhs6 right
  interval_cases hleftSign : cert246Data.signedSign left <;>
    interval_cases hrightSign : cert246Data.signedSign right <;>
      simp [signedValue, hleftSign, hrightSign]

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Sparse.RhsIndexSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # Soundness of sparse RHS index checks -/


namespace PrimeGaps.Gap246

/-- A successful ranged packed-key check bounds every RHS entry in that range. -/
theorem rhsKeysRangeCheck_sound
    {groupCount signatureCount keyEnc lower upper : ℕ}
    (hcheck : cert246Data.rhsKeysRangeCheck groupCount signatureCount keyEnc lower upper = true) :
    ∀ entry, lower ≤ entry → entry < upper →
      let field := cert246Data.keyField keyEnc entry
      cert246Data.keyGroup field < groupCount ∧
        cert246Data.keyTarget field < signatureCount := by
  intro entry hlower hupper
  unfold cert246Data.rhsKeysRangeCheck at hcheck
  have h := boolRec_sound_rhs6
    (fun entry ↦
      let field := cert246Data.keyField keyEnc entry
      Bool.and' (Nat.blt (cert246Data.keyGroup field) groupCount)
        (Nat.blt (cert246Data.keyTarget field) signatureCount))
    (upper - lower) lower hcheck entry (by omega) (by omega)
  simpa only [Bool.and'_eq_and, Bool.and_eq_true, Nat.blt_eq] using h

/-- A successful ranged signature check bounds every decoded RHS feature signature in that
range. -/
theorem rhsFeatureSignatureRangeCheck_sound
    {signatureCount featureEnc lower upper : ℕ}
    (hcheck : cert246Data.rhsFeatureSignatureRangeCheck signatureCount featureEnc lower upper =
      true) :
    ∀ feature, lower ≤ feature → feature < upper →
      cert246Data.rhsFeatureSignature
        (cert246Data.rhsFeatureField featureEnc feature) < signatureCount := by
  intro feature hlower hupper
  unfold cert246Data.rhsFeatureSignatureRangeCheck at hcheck
  have h := boolRec_sound_rhs6
    (fun feature ↦ Nat.blt
      (cert246Data.rhsFeatureSignature (cert246Data.rhsFeatureField featureEnc feature))
      signatureCount)
    (upper - lower) lower hcheck feature (by omega) (by omega)
  exact Nat.blt_eq.mp h

/-- A successful ranged sparse-location check decodes every RHS group row in that range. -/
theorem rhsLocationIndexRangeCheck_sound
    {signatureCount entryCount locationCs locationPmask keyEnc lower upper : ℕ}
    {locationTree : Lean.RArray ℕ}
    (hcheck : cert246Data.rhsLocationIndexRangeCheck signatureCount entryCount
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
  unfold cert246Data.rhsLocationIndexRangeCheck at hcheck
  have hgroupCheck := boolRec_sound_rhs6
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
  have hentry := boolRec_sound_rhs6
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

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.RHS.HighLevel -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/







/-! # Mathematical interface to the packed sparse RHS data -/

set_option maxRecDepth 100000


namespace PrimeGaps.Gap246

/-- One packed RHS marginal feature. -/
noncomputable def certRhsFeature (index : Fin 1504) : RhsMarginalFeature 272 :=
  let field := cert246Data.rhsFeatureField cert246Data.rhsFeatureEnc index
  {
    signature := ⟨cert246Data.rhsFeatureSignature field % 272, by omega⟩
    residualDegree := cert246Data.rhsFeatureResidual field
    radialDegree := cert246Data.rhsFeatureRadial field
    weight := signedValue (cert246Data.treeAt 8 255 256 (2 ^ 256 - 1)
      cert246Data.rhsWeightT index)
  }

/-- Consecutive RHS groups with fixed residual and radial degrees. -/
noncomputable def certRhsPartition : RhsDegreePartition 1504 172 :=
  {
    group := fun group ↦
      let field := cert246Data.groupField cert246Data.rhsGroupEnc group
      {
        start := cert246Data.groupStart field
        size := cert246Data.groupSize field
        residualDegree := cert246Data.groupLowDegree field
        radialDegree := cert246Data.groupHighDegree field
      }
    locateGroup := fun feature ↦
      let field := cert246Data.inverseField cert246Data.rhsInverseEnc feature
      ⟨cert246Data.inverseGroup field % 172, by omega⟩
    locateOffset := fun feature ↦
      cert246Data.inverseOffset
        (cert246Data.inverseField cert246Data.rhsInverseEnc feature)
  }

/-- The generated RHS groups enumerate all features with their recorded degree keys. -/
theorem certRhsPartition_valid : certRhsPartition.Valid certRhsFeature := by
  refine { bound := ?_, locateOffset_lt := ?_, right_inv := ?_, left_inv := ?_, key := ?_ } <;>
    decide +kernel

/-- Every packed RHS group lies inside the flattened feature array. -/
theorem certRhsPartition_bound : ∀ group,
    (certRhsPartition.group group).start + (certRhsPartition.group group).size ≤ 1504 :=
  certRhsPartition_valid.bound

/-- Each RHS group's residual-plus-radial degree is at most one above the degree bound. -/
theorem certRhsGroupDegree_bound : ∀ group < 172,
    let field := cert246Data.groupField cert246Data.rhsGroupEnc group
    cert246Data.groupLowDegree field + cert246Data.groupHighDegree field ≤ 26 := by
  decide +kernel

/-- Packed location of the marginal feature representing one label-and-erasure transition. -/
noncomputable abbrev certRhsLocations : Fin 1295 → Fin 26 → Fin 1504 := fun label exponent ↦
  ⟨cert246Data.treeAt 10 1023 16 65535 cert246Data.rhsSourceLocationT
    (label * 26 + exponent) % 1504, by omega⟩

/-- One externally stored sparse RHS-transform value. -/
noncomputable def certRhsTransformValue (entry : Fin 6057) : ℤ :=
  signedValue (cert246Data.treeAt 7 127 384 (2 ^ 384 - 1)
    cert246Data.rhsTransformT entry)

/-- Sparse locations and keys for the RHS transform. -/
noncomputable def certRhsTransformIndex : LhsSparseTransformIndex 172 272 6057 :=
  {
    location := fun group target ↦
      ⟨cert246Data.treeAt 12 4095 16 65535 cert246Data.rhsLocationT
        (group * 272 + target) % 6058, by omega⟩
    entryGroup := fun entry ↦
      ⟨cert246Data.keyGroup
        (cert246Data.keyField cert246Data.rhsKeyEnc entry) % 172, by omega⟩
    entryTarget := fun entry ↦
      ⟨cert246Data.keyTarget
        (cert246Data.keyField cert246Data.rhsKeyEnc entry) % 272, by omega⟩
  }

/-- Every nonzero sparse RHS location is bounded and decodes to its queried key. -/
theorem certRhsLocationIndex : ∀ group < 172, ∀ target < 272,
    let location := cert246Data.treeAt 12 4095 16 65535 cert246Data.rhsLocationT
      (group * 272 + target)
    location = 0 ∨
      (0 < location ∧ location ≤ 6057 ∧
        cert246Data.keyGroup
            (cert246Data.keyField cert246Data.rhsKeyEnc (location - 1)) = group ∧
          cert246Data.keyTarget
            (cert246Data.keyField cert246Data.rhsKeyEnc (location - 1)) = target) := by
  have hblocks : ∀ block : Fin 22, CertRhsLocationBlockCorrect block :=
    fun b => cert246Data.right_locations_checked b b.isLt
  intro group hgroup target htarget
  let block : Fin 22 := ⟨group / 8, by omega⟩
  apply rhsLocationIndexRangeCheck_sound (hblocks block) group
  · dsimp only [block]
    exact Nat.div_mul_le_self group 8
  · dsimp only [block]
    omega
  · exact htarget

/-- Every positive sparse RHS location points back to its group and target. -/
theorem certRhsTransformIndex_valid : certRhsTransformIndex.Valid := by
  refine { right_inv := ?_ }
  intro group target
  let location := cert246Data.treeAt 12 4095 16 65535 cert246Data.rhsLocationT
    (group * 272 + target)
  have hindex := certRhsLocationIndex group group.isLt target target.isLt
  change location = 0 ∨
    (0 < location ∧ location ≤ 6057 ∧
      cert246Data.keyGroup
          (cert246Data.keyField cert246Data.rhsKeyEnc (location - 1)) = group ∧
        cert246Data.keyTarget
          (cert246Data.keyField cert246Data.rhsKeyEnc (location - 1)) = target) at hindex
  change if h : location % 6058 = 0 then True else
    (⟨cert246Data.keyGroup
        (cert246Data.keyField cert246Data.rhsKeyEnc (location % 6058 - 1)) % 172,
        by omega⟩ : Fin 172) = group ∧
      (⟨cert246Data.keyTarget
        (cert246Data.keyField cert246Data.rhsKeyEnc (location % 6058 - 1)) % 272,
        by omega⟩ : Fin 272) = target
  rcases hindex with hzero | hpositive
  · simp only [hzero, Nat.zero_mod, ↓reduceDIte]
  · have hlt : location < 6058 := by omega
    have hmod : location % 6058 = location := Nat.mod_eq_of_lt hlt
    have hnonzero : location ≠ 0 := Nat.ne_of_gt hpositive.1
    simp only [hmod, hnonzero, ↓reduceDIte]
    apply And.intro <;> apply Fin.ext
    · change cert246Data.keyGroup
          (cert246Data.keyField cert246Data.rhsKeyEnc (location - 1)) % 172 = group
      rw [hpositive.2.2.1, Nat.mod_eq_of_lt group.isLt]
    · change cert246Data.keyTarget
          (cert246Data.keyField cert246Data.rhsKeyEnc (location - 1)) % 272 = target
      rw [hpositive.2.2.2, Nat.mod_eq_of_lt target.isLt]

/-- Every packed RHS transform key has in-range group and target components. -/
theorem certRhsKeys_bound : ∀ entry < 6057,
    let field := cert246Data.keyField cert246Data.rhsKeyEnc entry
    cert246Data.keyGroup field < 172 ∧ cert246Data.keyTarget field < 272 := by
  have hblocks : ∀ block : Fin 24, CertRhsKeysBlockCorrect block :=
    fun b => cert246Data.right_keys_checked b b.isLt
  intro entry hentry
  let block : Fin 24 := ⟨entry / 256, by omega⟩
  apply rhsKeysRangeCheck_sound (hblocks block) entry
  · dsimp only [block]
    exact Nat.div_mul_le_self entry 256
  · dsimp only [block]
    omega

/-- Every packed RHS location is zero or a valid one-based transform index. -/
theorem certRhsLocations_bound : ∀ group < 172, ∀ target < 272,
    cert246Data.treeAt 12 4095 16 65535 cert246Data.rhsLocationT
      (group * 272 + target) ≤ 6057 := by
  intro group hgroup target htarget
  rcases certRhsLocationIndex group hgroup target htarget with hzero | hpositive
  · rw [hzero]
    omega
  · exact hpositive.2.1

/-- Sparse RHS transform with direct evaluation outside its stored support. -/
noncomputable def certRhsTransform : Fin 172 → Fin 272 → ℤ :=
  preEpsWitnessInt.rhsSparseTransformGet certRhsFeature certRhsPartition
    certRhsPartition_valid certRhsTransformValue certRhsTransformIndex

/-- One mathematical upper-triangular RHS degree row. -/
noncomputable def certRhsRow (group : Fin 172) : ℤ :=
  preEpsWitnessInt.rhsDegreeGroupSymmetricRowTransformed certFactorTables certRhsFeature
    certRhsPartition certRhsPartition_valid certRhsTransform group

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Sparse.RhsTransformSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # Soundness of sparse RHS transform sums -/


namespace PrimeGaps.Gap246

open Finset

/-- Integer weight represented by one packed RHS feature. -/
noncomputable def rhsFeatureWeight
    (weightCs weightPmask weightWidth weightMask : ℕ)
    (weightTree : Lean.RArray ℕ) (feature : ℕ) : ℤ :=
  signedValue (cert246Data.treeAt weightCs weightPmask weightWidth weightMask
    weightTree feature)

/-- Mathematical integer sum represented by one raw sparse RHS transform. -/
noncomputable def rhsTransformSpec
    (featureEnc groupEnc weightCs weightPmask weightWidth weightMask pairCs pairPmask pairWidth
      pairMask outMask : ℕ) (weightTree pairTree : Lean.RArray ℕ)
    (group target : ℕ) : ℤ :=
  let groupField := cert246Data.groupField groupEnc group
  ∑ offset ∈ Finset.range (cert246Data.groupSize groupField),
    let position := cert246Data.groupStart groupField + offset
    let featureField := cert246Data.rhsFeatureField featureEnc position
    rhsFeatureWeight weightCs weightPmask weightWidth weightMask weightTree position *
      cert246Data.rhsMomentPred pairCs pairPmask pairWidth pairMask outMask pairTree target
        (cert246Data.rhsFeatureSignature featureField)

/-- The raw two-lane RHS transform denotes its integer finite sum. -/
theorem rhsTransformValue_sound
    (featureEnc groupEnc weightCs weightPmask weightWidth weightMask pairCs pairPmask pairWidth
      pairMask outMask : ℕ) (weightTree pairTree : Lean.RArray ℕ)
    (group target : ℕ) :
    signedValue (cert246Data.rhsTransformValue featureEnc groupEnc weightCs weightPmask
      weightWidth weightMask pairCs pairPmask pairWidth pairMask outMask weightTree pairTree
      group target) = rhsTransformSpec featureEnc groupEnc weightCs weightPmask weightWidth
        weightMask pairCs pairPmask pairWidth pairMask outMask weightTree pairTree group
        target := by
  unfold cert246Data.rhsTransformValue rhsTransformSpec
  let groupField := cert246Data.groupField groupEnc group
  let weight : ℕ → ℕ := fun cursor ↦
    cert246Data.treeAt weightCs weightPmask weightWidth weightMask weightTree cursor
  let moment : ℕ → ℕ := fun cursor ↦
    let featureField := cert246Data.rhsFeatureField featureEnc cursor
    cert246Data.rhsMomentPred pairCs pairPmask pairWidth pairMask outMask pairTree target
      (cert246Data.rhsFeatureSignature featureField)
  simp only [Nat.add_eq, Nat.mul_eq]
  rw [signedRec_sound_rhs6 (fun cursor ↦ Nat.beq (cert246Data.signedSign (weight cursor)) 0)
    (fun cursor ↦ cert246Data.signedMagnitude (weight cursor) * moment cursor)]
  simp only [Int.ofNat_zero, sub_self, zero_add]
  apply Finset.sum_congr rfl
  intro offset _
  unfold weight moment rhsFeatureWeight
  simp only [Nat.beq_eq]
  exact signedScaleTerm_rhs6 _ _

/-- A successful raw RHS transform-range check yields every stored equality in that range. -/
theorem rhsTransformCheck_sound
    {transformCs transformPmask transformWidth transformMask featureEnc groupEnc keyEnc weightCs
      weightPmask weightWidth weightMask pairCs pairPmask pairWidth pairMask outMask lower
      upper : ℕ}
    {transformTree weightTree pairTree : Lean.RArray ℕ}
    (hcheck : cert246Data.rhsTransformCheck transformCs transformPmask transformWidth
      transformMask featureEnc groupEnc keyEnc weightCs weightPmask weightWidth weightMask pairCs
      pairPmask pairWidth pairMask outMask transformTree weightTree pairTree lower upper = true) :
    ∀ entry, lower ≤ entry → entry < upper →
      cert246Data.treeAt transformCs transformPmask transformWidth transformMask transformTree
          entry =
        let key := cert246Data.keyField keyEnc entry
        cert246Data.rhsTransformValue featureEnc groupEnc weightCs weightPmask weightWidth
          weightMask pairCs pairPmask pairWidth pairMask outMask weightTree pairTree
          (cert246Data.keyGroup key) (cert246Data.keyTarget key) := by
  intro entry hlower hupper
  unfold cert246Data.rhsTransformCheck at hcheck
  have h := boolRec_sound_rhs6
    (fun entry ↦
      let key := cert246Data.keyField keyEnc entry
      Nat.beq
        (cert246Data.treeAt transformCs transformPmask transformWidth transformMask
          transformTree entry)
        (cert246Data.rhsTransformValue featureEnc groupEnc weightCs weightPmask weightWidth
          weightMask pairCs pairPmask pairWidth pairMask outMask weightTree pairTree
          (cert246Data.keyGroup key) (cert246Data.keyTarget key)))
    (upper - lower) lower hcheck entry hlower (by omega)
  simpa only [Nat.beq_eq] using h

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.RHS.ConcreteSound.Transform.Basic -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/







/-! # Concrete soundness bridge for the packed sparse RHS kernel -/

set_option maxRecDepth 100000


namespace PrimeGaps.Gap246

open Finset

/-- Every packed RHS feature signature is an in-range signature index. -/
theorem certRhsFeatureSignature_bound : ∀ feature < 1504,
    cert246Data.rhsFeatureSignature
      (cert246Data.rhsFeatureField cert246Data.rhsFeatureEnc feature) < 272 := by
  have hblocks : ∀ block : Fin 6, CertRhsFeatureSignatureBlockCorrect block :=
    fun b => cert246Data.right_signatures_checked b b.isLt
  intro feature hfeature
  let block : Fin 6 := ⟨feature / 256, by omega⟩
  apply rhsFeatureSignatureRangeCheck_sound (hblocks block) feature
  · dsimp only [block]
    exact Nat.div_mul_le_self feature 256
  · dsimp only [block]
    omega

/-- The mathematical feature signature removes the redundant checked modulus. -/
theorem certRhsFeatureSignature_raw (feature : Fin 1504) :
    (certRhsFeature feature).signature.val = cert246Data.rhsFeatureSignature
      (cert246Data.rhsFeatureField cert246Data.rhsFeatureEnc feature) := by
  unfold certRhsFeature
  dsimp only
  rw [Nat.mod_eq_of_lt (certRhsFeatureSignature_bound feature feature.isLt)]

/-- The packed feature at a valid group offset is the corresponding mathematical member. -/
theorem certRhsMember (group : Fin 172) (offset : Fin (certRhsPartition.group group).size) :
    certRhsPartition.member certRhsPartition_bound group offset =
      ⟨(certRhsPartition.group group).start + offset,
        lt_of_lt_of_le (Nat.add_lt_add_left offset.isLt _)
          (certRhsPartition_bound group)⟩ := by
  apply Fin.ext
  rfl

/-- The raw weight at a group offset is the corresponding mathematical feature weight. -/
theorem certRhsFeatureWeight (group : Fin 172)
    (offset : Fin (certRhsPartition.group group).size) :
    rhsFeatureWeight 8 255 256 (2 ^ 256 - 1) cert246Data.rhsWeightT
        ((certRhsPartition.group group).start + offset) =
      (certRhsFeature (certRhsPartition.member certRhsPartition_bound group offset)).weight := by
  rw [certRhsMember]
  rfl

/-- The raw low-lane lookup is the mathematical predecessor moment lookup. -/
theorem certRhsMomentPred (target signature : Fin 272) :
    cert246Data.rhsMomentPred 7 127 512 (2 ^ 512 - 1) (2 ^ 256 - 1)
        cert246Data.pairT target signature =
      certPairValue (signaturePairIndex target signature) % 2 ^ 256 := by
  simp only [cert246Data.rhsMomentPred, certPairValue, signaturePairIndex_divNat,
    signaturePairIndex_modNat]
  exact Nat.and_two_pow_sub_one_eq_mod _ 256

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.RHS.ConcreteSound.Transform.Direct -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Direct RHS transform soundness -/


namespace PrimeGaps.Gap246

open Finset

/-- Concrete direct RHS transform with no dependent certificate fields in its type. -/
noncomputable def certRhsDirectTransform (group : Fin 172) (target : Fin 272) : ℤ :=
  ∑ offset : Fin (certRhsPartition.group group).size,
    (certRhsFeature (certRhsPartition.member certRhsPartition_bound group offset)).weight *
      ((certPairValue (signaturePairIndex target
        (certRhsFeature
          (certRhsPartition.member certRhsPartition_bound group offset)).signature) %
            2 ^ 256 : ℕ) : ℤ)

/-- The mathematical specification of a raw transform is the direct sparse-transform sum. -/
theorem certRhsTransformSpec_eq (group : Fin 172) (target : Fin 272) :
    rhsTransformSpec cert246Data.rhsFeatureEnc cert246Data.rhsGroupEnc 8 255 256
        (2 ^ 256 - 1) 7 127 512 (2 ^ 512 - 1) (2 ^ 256 - 1)
        cert246Data.rhsWeightT cert246Data.pairT group target =
      certRhsDirectTransform group target := by
  unfold rhsTransformSpec certRhsDirectTransform
  change (∑ offset ∈ Finset.range (certRhsPartition.group group).size,
      rhsFeatureWeight 8 255 256 (2 ^ 256 - 1) cert246Data.rhsWeightT
          ((certRhsPartition.group group).start + offset) *
        cert246Data.rhsMomentPred 7 127 512 (2 ^ 512 - 1) (2 ^ 256 - 1)
          cert246Data.pairT target
            (cert246Data.rhsFeatureSignature
              (cert246Data.rhsFeatureField cert246Data.rhsFeatureEnc
                ((certRhsPartition.group group).start + offset))) = _)
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro offset _
  rw [certRhsFeatureWeight group offset]
  have hsignature : cert246Data.rhsFeatureSignature
      (cert246Data.rhsFeatureField cert246Data.rhsFeatureEnc
        ((certRhsPartition.group group).start + offset)) =
      (certRhsFeature
        (certRhsPartition.member certRhsPartition_bound group offset)).signature.val := by
    rw [certRhsMember]
    unfold certRhsFeature
    dsimp only
    rw [Nat.mod_eq_of_lt (certRhsFeatureSignature_bound _
      (lt_of_lt_of_le (Nat.add_lt_add_left offset.isLt _)
        (certRhsPartition_bound group)))]
  rw [hsignature]
  rw [certRhsMomentPred]

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.RHS.ConcreteSound.Transform.Checked -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Checked sparse RHS transform soundness -/


namespace PrimeGaps.Gap246

open Finset

/-- Pointwise raw equalities for all stored RHS transform entries. -/
def CertRhsTransformChecks : Prop :=
  ∀ entry < 6057,
    let key := cert246Data.keyField cert246Data.rhsKeyEnc entry
    cert246Data.treeAt 7 127 384 (2 ^ 384 - 1) cert246Data.rhsTransformT entry =
      cert246Data.rhsTransformValue cert246Data.rhsFeatureEnc
        cert246Data.rhsGroupEnc 8 255 256 (2 ^ 256 - 1) 7 127 512
        (2 ^ 512 - 1) (2 ^ 256 - 1) cert246Data.rhsWeightT cert246Data.pairT
        (cert246Data.keyGroup key) (cert246Data.keyTarget key)

/-- Raw transform checks certify every stored mathematical sparse-transform value. -/
theorem certRhsTransformValues_correct (hchecks : CertRhsTransformChecks) :
    ∀ entry, RhsSparseTransformValueCorrectAt preEpsWitnessInt certRhsFeature
      certRhsPartition certRhsPartition_valid certRhsTransformValue certRhsTransformIndex
        entry := by
  intro entry
  let field := cert246Data.keyField cert246Data.rhsKeyEnc entry
  have hbound := certRhsKeys_bound entry entry.isLt
  let rawGroup : Fin 172 := ⟨cert246Data.keyGroup field, hbound.1⟩
  let rawTarget : Fin 272 := ⟨cert246Data.keyTarget field, hbound.2⟩
  let modGroup : Fin 172 := ⟨cert246Data.keyGroup field % 172, by omega⟩
  let modTarget : Fin 272 := ⟨cert246Data.keyTarget field % 272, by omega⟩
  change signedValue
      (cert246Data.treeAt 7 127 384 (2 ^ 384 - 1) cert246Data.rhsTransformT entry) =
    certRhsDirectTransform modGroup modTarget
  have hgroup : modGroup = rawGroup := by
    exact Fin.ext (Nat.mod_eq_of_lt hbound.1)
  have htarget : modTarget = rawTarget := by
    exact Fin.ext (Nat.mod_eq_of_lt hbound.2)
  rw [hgroup, htarget]
  rw [hchecks entry entry.isLt]
  rw [rhsTransformValue_sound]
  exact certRhsTransformSpec_eq rawGroup rawTarget

/-- All sparse RHS transform lookups are exact once the stored entries are checked. -/
theorem certRhsTransform_correct (hchecks : CertRhsTransformChecks) :
    ∀ group target, RhsDegreeTransformCorrectAt preEpsWitnessInt certRhsFeature
      certRhsPartition certRhsPartition_valid certRhsTransform group target := by
  simpa only [certRhsTransform] using
    preEpsWitnessInt.rhsSparseTransformGet_correct certRhsFeature certRhsPartition
      certRhsPartition_valid certRhsTransformValue certRhsTransformIndex
      certRhsTransformIndex_valid (certRhsTransformValues_correct hchecks)

/-- A positive raw location reads the same stored value as the mathematical sparse interface. -/
theorem certRhsTransformAt_eq (group target : ℕ) (hgroup : group < 172)
    (htarget : target < 272)
    (hpositive : 0 < cert246Data.treeAt 12 4095 16 65535 cert246Data.rhsLocationT
      (group * 272 + target)) :
    signedValue (cert246Data.rhsTransformAt 272 12 4095 7 127 384 (2 ^ 384 - 1)
      cert246Data.rhsLocationT cert246Data.rhsTransformT group target) =
      certRhsTransform ⟨group, hgroup⟩ ⟨target, htarget⟩ := by
  let location := cert246Data.treeAt 12 4095 16 65535 cert246Data.rhsLocationT
    (group * 272 + target)
  have hlocation : location < 6058 := by
    have := certRhsLocations_bound group hgroup target htarget
    omega
  have hne : location ≠ 0 := by omega
  unfold certRhsTransform PreEpsCertificateExplicitDagInt.rhsSparseTransformGet
  change signedValue (cert246Data.treeAt 7 127 384 (2 ^ 384 - 1)
      cert246Data.rhsTransformT (location - 1)) = _
  simp only [certRhsTransformIndex, Fin.val_mk, Nat.mod_eq_of_lt hlocation, hne,
    ↓reduceDIte, LhsSparseTransformIndex.entryOf, certRhsTransformValue, location]

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Sparse.RhsContractionSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Soundness of sparse RHS contractions -/


namespace PrimeGaps.Gap246

open Finset

/-- Mathematical integer sum represented by one raw RHS group contraction. -/
noncomputable def rhsContractionSpec
    (signatureCount featureEnc groupEnc locationCs locationPmask transformCs transformPmask
      transformWidth transformMask weightCs weightPmask weightWidth weightMask : ℕ)
    (locationTree transformTree weightTree : Lean.RArray ℕ) (left right : ℕ) : ℤ :=
  let leftField := cert246Data.groupField groupEnc left
  let rightField := cert246Data.groupField groupEnc right
  let useLeft := Nat.ble (cert246Data.groupSize leftField)
    (cert246Data.groupSize rightField)
  let sourceField : ℕ := Bool.rec rightField leftField useLeft
  let transformGroup : ℕ := Bool.rec left right useLeft
  ∑ offset ∈ Finset.range (cert246Data.groupSize sourceField),
    let position := cert246Data.groupStart sourceField + offset
    let featureField := cert246Data.rhsFeatureField featureEnc position
    rhsFeatureWeight weightCs weightPmask weightWidth weightMask weightTree position *
      signedValue (cert246Data.rhsTransformAt signatureCount locationCs locationPmask
        transformCs transformPmask transformWidth transformMask locationTree transformTree
        transformGroup (cert246Data.rhsFeatureSignature featureField))

/-- The raw two-lane RHS contraction denotes its integer finite sum. -/
theorem rhsContractionValue_sound
    (signatureCount featureEnc groupEnc locationCs locationPmask transformCs transformPmask
      transformWidth transformMask weightCs weightPmask weightWidth weightMask : ℕ)
    (locationTree transformTree weightTree : Lean.RArray ℕ) (left right : ℕ) :
    signedValue (cert246Data.rhsContractionValue signatureCount featureEnc groupEnc locationCs
      locationPmask transformCs transformPmask transformWidth transformMask weightCs weightPmask
      weightWidth weightMask locationTree transformTree weightTree left right) =
      rhsContractionSpec signatureCount featureEnc groupEnc locationCs locationPmask transformCs
        transformPmask transformWidth transformMask weightCs weightPmask weightWidth weightMask
        locationTree transformTree weightTree left right := by
  unfold cert246Data.rhsContractionValue rhsContractionSpec
  let leftField := cert246Data.groupField groupEnc left
  let rightField := cert246Data.groupField groupEnc right
  let useLeft := Nat.ble (cert246Data.groupSize leftField)
    (cert246Data.groupSize rightField)
  let sourceField : ℕ := Bool.rec rightField leftField useLeft
  let transformGroup : ℕ := Bool.rec left right useLeft
  let weight : ℕ → ℕ := fun cursor ↦
    cert246Data.treeAt weightCs weightPmask weightWidth weightMask weightTree cursor
  let transform : ℕ → ℕ := fun cursor ↦
    let featureField := cert246Data.rhsFeatureField featureEnc cursor
    cert246Data.rhsTransformAt signatureCount locationCs locationPmask transformCs
      transformPmask transformWidth transformMask locationTree transformTree transformGroup
      (cert246Data.rhsFeatureSignature featureField)
  simp only [Nat.add_eq, Nat.mul_eq]
  rw [signedRec_sound_rhs6
    (fun cursor ↦ Nat.beq (cert246Data.signedSign (weight cursor))
      (cert246Data.signedSign (transform cursor)))
    (fun cursor ↦ cert246Data.signedMagnitude (weight cursor) *
      cert246Data.signedMagnitude (transform cursor))]
  simp only [Int.ofNat_zero, sub_self, zero_add]
  apply Finset.sum_congr rfl
  intro offset _
  unfold weight transform rhsFeatureWeight
  simp only [Nat.beq_eq]
  exact signedProductTerm_rhs6 _ _

end PrimeGaps.Gap246
end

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
theorem labelSign_lt_two_rhs6 (field : ℕ) : cert246Data.labelSign field < 2 := by
  unfold cert246Data.labelSign
  exact Nat.lt_of_le_of_lt Nat.and_le_right (Nat.lt_succ_self 1)

/-- The dependency-free factorial fold agrees with the mathematical factorial. -/
theorem factorialFold_eq_factorial_rhs6 (n : ℕ) : cert246Data.factorialFold n = n ! := by
  induction n with
  | zero => rfl
  | succ n inductionHypothesis =>
      have hstep : cert246Data.factorialFold (n + 1) =
        Nat.mul (Nat.succ n) (cert246Data.factorialFold n) := rfl
      rw [hstep, inductionHypothesis, Nat.mul_eq, Nat.factorial_succ]

/-- The dependency-free descending-factorial fold agrees with the mathematical one. -/
theorem descFactorialFold_eq_descFactorial_rhs6 (n k : ℕ) :
    cert246Data.descFactorialFold n k = Nat.descFactorial n k := by
  induction k with
  | zero => rfl
  | succ k inductionHypothesis =>
      have hstep : cert246Data.descFactorialFold n (k + 1) =
        Nat.mul (Nat.sub n k) (cert246Data.descFactorialFold n k) := rfl
      rw [hstep, inductionHypothesis, Nat.mul_eq, Nat.sub_eq, Nat.descFactorial_succ]

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Sparse.RhsFeatureSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/







/-! # Soundness of sparse RHS feature and support checks -/


namespace PrimeGaps.Gap246

/-- A successful raw feature-key check exposes its four component facts. -/
theorem rhsFeatureKeyAt_sound
    {featureCount degreeBound sourceCs sourcePmask eraseCs erasePmask labelEnc featureEnc label
      exponent : ℕ} {sourceTree eraseTree : Lean.RArray ℕ}
    (hcheck : cert246Data.rhsFeatureKeyAt featureCount degreeBound sourceCs sourcePmask
      eraseCs erasePmask labelEnc featureEnc sourceTree eraseTree label exponent = true) :
    let labelField := cert246Data.labelField labelEnc label
    let sourceSignature := cert246Data.labelSignature labelField
    let location := cert246Data.treeAt sourceCs sourcePmask 16 65535 sourceTree
      (label * (degreeBound + 1) + exponent)
    let erasedSignature := cert246Data.treeAt eraseCs erasePmask 16 65535 eraseTree
      (sourceSignature * (degreeBound + 1) + exponent)
    let featureField := cert246Data.rhsFeatureField featureEnc location
    location < featureCount ∧ cert246Data.rhsFeatureSignature featureField = erasedSignature ∧
      cert246Data.rhsFeatureResidual featureField = cert246Data.labelDegree labelField - exponent ∧
      cert246Data.rhsFeatureRadial featureField =
        cert246Data.labelA labelField + exponent + 1 := by
  unfold cert246Data.rhsFeatureKeyAt at hcheck
  dsimp only
  simpa only [Bool.and'_eq_and, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.add_eq,
    Nat.mul_eq, Nat.sub_eq] using hcheck

/-- A successful label check covers its identity transition and every signature position. -/
theorem rhsFeatureKeyLabelCheck_sound
    {featureCount degreeBound sourceCs sourcePmask eraseCs erasePmask sigEnc labelEnc featureEnc
      label : ℕ} {sourceTree eraseTree : Lean.RArray ℕ}
    (hcheck : cert246Data.rhsFeatureKeyLabelCheck featureCount degreeBound sourceCs sourcePmask
      eraseCs erasePmask sigEnc labelEnc featureEnc sourceTree eraseTree label = true) :
    cert246Data.rhsFeatureKeyAt featureCount degreeBound sourceCs sourcePmask eraseCs erasePmask
        labelEnc featureEnc sourceTree eraseTree label 0 = true ∧
      ∀ position < cert246Data.sigCount (cert246Data.sigField sigEnc
          (cert246Data.labelSignature (cert246Data.labelField labelEnc label))),
        cert246Data.rhsFeatureKeyAt featureCount degreeBound sourceCs sourcePmask eraseCs
          erasePmask labelEnc featureEnc sourceTree eraseTree label
            (2 * cert246Data.sigNib
              (cert246Data.sigField sigEnc
                (cert246Data.labelSignature (cert246Data.labelField labelEnc label))) position) =
                  true := by
  unfold cert246Data.rhsFeatureKeyLabelCheck at hcheck
  obtain ⟨hidentity, hpositions⟩ := Bool.and_eq_true_iff.mp hcheck
  refine ⟨hidentity, fun position hposition ↦ ?_⟩
  exact boolRec_sound_rhs6 _ _ _ hpositions position (by omega) (by omega)

/-- A successful range check supplies every label-and-erasure feature-key check in the range. -/
theorem rhsFeatureKeysCheck_sound
    {featureCount degreeBound sourceCs sourcePmask eraseCs erasePmask sigEnc labelEnc featureEnc
      lower upper : ℕ} {sourceTree eraseTree : Lean.RArray ℕ}
    (hcheck : cert246Data.rhsFeatureKeysCheck featureCount degreeBound sourceCs sourcePmask
      eraseCs erasePmask sigEnc labelEnc featureEnc lower upper sourceTree eraseTree = true) :
    ∀ label, lower ≤ label → label < upper →
      cert246Data.rhsFeatureKeyLabelCheck featureCount degreeBound sourceCs sourcePmask eraseCs
        erasePmask sigEnc labelEnc featureEnc sourceTree eraseTree label = true := by
  intro label hlower hupper
  unfold cert246Data.rhsFeatureKeysCheck at hcheck
  exact boolRec_sound_rhs6 _ (upper - lower) lower hcheck label hlower (by omega)

/-- A successful pair-support check makes every smaller-side RHS transform location positive. -/
theorem rhsSupportPairCheck_sound
    {signatureCount featureEnc groupEnc locationCs locationPmask left right : ℕ}
    {locationTree : Lean.RArray ℕ}
    (hcheck : cert246Data.rhsSupportPairCheck signatureCount featureEnc groupEnc
      locationCs locationPmask locationTree left right = true) :
    let leftField := cert246Data.groupField groupEnc left
    let rightField := cert246Data.groupField groupEnc right
    let useLeft := Nat.ble (cert246Data.groupSize leftField)
      (cert246Data.groupSize rightField)
    let sourceField : ℕ := Bool.rec rightField leftField useLeft
    let transformGroup : ℕ := Bool.rec left right useLeft
    ∀ offset < cert246Data.groupSize sourceField,
      let featureField := cert246Data.rhsFeatureField featureEnc
        (cert246Data.groupStart sourceField + offset)
      let target := cert246Data.rhsFeatureSignature featureField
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
            let featureField := cert246Data.rhsFeatureField featureEnc cursor
            let target := cert246Data.rhsFeatureSignature featureField
            Bool.rec false (inductionHypothesis cursor.succ)
              (Nat.blt 0 (cert246Data.treeAt locationCs locationPmask 16 65535 locationTree
                (transformGroup * signatureCount + target))))
          (cert246Data.groupSize sourceField)
          (cert246Data.groupStart sourceField) = true := by
    simpa only [cert246Data.rhsSupportPairCheck, leftField, rightField, useLeft,
      sourceField, transformGroup, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] using hcheck
  have h := boolRec_sound_rhs6
    (fun cursor ↦
      let featureField := cert246Data.rhsFeatureField featureEnc cursor
      let target := cert246Data.rhsFeatureSignature featureField
      Nat.blt 0 (cert246Data.treeAt locationCs locationPmask 16 65535 locationTree
        (transformGroup * signatureCount + target)))
    (cert246Data.groupSize sourceField)
    (cert246Data.groupStart sourceField) hscan
    (cert246Data.groupStart sourceField + offset) (by omega) (by omega)
  simpa only [Nat.blt_eq, leftField, rightField, useLeft, sourceField, transformGroup] using h

/-- A successful row-support check covers every contraction query in that upper RHS row. -/
theorem rhsSupportRowCheck_sound
    {groupCount signatureCount featureEnc groupEnc locationCs locationPmask : ℕ}
    {locationTree : Lean.RArray ℕ} {left : ℕ}
    (hcheck : cert246Data.rhsSupportRowCheck groupCount signatureCount featureEnc groupEnc
      locationCs locationPmask locationTree left = true) :
    ∀ right, left ≤ right → right < groupCount →
      let leftField := cert246Data.groupField groupEnc left
      let rightField := cert246Data.groupField groupEnc right
      let useLeft := Nat.ble (cert246Data.groupSize leftField)
        (cert246Data.groupSize rightField)
      let sourceField : ℕ := Bool.rec rightField leftField useLeft
      let transformGroup : ℕ := Bool.rec left right useLeft
      ∀ offset < cert246Data.groupSize sourceField,
        let featureField := cert246Data.rhsFeatureField featureEnc
          (cert246Data.groupStart sourceField + offset)
        let target := cert246Data.rhsFeatureSignature featureField
        0 < cert246Data.treeAt locationCs locationPmask 16 65535 locationTree
          (transformGroup * signatureCount + target) := by
  intro right hright hrightBound
  unfold cert246Data.rhsSupportRowCheck at hcheck
  have hpair := boolRec_sound_rhs6
    (fun right ↦ cert246Data.rhsSupportPairCheck signatureCount featureEnc groupEnc
      locationCs locationPmask locationTree left right)
    (groupCount - left) left hcheck right hright (by omega)
  exact rhsSupportPairCheck_sound hpair

/-- A successful radial range check supplies every checked local recurrence entry. -/
theorem rhsRadialCheck_sound
    {dimension epsilonDenominator radialDimension radialCs radialPmask radialWidth radialMask
      lower upper : ℕ} {radialTree : Lean.RArray ℕ}
    (hcheck : cert246Data.rhsRadialCheck dimension epsilonDenominator radialDimension radialCs
      radialPmask radialWidth radialMask lower upper radialTree = true) :
    ∀ index, lower ≤ index → index < upper →
      cert246Data.rhsRadialEntryCheck dimension epsilonDenominator radialDimension radialCs
        radialPmask radialWidth radialMask index radialTree = true := by
  intro index hlower hupper
  unfold cert246Data.rhsRadialCheck at hcheck
  exact boolRec_sound_rhs6 _ (upper - lower) lower hcheck index hlower (by omega)

/-- A valid successful radial entry is its boundary formula or its local recurrence. -/
theorem rhsRadialEntryCheck_sound
    {dimension epsilonDenominator radialDimension radialCs radialPmask radialWidth radialMask
      index : ℕ} {radialTree : Lean.RArray ℕ}
    (hcheck : cert246Data.rhsRadialEntryCheck dimension epsilonDenominator radialDimension
      radialCs radialPmask radialWidth radialMask index radialTree = true)
    (hlower : dimension - 1 ≤ index / radialDimension)
    (hupper : index / radialDimension + index % radialDimension ≤ 2 * dimension + 1) :
    let q := index / radialDimension
    let e := index % radialDimension
    let value := cert246Data.treeAt radialCs radialPmask radialWidth radialMask radialTree index
    if e = 0 then value = cert246Data.rhsRadialBoundary dimension epsilonDenominator q
    else epsilonDenominator * value + epsilonDenominator * q *
        cert246Data.treeAt radialCs radialPmask radialWidth radialMask radialTree
          ((q + 1) * radialDimension + (e - 1)) =
      (epsilonDenominator + 1) *
        cert246Data.treeAt radialCs radialPmask radialWidth radialMask radialTree
          (q * radialDimension + (e - 1)) := by
  dsimp only
  unfold cert246Data.rhsRadialEntryCheck at hcheck
  dsimp only at hcheck
  have hregion : Bool.and' (Nat.ble (Nat.sub dimension 1) (index / radialDimension))
      (Nat.ble (Nat.add (index / radialDimension) (index % radialDimension))
        (Nat.add (Nat.mul 2 dimension) 1)) = true := by
    simp only [Bool.and'_eq_and, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq,
      Nat.sub_eq, hlower, hupper, and_self]
  rw [hregion] at hcheck
  by_cases he : index % radialDimension = 0
  · rw [show Nat.beq (index % radialDimension) 0 = true from Nat.beq_eq.mpr he] at hcheck
    simpa only [he, if_true, Nat.beq_eq] using hcheck
  · rw [show Nat.beq (index % radialDimension) 0 = false from
      Bool.eq_false_of_not_eq_true fun h ↦ he (Nat.beq_eq.mp h)] at hcheck
    simpa only [he, if_false, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] using hcheck

/-- The first-order radial boundary is the degree-zero generic radial formula. -/
@[simp] theorem rhsRadialBoundary_eq_formula (dimension epsilonDenominator q : ℕ) :
    cert246Data.rhsRadialBoundary dimension epsilonDenominator q =
      cert246Data.rhsRadialFormula dimension epsilonDenominator q 0 := by
  simp [cert246Data.rhsRadialBoundary, cert246Data.rhsRadialFormula,
    descFactorialFold_eq_descFactorial_rhs6]

/-- The generic first-order radial formula is the generic cleared radial factor. -/
theorem rhsRadialFormula_eq (dimension epsilonDenominator q e : ℕ) :
    cert246Data.rhsRadialFormula dimension epsilonDenominator q e =
      radialExplicitInt dimension epsilonDenominator q e := rfl

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.RHS.ConcreteSound.Contraction -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/








/-! # Concrete RHS contraction soundness -/


namespace PrimeGaps.Gap246

open Finset

/-- One oriented smaller-side contraction in the concrete mathematical interface. -/
noncomputable def certRhsContractionSide (source transformGroup : Fin 172) : ℤ :=
  ∑ offset : Fin (certRhsPartition.group source).size,
    let feature := certRhsPartition.member certRhsPartition_bound source offset
    (certRhsFeature feature).weight *
      certRhsTransform transformGroup (certRhsFeature feature).signature

/-- The raw oriented contraction is the corresponding mathematical finite sum. -/
theorem certRhsContractionSide_sound (source transformGroup : Fin 172)
    (hsupport : ∀ offset < (certRhsPartition.group source).size,
      let featureField := cert246Data.rhsFeatureField cert246Data.rhsFeatureEnc
        ((certRhsPartition.group source).start + offset)
      let target := cert246Data.rhsFeatureSignature featureField
      0 < cert246Data.treeAt 12 4095 16 65535 cert246Data.rhsLocationT
        (transformGroup * 272 + target)) :
    (∑ offset ∈ Finset.range (certRhsPartition.group source).size,
      let position := (certRhsPartition.group source).start + offset
      let featureField := cert246Data.rhsFeatureField cert246Data.rhsFeatureEnc position
      let target := cert246Data.rhsFeatureSignature featureField
      rhsFeatureWeight 8 255 256 (2 ^ 256 - 1) cert246Data.rhsWeightT position *
        signedValue (cert246Data.rhsTransformAt 272 12 4095 7 127 384
          (2 ^ 384 - 1) cert246Data.rhsLocationT cert246Data.rhsTransformT
          transformGroup target)) = certRhsContractionSide source transformGroup := by
  unfold certRhsContractionSide
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro offset _
  dsimp only
  rw [certRhsFeatureWeight source offset]
  let feature := certRhsPartition.member certRhsPartition_bound source offset
  let rawTarget := cert246Data.rhsFeatureSignature
    (cert246Data.rhsFeatureField cert246Data.rhsFeatureEnc
      ((certRhsPartition.group source).start + offset))
  have htarget : rawTarget < 272 := by
    have hposition : (certRhsPartition.group source).start + offset < 1504 :=
      lt_of_lt_of_le (Nat.add_lt_add_left offset.isLt _) (certRhsPartition_bound source)
    exact certRhsFeatureSignature_bound _ hposition
  have hpositive : 0 < cert246Data.treeAt 12 4095 16 65535
      cert246Data.rhsLocationT (transformGroup * 272 + rawTarget) :=
    hsupport offset offset.isLt
  rw [certRhsTransformAt_eq transformGroup rawTarget transformGroup.isLt htarget hpositive]
  have hsignature : (⟨rawTarget, htarget⟩ : Fin 272) =
      (certRhsFeature feature).signature := by
    apply Fin.ext
    exact (by
      simpa only [rawTarget, feature, certRhsMember] using
        (certRhsFeatureSignature_raw feature).symm)
  rw [hsignature]

/-- Concrete smaller-side RHS contraction, stated without dependent certificate fields. -/
noncomputable def certRhsContraction (left right : Fin 172) : ℤ :=
  Bool.rec (certRhsContractionSide right left) (certRhsContractionSide left right)
    (Nat.ble (certRhsPartition.group left).size (certRhsPartition.group right).size)

/-- The concrete contraction is the abstract certificate contraction. -/
theorem certRhsContraction_eq (left right : Fin 172) :
    certRhsContraction left right =
      preEpsWitnessInt.rhsDegreeContraction certRhsFeature certRhsPartition
        certRhsPartition_valid certRhsTransform left right := by
  unfold certRhsContraction PreEpsCertificateExplicitDagInt.rhsDegreeContraction
  by_cases hsize : (certRhsPartition.group left).size ≤
      (certRhsPartition.group right).size
  · rw [if_pos hsize, show Nat.ble (certRhsPartition.group left).size
      (certRhsPartition.group right).size = true from Nat.ble_eq.mpr hsize]
    rfl
  · have hble : Nat.ble (certRhsPartition.group left).size
        (certRhsPartition.group right).size = false :=
      Bool.eq_false_of_not_eq_true fun htrue ↦ hsize (Nat.ble_eq.mp htrue)
    rw [if_neg hsize, hble]
    rfl

/-- Raw contraction soundness from pointwise positivity of all queried sparse locations. -/
theorem certRhsContractionSpec_eq_of_support (left right : Fin 172)
    (hqueries :
      let leftField := cert246Data.groupField cert246Data.rhsGroupEnc left
      let rightField := cert246Data.groupField cert246Data.rhsGroupEnc right
      let useLeft := Nat.ble (cert246Data.groupSize leftField)
        (cert246Data.groupSize rightField)
      let sourceField : ℕ := Bool.rec rightField leftField useLeft
      let transformGroup : ℕ := Bool.rec left right useLeft
      ∀ offset < cert246Data.groupSize sourceField,
        let featureField := cert246Data.rhsFeatureField cert246Data.rhsFeatureEnc
          (cert246Data.groupStart sourceField + offset)
        let target := cert246Data.rhsFeatureSignature featureField
        0 < cert246Data.treeAt 12 4095 16 65535 cert246Data.rhsLocationT
          (transformGroup * 272 + target)) :
    rhsContractionSpec 272 cert246Data.rhsFeatureEnc cert246Data.rhsGroupEnc
        12 4095 7 127 384 (2 ^ 384 - 1) 8 255 256 (2 ^ 256 - 1)
        cert246Data.rhsLocationT cert246Data.rhsTransformT cert246Data.rhsWeightT
        left right = certRhsContraction left right := by
  rcases hble : Nat.ble
      (cert246Data.groupSize
        (cert246Data.groupField cert246Data.rhsGroupEnc left))
      (cert246Data.groupSize
        (cert246Data.groupField cert246Data.rhsGroupEnc right)) with _ | _
  · have hside := certRhsContractionSide_sound right left (by
      simpa only [hble, certRhsPartition] using hqueries)
    simpa only [rhsContractionSpec, certRhsContraction, certRhsPartition, hble] using hside
  · have hside := certRhsContractionSide_sound left right (by
      simpa only [hble, certRhsPartition] using hqueries)
    simpa only [rhsContractionSpec, certRhsContraction, certRhsPartition, hble] using hside

/-- Pointwise correctness required of the packed RHS radial-factor table. -/
def CertRhsRadialChecks : Prop :=
  ∀ q e, 49 ≤ q → q + e ≤ 101 →
    cert246Data.treeAt 6 63 832 (2 ^ 832 - 1) cert246Data.rhsRadialT
        (q * 102 + e) = cert246Data.rhsRadialFormula 50 25 q e

/-- A checked radial-table entry is the corresponding direct mathematical factor. -/
theorem certRhsRadial_correct (hchecks : CertRhsRadialChecks) (q e : ℕ)
    (hlower : 49 ≤ q) (hupper : q + e ≤ 101) :
    cert246Data.treeAt 6 63 832 (2 ^ 832 - 1) cert246Data.rhsRadialT
        (q * 102 + e) = certFactorTables.radial q e := by
  rw [hchecks q e hlower hupper, rhsRadialFormula_eq]
  rfl

/-- One concrete pair of RHS degree groups. -/
noncomputable def certRhsPair (left right : Fin 172) : ℤ :=
  let leftGroup := certRhsPartition.group left
  let rightGroup := certRhsPartition.group right
  certFactorTables.radial
      (49 + leftGroup.residualDegree + rightGroup.residualDegree)
      (leftGroup.radialDegree + rightGroup.radialDegree) *
    certRhsContraction left right

/-- The concrete RHS group pair is the corresponding abstract transformed group pair. -/
theorem certRhsPair_eq (left right : Fin 172) :
    certRhsPair left right =
      preEpsWitnessInt.rhsDegreeGroupPairTransformed certFactorTables certRhsFeature
        certRhsPartition certRhsPartition_valid certRhsTransform left right := by
  unfold certRhsPair PreEpsCertificateExplicitDagInt.rhsDegreeGroupPairTransformed
  rw [certRhsContraction_eq]
  dsimp only
  rw [show 50 - 1 = 49 by norm_num]
  rw [Nat.add_assoc]

/-- A concrete RHS pair addressed by a natural group index, or zero out of range. -/
noncomputable def certRhsPairNat (left : Fin 172) (right : ℕ) : ℤ :=
  if hright : right < 172 then certRhsPair left ⟨right, hright⟩ else 0

/-- An in-range natural group index reads the corresponding concrete RHS pair. -/
theorem certRhsPairNat_eq (left : Fin 172) (right : ℕ) (hright : right < 172) :
    certRhsPairNat left right = certRhsPair left ⟨right, hright⟩ := by
  simp only [certRhsPairNat, dif_pos hright]

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Sparse.RhsRowSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/









/-! # Soundness of sparse RHS rows -/


namespace PrimeGaps.Gap246

open Finset

/-- Mathematical integer sum represented by one raw RHS row. -/
noncomputable def rhsRowSpec
    (dimension groupCount signatureCount radialDimension featureEnc groupEnc locationCs
      locationPmask transformCs transformPmask transformWidth transformMask weightCs weightPmask
      weightWidth weightMask radialCs radialPmask radialWidth radialMask : ℕ)
    (locationTree transformTree weightTree radialTree : Lean.RArray ℕ) (left : ℕ) : ℤ :=
  let leftField := cert246Data.groupField groupEnc left
  ∑ offset ∈ Finset.range (groupCount - left),
    let right := left + offset
    let rightField := cert246Data.groupField groupEnc right
    let q := dimension - 1 + cert246Data.groupLowDegree leftField +
      cert246Data.groupLowDegree rightField
    let e := cert246Data.groupHighDegree leftField + cert246Data.groupHighDegree rightField
    let radial := cert246Data.treeAt radialCs radialPmask radialWidth radialMask radialTree
      (q * radialDimension + e)
    let factor := Bool.rec radial (2 * radial) (Nat.blt left right)
    factor * rhsContractionSpec signatureCount featureEnc groupEnc locationCs locationPmask
      transformCs transformPmask transformWidth transformMask weightCs weightPmask weightWidth
      weightMask locationTree transformTree weightTree left right

/-- The raw two-lane RHS row denotes its integer finite sum. -/
theorem rhsRowValue_sound
    (dimension groupCount signatureCount radialDimension featureEnc groupEnc locationCs
      locationPmask transformCs transformPmask transformWidth transformMask weightCs weightPmask
      weightWidth weightMask radialCs radialPmask radialWidth radialMask : ℕ)
    (locationTree transformTree weightTree radialTree : Lean.RArray ℕ) (left : ℕ) :
    signedValue (cert246Data.rhsRowValue dimension groupCount signatureCount radialDimension
      featureEnc groupEnc locationCs locationPmask transformCs transformPmask transformWidth
      transformMask weightCs weightPmask weightWidth weightMask radialCs radialPmask radialWidth
      radialMask locationTree transformTree weightTree radialTree left) =
      rhsRowSpec dimension groupCount signatureCount radialDimension featureEnc groupEnc locationCs
        locationPmask transformCs transformPmask transformWidth transformMask weightCs weightPmask
        weightWidth weightMask radialCs radialPmask radialWidth radialMask locationTree
        transformTree weightTree radialTree left := by
  unfold cert246Data.rhsRowValue rhsRowSpec
  let leftField := cert246Data.groupField groupEnc left
  let contraction : ℕ → ℕ := fun right ↦
    cert246Data.rhsContractionValue signatureCount featureEnc groupEnc locationCs locationPmask
      transformCs transformPmask transformWidth transformMask weightCs weightPmask weightWidth
      weightMask locationTree transformTree weightTree left right
  let factor : ℕ → ℕ := fun right ↦
    let rightField := cert246Data.groupField groupEnc right
    let q := dimension - 1 + cert246Data.groupLowDegree leftField +
      cert246Data.groupLowDegree rightField
    let e := cert246Data.groupHighDegree leftField + cert246Data.groupHighDegree rightField
    let radial := cert246Data.treeAt radialCs radialPmask radialWidth radialMask radialTree
      (q * radialDimension + e)
    Bool.rec radial (2 * radial) (Nat.blt left right)
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  rw [signedRec_sound_rhs6
    (fun right ↦ Nat.beq (cert246Data.signedSign (contraction right)) 0)
    (fun right ↦ factor right * cert246Data.signedMagnitude (contraction right))]
  simp only [Int.ofNat_zero, sub_self, zero_add]
  apply Finset.sum_congr rfl
  intro offset _
  let value := contraction (left + offset)
  have hterm :
      (if cert246Data.signedSign value = 0 then
          ((factor (left + offset) * cert246Data.signedMagnitude value : ℕ) : ℤ)
        else -((factor (left + offset) * cert246Data.signedMagnitude value : ℕ) : ℤ)) =
        Int.ofNat (factor (left + offset)) * signedValue value :=
    calc
      _ = if cert246Data.signedSign value = 0 then
            ((cert246Data.signedMagnitude value * factor (left + offset) : ℕ) : ℤ)
          else -((cert246Data.signedMagnitude value * factor (left + offset) : ℕ) : ℤ) := by
        split <;> rw [Nat.mul_comm]
      _ = signedValue value * Int.ofNat (factor (left + offset)) :=
        signedScaleTermNat_rhs6 value (factor (left + offset))
      _ = _ := by ring
  simp only [Nat.beq_eq]
  rw [hterm]
  have hcontraction := rhsContractionValue_sound signatureCount featureEnc groupEnc locationCs
    locationPmask transformCs transformPmask transformWidth transformMask weightCs weightPmask
    weightWidth weightMask locationTree transformTree weightTree left (left + offset)
  change signedValue value = _ at hcontraction
  rw [hcontraction]
  unfold factor
  rcases hfactor : Nat.blt left (left + offset) with _ | _ <;> norm_num [leftField]

private theorem rhsRowCheck_entry
    {dimension groupCount signatureCount radialDimension featureEnc groupEnc locationCs
      locationPmask transformCs transformPmask transformWidth transformMask rowCs rowPmask rowWidth
      rowMask weightCs weightPmask weightWidth weightMask radialCs radialPmask radialWidth
      radialMask lower upper : ℕ}
    {locationTree transformTree rowTree weightTree radialTree : Lean.RArray ℕ}
    (hcheck : cert246Data.rhsRowCheck dimension groupCount signatureCount radialDimension
      featureEnc groupEnc locationCs locationPmask transformCs transformPmask transformWidth
      transformMask rowCs rowPmask rowWidth rowMask weightCs weightPmask weightWidth weightMask
      radialCs radialPmask radialWidth radialMask locationTree transformTree rowTree weightTree
      radialTree lower upper = true) :
    ∀ left, lower ≤ left → left < upper →
      ((Nat.beq (cert246Data.treeAt rowCs rowPmask rowWidth rowMask rowTree left)
          (cert246Data.rhsRowValue dimension groupCount signatureCount radialDimension featureEnc
            groupEnc locationCs locationPmask transformCs transformPmask transformWidth
            transformMask weightCs weightPmask weightWidth weightMask radialCs radialPmask
            radialWidth radialMask locationTree transformTree weightTree radialTree left))
        && (cert246Data.rhsSupportRowCheck groupCount signatureCount featureEnc groupEnc locationCs
          locationPmask locationTree left)) = true := by
  intro left hlower hupper
  unfold cert246Data.rhsRowCheck at hcheck
  exact boolRec_sound_rhs6 _ (upper - lower) lower hcheck left hlower (by omega)

/-- A successful RHS row-range check yields every stored equality in that range. -/
theorem rhsRowCheck_sound
    {dimension groupCount signatureCount radialDimension featureEnc groupEnc locationCs
      locationPmask transformCs transformPmask transformWidth transformMask rowCs rowPmask rowWidth
      rowMask weightCs weightPmask weightWidth weightMask radialCs radialPmask radialWidth
      radialMask lower upper : ℕ}
    {locationTree transformTree rowTree weightTree radialTree : Lean.RArray ℕ}
    (hcheck : cert246Data.rhsRowCheck dimension groupCount signatureCount radialDimension
      featureEnc groupEnc locationCs locationPmask transformCs transformPmask transformWidth
      transformMask rowCs rowPmask rowWidth rowMask weightCs weightPmask weightWidth weightMask
      radialCs radialPmask radialWidth radialMask locationTree transformTree rowTree weightTree
      radialTree lower upper = true) :
    ∀ left, lower ≤ left → left < upper →
      cert246Data.treeAt rowCs rowPmask rowWidth rowMask rowTree left =
        cert246Data.rhsRowValue dimension groupCount signatureCount radialDimension featureEnc
          groupEnc locationCs locationPmask transformCs transformPmask transformWidth transformMask
          weightCs weightPmask weightWidth weightMask radialCs radialPmask radialWidth radialMask
          locationTree transformTree weightTree radialTree left := by
  intro left hlower hupper
  exact Nat.beq_eq.mp (Bool.and_eq_true_iff.mp
    (rhsRowCheck_entry hcheck left hlower hupper)).1

/-- A successful RHS row-range check validates every sparse query made by those rows. -/
theorem rhsRowCheck_support_sound
    {dimension groupCount signatureCount radialDimension featureEnc groupEnc locationCs
      locationPmask transformCs transformPmask transformWidth transformMask rowCs rowPmask rowWidth
      rowMask weightCs weightPmask weightWidth weightMask radialCs radialPmask radialWidth
      radialMask lower upper : ℕ}
    {locationTree transformTree rowTree weightTree radialTree : Lean.RArray ℕ}
    (hcheck : cert246Data.rhsRowCheck dimension groupCount signatureCount radialDimension
      featureEnc groupEnc locationCs locationPmask transformCs transformPmask transformWidth
      transformMask rowCs rowPmask rowWidth rowMask weightCs weightPmask weightWidth weightMask
      radialCs radialPmask radialWidth radialMask locationTree transformTree rowTree weightTree
      radialTree lower upper = true) :
    ∀ left, lower ≤ left → left < upper →
      cert246Data.rhsSupportRowCheck groupCount signatureCount featureEnc groupEnc locationCs
        locationPmask locationTree left = true := fun left hlower hupper ↦
  (Bool.and_eq_true_iff.mp (rhsRowCheck_entry hcheck left hlower hupper)).2

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.RHS.ConcreteSound.Rows -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # Concrete RHS row soundness -/


namespace PrimeGaps.Gap246

open Finset

/-- Concrete upper-triangular RHS row indexed by offsets from its diagonal. -/
noncomputable def certRhsDirectRow (left : Fin 172) : ℤ :=
  ∑ offset ∈ Finset.range (172 - left),
    if left.val < left.val + offset then
      2 * certRhsPairNat left (left + offset)
    else certRhsPairNat left (left + offset)

/-- The same concrete RHS row written as a sum over all finite group indices. -/
noncomputable def certRhsFullRow (left : Fin 172) : ℤ :=
  ∑ right : Fin 172, if left < right then 2 * certRhsPair left right
    else if left = right then certRhsPair left right else 0

/-- The full concrete RHS row is the standard abstract transformed row. -/
theorem certRhsFullRow_eq (left : Fin 172) : certRhsFullRow left = certRhsRow left := by
  unfold certRhsFullRow certRhsRow
    PreEpsCertificateExplicitDagInt.rhsDegreeGroupSymmetricRowTransformed
  apply Finset.sum_congr rfl
  intro right _
  rw [certRhsPair_eq]

/-- The full finite RHS row is its natural-index range sum. -/
theorem certRhsFullRow_eq_range (left : Fin 172) :
    certRhsFullRow left =
      ∑ right ∈ Finset.range 172,
        if left.val < right then 2 * certRhsPairNat left right
        else if left.val = right then certRhsPairNat left right else 0 := by
  let f : ℕ → ℤ := fun right ↦
    if left.val < right then 2 * certRhsPairNat left right
    else if left.val = right then certRhsPairNat left right else 0
  change certRhsFullRow left = ∑ right ∈ Finset.range 172, f right
  calc
    certRhsFullRow left = ∑ right : Fin 172, f right.val := by
      unfold certRhsFullRow
      apply Finset.sum_congr rfl
      intro right _
      unfold f
      rw [certRhsPairNat_eq left right.val right.isLt]
      have hright : (⟨right.val, right.isLt⟩ : Fin 172) = right := Fin.ext rfl
      rw [hright]
      simp only [Fin.ext_iff]
      by_cases hlt : left < right
      · have hltNat : left.val < right.val := Fin.lt_def.mp hlt
        rw [if_pos hlt, if_pos hltNat]
      · have hltNat : ¬left.val < right.val :=
          fun h ↦ hlt (Fin.lt_def.mpr h)
        rw [if_neg hlt, if_neg hltNat]
    _ = ∑ right ∈ Finset.range 172, f right := Fin.sum_univ_eq_sum_range f 172

/-- The diagonal-offset RHS row equals the same row over all finite group indices. -/
theorem certRhsDirectRow_eq_full (left : Fin 172) :
    certRhsDirectRow left = certRhsFullRow left := by
  rw [certRhsFullRow_eq_range]
  unfold certRhsDirectRow
  let f : ℕ → ℤ := fun right ↦
    if left.val < right then 2 * certRhsPairNat left right
    else if left.val = right then certRhsPairNat left right else 0
  change (∑ offset ∈ Finset.range (172 - left),
      if left.val < left.val + offset then 2 * certRhsPairNat left (left + offset)
      else certRhsPairNat left (left + offset)) = ∑ right ∈ Finset.range 172, f right
  have hsplit : (∑ right ∈ Finset.range 172, f right) =
      (∑ right ∈ Finset.range left, f right) +
        ∑ offset ∈ Finset.range (172 - left), f (left + offset) := by
    have h := Finset.sum_range_add f left (172 - left)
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

/-- The offset-indexed concrete RHS row is the standard mathematical transformed row. -/
theorem certRhsDirectRow_eq (left : Fin 172) : certRhsDirectRow left = certRhsRow left :=
  (certRhsDirectRow_eq_full left).trans (certRhsFullRow_eq left)

/-- One raw RHS row specification is the concrete offset-indexed mathematical row. -/
theorem certRhsRowSpec_eq (hradial : CertRhsRadialChecks) (left : Fin 172)
    (hsupport : cert246Data.rhsSupportRowCheck 172 272 cert246Data.rhsFeatureEnc
      cert246Data.rhsGroupEnc 12 4095 cert246Data.rhsLocationT left = true) :
    rhsRowSpec 50 172 272 102 cert246Data.rhsFeatureEnc cert246Data.rhsGroupEnc
        12 4095 7 127 384 (2 ^ 384 - 1) 8 255 256 (2 ^ 256 - 1)
        6 63 832 (2 ^ 832 - 1) cert246Data.rhsLocationT
        cert246Data.rhsTransformT cert246Data.rhsWeightT cert246Data.rhsRadialT left =
      certRhsDirectRow left := by
  unfold rhsRowSpec certRhsDirectRow
  apply Finset.sum_congr rfl
  intro offset hoffset
  have hoffsetLt := Finset.mem_range.mp hoffset
  let rightNat := left.val + offset
  have hright : rightNat < 172 := by
    dsimp only [rightNat]
    omega
  let right : Fin 172 := ⟨rightNat, hright⟩
  let leftField := cert246Data.groupField cert246Data.rhsGroupEnc left.val
  let rightField := cert246Data.groupField cert246Data.rhsGroupEnc rightNat
  let q := 49 + cert246Data.groupLowDegree leftField +
    cert246Data.groupLowDegree rightField
  let e := cert246Data.groupHighDegree leftField +
    cert246Data.groupHighDegree rightField
  have hleftDegree := certRhsGroupDegree_bound left left.isLt
  have hrightDegree := certRhsGroupDegree_bound right right.isLt
  have hleftDegreeRaw : cert246Data.groupLowDegree leftField +
      cert246Data.groupHighDegree leftField ≤ 26 := by
    simpa only [leftField] using hleftDegree
  have hrightDegreeRaw : cert246Data.groupLowDegree rightField +
      cert246Data.groupHighDegree rightField ≤ 26 := by
    simpa only [rightField, right, Fin.val_mk] using hrightDegree
  have hq : 49 ≤ q := by
    dsimp only [q]
    omega
  have hqe : q + e ≤ 101 := by
    dsimp only [q, e]
    omega
  have hleftRight : left.val ≤ right.val := by
    dsimp only [right]
    omega
  have hqueries := rhsSupportRowCheck_sound hsupport right hleftRight right.isLt
  rw [certRhsPairNat_eq left rightNat hright]
  change Bool.rec
      (cert246Data.treeAt 6 63 832 (2 ^ 832 - 1) cert246Data.rhsRadialT
        (q * 102 + e) : ℤ)
      (2 * (cert246Data.treeAt 6 63 832 (2 ^ 832 - 1) cert246Data.rhsRadialT
        (q * 102 + e) : ℤ))
      (Nat.blt left.val rightNat) *
        rhsContractionSpec 272 cert246Data.rhsFeatureEnc cert246Data.rhsGroupEnc
          12 4095 7 127 384 (2 ^ 384 - 1) 8 255 256 (2 ^ 256 - 1)
          cert246Data.rhsLocationT cert246Data.rhsTransformT
          cert246Data.rhsWeightT left.val rightNat =
    if left.val < rightNat then 2 * certRhsPair left right
    else certRhsPair left right
  rw [certRhsRadial_correct hradial q e hq hqe]
  rw [certRhsContractionSpec_eq_of_support left right hqueries]
  unfold certRhsPair
  change Bool.rec (certFactorTables.radial q e : ℤ)
      (2 * (certFactorTables.radial q e : ℤ)) (Nat.blt left.val rightNat) *
        certRhsContraction left right =
      if left.val < rightNat then
        2 * ((certFactorTables.radial q e : ℤ) * certRhsContraction left right)
      else (certFactorTables.radial q e : ℤ) * certRhsContraction left right
  by_cases hlt : left.val < rightNat
  · have hblt : Nat.blt left.val rightNat = true := Nat.blt_eq.mpr hlt
    simp only [hblt, hlt, if_true]
    ring
  · have hblt : Nat.blt left.val rightNat = false :=
      Bool.eq_false_of_not_eq_true fun htrue ↦ hlt (Nat.blt_eq.mp htrue)
    simp only [hblt, hlt, if_false]

/-- One complete raw RHS row check implies equality with the mathematical row. -/
theorem certRhsRowCheck_correct (hradial : CertRhsRadialChecks) (left : Fin 172)
    (hcheck : cert246Data.rhsRowCheck 50 172 272 102 cert246Data.rhsFeatureEnc
      cert246Data.rhsGroupEnc 12 4095 7 127 384 (2 ^ 384 - 1)
      5 31 1088 (2 ^ 1088 - 1) 8 255 256 (2 ^ 256 - 1)
      6 63 832 (2 ^ 832 - 1) cert246Data.rhsLocationT
      cert246Data.rhsTransformT cert246Data.rhsRowT cert246Data.rhsWeightT
      cert246Data.rhsRadialT left (left + 1) = true) :
    certRhsStoredRow left = certRhsRow left := by
  have hstored := congrArg signedValue (rhsRowCheck_sound hcheck left (by omega) (by omega))
  have hsupport := rhsRowCheck_support_sound hcheck left (by omega) (by omega)
  unfold certRhsStoredRow
  rw [hstored]
  rw [rhsRowValue_sound]
  rw [certRhsRowSpec_eq hradial left hsupport]
  exact certRhsDirectRow_eq left

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.RHS.ConcreteSound -/
section
/-! # Concrete soundness bridge for the packed sparse RHS kernel -/
end

/- PrimeGapsCert.Gap246.Sparse.WeightBase -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/







/-! # Shared definitions for carry-free packed RHS weight soundness -/


open scoped Nat

namespace PrimeGaps.Gap246

open Finset

/-- Polynomial code of fixed-width natural digits. -/
noncomputable def rhsWeightLaneCode {count : ℕ} (base : ℕ) (digit : Fin count → ℕ) : ℕ :=
  ∑ index, digit index * base ^ index.val

private theorem rhsWeightLaneCode_add {count base : ℕ} (left right : Fin count → ℕ) :
    rhsWeightLaneCode base (fun index ↦ left index + right index) =
      rhsWeightLaneCode base left + rhsWeightLaneCode base right := by
  unfold rhsWeightLaneCode
  simp_rw [add_mul]
  exact Finset.sum_add_distrib

private theorem rhsWeightLaneCode_eq_ofDigits {count base : ℕ} (digit : Fin count → ℕ) :
    rhsWeightLaneCode base digit = Nat.ofDigits base (List.ofFn digit) := by
  rw [Nat.ofDigits_eq_sum_mapIdx]
  simp only [List.mapIdx_eq_ofFn, List.get_ofFn, List.length_ofFn, Fin.val_cast,
    List.sum_ofFn]
  rfl

private theorem rhsWeightLaneCode_injective {count base : ℕ} (left right : Fin count → ℕ)
    (hbase : 1 < base) (hleft : ∀ index, left index < base)
    (hright : ∀ index, right index < base)
    (hcode : rhsWeightLaneCode base left = rhsWeightLaneCode base right) : left = right := by
  have hdigits : List.ofFn left = List.ofFn right := by
    apply Nat.ofDigits_inj_of_len_eq hbase
    · simp
    · intro digit hdigit
      obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hdigit
      exact hleft index
    · intro digit hdigit
      obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hdigit
      exact hright index
    · rw [← rhsWeightLaneCode_eq_ofDigits, ← rhsWeightLaneCode_eq_ofDigits]
      exact hcode
  exact List.ofFn_inj.mp hdigits

/-- A carry-free equality of whole packed lanes implies every signed digit equality. -/
theorem rhsWeightLaneBalance_sound {count laneWidth sourceBound expectedBound : ℕ}
    (sourcePositive sourceNegative expectedPositive expectedNegative : Fin count → ℕ)
    (hsourcePositive : ∀ index, sourcePositive index ≤ sourceBound)
    (hsourceNegative : ∀ index, sourceNegative index ≤ sourceBound)
    (hexpectedPositive : ∀ index, expectedPositive index ≤ expectedBound)
    (hexpectedNegative : ∀ index, expectedNegative index ≤ expectedBound)
    (hlaneWidth : 0 < laneWidth)
    (hbound : sourceBound + expectedBound < 2 ^ laneWidth)
    (hcode : rhsWeightLaneCode (2 ^ laneWidth) sourcePositive +
        rhsWeightLaneCode (2 ^ laneWidth) expectedNegative =
      rhsWeightLaneCode (2 ^ laneWidth) sourceNegative +
        rhsWeightLaneCode (2 ^ laneWidth) expectedPositive) :
    ∀ index, (expectedPositive index : ℤ) - expectedNegative index =
      (sourcePositive index : ℤ) - sourceNegative index := by
  have hbase : 1 < 2 ^ laneWidth :=
    one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hlaneWidth)
  have hdigits := rhsWeightLaneCode_injective
    (fun index ↦ sourcePositive index + expectedNegative index)
    (fun index ↦ sourceNegative index + expectedPositive index) hbase
    (fun index ↦ lt_of_le_of_lt
      (Nat.add_le_add (hsourcePositive index) (hexpectedNegative index)) hbound)
    (fun index ↦ lt_of_le_of_lt
      (Nat.add_le_add (hsourceNegative index) (hexpectedPositive index)) hbound)
    (by simpa only [rhsWeightLaneCode_add] using hcode)
  intro index
  have hdigit := congrFun hdigits index
  have hdigitInteger :
      (sourcePositive index : ℤ) + expectedNegative index =
        sourceNegative index + expectedPositive index := by
    exact_mod_cast hdigit
  omega

/-- Number of source labels scanned by the global RHS feature-weight check. -/
def certRhsLabelCount : ℕ := 1295

/-- Number of stored marginal features scanned by the global RHS feature-weight check. -/
def certRhsFeatureCount : ℕ := 1504

/-- Largest exponent carried by one source label. -/
def certRhsDegreeBound : ℕ := 25

/-- Chunk shift of the packed source-location table. -/
def certRhsSourceCs : ℕ := 10

/-- Chunk mask of the packed source-location table. -/
def certRhsSourcePmask : ℕ := 1023

/-- Chunk shift of the packed coefficient-magnitude table. -/
def certRhsCoefficientCs : ℕ := 9

/-- Chunk mask of the packed coefficient-magnitude table. -/
def certRhsCoefficientPmask : ℕ := 511

/-- Entry width of the packed coefficient-magnitude table. -/
def certRhsCoefficientWidth : ℕ := 128

/-- Entry mask of the packed coefficient-magnitude table. -/
def certRhsCoefficientMask : ℕ := 2 ^ 128 - 1

/-- Chunk shift of the packed feature-weight table. -/
def certRhsWeightCs : ℕ := 8

/-- Chunk mask of the packed feature-weight table. -/
def certRhsWeightPmask : ℕ := 255

/-- Entry width of the packed feature-weight table. -/
def certRhsWeightWidth : ℕ := 256

/-- Entry mask of the packed feature-weight table. -/
def certRhsWeightMask : ℕ := 2 ^ 256 - 1

/-- Packed descriptor of one source label. -/
noncomputable def certRhsLabelField (label : ℕ) : ℕ :=
  cert246Data.labelField cert246Data.labelEnc label

/-- Packed signature descriptor selected by one source label. -/
noncomputable def certRhsSignatureField (label : ℕ) : ℕ :=
  cert246Data.sigField cert246Data.sigEnc (cert246Data.labelSignature (certRhsLabelField label))

/-- Whether one bounded exponent represents a canonical transition of a source label. -/
noncomputable def certRhsActive (label exponent : ℕ) : Bool :=
  cert246Data.rhsSignatureHasExponent (certRhsSignatureField label) exponent

/-- Packed feature location of one bounded source transition. -/
noncomputable def certRhsSourceLocation (label exponent : ℕ) : ℕ :=
  cert246Data.treeAt certRhsSourceCs certRhsSourcePmask 16 65535
    cert246Data.rhsSourceLocationT (label * (certRhsDegreeBound + 1) + exponent)

/-- Unsigned magnitude of one bounded source transition. -/
noncomputable def certRhsMagnitude (label exponent : ℕ) : ℕ :=
  cert246Data.treeAt certRhsCoefficientCs certRhsCoefficientPmask certRhsCoefficientWidth
      certRhsCoefficientMask cert246Data.coeffMag label * exponent ! *
    (cert246Data.labelA (certRhsLabelField label)) ! *
      Nat.descFactorial (certRhsDegreeBound + 1)
        (certRhsDegreeBound - (cert246Data.labelA (certRhsLabelField label) + exponent))

/-- Sign bit of every transition arising from one source label. -/
noncomputable def certRhsSign (label : ℕ) : ℕ :=
  cert246Data.labelSign (certRhsLabelField label)

/-- One stored packed feature weight. -/
noncomputable def certRhsExpectedWeight (feature : ℕ) : ℕ :=
  cert246Data.treeAt certRhsWeightCs certRhsWeightPmask certRhsWeightWidth certRhsWeightMask
    cert246Data.rhsWeightT feature

/-- Total magnitude of every active source transition. -/
noncomputable def certRhsSourceBound : ℕ :=
  ∑ label ∈ Finset.range certRhsLabelCount,
    ∑ exponent ∈ Finset.range (certRhsDegreeBound + 1),
      if certRhsActive label exponent = true then certRhsMagnitude label exponent else 0

/-- Positive or negative source magnitude accumulated at one feature location. -/
noncomputable def certRhsSourceDigit (positive : Bool) (feature : Fin certRhsFeatureCount) : ℕ :=
  ∑ label ∈ Finset.range certRhsLabelCount,
    ∑ exponent ∈ Finset.range (certRhsDegreeBound + 1),
      if certRhsActive label exponent = true ∧
          (certRhsSign label = 0) = (positive = true) ∧
          certRhsSourceLocation label exponent = feature.val then
        certRhsMagnitude label exponent
      else 0

/-- Positive or negative magnitude of one proposed stored feature weight. -/
noncomputable def certRhsExpectedDigit (positive : Bool)
    (feature : Fin certRhsFeatureCount) : ℕ :=
  let value := certRhsExpectedWeight feature
  if (cert246Data.signedSign value = 0) = (positive = true) then
    cert246Data.signedMagnitude value
  else 0

/-- The raw checkpoint comparison for one source-label block. -/
noncomputable def certRhsSourceCheckpointBlockCheck (laneWidth blockSize block : ℕ)
    (bound positive negative : Lean.RArray ℕ) : Bool :=
  cert246Data.rhsSourceWeightCheckpointBlockCheck certRhsLabelCount certRhsDegreeBound
    certRhsSourceCs certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask
    certRhsCoefficientWidth certRhsCoefficientMask laneWidth cert246Data.sigEnc
    cert246Data.labelEnc blockSize block cert246Data.rhsSourceLocationT cert246Data.coeffMag
    bound positive negative

/-- The raw checkpoint comparison for one stored-feature block. -/
noncomputable def certRhsExpectedCheckpointBlockCheck (laneWidth blockSize block : ℕ)
    (bound positive negative : Lean.RArray ℕ) : Bool :=
  cert246Data.rhsExpectedWeightCheckpointBlockCheck certRhsFeatureCount certRhsWeightCs
    certRhsWeightPmask certRhsWeightWidth certRhsWeightMask laneWidth blockSize block
    cert246Data.rhsWeightT bound positive negative

private theorem rhsSignaturePositionScan_sound (signatureField exponent : ℕ) :
    ∀ count cursor,
      Nat.rec (motive := fun _ ↦ ℕ → Bool)
          (fun _ ↦ false)
          (fun _ inductionHypothesis position ↦
            (Nat.beq (2 * cert246Data.sigNib signatureField position) exponent) ||
              (inductionHypothesis position.succ))
          count cursor = true ↔
        ∃ position, cursor ≤ position ∧ position < cursor + count ∧
          2 * cert246Data.sigNib signatureField position = exponent := by
  intro count
  induction count with
  | zero =>
      intro cursor
      simp only [Nat.rec_zero, Bool.false_eq_true, false_iff]
      rintro ⟨position, hlower, hupper, _⟩
      omega
  | succ count inductionHypothesis =>
      intro cursor
      simp only [Bool.or_eq_true, Nat.beq_eq, inductionHypothesis cursor.succ]
      constructor
      · rintro (hvalue | ⟨position, hlower, hupper, hvalue⟩)
        · exact ⟨cursor, le_rfl, by omega, hvalue⟩
        · exact ⟨position, by omega, by omega, hvalue⟩
      · rintro ⟨position, hlower, hupper, hvalue⟩
        rcases Nat.eq_or_lt_of_le hlower with rfl | hlower
        · exact Or.inl hvalue
        · exact Or.inr ⟨position, by omega, by omega, hvalue⟩

/-- The bounded raw signature scan recognizes precisely the identity exponent or one stored
signature position. -/
theorem rhsSignatureHasExponent_sound (signatureField exponent : ℕ) :
    cert246Data.rhsSignatureHasExponent signatureField exponent = true ↔
      exponent = 0 ∨ ∃ position < cert246Data.sigCount signatureField,
        2 * cert246Data.sigNib signatureField position = exponent := by
  unfold cert246Data.rhsSignatureHasExponent
  simp only [Bool.or'_eq_or, Nat.mul_eq]
  rw [Bool.or_eq_true, Nat.beq_eq, rhsSignaturePositionScan_sound]
  simp only [Nat.zero_le, zero_add, true_and]

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Sparse.WeightSource -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Source-fold soundness for packed RHS weights -/


namespace PrimeGaps.Gap246

open Finset

private theorem rhsSourceWeightExponentLanes_sound (laneWidth label : ℕ) :
    ∀ count cursor lanes,
      let result := cert246Data.rhsSourceWeightExponentLanes certRhsDegreeBound certRhsSourceCs
        certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask certRhsCoefficientWidth
        certRhsCoefficientMask laneWidth cert246Data.labelEnc cert246Data.rhsSourceLocationT
        cert246Data.coeffMag label (certRhsSignatureField label) count cursor lanes
      result.bound = lanes.bound + (∑ offset ∈ Finset.range count,
            if certRhsActive label (cursor + offset) = true then
              certRhsMagnitude label (cursor + offset) else 0) ∧
        result.positive = lanes.positive + (∑ offset ∈ Finset.range count,
            if certRhsActive label (cursor + offset) = true ∧ certRhsSign label = 0 then
              Nat.shiftLeft (certRhsMagnitude label (cursor + offset))
                (laneWidth * certRhsSourceLocation label (cursor + offset)) else 0) ∧
        result.negative = lanes.negative + (∑ offset ∈ Finset.range count,
            if certRhsActive label (cursor + offset) = true ∧ certRhsSign label ≠ 0 then
              Nat.shiftLeft (certRhsMagnitude label (cursor + offset))
                (laneWidth * certRhsSourceLocation label (cursor + offset)) else 0) := by
  intro count
  induction count with
  | zero =>
      intro cursor lanes
      simp [cert246Data.rhsSourceWeightExponentLanes]
  | succ count inductionHypothesis =>
      intro cursor lanes
      dsimp only
      rw [sum_range_head (fun exponent ↦
        if certRhsActive label exponent = true then certRhsMagnitude label exponent else 0)
        cursor count]
      rw [sum_range_head (fun exponent ↦
        if certRhsActive label exponent = true ∧ certRhsSign label = 0 then
          Nat.shiftLeft (certRhsMagnitude label exponent)
            (laneWidth * certRhsSourceLocation label exponent) else 0) cursor count]
      rw [sum_range_head (fun exponent ↦
        if certRhsActive label exponent = true ∧ certRhsSign label ≠ 0 then
          Nat.shiftLeft (certRhsMagnitude label exponent)
            (laneWidth * certRhsSourceLocation label exponent) else 0) cursor count]
      simp only [cert246Data.rhsSourceWeightExponentLanes]
      by_cases hactive : certRhsActive label cursor = true
      · have hraw : cert246Data.rhsSignatureHasExponent
            (certRhsSignatureField label) cursor = true := hactive
        rw [hraw]
        norm_num only
        simp only [if_pos True.intro]
        let next := cert246Data.rhsSourceWeightLanesAdd certRhsDegreeBound certRhsSourceCs
          certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask certRhsCoefficientWidth
          certRhsCoefficientMask laneWidth cert246Data.labelEnc cert246Data.rhsSourceLocationT
          cert246Data.coeffMag label cursor lanes
        rcases inductionHypothesis cursor.succ next with ⟨hbound, hpositive, hnegative⟩
        rw [hbound, hpositive, hnegative]
        unfold next cert246Data.rhsSourceWeightLanesAdd cert246Data.rhsWeightLanesAdd
        simp only [factorialFold_eq_factorial_rhs6, descFactorialFold_eq_descFactorial_rhs6]
        by_cases hsign : certRhsSign label = 0
        · have hsignRaw : cert246Data.labelSign
              (cert246Data.labelField cert246Data.labelEnc label) = 0 := by
            simpa only [certRhsSign, certRhsLabelField] using hsign
          rw [if_pos hsignRaw]
          simp [hactive, hsign, certRhsMagnitude, certRhsSourceLocation, certRhsLabelField]
          omega
        · have hsignRaw : cert246Data.labelSign
              (cert246Data.labelField cert246Data.labelEnc label) ≠ 0 := by
            simpa only [certRhsSign, certRhsLabelField] using hsign
          rw [if_neg hsignRaw]
          simp [hactive, hsign, certRhsMagnitude, certRhsSourceLocation, certRhsLabelField]
          omega
      · have hraw : cert246Data.rhsSignatureHasExponent
            (certRhsSignatureField label) cursor = false := Bool.eq_false_of_not_eq_true hactive
        rw [hraw]
        simp only [Bool.false_eq_true, if_false]
        rcases inductionHypothesis cursor.succ lanes with ⟨hbound, hpositive, hnegative⟩
        rw [hbound, hpositive, hnegative]
        simp [hactive]

private theorem rhsSourceWeightLabelLanes_sound (laneWidth label : ℕ)
    (lanes : cert246Data.RhsWeightLanes) :
    let result := cert246Data.rhsSourceWeightLabelLanes certRhsDegreeBound certRhsSourceCs
      certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask certRhsCoefficientWidth
      certRhsCoefficientMask laneWidth cert246Data.sigEnc cert246Data.labelEnc
      cert246Data.rhsSourceLocationT cert246Data.coeffMag label lanes
    result.bound = lanes.bound + (∑ exponent ∈ Finset.range (certRhsDegreeBound + 1),
          if certRhsActive label exponent = true then certRhsMagnitude label exponent else 0) ∧
      result.positive = lanes.positive + (∑ exponent ∈ Finset.range (certRhsDegreeBound + 1),
          if certRhsActive label exponent = true ∧ certRhsSign label = 0 then
            Nat.shiftLeft (certRhsMagnitude label exponent)
              (laneWidth * certRhsSourceLocation label exponent) else 0) ∧
      result.negative = lanes.negative + (∑ exponent ∈ Finset.range (certRhsDegreeBound + 1),
          if certRhsActive label exponent = true ∧ certRhsSign label ≠ 0 then
            Nat.shiftLeft (certRhsMagnitude label exponent)
              (laneWidth * certRhsSourceLocation label exponent) else 0) := by
  unfold cert246Data.rhsSourceWeightLabelLanes
  dsimp only
  simpa only [certRhsSignatureField, certRhsLabelField, Nat.zero_add] using
    rhsSourceWeightExponentLanes_sound laneWidth label (certRhsDegreeBound + 1) 0 lanes

/-- The source-label range fold equals its direct bounded finite sums. -/
theorem rhsSourceWeightLabelRangeLanes_sound (laneWidth : ℕ) :
    ∀ count cursor,
      let result := cert246Data.rhsSourceWeightLabelRangeLanes certRhsDegreeBound certRhsSourceCs
        certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask certRhsCoefficientWidth
        certRhsCoefficientMask laneWidth cert246Data.sigEnc cert246Data.labelEnc
        cert246Data.rhsSourceLocationT cert246Data.coeffMag count cursor
      result.bound = (∑ offset ∈ Finset.range count,
            ∑ exponent ∈ Finset.range (certRhsDegreeBound + 1),
              if certRhsActive (cursor + offset) exponent = true then
                certRhsMagnitude (cursor + offset) exponent else 0) ∧
        result.positive = (∑ offset ∈ Finset.range count,
            ∑ exponent ∈ Finset.range (certRhsDegreeBound + 1),
              if certRhsActive (cursor + offset) exponent = true ∧
                  certRhsSign (cursor + offset) = 0 then
                Nat.shiftLeft (certRhsMagnitude (cursor + offset) exponent)
                  (laneWidth * certRhsSourceLocation (cursor + offset) exponent) else 0) ∧
        result.negative = (∑ offset ∈ Finset.range count,
            ∑ exponent ∈ Finset.range (certRhsDegreeBound + 1),
              if certRhsActive (cursor + offset) exponent = true ∧
                  certRhsSign (cursor + offset) ≠ 0 then
                Nat.shiftLeft (certRhsMagnitude (cursor + offset) exponent)
                  (laneWidth * certRhsSourceLocation (cursor + offset) exponent) else 0) := by
  intro count
  induction count with
  | zero =>
      intro cursor
      simp [cert246Data.rhsSourceWeightLabelRangeLanes]
  | succ count inductionHypothesis =>
      intro cursor
      dsimp only
      rw [sum_range_head (fun label ↦
        ∑ exponent ∈ Finset.range (certRhsDegreeBound + 1),
          if certRhsActive label exponent = true then certRhsMagnitude label exponent else 0)
        cursor count]
      rw [sum_range_head (fun label ↦
        ∑ exponent ∈ Finset.range (certRhsDegreeBound + 1),
          if certRhsActive label exponent = true ∧ certRhsSign label = 0 then
            Nat.shiftLeft (certRhsMagnitude label exponent)
              (laneWidth * certRhsSourceLocation label exponent) else 0) cursor count]
      rw [sum_range_head (fun label ↦
        ∑ exponent ∈ Finset.range (certRhsDegreeBound + 1),
          if certRhsActive label exponent = true ∧ certRhsSign label ≠ 0 then
            Nat.shiftLeft (certRhsMagnitude label exponent)
              (laneWidth * certRhsSourceLocation label exponent) else 0) cursor count]
      simp only [cert246Data.rhsSourceWeightLabelRangeLanes]
      rcases inductionHypothesis cursor.succ with ⟨hbound, hpositive, hnegative⟩
      rcases rhsSourceWeightLabelLanes_sound laneWidth cursor
        (cert246Data.rhsSourceWeightLabelRangeLanes certRhsDegreeBound certRhsSourceCs
          certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask certRhsCoefficientWidth
          certRhsCoefficientMask laneWidth cert246Data.sigEnc cert246Data.labelEnc
          cert246Data.rhsSourceLocationT cert246Data.coeffMag count cursor.succ) with
        ⟨hlabelBound, hlabelPositive, hlabelNegative⟩
      constructor
      · rw [hlabelBound, hbound]
        simp only [Nat.succ_eq_add_one, Nat.add_comm, Nat.add_left_comm]
      · constructor
        · rw [hlabelPositive, hpositive]
          simp only [Nat.succ_eq_add_one, Nat.add_comm, Nat.add_left_comm]
        · rw [hlabelNegative, hnegative]
          simp only [Nat.succ_eq_add_one, Nat.add_comm, Nat.add_left_comm]

/-- Two weight-lane records are equal when their three natural components are equal. -/
theorem rhsWeightLanes_ext {left right : cert246Data.RhsWeightLanes}
    (hbound : left.bound = right.bound) (hpositive : left.positive = right.positive)
    (hnegative : left.negative = right.negative) : left = right := by
  cases left
  cases right
  simp_all

/-- Consecutive source-label ranges combine componentwise. -/
private theorem rhsSourceWeightLabelRangeLanes_add (laneWidth first second cursor : ℕ) :
    cert246Data.rhsSourceWeightLabelRangeLanes certRhsDegreeBound certRhsSourceCs
        certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask certRhsCoefficientWidth
        certRhsCoefficientMask laneWidth cert246Data.sigEnc cert246Data.labelEnc
        cert246Data.rhsSourceLocationT cert246Data.coeffMag (first + second) cursor =
      cert246Data.rhsWeightLanesMerge
        (cert246Data.rhsSourceWeightLabelRangeLanes certRhsDegreeBound certRhsSourceCs
          certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask certRhsCoefficientWidth
          certRhsCoefficientMask laneWidth cert246Data.sigEnc cert246Data.labelEnc
          cert246Data.rhsSourceLocationT cert246Data.coeffMag first cursor)
        (cert246Data.rhsSourceWeightLabelRangeLanes certRhsDegreeBound certRhsSourceCs
          certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask certRhsCoefficientWidth
          certRhsCoefficientMask laneWidth cert246Data.sigEnc cert246Data.labelEnc
          cert246Data.rhsSourceLocationT cert246Data.coeffMag second (cursor + first)) := by
  have hfull := rhsSourceWeightLabelRangeLanes_sound laneWidth (first + second) cursor
  have hfirst := rhsSourceWeightLabelRangeLanes_sound laneWidth first cursor
  have hsecond := rhsSourceWeightLabelRangeLanes_sound laneWidth second (cursor + first)
  rcases hfull with ⟨hfullBound, hfullPositive, hfullNegative⟩
  rcases hfirst with ⟨hfirstBound, hfirstPositive, hfirstNegative⟩
  rcases hsecond with ⟨hsecondBound, hsecondPositive, hsecondNegative⟩
  apply rhsWeightLanes_ext
  · simp only [cert246Data.rhsWeightLanesMerge, Nat.add_eq]
    rw [hfullBound, hfirstBound, hsecondBound, Finset.sum_range_add]
    simp only [Nat.add_assoc]
  · simp only [cert246Data.rhsWeightLanesMerge, Nat.add_eq]
    rw [hfullPositive, hfirstPositive, hsecondPositive, Finset.sum_range_add]
    simp only [Nat.add_assoc]
  · simp only [cert246Data.rhsWeightLanesMerge, Nat.add_eq]
    rw [hfullNegative, hfirstNegative, hsecondNegative, Finset.sum_range_add]
    simp only [Nat.add_assoc]

/-- The fixed-block source fold is extensionally the corresponding consecutive range scan. -/
private theorem rhsSourceWeightBlockRangeLanes_eq (laneWidth blockSize : ℕ) : ∀ count cursor,
    cert246Data.rhsSourceWeightBlockRangeLanes certRhsDegreeBound certRhsSourceCs
        certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask certRhsCoefficientWidth
        certRhsCoefficientMask laneWidth cert246Data.sigEnc cert246Data.labelEnc
        cert246Data.rhsSourceLocationT cert246Data.coeffMag blockSize count cursor =
      cert246Data.rhsSourceWeightLabelRangeLanes certRhsDegreeBound certRhsSourceCs
        certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask certRhsCoefficientWidth
        certRhsCoefficientMask laneWidth cert246Data.sigEnc cert246Data.labelEnc
        cert246Data.rhsSourceLocationT cert246Data.coeffMag (count * blockSize) cursor := by
  intro count
  induction count with
  | zero =>
      intro cursor
      simp [cert246Data.rhsSourceWeightBlockRangeLanes, cert246Data.rhsSourceWeightLabelRangeLanes]
  | succ count inductionHypothesis =>
      intro cursor
      simp only [cert246Data.rhsSourceWeightBlockRangeLanes]
      rw [inductionHypothesis]
      simpa only [Nat.add_eq, Nat.succ_mul, Nat.add_comm] using
        (rhsSourceWeightLabelRangeLanes_add laneWidth blockSize (count * blockSize) cursor).symm

/-- Chunking changes only the reduction tree, not the accumulated source lanes. -/
theorem rhsSourceWeightChunkedLanes_eq (laneWidth blockSize : ℕ) :
    cert246Data.rhsSourceWeightChunkedLanes certRhsLabelCount certRhsDegreeBound
        certRhsSourceCs certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask
        certRhsCoefficientWidth certRhsCoefficientMask laneWidth cert246Data.sigEnc
        cert246Data.labelEnc blockSize cert246Data.rhsSourceLocationT cert246Data.coeffMag =
      cert246Data.rhsSourceWeightLanes certRhsLabelCount certRhsDegreeBound certRhsSourceCs
        certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask certRhsCoefficientWidth
        certRhsCoefficientMask laneWidth cert246Data.sigEnc cert246Data.labelEnc
        cert246Data.rhsSourceLocationT cert246Data.coeffMag := by
  unfold cert246Data.rhsSourceWeightChunkedLanes cert246Data.rhsSourceWeightLanes
  by_cases hzero : blockSize = 0
  · subst blockSize
    rfl
  · have hpositive : Nat.blt 0 blockSize = true := Nat.blt_eq.mpr (Nat.pos_of_ne_zero hzero)
    rw [hpositive]
    change cert246Data.rhsWeightLanesMerge
      (cert246Data.rhsSourceWeightBlockRangeLanes certRhsDegreeBound certRhsSourceCs
        certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask certRhsCoefficientWidth
        certRhsCoefficientMask laneWidth cert246Data.sigEnc cert246Data.labelEnc
        cert246Data.rhsSourceLocationT cert246Data.coeffMag blockSize
        (certRhsLabelCount / blockSize) 0)
      (cert246Data.rhsSourceWeightLabelRangeLanes certRhsDegreeBound certRhsSourceCs
        certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask certRhsCoefficientWidth
        certRhsCoefficientMask laneWidth cert246Data.sigEnc cert246Data.labelEnc
        cert246Data.rhsSourceLocationT cert246Data.coeffMag (certRhsLabelCount % blockSize)
        (certRhsLabelCount / blockSize * blockSize)) = _
    rw [rhsSourceWeightBlockRangeLanes_eq]
    have hcombine := rhsSourceWeightLabelRangeLanes_add laneWidth
      ((certRhsLabelCount / blockSize) * blockSize) (certRhsLabelCount % blockSize) 0
    have hcount : certRhsLabelCount / blockSize * blockSize +
        certRhsLabelCount % blockSize = certRhsLabelCount := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod certRhsLabelCount blockSize
    rw [Nat.zero_add] at hcombine
    rw [hcount] at hcombine
    exact hcombine.symm

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Sparse.WeightExpected -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Expected-fold soundness for packed RHS weights -/


namespace PrimeGaps.Gap246

open Finset

/-- The expected-feature range fold equals its direct bounded finite sums. -/
theorem rhsExpectedWeightRangeLanes_sound (laneWidth : ℕ) :
    ∀ count cursor,
      let result := cert246Data.rhsExpectedWeightRangeLanes certRhsWeightCs certRhsWeightPmask
        certRhsWeightWidth certRhsWeightMask laneWidth cert246Data.rhsWeightT count cursor
      result.positive = (
          ∑ offset ∈ Finset.range count,
            let feature := cursor + offset
            let value := certRhsExpectedWeight feature
            if cert246Data.signedSign value = 0 then
              Nat.shiftLeft (cert246Data.signedMagnitude value)
                (laneWidth * feature)
            else 0) ∧
        result.negative = (
          ∑ offset ∈ Finset.range count,
            let feature := cursor + offset
            let value := certRhsExpectedWeight feature
            if cert246Data.signedSign value = 0 then 0
            else Nat.shiftLeft (cert246Data.signedMagnitude value)
              (laneWidth * feature)) ∧
        ∀ feature, cursor ≤ feature → feature < cursor + count →
          cert246Data.signedMagnitude (certRhsExpectedWeight feature) ≤ result.bound := by
  intro count
  induction count with
  | zero =>
      intro cursor
      simp [cert246Data.rhsExpectedWeightRangeLanes]
      omega
  | succ count inductionHypothesis =>
      intro cursor
      dsimp only
      rw [sum_range_head (fun feature ↦
        let value := certRhsExpectedWeight feature
        if cert246Data.signedSign value = 0 then
          Nat.shiftLeft (cert246Data.signedMagnitude value) (laneWidth * feature)
        else 0) cursor count]
      rw [sum_range_head (fun feature ↦
        let value := certRhsExpectedWeight feature
        if cert246Data.signedSign value = 0 then 0
        else Nat.shiftLeft (cert246Data.signedMagnitude value) (laneWidth * feature))
        cursor count]
      simp only [cert246Data.rhsExpectedWeightRangeLanes]
      rcases inductionHypothesis cursor.succ with ⟨hpositive, hnegative, hbound⟩
      let value := certRhsExpectedWeight cursor
      have hexpected : cert246Data.treeAt certRhsWeightCs certRhsWeightPmask certRhsWeightWidth
          certRhsWeightMask cert246Data.rhsWeightT cursor =
          certRhsExpectedWeight cursor := rfl
      rw [hexpected]
      by_cases hsign : cert246Data.signedSign value = 0
      · have hsignExpected : cert246Data.signedSign (certRhsExpectedWeight cursor) = 0 := by
          simpa only [value] using hsign
        simp only [hsignExpected, if_pos]
        constructor
        · rw [hpositive]
          simp only [Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, Nat.add_comm, Nat.add_left_comm]
        · constructor
          · rw [hnegative]
            simp only [zero_add, Nat.succ_eq_add_one, Nat.add_comm, Nat.add_left_comm]
          · intro feature hlower hupper
            rcases Nat.eq_or_lt_of_le hlower with rfl | hlower
            · exact Nat.le_max_right _ _
            · exact (hbound feature (by omega) (by omega)).trans (Nat.le_max_left _ _)
      · have hsignExpected : cert246Data.signedSign (certRhsExpectedWeight cursor) ≠ 0 := by
          simpa only [value] using hsign
        simp only [hsignExpected, if_false]
        constructor
        · rw [hpositive]
          simp only [zero_add, Nat.succ_eq_add_one, Nat.add_comm, Nat.add_left_comm]
        · constructor
          · rw [hnegative]
            simp only [Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one, Nat.add_comm, Nat.add_left_comm]
          · intro feature hlower hupper
            rcases Nat.eq_or_lt_of_le hlower with rfl | hlower
            · exact Nat.le_max_right _ _
            · exact (hbound feature (by omega) (by omega)).trans (Nat.le_max_left _ _)

/-- Consecutive expected-feature ranges combine with maximum digit bound. -/
private theorem rhsExpectedWeightRangeLanes_add (laneWidth : ℕ) :
    ∀ first second cursor,
    cert246Data.rhsExpectedWeightRangeLanes certRhsWeightCs certRhsWeightPmask
        certRhsWeightWidth certRhsWeightMask laneWidth cert246Data.rhsWeightT
        (first + second) cursor =
      cert246Data.rhsExpectedWeightLanesMerge
        (cert246Data.rhsExpectedWeightRangeLanes certRhsWeightCs certRhsWeightPmask
          certRhsWeightWidth certRhsWeightMask laneWidth cert246Data.rhsWeightT first cursor)
        (cert246Data.rhsExpectedWeightRangeLanes certRhsWeightCs certRhsWeightPmask
          certRhsWeightWidth certRhsWeightMask laneWidth cert246Data.rhsWeightT second
          (cursor + first)) := by
  intro first
  induction first with
  | zero =>
      intro second cursor
      simp [cert246Data.rhsExpectedWeightRangeLanes,
        cert246Data.rhsExpectedWeightLanesMerge]
  | succ first inductionHypothesis =>
      intro second cursor
      rw [Nat.succ_add]
      simp only [cert246Data.rhsExpectedWeightRangeLanes]
      rw [inductionHypothesis second (cursor + 1)]
      rw [show cursor + 1 + first = cursor + (first + 1) by omega]
      by_cases hsign : cert246Data.signedSign
          (cert246Data.treeAt certRhsWeightCs certRhsWeightPmask certRhsWeightWidth
            certRhsWeightMask cert246Data.rhsWeightT cursor) = 0
      · simp only [if_pos hsign, Nat.succ_eq_add_one]
        apply rhsWeightLanes_ext <;>
          simp only [cert246Data.rhsExpectedWeightLanesMerge, Nat.add_eq] <;> omega
      · simp only [if_neg hsign, Nat.succ_eq_add_one]
        apply rhsWeightLanes_ext <;>
          simp only [cert246Data.rhsExpectedWeightLanesMerge, Nat.add_eq] <;> omega

/-- The fixed-block expected fold is extensionally the corresponding consecutive range scan. -/
private theorem rhsExpectedWeightBlockRangeLanes_eq (laneWidth blockSize : ℕ) : ∀ count cursor,
    cert246Data.rhsExpectedWeightBlockRangeLanes certRhsWeightCs certRhsWeightPmask
        certRhsWeightWidth certRhsWeightMask laneWidth cert246Data.rhsWeightT blockSize count
        cursor =
      cert246Data.rhsExpectedWeightRangeLanes certRhsWeightCs certRhsWeightPmask
        certRhsWeightWidth certRhsWeightMask laneWidth cert246Data.rhsWeightT
        (count * blockSize) cursor := by
  intro count
  induction count with
  | zero =>
      intro cursor
      simp [cert246Data.rhsExpectedWeightBlockRangeLanes,
        cert246Data.rhsExpectedWeightRangeLanes]
  | succ count inductionHypothesis =>
      intro cursor
      simp only [cert246Data.rhsExpectedWeightBlockRangeLanes]
      rw [inductionHypothesis]
      simpa only [Nat.add_eq, Nat.succ_mul, Nat.add_comm] using
        (rhsExpectedWeightRangeLanes_add laneWidth blockSize (count * blockSize) cursor).symm

/-- Chunking changes only the reduction tree of the expected-weight lanes. -/
theorem rhsExpectedWeightChunkedLanes_eq (laneWidth blockSize : ℕ) :
    cert246Data.rhsExpectedWeightChunkedLanes certRhsFeatureCount certRhsWeightCs
        certRhsWeightPmask certRhsWeightWidth certRhsWeightMask laneWidth blockSize
        cert246Data.rhsWeightT =
      cert246Data.rhsExpectedWeightLanes certRhsFeatureCount certRhsWeightCs
        certRhsWeightPmask certRhsWeightWidth certRhsWeightMask laneWidth
        cert246Data.rhsWeightT := by
  unfold cert246Data.rhsExpectedWeightChunkedLanes cert246Data.rhsExpectedWeightLanes
  by_cases hzero : blockSize = 0
  · subst blockSize
    rfl
  · have hpositive : Nat.blt 0 blockSize = true :=
      Nat.blt_eq.mpr (Nat.pos_of_ne_zero hzero)
    rw [hpositive]
    change cert246Data.rhsExpectedWeightLanesMerge
      (cert246Data.rhsExpectedWeightBlockRangeLanes certRhsWeightCs certRhsWeightPmask
        certRhsWeightWidth certRhsWeightMask laneWidth cert246Data.rhsWeightT blockSize
        (certRhsFeatureCount / blockSize) 0)
      (cert246Data.rhsExpectedWeightRangeLanes certRhsWeightCs certRhsWeightPmask
        certRhsWeightWidth certRhsWeightMask laneWidth cert246Data.rhsWeightT
        (certRhsFeatureCount % blockSize) (certRhsFeatureCount / blockSize * blockSize)) = _
    rw [rhsExpectedWeightBlockRangeLanes_eq]
    have hcombine := rhsExpectedWeightRangeLanes_add laneWidth
      ((certRhsFeatureCount / blockSize) * blockSize) (certRhsFeatureCount % blockSize) 0
    have hcount : certRhsFeatureCount / blockSize * blockSize +
        certRhsFeatureCount % blockSize = certRhsFeatureCount := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod certRhsFeatureCount blockSize
    rw [Nat.zero_add] at hcombine
    rw [hcount] at hcombine
    exact hcombine.symm

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Sparse.WeightCore -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Checkpoint soundness for packed RHS weights -/


namespace PrimeGaps.Gap246

open Finset

/-- A successful componentwise lane comparison is equality of the records. -/
theorem rhsWeightLanesEqCheck_sound {actual expected : cert246Data.RhsWeightLanes}
    (hcheck : cert246Data.rhsWeightLanesEqCheck actual expected = true) :
    actual = expected := by
  unfold cert246Data.rhsWeightLanesEqCheck at hcheck
  simp only [Bool.and'_eq_and, Bool.and_eq_true, Nat.beq_eq] at hcheck
  exact rhsWeightLanes_ext hcheck.1 hcheck.2.1 hcheck.2.2

/-- Verified source checkpoints replace every full block in the bounded block fold. -/
private theorem rhsSourceWeightBlockRangeLanes_eq_checkpoints (laneWidth blockSize : ℕ)
    (bound positive negative : Lean.RArray ℕ)
    (hchecks : ∀ block < certRhsLabelCount / blockSize,
      certRhsSourceCheckpointBlockCheck laneWidth blockSize block bound positive negative =
        true) :
    ∀ count block, block + count ≤ certRhsLabelCount / blockSize →
      cert246Data.rhsSourceWeightBlockRangeLanes certRhsDegreeBound certRhsSourceCs
          certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask
          certRhsCoefficientWidth certRhsCoefficientMask laneWidth cert246Data.sigEnc
          cert246Data.labelEnc cert246Data.rhsSourceLocationT cert246Data.coeffMag blockSize
          count (block * blockSize) =
        cert246Data.rhsSourceWeightCheckpointFold bound positive negative count block := by
  intro count
  induction count with
  | zero =>
      intro block _
      simp [cert246Data.rhsSourceWeightBlockRangeLanes,
        cert246Data.rhsSourceWeightCheckpointFold]
  | succ count inductionHypothesis =>
      intro block hbound
      have hblock : block < certRhsLabelCount / blockSize := by omega
      have hcheck := hchecks block hblock
      unfold certRhsSourceCheckpointBlockCheck
        cert246Data.rhsSourceWeightCheckpointBlockCheck at hcheck
      have hfull : Nat.blt block (certRhsLabelCount / blockSize) = true :=
        Nat.blt_eq.mpr hblock
      simp only [hfull, Nat.mul_eq] at hcheck
      have hhead := rhsWeightLanesEqCheck_sound hcheck
      simp only [cert246Data.rhsSourceWeightBlockRangeLanes,
        cert246Data.rhsSourceWeightCheckpointFold, Nat.add_eq]
      rw [show block * blockSize + blockSize = (block + 1) * blockSize by
        simp only [Nat.add_mul, one_mul]]
      rw [inductionHypothesis (block + 1) (by omega), hhead]

/-- Verified expected checkpoints replace every full block in the bounded block fold. -/
private theorem rhsExpectedWeightBlockRangeLanes_eq_checkpoints (laneWidth blockSize : ℕ)
    (bound positive negative : Lean.RArray ℕ)
    (hchecks : ∀ block < certRhsFeatureCount / blockSize,
      certRhsExpectedCheckpointBlockCheck laneWidth blockSize block bound positive negative =
        true) :
    ∀ count block, block + count ≤ certRhsFeatureCount / blockSize →
      cert246Data.rhsExpectedWeightBlockRangeLanes certRhsWeightCs certRhsWeightPmask
          certRhsWeightWidth certRhsWeightMask laneWidth cert246Data.rhsWeightT blockSize count
          (block * blockSize) =
        cert246Data.rhsExpectedWeightCheckpointFold bound positive negative count block := by
  intro count
  induction count with
  | zero =>
      intro block _
      simp [cert246Data.rhsExpectedWeightBlockRangeLanes,
        cert246Data.rhsExpectedWeightCheckpointFold]
  | succ count inductionHypothesis =>
      intro block hbound
      have hblock : block < certRhsFeatureCount / blockSize := by omega
      have hcheck := hchecks block hblock
      unfold certRhsExpectedCheckpointBlockCheck
        cert246Data.rhsExpectedWeightCheckpointBlockCheck at hcheck
      have hfull : Nat.blt block (certRhsFeatureCount / blockSize) = true :=
        Nat.blt_eq.mpr hblock
      simp only [hfull, Nat.mul_eq] at hcheck
      have hhead := rhsWeightLanesEqCheck_sound hcheck
      simp only [cert246Data.rhsExpectedWeightBlockRangeLanes,
        cert246Data.rhsExpectedWeightCheckpointFold, Nat.add_eq]
      rw [show block * blockSize + blockSize = (block + 1) * blockSize by
        simp only [Nat.add_mul, one_mul]]
      rw [inductionHypothesis (block + 1) (by omega), hhead]

/-- All verified source blocks identify the chunked source fold with its proposed checkpoints. -/
theorem rhsSourceWeightChunkedLanes_eq_checkpoints (laneWidth blockSize : ℕ)
    (bound positive negative : Lean.RArray ℕ)
    (hpositive : 0 < blockSize)
    (hchecks : ∀ block < certRhsLabelCount / blockSize + 1,
      certRhsSourceCheckpointBlockCheck laneWidth blockSize block bound positive negative =
        true) :
    cert246Data.rhsSourceWeightChunkedLanes certRhsLabelCount certRhsDegreeBound
        certRhsSourceCs certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask
        certRhsCoefficientWidth certRhsCoefficientMask laneWidth cert246Data.sigEnc
        cert246Data.labelEnc blockSize cert246Data.rhsSourceLocationT cert246Data.coeffMag =
      cert246Data.rhsWeightLanesMerge
        (cert246Data.rhsSourceWeightCheckpointFold bound positive negative
          (certRhsLabelCount / blockSize) 0)
        (cert246Data.rhsWeightCheckpointAt bound positive negative
          (certRhsLabelCount / blockSize)) := by
  unfold cert246Data.rhsSourceWeightChunkedLanes
  have hrawPositive : Nat.blt 0 blockSize = true := Nat.blt_eq.mpr hpositive
  rw [hrawPositive]
  change cert246Data.rhsWeightLanesMerge
    (cert246Data.rhsSourceWeightBlockRangeLanes certRhsDegreeBound certRhsSourceCs
      certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask certRhsCoefficientWidth
      certRhsCoefficientMask laneWidth cert246Data.sigEnc cert246Data.labelEnc
      cert246Data.rhsSourceLocationT cert246Data.coeffMag blockSize
      (certRhsLabelCount / blockSize) 0)
    (cert246Data.rhsSourceWeightLabelRangeLanes certRhsDegreeBound certRhsSourceCs
      certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask certRhsCoefficientWidth
      certRhsCoefficientMask laneWidth cert246Data.sigEnc cert246Data.labelEnc
      cert246Data.rhsSourceLocationT cert246Data.coeffMag (certRhsLabelCount % blockSize)
      (certRhsLabelCount / blockSize * blockSize)) = _
  have hfold := rhsSourceWeightBlockRangeLanes_eq_checkpoints laneWidth blockSize bound
    positive negative (fun block hblock ↦ hchecks block (by omega))
    (certRhsLabelCount / blockSize) 0 (by omega)
  simp only [Nat.zero_mul] at hfold
  rw [hfold]
  have hremainder := hchecks (certRhsLabelCount / blockSize) (by omega)
  unfold certRhsSourceCheckpointBlockCheck
    cert246Data.rhsSourceWeightCheckpointBlockCheck at hremainder
  have hself : Nat.blt (certRhsLabelCount / blockSize)
      (certRhsLabelCount / blockSize) = false :=
    Bool.eq_false_of_not_eq_true fun h ↦ (Nat.blt_eq.mp h).false
  simp only [hself, Nat.mul_eq] at hremainder
  rw [rhsWeightLanesEqCheck_sound hremainder]

/-- All verified expected blocks identify the chunked feature fold with its checkpoints. -/
theorem rhsExpectedWeightChunkedLanes_eq_checkpoints (laneWidth blockSize : ℕ)
    (bound positive negative : Lean.RArray ℕ)
    (hpositive : 0 < blockSize)
    (hchecks : ∀ block < certRhsFeatureCount / blockSize + 1,
      certRhsExpectedCheckpointBlockCheck laneWidth blockSize block bound positive negative =
        true) :
    cert246Data.rhsExpectedWeightChunkedLanes certRhsFeatureCount certRhsWeightCs
        certRhsWeightPmask certRhsWeightWidth certRhsWeightMask laneWidth blockSize
        cert246Data.rhsWeightT =
      cert246Data.rhsExpectedWeightLanesMerge
        (cert246Data.rhsExpectedWeightCheckpointFold bound positive negative
          (certRhsFeatureCount / blockSize) 0)
        (cert246Data.rhsWeightCheckpointAt bound positive negative
          (certRhsFeatureCount / blockSize)) := by
  unfold cert246Data.rhsExpectedWeightChunkedLanes
  have hrawPositive : Nat.blt 0 blockSize = true := Nat.blt_eq.mpr hpositive
  rw [hrawPositive]
  change cert246Data.rhsExpectedWeightLanesMerge
    (cert246Data.rhsExpectedWeightBlockRangeLanes certRhsWeightCs certRhsWeightPmask
      certRhsWeightWidth certRhsWeightMask laneWidth cert246Data.rhsWeightT blockSize
      (certRhsFeatureCount / blockSize) 0)
    (cert246Data.rhsExpectedWeightRangeLanes certRhsWeightCs certRhsWeightPmask
      certRhsWeightWidth certRhsWeightMask laneWidth cert246Data.rhsWeightT
      (certRhsFeatureCount % blockSize) (certRhsFeatureCount / blockSize * blockSize)) = _
  have hfold := rhsExpectedWeightBlockRangeLanes_eq_checkpoints laneWidth blockSize bound
    positive negative (fun block hblock ↦ hchecks block (by omega))
    (certRhsFeatureCount / blockSize) 0 (by omega)
  simp only [Nat.zero_mul] at hfold
  rw [hfold]
  have hremainder := hchecks (certRhsFeatureCount / blockSize) (by omega)
  unfold certRhsExpectedCheckpointBlockCheck
    cert246Data.rhsExpectedWeightCheckpointBlockCheck at hremainder
  have hself : Nat.blt (certRhsFeatureCount / blockSize)
      (certRhsFeatureCount / blockSize) = false :=
    Bool.eq_false_of_not_eq_true fun h ↦ (Nat.blt_eq.mp h).false
  simp only [hself, Nat.mul_eq] at hremainder
  rw [rhsWeightLanesEqCheck_sound hremainder]

/-- Independently verified partial lanes imply the original global RHS weight check. -/
theorem rhsWeightEncodingCheck_of_checkpoints (laneWidth sourceBlockSize expectedBlockSize : ℕ)
    (sourceBound sourcePositive sourceNegative expectedBound expectedPositive expectedNegative :
      Lean.RArray ℕ)
    (hsourcePositive : 0 < sourceBlockSize) (hexpectedPositive : 0 < expectedBlockSize)
    (hsource : ∀ block < certRhsLabelCount / sourceBlockSize + 1,
      certRhsSourceCheckpointBlockCheck laneWidth sourceBlockSize block sourceBound
        sourcePositive sourceNegative = true)
    (hexpected : ∀ block < certRhsFeatureCount / expectedBlockSize + 1,
      certRhsExpectedCheckpointBlockCheck laneWidth expectedBlockSize block expectedBound
        expectedPositive expectedNegative = true)
    (hbalance : cert246Data.rhsWeightCheckpointBalanceCheck laneWidth
      (certRhsLabelCount / sourceBlockSize) (certRhsFeatureCount / expectedBlockSize)
      sourceBound sourcePositive sourceNegative expectedBound expectedPositive expectedNegative =
        true) :
    cert246Data.rhsWeightEncodingCheck certRhsLabelCount certRhsFeatureCount certRhsDegreeBound
        certRhsSourceCs certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask
        certRhsCoefficientWidth certRhsCoefficientMask certRhsWeightCs certRhsWeightPmask
        certRhsWeightWidth certRhsWeightMask laneWidth cert246Data.sigEnc cert246Data.labelEnc
        cert246Data.rhsSourceLocationT cert246Data.coeffMag cert246Data.rhsWeightT = true := by
  unfold cert246Data.rhsWeightEncodingCheck
  rw [← rhsSourceWeightChunkedLanes_eq laneWidth sourceBlockSize,
    ← rhsExpectedWeightChunkedLanes_eq laneWidth expectedBlockSize]
  rw [rhsSourceWeightChunkedLanes_eq_checkpoints laneWidth sourceBlockSize sourceBound
      sourcePositive sourceNegative hsourcePositive hsource,
    rhsExpectedWeightChunkedLanes_eq_checkpoints laneWidth expectedBlockSize expectedBound
      expectedPositive expectedNegative hexpectedPositive hexpected]
  simpa only [cert246Data.rhsWeightCheckpointBalanceCheck] using hbalance

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Sparse.WeightDigits -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Digit reconstruction for carry-free packed RHS weights -/


namespace PrimeGaps.Gap246

open Finset

/-- Reindex a rectangular shifted sum as one carry-free lane code. -/
theorem rhsShiftedSum_eq_laneCode (outerCount innerCount featureCount laneWidth : ℕ)
    (enabled : ℕ → ℕ → Bool) (location magnitude : ℕ → ℕ → ℕ)
    (hlocation : ∀ outer < outerCount, ∀ inner < innerCount,
      enabled outer inner = true → location outer inner < featureCount) :
    (∑ outer ∈ Finset.range outerCount, ∑ inner ∈ Finset.range innerCount,
        if enabled outer inner = true then
          Nat.shiftLeft (magnitude outer inner) (laneWidth * location outer inner)
        else 0) =
      rhsWeightLaneCode (2 ^ laneWidth) (fun (feature : Fin featureCount) ↦
        ∑ outer ∈ Finset.range outerCount, ∑ inner ∈ Finset.range innerCount,
          if enabled outer inner = true ∧ location outer inner = feature.val then
            magnitude outer inner
          else 0) := by
  symm
  unfold rhsWeightLaneCode
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro outer houter
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro inner hinner
  by_cases henabled : enabled outer inner = true
  · have hlocation' := hlocation outer (Finset.mem_range.mp houter) inner
      (Finset.mem_range.mp hinner) henabled
    let feature : Fin featureCount := ⟨location outer inner, hlocation'⟩
    rw [Finset.sum_eq_single feature]
    · simp only [henabled, true_and, if_true, feature]
      symm
      rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, pow_mul]
    · intro other _ hne
      have hvalue : location outer inner ≠ other.val := by
        intro heq
        exact hne (Fin.ext heq.symm)
      simp [hvalue]
    · simp
  · simp [henabled]

/-- Every source digit is bounded by the total active source magnitude. -/
theorem certRhsSourceDigit_le_bound (positive : Bool) (feature : Fin certRhsFeatureCount) :
    certRhsSourceDigit positive feature ≤ certRhsSourceBound := by
  unfold certRhsSourceDigit certRhsSourceBound
  apply Finset.sum_le_sum
  intro label hlabel
  apply Finset.sum_le_sum
  intro exponent hexponent
  by_cases hselected : certRhsActive label exponent = true ∧
      (certRhsSign label = 0) = (positive = true) ∧
      certRhsSourceLocation label exponent = feature.val
  · rw [if_pos hselected, if_pos hselected.1]
  · rw [if_neg hselected]
    exact Nat.zero_le _

/-- The two unsigned source digits at one feature are their direct signed rectangular sum. -/
theorem certRhsSourceDigit_sub (feature : Fin certRhsFeatureCount) :
    (certRhsSourceDigit true feature : ℤ) - certRhsSourceDigit false feature =
      ∑ label ∈ Finset.range certRhsLabelCount,
        ∑ exponent ∈ Finset.range (certRhsDegreeBound + 1),
          if certRhsActive label exponent = true ∧
              certRhsSourceLocation label exponent = feature.val then
            if certRhsSign label = 0 then (certRhsMagnitude label exponent : ℤ)
            else -(certRhsMagnitude label exponent : ℤ)
          else 0 := by
  unfold certRhsSourceDigit
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro label hlabel
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro exponent hexponent
  by_cases hactive : certRhsActive label exponent = true
  · by_cases hlocation : certRhsSourceLocation label exponent = feature.val
    · by_cases hsign : certRhsSign label = 0 <;> simp [hactive, hlocation, hsign]
    · simp [hactive, hlocation]
  · simp [hactive]

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.Sparse.WeightSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Final soundness of carry-free packed RHS weight lanes -/


namespace PrimeGaps.Gap246

open Finset

/-- A successful carry-free raw check recovers every proposed signed feature weight as the
difference of its positive and negative source-transition fibers. -/
theorem rhsWeightEncodingCheck_sound (laneWidth : ℕ) (hlaneWidth : 0 < laneWidth)
    (hlocation : ∀ label < certRhsLabelCount, ∀ exponent < certRhsDegreeBound + 1,
      certRhsActive label exponent = true →
        certRhsSourceLocation label exponent < certRhsFeatureCount)
    (hcheck : cert246Data.rhsWeightEncodingCheck certRhsLabelCount certRhsFeatureCount
      certRhsDegreeBound certRhsSourceCs certRhsSourcePmask certRhsCoefficientCs
      certRhsCoefficientPmask certRhsCoefficientWidth certRhsCoefficientMask certRhsWeightCs
      certRhsWeightPmask certRhsWeightWidth certRhsWeightMask laneWidth cert246Data.sigEnc
      cert246Data.labelEnc cert246Data.rhsSourceLocationT cert246Data.coeffMag
      cert246Data.rhsWeightT = true) :
    ∀ feature : Fin certRhsFeatureCount, signedValue (certRhsExpectedWeight feature) =
      (certRhsSourceDigit true feature : ℤ) - certRhsSourceDigit false feature := by
  let source := cert246Data.rhsSourceWeightLanes certRhsLabelCount certRhsDegreeBound
    certRhsSourceCs certRhsSourcePmask certRhsCoefficientCs certRhsCoefficientPmask
    certRhsCoefficientWidth certRhsCoefficientMask laneWidth cert246Data.sigEnc
    cert246Data.labelEnc cert246Data.rhsSourceLocationT cert246Data.coeffMag
  let expected := cert246Data.rhsExpectedWeightLanes certRhsFeatureCount certRhsWeightCs
    certRhsWeightPmask certRhsWeightWidth certRhsWeightMask laneWidth cert246Data.rhsWeightT
  unfold cert246Data.rhsWeightEncodingCheck at hcheck
  change Bool.and' (Nat.blt (source.bound + expected.bound) (2 ^ laneWidth))
      (Nat.beq (source.positive + expected.negative)
        (source.negative + expected.positive)) = true at hcheck
  rw [Bool.and'_eq_and, Bool.and_eq_true] at hcheck
  obtain ⟨hboundRaw, hcodeRaw⟩ := hcheck
  have hbound : source.bound + expected.bound < 2 ^ laneWidth :=
    Nat.blt_eq.mp hboundRaw
  have hcode : source.positive + expected.negative =
      source.negative + expected.positive := Nat.beq_eq.mp hcodeRaw
  have hsource := rhsSourceWeightLabelRangeLanes_sound laneWidth certRhsLabelCount 0
  change source.bound = _ ∧ source.positive = _ ∧ source.negative = _ at hsource
  rcases hsource with ⟨hsourceBound, hsourcePositiveRaw, hsourceNegativeRaw⟩
  have hsourceBound' : source.bound = certRhsSourceBound := by
    simpa only [certRhsSourceBound, Nat.zero_add] using hsourceBound
  have hsourcePositive : source.positive =
      rhsWeightLaneCode (2 ^ laneWidth) (certRhsSourceDigit true) := by
    rw [hsourcePositiveRaw]
    have h := rhsShiftedSum_eq_laneCode certRhsLabelCount (certRhsDegreeBound + 1)
      certRhsFeatureCount laneWidth
      (fun label exponent ↦ (certRhsActive label exponent) &&
        (Nat.beq (certRhsSign label) 0)) certRhsSourceLocation certRhsMagnitude (by
          intro label hlabel exponent hexponent henabled
          rw [Bool.and_eq_true] at henabled
          exact hlocation label hlabel exponent hexponent henabled.1)
    have hdigit :
        (fun feature : Fin certRhsFeatureCount ↦
          ∑ label ∈ Finset.range certRhsLabelCount,
            ∑ exponent ∈ Finset.range (certRhsDegreeBound + 1),
              if (certRhsActive label exponent = true ∧ certRhsSign label = 0) ∧
                  certRhsSourceLocation label exponent = feature.val then
                certRhsMagnitude label exponent
              else 0) = certRhsSourceDigit true := by
      funext feature
      simp [certRhsSourceDigit, and_assoc]
    rw [← hdigit]
    simpa only [Bool.and_eq_true, Nat.beq_eq, Nat.zero_add] using h
  have hsourceNegative : source.negative =
      rhsWeightLaneCode (2 ^ laneWidth) (certRhsSourceDigit false) := by
    rw [hsourceNegativeRaw]
    have h := rhsShiftedSum_eq_laneCode certRhsLabelCount (certRhsDegreeBound + 1)
      certRhsFeatureCount laneWidth
      (fun label exponent ↦ (certRhsActive label exponent) &&
        (decide (certRhsSign label ≠ 0))) certRhsSourceLocation certRhsMagnitude (by
          intro label hlabel exponent hexponent henabled
          rw [Bool.and_eq_true] at henabled
          exact hlocation label hlabel exponent hexponent henabled.1)
    have hdigit :
        (fun feature : Fin certRhsFeatureCount ↦
          ∑ label ∈ Finset.range certRhsLabelCount,
            ∑ exponent ∈ Finset.range (certRhsDegreeBound + 1),
              if (certRhsActive label exponent = true ∧ certRhsSign label ≠ 0) ∧
                  certRhsSourceLocation label exponent = feature.val then
                certRhsMagnitude label exponent
              else 0) = certRhsSourceDigit false := by
      funext feature
      simp [certRhsSourceDigit, and_assoc]
    rw [← hdigit]
    simpa only [Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add] using h
  have hexpected := rhsExpectedWeightRangeLanes_sound laneWidth certRhsFeatureCount 0
  change expected.positive = _ ∧ expected.negative = _ ∧ _ at hexpected
  rcases hexpected with ⟨hexpectedPositiveRaw, hexpectedNegativeRaw, hexpectedBound⟩
  have hexpectedPositive : expected.positive =
      rhsWeightLaneCode (2 ^ laneWidth) (certRhsExpectedDigit true) := by
    rw [hexpectedPositiveRaw]
    unfold rhsWeightLaneCode certRhsExpectedDigit
    symm
    let term : ℕ → ℕ := fun index ↦
      (let value := certRhsExpectedWeight index
       if (cert246Data.signedSign value = 0) = (true = true) then
         cert246Data.signedMagnitude value else 0) *
        (2 ^ laneWidth) ^ index
    change (∑ index : Fin certRhsFeatureCount, term index.val) = _
    rw [Fin.sum_univ_eq_sum_range term]
    apply Finset.sum_congr rfl
    intro feature hfeature
    simp only [Nat.zero_add]
    by_cases hsign : cert246Data.signedSign (certRhsExpectedWeight feature) = 0
    · simp [term, hsign, Nat.shiftLeft_eq', Nat.shiftLeft_eq, pow_mul]
    · simp [term, hsign]
  have hexpectedNegative : expected.negative =
      rhsWeightLaneCode (2 ^ laneWidth) (certRhsExpectedDigit false) := by
    rw [hexpectedNegativeRaw]
    unfold rhsWeightLaneCode certRhsExpectedDigit
    symm
    let term : ℕ → ℕ := fun index ↦
      (let value := certRhsExpectedWeight index
       if (cert246Data.signedSign value = 0) = (false = true) then
         cert246Data.signedMagnitude value else 0) *
        (2 ^ laneWidth) ^ index
    change (∑ index : Fin certRhsFeatureCount, term index.val) = _
    rw [Fin.sum_univ_eq_sum_range term]
    apply Finset.sum_congr rfl
    intro feature hfeature
    simp only [Nat.zero_add]
    by_cases hsign : cert246Data.signedSign (certRhsExpectedWeight feature) = 0
    · simp [term, hsign]
    · simp [term, hsign, Nat.shiftLeft_eq', Nat.shiftLeft_eq, pow_mul]
  have hbalance := rhsWeightLaneBalance_sound (certRhsSourceDigit true)
    (certRhsSourceDigit false) (certRhsExpectedDigit true) (certRhsExpectedDigit false)
    (fun feature ↦ hsourceBound' ▸ certRhsSourceDigit_le_bound true feature)
    (fun feature ↦ hsourceBound' ▸ certRhsSourceDigit_le_bound false feature)
    (fun feature ↦ by
      unfold certRhsExpectedDigit
      have hmagnitude := hexpectedBound feature.val (by omega) (by omega)
      change cert246Data.signedMagnitude (certRhsExpectedWeight feature) ≤ expected.bound
        at hmagnitude
      by_cases hsign : cert246Data.signedSign (certRhsExpectedWeight feature) = 0
      · simpa [hsign] using hmagnitude
      · simp [hsign])
    (fun feature ↦ by
      unfold certRhsExpectedDigit
      have hmagnitude := hexpectedBound feature.val (by omega) (by omega)
      change cert246Data.signedMagnitude (certRhsExpectedWeight feature) ≤ expected.bound
        at hmagnitude
      by_cases hsign : cert246Data.signedSign (certRhsExpectedWeight feature) = 0
      · simp [hsign]
      · simpa [hsign] using hmagnitude)
    hlaneWidth hbound (by
      rw [← hsourcePositive, ← hsourceNegative, ← hexpectedPositive,
        ← hexpectedNegative]
      exact hcode)
  intro feature
  have hdigit := hbalance feature
  rw [← hdigit]
  unfold certRhsExpectedDigit signedValue
  by_cases hsign : cert246Data.signedSign (certRhsExpectedWeight feature) = 0 <;> simp [hsign]

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.RHS.WeightBridge -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # Concrete bridge for the carry-free RHS feature-weight check -/


open scoped Nat

namespace PrimeGaps.Gap246

open Finset

/-- Successful first-order key checks for every source label. -/
def CertRhsFeatureKeyChecks : Prop :=
  ∀ label < 1295,
    cert246Data.rhsFeatureKeyLabelCheck 1504 25 10 1023 10 1023
      cert246Data.sigEnc cert246Data.labelEnc cert246Data.rhsFeatureEnc
      cert246Data.rhsSourceLocationT cert246Data.eraseTargetT label = true

private theorem certSignatureHasExponent_iff (row : Fin 272) (exponent : ℕ) :
    cert246Data.rhsSignatureHasExponent
        (cert246Data.sigField cert246Data.sigEnc row) exponent = true ↔
      exponent ∈ insert 0 (certSig row).toFinset := by
  rw [rhsSignatureHasExponent_sound, Finset.mem_insert]
  constructor
  · rintro (rfl | ⟨position, hposition, hvalue⟩)
    · exact Or.inl rfl
    · apply Or.inr
      apply List.mem_toFinset.mpr
      have hexponent : exponent ∈ PrimeGaps.Gap246.sigOf cert246Data.sigEnc row := by
        rw [PrimeGaps.Gap246.sigOf, PrimeGaps.Gap246.decodeSig_eq_map]
        simp only [Multiset.mem_coe, List.mem_map, List.mem_range]
        exact ⟨position, hposition, hvalue⟩
      rw [← certSig_coe row] at hexponent
      exact Multiset.mem_coe.mp hexponent
  · rintro (rfl | hexponent)
    · exact Or.inl rfl
    · apply Or.inr
      have hexponent' : exponent ∈ PrimeGaps.Gap246.sigOf cert246Data.sigEnc row := by
        rw [← certSig_coe row]
        exact Multiset.mem_coe.mpr (List.mem_toFinset.mp hexponent)
      rw [PrimeGaps.Gap246.sigOf, PrimeGaps.Gap246.decodeSig_eq_map] at hexponent'
      simp only [Multiset.mem_coe, List.mem_map, List.mem_range] at hexponent'
      exact hexponent'

/-- The raw bounded-alphabet predicate recognizes exactly the mathematical transitions of one
source label. -/
theorem certRhsActive_iff (label : Fin 1295) (exponent : Fin 26) :
    certRhsActive label exponent = true ↔
      exponent.val ∈ insert 0 (certSig (certLabelSignature label)).toFinset := by
  unfold certRhsActive certRhsSignatureField certRhsLabelField
  change cert246Data.rhsSignatureHasExponent
      (cert246Data.sigField cert246Data.sigEnc (certLabelSignature label)) exponent = true ↔ _
  exact certSignatureHasExponent_iff (certLabelSignature label) exponent

private theorem certRhsSourceLocation_bound (hchecks : CertRhsFeatureKeyChecks) (label : ℕ)
    (hlabel : label < 1295) (exponent : ℕ) (hexponent : exponent < 26)
    (hactive : certRhsActive label exponent = true) :
    certRhsSourceLocation label exponent < 1504 := by
  let labelFin : Fin 1295 := ⟨label, hlabel⟩
  let exponentFin : Fin 26 := ⟨exponent, hexponent⟩
  have hexponentMem : exponent ∈ insert 0 (certSig (certLabelSignature labelFin)).toFinset :=
    (certRhsActive_iff labelFin exponentFin).mp hactive
  have hlabelCheck := rhsFeatureKeyLabelCheck_sound (hchecks label hlabel)
  have hentry : cert246Data.rhsFeatureKeyAt 1504 25 10 1023 10 1023
      cert246Data.labelEnc cert246Data.rhsFeatureEnc
      cert246Data.rhsSourceLocationT cert246Data.eraseTargetT label exponent = true := by
    rcases Finset.mem_insert.mp hexponentMem with hzero | hmember
    · simpa only [hzero] using hlabelCheck.1
    · have hmember' : exponent ∈ PrimeGaps.Gap246.sigOf cert246Data.sigEnc
          (certLabelSignature labelFin) := by
        rw [← certSig_coe (certLabelSignature labelFin)]
        exact Multiset.mem_coe.mpr (List.mem_toFinset.mp hmember)
      rw [PrimeGaps.Gap246.sigOf, PrimeGaps.Gap246.decodeSig_eq_map] at hmember'
      simp only [Multiset.mem_coe, List.mem_map, List.mem_range] at hmember'
      obtain ⟨position, hposition, hvalue⟩ := hmember'
      have hposition' : position < cert246Data.sigCount
          (cert246Data.sigField cert246Data.sigEnc
            (cert246Data.labelSignature (cert246Data.labelField cert246Data.labelEnc label))) := by
        simpa only [certLabelSignature, certLabelField, labelFin] using hposition
      have hpositionCheck := hlabelCheck.2 position hposition'
      have hvalue' : 2 * cert246Data.sigNib
          (cert246Data.sigField cert246Data.sigEnc
            (cert246Data.labelSignature (cert246Data.labelField cert246Data.labelEnc label)))
            position = exponent := by
        simpa only [certLabelSignature, certLabelField, labelFin] using hvalue
      rwa [hvalue'] at hpositionCheck
  have hsound := rhsFeatureKeyAt_sound hentry
  dsimp only at hsound
  norm_num at hsound
  simpa only [certRhsSourceLocation, certRhsSourceCs, certRhsSourcePmask, certRhsDegreeBound]
    using hsound.1

/-- Every active concrete source transition addresses a valid packed feature lane. -/
theorem certRhsWeightLocations_bound (hchecks : CertRhsFeatureKeyChecks) :
    ∀ label < certRhsLabelCount, ∀ exponent < certRhsDegreeBound + 1,
      certRhsActive label exponent = true →
        certRhsSourceLocation label exponent < certRhsFeatureCount := by
  intro label hlabel exponent hexponent hactive
  apply certRhsSourceLocation_bound hchecks label
      (by simpa only [certRhsLabelCount] using hlabel) exponent
      (by simpa only [certRhsDegreeBound] using hexponent)
  simpa only using hactive

private theorem certRhsRawLocation (hchecks : CertRhsFeatureKeyChecks) (label : Fin 1295)
    (exponent : Fin 26)
    (hexponent : exponent.val ∈ insert 0 (certSig (certLabelSignature label)).toFinset) :
    certRhsSourceLocation label exponent =
      (preEpsWitnessInt.rhsLocateTransition certRhsLocations
        ⟨label, exponent.val, hexponent⟩).val := by
  have hactive := (certRhsActive_iff label exponent).mpr hexponent
  have hbound := certRhsSourceLocation_bound hchecks label label.isLt exponent
    exponent.isLt hactive
  unfold PreEpsCertificateExplicitDagInt.rhsLocateTransition certRhsLocations
  simp only [PreEpsCertificateExplicitDagInt.rhsTransitionExponent, Fin.val_mk]
  rw [Nat.mod_eq_of_lt]
  · rfl
  · simpa only [certRhsSourceLocation, certRhsSourceCs, certRhsSourcePmask, certRhsDegreeBound]
      using hbound

set_option exponentiation.threshold 1000 in
private theorem certRhsRawTransitionWeight (label : Fin 1295) (exponent : ℕ)
    (hexponent : exponent ∈ insert 0 (certSig (certLabelSignature label)).toFinset) :
    (if certRhsSign label = 0 then (certRhsMagnitude label exponent : ℤ)
      else - (certRhsMagnitude label exponent : ℤ)) =
      preEpsWitnessInt.rhsTransitionWeight certFactorTables ⟨label, exponent, hexponent⟩ := by
  simp only [certRhsSign, certRhsLabelField, certRhsMagnitude, certRhsCoefficientCs,
    certRhsCoefficientPmask, certRhsCoefficientWidth, certRhsCoefficientMask, certRhsDegreeBound]
  unfold PreEpsCertificateExplicitDagInt.rhsTransitionWeight
    certFactorTables directEpsPairFactorTables marginalFactorInt preEpsWitnessInt
    certLabelCoefficient certLabelA certLabelField
  dsimp only
  change (if cert246Data.labelSign (cert246Data.labelField cert246Data.labelEnc label) = 0 then
      ((cert246Data.treeAt 9 511 128 (2 ^ 128 - 1) cert246Data.coeffMag label *
        exponent ! *
        (cert246Data.labelA (cert246Data.labelField cert246Data.labelEnc label)) ! *
        Nat.descFactorial 26 (25 -
          (cert246Data.labelA (cert246Data.labelField cert246Data.labelEnc label) +
            exponent)) : ℕ) : ℤ)
    else - ((cert246Data.treeAt 9 511 128 (2 ^ 128 - 1) cert246Data.coeffMag label *
        exponent ! *
        (cert246Data.labelA (cert246Data.labelField cert246Data.labelEnc label)) ! *
        Nat.descFactorial 26 (25 -
          (cert246Data.labelA (cert246Data.labelField cert246Data.labelEnc label) +
            exponent)) : ℕ) : ℤ)) =
    (if cert246Data.labelSign (cert246Data.labelField cert246Data.labelEnc label) = 1 then
        -(cert246Data.treeAt 9 511 128 (2 ^ 128 - 1) cert246Data.coeffMag label : ℤ)
      else cert246Data.treeAt 9 511 128 (2 ^ 128 - 1) cert246Data.coeffMag label) *
      ((exponent ! *
        (cert246Data.labelA (cert246Data.labelField cert246Data.labelEnc label)) ! *
        Nat.descFactorial 26 (25 -
          (cert246Data.labelA (cert246Data.labelField cert246Data.labelEnc label) +
            exponent)) : ℕ) : ℤ)
  have hsign := labelSign_lt_two_rhs6 (cert246Data.labelField cert246Data.labelEnc label)
  by_cases hzero : cert246Data.labelSign (cert246Data.labelField cert246Data.labelEnc label) = 0
  · rw [if_pos hzero, if_neg (by omega)]
    push_cast
    ring
  · have hone : cert246Data.labelSign
        (cert246Data.labelField cert246Data.labelEnc label) = 1 := by omega
    rw [if_neg hzero, if_pos hone]
    push_cast
    ring

private theorem agreeIf (x : ℕ) (y z : Fin 1504) (a b : ℤ)
    (hx : x = y.val) (ha : a = b) :
    (if x = z.val then a else 0) = (if y = z then b else 0) := by
  subst x
  subst a
  simp only [Fin.ext_iff]

private theorem certRhsExponentSum (hchecks : CertRhsFeatureKeyChecks)
    (label : Fin 1295) (feature : Fin 1504) :
    (∑ exponent ∈ Finset.range 26,
      if certRhsActive label exponent = true ∧
          certRhsSourceLocation label exponent = feature.val then
        if certRhsSign label = 0 then (certRhsMagnitude label exponent : ℤ)
        else - (certRhsMagnitude label exponent : ℤ)
      else 0) =
      ∑ exponent ∈ (insert 0 (certSig (certLabelSignature label)).toFinset).attach,
        if preEpsWitnessInt.rhsLocateTransition certRhsLocations
            ⟨label, exponent.val, exponent.property⟩ = feature then
          preEpsWitnessInt.rhsTransitionWeight certFactorTables
            ⟨label, exponent.val, exponent.property⟩
        else 0 := by
  let exponents := insert 0 (certSig (certLabelSignature label)).toFinset
  let rawTerm : ℕ → ℤ := fun exponent ↦
    if certRhsSourceLocation label exponent = feature.val then
      if certRhsSign label = 0 then (certRhsMagnitude label exponent : ℤ)
      else - (certRhsMagnitude label exponent : ℤ)
    else 0
  calc
    (∑ exponent ∈ Finset.range 26,
        if certRhsActive label exponent = true ∧
            certRhsSourceLocation label exponent = feature.val then
          if certRhsSign label = 0 then (certRhsMagnitude label exponent : ℤ)
          else - (certRhsMagnitude label exponent : ℤ)
        else 0) =
        ∑ exponent ∈ Finset.range 26,
          if exponent ∈ exponents then rawTerm exponent else 0 := by
      apply Finset.sum_congr rfl
      intro exponent hexponent
      let exponentFin : Fin 26 := ⟨exponent, Finset.mem_range.mp hexponent⟩
      have hactive := certRhsActive_iff label exponentFin
      by_cases hmember : exponent ∈ exponents
      · have hactive' : certRhsActive label exponent = true := by
          apply hactive.mpr
          simpa only [exponents, exponentFin] using hmember
        simp [hactive', hmember, rawTerm]
      · have hactive' : certRhsActive label exponent ≠ true := by
          intro h
          apply hmember
          simpa only [exponents, exponentFin] using hactive.mp h
        simp [hactive', hmember]
    _ = ∑ exponent ∈ exponents, rawTerm exponent := by
      rw [← Finset.sum_filter]
      have hfilter : {exponent ∈ Finset.range 26 | exponent ∈ exponents} =
          exponents := by
        ext exponent
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · exact fun h ↦ h.2
        · intro hmember
          refine ⟨?_, hmember⟩
          rcases Finset.mem_insert.mp hmember with rfl | hsignature
          · norm_num
          · exact lt_trans
              (certSig_exponent_lt (certLabelSignature label) (certLabelSignature label).isLt
                exponent (List.mem_toFinset.mp hsignature)) (by norm_num)
      rw [hfilter]
    _ = ∑ exponent ∈ exponents.attach, rawTerm exponent.val :=
      (Finset.sum_attach exponents rawTerm).symm
    _ = ∑ exponent ∈ exponents.attach,
        if preEpsWitnessInt.rhsLocateTransition certRhsLocations
            ⟨label, exponent.val, exponent.property⟩ = feature then
          preEpsWitnessInt.rhsTransitionWeight certFactorTables
            ⟨label, exponent.val, exponent.property⟩
        else 0 := by
      refine Finset.sum_congr rfl ?_
      intro exponent hexponent
      have hexponentBound : exponent.val < 26 := by
        rcases Finset.mem_insert.mp exponent.property with hzero | hsignature
        · omega
        · exact lt_trans
            (certSig_exponent_lt (certLabelSignature label) (certLabelSignature label).isLt
              exponent.val (List.mem_toFinset.mp hsignature)) (by norm_num)
      let exponentFin : Fin 26 := ⟨exponent.val, hexponentBound⟩
      have hlocation := certRhsRawLocation hchecks label exponentFin exponent.property
      change certRhsSourceLocation label exponent.val =
        (preEpsWitnessInt.rhsLocateTransition certRhsLocations
          ⟨label, exponent.val, exponent.property⟩).val at hlocation
      have hweight := certRhsRawTransitionWeight label exponent.val exponent.property
      exact agreeIf _ _ feature _ _ hlocation hweight

/-- The rectangular source scan is exactly the mathematical dependent-transition fiber. -/
theorem certRhsSourceDigit_correct (hchecks : CertRhsFeatureKeyChecks) (feature : Fin 1504) :
    (certRhsSourceDigit true feature : ℤ) - certRhsSourceDigit false feature =
      ∑ transition ∈ preEpsWitnessInt.rhsTransitions,
        if preEpsWitnessInt.rhsLocateTransition certRhsLocations transition = feature then
          preEpsWitnessInt.rhsTransitionWeight certFactorTables transition
        else 0 := by
  let rawFeature : Fin certRhsFeatureCount :=
    ⟨feature.val, by simpa only [certRhsFeatureCount] using feature.isLt⟩
  change (certRhsSourceDigit true rawFeature : ℤ) -
      certRhsSourceDigit false rawFeature = _
  rw [certRhsSourceDigit_sub]
  change (∑ label ∈ Finset.range 1295,
    ∑ exponent ∈ Finset.range 26,
      if certRhsActive label exponent = true ∧
          certRhsSourceLocation label exponent = feature.val then
        if certRhsSign label = 0 then (certRhsMagnitude label exponent : ℤ)
        else - (certRhsMagnitude label exponent : ℤ)
      else 0) = _
  rw [← Fin.sum_univ_eq_sum_range]
  rw [PreEpsCertificateExplicitDagInt.rhsTransitions, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro label hlabel
  exact certRhsExponentSum hchecks label feature

/-- Pointwise correctness of the raw carry-free lanes supplies the mathematical feature-weight
specification. -/
theorem certRhsFeatureWeights_of_raw (hchecks : CertRhsFeatureKeyChecks)
    (hraw : ∀ feature : Fin 1504,
      signedValue (certRhsExpectedWeight feature) =
        (certRhsSourceDigit true feature : ℤ) - certRhsSourceDigit false feature) :
    ∀ feature,
      RhsMarginalFeature.WeightCorrectAt preEpsWitnessInt certFactorTables certRhsFeature
        certRhsLocations feature := by
  intro feature
  unfold RhsMarginalFeature.WeightCorrectAt
  rw [← certRhsSourceDigit_correct hchecks feature]
  simpa only [certRhsFeature, certRhsExpectedWeight, certRhsWeightCs, certRhsWeightPmask,
    certRhsWeightWidth, certRhsWeightMask] using hraw feature

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.RHS.Assembly.KeyChecks -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/






/-! # Assembly of the complete packed sparse RHS feature-key checks -/


namespace PrimeGaps.Gap246

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 3000 in
/-- Every source-label erasure lookup passes its complete packed feature-key check. -/
theorem certRhsFeatureKeyChecks_complete : CertRhsFeatureKeyChecks := by
  have hblocks : ∀ block : Fin 41, CertRhsFeatureKeyBlockCorrect block :=
    fun b => cert246Data.right_sources_checked b b.isLt
  intro label hlabel
  let block : Fin 41 := ⟨label / 32, by
    apply Nat.div_lt_of_lt_mul
    exact lt_of_lt_of_le hlabel (by norm_num)⟩
  have hraw := hblocks block
  unfold CertRhsFeatureKeyBlockCorrect at hraw
  apply rhsFeatureKeysCheck_sound hraw label
  · dsimp only [block]
    exact Nat.div_mul_le_self label 32
  · have hmod := Nat.mod_lt label (by norm_num : 0 < 32)
    have hdecompose := Nat.mod_add_div' label 32
    have hstop : label < (label / 32 + 1) * 32 := by omega
    dsimp only [block]
    exact lt_min hlabel hstop

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.RHS.FeatureSound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # Soundness of the packed RHS marginal-feature aggregation -/


namespace PrimeGaps.Gap246

open Finset

/-- Location of one dependent marginal transition in the packed feature table. -/
noncomputable def certRhsLocate (transition : preEpsWitnessInt.RhsTransition) : Fin 1504 :=
  preEpsWitnessInt.rhsLocateTransition certRhsLocations transition

/-- Every stored marginal-feature weight equals its complete mathematical transition fiber. -/
def CertRhsWeightEncoding : Prop :=
  ∀ feature,
    RhsMarginalFeature.WeightCorrectAt preEpsWitnessInt certFactorTables certRhsFeature
      certRhsLocations feature

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 1000 in
/-- The carry-free packed identity certifies every marginal-feature weight. -/
theorem certRhsWeightEncoding_complete
    (hchecks : CertRhsFeatureKeyChecks) : CertRhsWeightEncoding := by
  have hcheck : cert246Data.rhsWeightEncodingCheck certRhsLabelCount certRhsFeatureCount
      certRhsDegreeBound certRhsSourceCs certRhsSourcePmask certRhsCoefficientCs
      certRhsCoefficientPmask certRhsCoefficientWidth certRhsCoefficientMask certRhsWeightCs
      certRhsWeightPmask certRhsWeightWidth certRhsWeightMask 256
      cert246Data.sigEnc cert246Data.labelEnc cert246Data.rhsSourceLocationT
      cert246Data.coeffMag cert246Data.rhsWeightT = true := by
    exact cert246Data.right_weight_balance
  have hraw := rhsWeightEncodingCheck_sound 256
    (by decide +kernel)
    (certRhsWeightLocations_bound hchecks)
    hcheck
  exact certRhsFeatureWeights_of_raw hchecks hraw

private theorem certSig_mem_position {row : Fin 272} {exponent : ℕ}
    (hexponent : exponent ∈ certSig row) :
    ∃ position < cert246Data.sigCount
        (cert246Data.sigField cert246Data.sigEnc row),
      2 * cert246Data.sigNib
        (cert246Data.sigField cert246Data.sigEnc row) position = exponent := by
  have hexponent' : exponent ∈ PrimeGaps.Gap246.sigOf cert246Data.sigEnc row := by
    rw [← certSig_coe row]
    exact Multiset.mem_coe.mpr hexponent
  rw [PrimeGaps.Gap246.sigOf, PrimeGaps.Gap246.decodeSig_eq_map] at hexponent'
  simp only [Multiset.mem_coe, List.mem_map, List.mem_range] at hexponent'
  obtain ⟨position, hposition, hvalue⟩ := hexponent'
  exact ⟨position, hposition, hvalue⟩

/-- The checked packed location of one valid transition has the complete mathematical key. -/
theorem certRhsFeatureKey (hchecks : CertRhsFeatureKeyChecks) (label : Fin 1295)
    (exponent : Fin 26)
    (hexponent : exponent.val ∈ insert 0 (certSig (certLabelSignature label)).toFinset) :
    (certRhsFeature (certRhsLocations label exponent)).signature =
        certErase (certLabelSignature label) exponent.val ∧
      (certRhsFeature (certRhsLocations label exponent)).residualDegree =
        (certSig (certLabelSignature label)).sum - exponent.val ∧
      (certRhsFeature (certRhsLocations label exponent)).radialDegree =
        certLabelA label + exponent.val + 1 := by
  let labelField := cert246Data.labelField cert246Data.labelEnc label
  let sourceSignature := cert246Data.labelSignature labelField
  let rawLocation := cert246Data.treeAt 10 1023 16 65535
    cert246Data.rhsSourceLocationT (label * 26 + exponent)
  let rawErase := cert246Data.treeAt 10 1023 16 65535 cert246Data.eraseTargetT
    (sourceSignature * 26 + exponent)
  have hlabel := rhsFeatureKeyLabelCheck_sound (hchecks label label.isLt)
  have hsource : sourceSignature < 272 :=
    (certLabels label label.isLt).1
  have hentry : cert246Data.rhsFeatureKeyAt 1504 25 10 1023 10 1023
      cert246Data.labelEnc cert246Data.rhsFeatureEnc
      cert246Data.rhsSourceLocationT cert246Data.eraseTargetT label exponent = true := by
    rcases Finset.mem_insert.mp hexponent with hzero | hmember
    · have hzero' : exponent.val = 0 := hzero
      simpa only [hzero'] using hlabel.1
    · obtain ⟨position, hposition, hvalue⟩ :=
        certSig_mem_position (List.mem_toFinset.mp hmember)
      have hposition' : position < cert246Data.sigCount
          (cert246Data.sigField cert246Data.sigEnc sourceSignature) := by
        simpa only [certLabelSignature, certLabelField, labelField, sourceSignature]
          using hposition
      have hvalue' : 2 * cert246Data.sigNib
          (cert246Data.sigField cert246Data.sigEnc sourceSignature) position =
          exponent.val := by
        simpa only [certLabelSignature, certLabelField, labelField, sourceSignature]
          using hvalue
      have hpositionCheck := hlabel.2 position hposition'
      rw [hvalue'] at hpositionCheck
      exact hpositionCheck
  have hraw := rhsFeatureKeyAt_sound hentry
  dsimp only at hraw
  norm_num at hraw
  have hlocation : rawLocation < 1504 :=
    hraw.1
  have heraseBound : rawErase < 272 := by
    rcases Finset.mem_insert.mp hexponent with hzero | hmember
    · have hid := (eraseTargetCheck_sound cert246Data.shared_checks.2.2.1
        sourceSignature hsource).1
      have hzero' : exponent.val = 0 := hzero
      dsimp only [rawErase]
      rw [hzero']
      norm_num at hid ⊢
      rw [hid]
      exact hsource
    · obtain ⟨position, hposition, hvalue⟩ :=
        certSig_mem_position (List.mem_toFinset.mp hmember)
      have htarget := (eraseTargetCheck_sound cert246Data.shared_checks.2.2.1
        sourceSignature hsource).2 position (by
          simpa only [certLabelSignature, certLabelField, labelField,
            sourceSignature] using hposition)
      have hvalue' : 2 * cert246Data.sigNib
          (cert246Data.sigField cert246Data.sigEnc sourceSignature) position =
          exponent.val := by
        simpa only [certLabelSignature, certLabelField, labelField, sourceSignature]
          using hvalue
      dsimp only at htarget
      norm_num at htarget
      rw [hvalue'] at htarget
      exact htarget.1
  have hlocationEq : certRhsLocations label exponent = ⟨rawLocation, hlocation⟩ := by
    unfold certRhsLocations
    exact Fin.ext (Nat.mod_eq_of_lt hlocation)
  have heraseEq : certErase (certLabelSignature label) exponent.val =
      ⟨rawErase, heraseBound⟩ := by
    unfold certErase
    by_cases hzero : exponent.val = 0
    · rw [if_pos hzero]
      apply Fin.ext
      have hid := (eraseTargetCheck_sound cert246Data.shared_checks.2.2.1
        sourceSignature hsource).1
      dsimp only [rawErase, certLabelSignature, sourceSignature, labelField]
      rw [hzero]
      exact hid.symm
    · rw [if_neg hzero]
      exact Fin.ext (Nat.mod_eq_of_lt heraseBound)
  rw [hlocationEq, heraseEq]
  constructor
  · apply Fin.ext
    unfold certRhsFeature
    dsimp only
    rw [hraw.2.1, Nat.mod_eq_of_lt heraseBound]
  · constructor
    · change cert246Data.rhsFeatureResidual
          (cert246Data.rhsFeatureField cert246Data.rhsFeatureEnc rawLocation) = _
      rw [hraw.2.2.1]
      congr 1
      rw [certSig_sum]
      simpa only [certLabelSignature, certLabelField, labelField] using
        (certLabels label label.isLt).2.1
    · change cert246Data.rhsFeatureRadial
          (cert246Data.rhsFeatureField cert246Data.rhsFeatureEnc rawLocation) = _
      simpa only [certLabelA, certLabelField, labelField] using hraw.2.2.2

/-- All checked label-and-erasure locations have the required marginal-feature keys. -/
theorem certRhsFeatureKeys_correct (hchecks : CertRhsFeatureKeyChecks) : ∀ label,
    RhsMarginalFeature.KeyCorrectAt preEpsWitnessInt certRhsFeature certRhsLocations label := by
  intro label exponent
  split_ifs with hexponent
  · exact certRhsFeatureKey hchecks label exponent hexponent

/-- The global signed encoding recovers every pointwise marginal-feature weight fiber. -/
theorem certRhsFeatureWeights_correct (hencoding : CertRhsWeightEncoding) : ∀ feature,
    RhsMarginalFeature.WeightCorrectAt preEpsWitnessInt certFactorTables certRhsFeature
      certRhsLocations feature :=
  hencoding

/-- Checked keys and weights make the packed features reproduce every marginal transition. -/
theorem certRhsFeatures_correct (hkeys : CertRhsFeatureKeyChecks)
    (hweights : CertRhsWeightEncoding) :
    RhsMarginalFeature.Correct preEpsWitnessInt certFactorTables certRhsFeature := by
  apply RhsMarginalFeature.correct_of_locationCorrect preEpsWitnessInt certFactorTables
    certRhsFeature certRhsLocate
  change RhsMarginalFeature.LocationCorrect preEpsWitnessInt certFactorTables certRhsFeature
    (preEpsWitnessInt.rhsLocateTransition certRhsLocations)
  exact RhsMarginalFeature.locationCorrect_of_checks preEpsWitnessInt certFactorTables
    certRhsFeature certRhsLocations (certRhsFeatureKeys_correct hkeys)
    (certRhsFeatureWeights_correct hweights)

/-- Complete checked feature keys also certify the packed feature weights and aggregation. -/
theorem certRhsFeatures_of_keyChecks (hkeys : CertRhsFeatureKeyChecks) :
    RhsMarginalFeature.Correct preEpsWitnessInt certFactorTables certRhsFeature := by
  apply certRhsFeatures_correct hkeys
  exact certRhsWeightEncoding_complete hkeys

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.RHS.Assembly.FeatureComplete -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Completion of the packed sparse RHS features -/


namespace PrimeGaps.Gap246

/-- The packed feature keys and the canonical weight encoding certify every RHS feature. -/
theorem certRhsFeatures_complete :
    RhsMarginalFeature.Correct preEpsWitnessInt certFactorTables certRhsFeature :=
  certRhsFeatures_of_keyChecks certRhsFeatureKeyChecks_complete

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.RHS.Assembly.Transform -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/






/-! # Assembly of the complete packed sparse RHS transform -/


namespace PrimeGaps.Gap246

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 3000 in
/-- Every stored sparse-transform entry passes its direct numerical check. -/
theorem certRhsTransformChecks_complete : CertRhsTransformChecks := by
  have hblocks : ∀ block : Fin 190, CertRhsTransformBlockCorrect block :=
    fun b => cert246Data.right_transforms_checked b b.isLt
  intro entry hentry
  let block : Fin 190 := ⟨entry / 32, by
    apply Nat.div_lt_of_lt_mul
    exact lt_of_lt_of_le hentry (by norm_num)⟩
  have hraw := hblocks block
  unfold CertRhsTransformBlockCorrect at hraw
  apply rhsTransformCheck_sound hraw entry
  · dsimp only [block]
    exact Nat.div_mul_le_self entry 32
  · have hmod := Nat.mod_lt entry (by norm_num : 0 < 32)
    have hdecompose := Nat.mod_add_div' entry 32
    have hstop : entry < (entry / 32 + 1) * 32 := by omega
    dsimp only [block]
    exact lt_min hentry hstop

/-- Every lookup in the complete checked sparse RHS transform is mathematically exact. -/
theorem certRhsTransform_complete : ∀ group target,
    RhsDegreeTransformCorrectAt preEpsWitnessInt certRhsFeature certRhsPartition
      certRhsPartition_valid certRhsTransform group target :=
  certRhsTransform_correct certRhsTransformChecks_complete

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.RHS.Assembly.RowSum -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # Sum of the complete packed sparse RHS rows -/


namespace PrimeGaps.Gap246

/-- The checked RHS rows cover the complete aggregated marginal-feature quadratic form. -/
theorem certRhsRowSum :
    (∑ row : Fin 172, certRhsRow row) =
      preEpsWitnessInt.rhsFeatureSum certFactorTables certRhsFeature := by
  simpa only [certRhsRow] using
    preEpsWitnessInt.sum_rhsDegreeGroupSymmetricRowTransformed certFactorTables
      certRhsFeature certRhsPartition certRhsPartition_valid certRhsTransform
      certRhsTransform_complete preMomentPred_comm_rhs6

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.RHS.Assembly.RadialChecks -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/






/-! # Assembly of the complete packed sparse RHS radial checks -/


namespace PrimeGaps.Gap246

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 3000 in
private theorem certRhsRadialEntries_complete : ∀ index,
    4998 ≤ index → index < 10404 →
      cert246Data.rhsRadialEntryCheck 50 25 102 6 63 832 (2 ^ 832 - 1)
        index cert246Data.rhsRadialT = true := by
  have hblocks : ∀ block : Fin 43, CertRhsRadialBlockCorrect block :=
    fun b => cert246Data.right_radial_checked b b.isLt
  intro index hlower hupper
  let block : Fin 43 := ⟨(index - 4998) / 128, by
    apply Nat.div_lt_of_lt_mul
    omega⟩
  have hraw := hblocks block
  unfold CertRhsRadialBlockCorrect at hraw
  apply rhsRadialCheck_sound hraw index
  · have hdiv := Nat.div_mul_le_self (index - 4998) 128
    dsimp only [block]
    omega
  · have hmod := Nat.mod_lt (index - 4998) (by norm_num : 0 < 128)
    have hdecompose := Nat.mod_add_div' (index - 4998) 128
    dsimp only [block]
    apply lt_min hupper
    omega

set_option exponentiation.threshold 1000 in
/-- Every needed packed radial entry equals the direct cleared radial-factor formula. -/
theorem certRhsRadialChecks_complete : CertRhsRadialChecks := by
  intro q e hlower hupper
  induction e generalizing q with
  | zero =>
      have hentry := certRhsRadialEntries_complete (q * 102) (by omega) (by omega)
      have hsound := rhsRadialEntryCheck_sound hentry (by omega) (by omega)
      simpa using hsound
  | succ e inductionHypothesis =>
      have he : e + 1 < 102 := by omega
      have hdiv : (q * 102 + (e + 1)) / 102 = q := by omega
      have hmod : (q * 102 + (e + 1)) % 102 = e + 1 := by omega
      have hentry := certRhsRadialEntries_complete (q * 102 + (e + 1))
        (by omega) (by omega)
      have hrec := rhsRadialEntryCheck_sound hentry (by omega) (by omega)
      simp only [hdiv, hmod, if_neg (by omega : e + 1 ≠ 0), Nat.add_sub_cancel] at hrec
      rw [inductionHypothesis q hlower (by omega)] at hrec
      rw [inductionHypothesis (q + 1) (by omega) (by omega)] at hrec
      have hformula :
          25 * cert246Data.rhsRadialFormula 50 25 q (e + 1) +
              25 * q * cert246Data.rhsRadialFormula 50 25 (q + 1) e =
            26 * cert246Data.rhsRadialFormula 50 25 q e := by
        simpa only [rhsRadialFormula_eq] using
          radialExplicitInt_recurrence 50 25 q e (by norm_num) (by omega)
      have hmul := Nat.add_right_cancel (hrec.trans hformula.symm)
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 25) hmul

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.RHS.Assembly.RowsComplete -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Completion of the packed sparse RHS rows -/


namespace PrimeGaps.Gap246

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 3000 in
/-- Every stored RHS row equals its mathematical upper-triangular degree row. -/
theorem certRhsRows_complete : ∀ row : Fin 172, certRhsStoredRow row = certRhsRow row := by
  have hrows : ∀ row : Fin 172, CertRhsRowCorrect row :=
    fun b => cert246Data.right_rows_checked b b.isLt
  intro row
  exact certRhsRowCheck_correct certRhsRadialChecks_complete row (hrows row)

end PrimeGaps.Gap246
end

/- PrimeGapsCert.Gap246.RHS.Assembly.StoredRowSum -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Sum of the stored packed sparse RHS rows -/


namespace PrimeGaps.Gap246

/-- The stored RHS row totals sum to the complete aggregated feature quadratic form. -/
theorem certRhsStoredRowSum :
    (∑ row : Fin 172, certRhsStoredRow row) =
      preEpsWitnessInt.rhsFeatureSum certFactorTables certRhsFeature := by
  simpa only [certRhsRows_complete] using certRhsRowSum

end PrimeGaps.Gap246
end

open PrimeGaps PrimeGaps.Gap246
theorem solution :
    (∑ row : Fin 172, certRhsStoredRow row) =
      ∑ i, ∑ j, preEpsWitnessInt.rhsPairTerm i j := by
  rw [certRhsStoredRowSum,
    preEpsWitnessInt.rhsFeatureSum_eq certFactorTables certRhsFeature
      certRhsFeatures_complete certFactorTables_correct]
