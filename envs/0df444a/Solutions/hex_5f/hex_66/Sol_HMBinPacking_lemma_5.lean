-- Prove2me | solution 1 for HMBinPacking.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T20:04:34.651798+00:00
-- url     : https://prove2.me/submissions/f6927163-a7f1-4900-80ee-facfd71d19cd

import Theorems.hex_89.hex_2b.Thm_BinaryTM2_polynomial_tree_realizer_combinators
import Theorems.hex_bf.hex_50.Thm_BinaryTM2_binary_natural_operations_and_cost
import Theorems.hex_38.hex_41.Thm_BinaryTM2_canonical_rational_operations_and_cost
import Theorems.hex_85.hex_8a.Thm_BinaryTM2_rational_vector_matrix_codecs_and_cost
import Theorems.hex_15.hex_d3.Thm_IntegerLattice_binary_ellipsoid_branch
import Mathlib
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
import Theorems.hex_a9.hex_2b.Thm_RationalEllipsoid_canonical_update_realizer
import Theorems.hex_80.hex_aa.Thm_EdgeSublinearMWIS_Main_realizer_native_program
import Definitions.hex_fb.hex_fa.Def_HMBinPacking_Instance
import Theorems.hex_02.hex_6a.Thm_BinaryTM2_run_bitstack_procedure
import Theorems.hex_f7.hex_fe.Thm_BinaryTM2_compose_outputs_within
import Definitions.hex_ed.hex_95.Def_OAILP_QF_BitStackWords
import Definitions.hex_0f.hex_0f.Def_OAILP_QF_BitStackBasicProcedures
import Definitions.hex_d9.hex_3f.Def_HMBinPacking_Oracles
import Definitions.hex_04.hex_93.Def_HMBinPacking_ILP
import Definitions.hex_37.hex_1d.Def_EdgeSublinearMWIS_Main_RationalEllipsoids
import Theorems.hex_75.hex_38.Thm_RationalEllipsoid_rounded_cut_at_nearby_point
import Theorems.hex_00.hex_0f.Thm_BinaryTM2_compile_adaptive_oracle_dialogue

/-! Bounded integer feasibility in the strong separation model. The binary arithmetic uses the Apache-2.0 EdgeSublinearMWIS realizer library. -/

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
theorem EdgeSublinearMWIS.Main.RealizerBounds.bit_fold_envelope :
    ∀ {β : Type} [inst : Coding β] {f : Bool × β → β}
  (R : Realizer f) (C q : ℕ),
  (∀ (x : Bool × β), R.time x ≤ C * (volume x + 1) ^ q) →
    ∀ (xs : List Bool) (acc : β) (z : ℕ),
      1 ≤ z →
        xs.length ≤ z →
          volume xs ≤ 5 * z →
            (∀ j ≤ xs.length,
                volume
                    (List.foldl (fun (b : β) (a : Bool) => f (a, b)) acc (List.take j xs)) ≤
                  12 * z) →
              R.fold.time (xs, acc) ≤ (C * 17 ^ q + 2000) * z ^ (q + 2) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.flattenList_polynomial :
    ∀ {α : Type} [inst : Coding α],
  PolyBound (flattenList (α:=α)) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.fold_prefix_bound :
    ∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β]
  {f : α × β → β} (R : Realizer f) (xs : List α) (b : β) (T V : ℕ),
  (∀ j ≤ xs.length,
      volume (List.foldl (fun (b : β) (a : α) => f (a, b)) b (List.take j xs)) ≤ V) →
    (∀ (j : ℕ) (hj : j < xs.length),
        R.time (xs[j], List.foldl (fun (b : β) (a : α) => f (a, b)) b (List.take j xs)) ≤ T) →
      R.foldTime b xs ≤ xs.length * (T + 20 * (volume xs + 2 * V + 1)) + 1 :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.length_volume :
    ∀ {α : Type} [inst : Coding α] (L : List α),
  L.length ≤ volume L :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.linear_and :
    Linear Realizer.and :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.linear_comp :
    ∀ {α β γ : Type} [inst : Coding α] [inst_1 : Coding β]
  [inst_2 : Coding γ] {f : α → β} {g : β → γ}
  {R : Realizer f} {S : Realizer g},
  Linear R →
    Linear S → Linear (R.comp S) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.linear_cons :
    ∀ {α : Type} [inst : Coding α],
  Linear (Realizer.cons : Realizer (fun x : α×List α => x.1::x.2)) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.linear_constant :
    ∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β]
  (b : β), Linear (Realizer.constant b : Realizer (fun _ : α => b)) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.linear_fst :
    ∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β],
  Linear (Realizer.fst : Realizer (Prod.fst : α×β → α)) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.linear_id :
    ∀ {α : Type} [inst : Coding α],
  Linear (Realizer.id : Realizer (id : α → α)) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.linear_not :
    Linear Realizer.not :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.linear_of :
    ∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β]
  {f : α → β} (R : Realizer f) (C : ℕ),
  0 < C →
    (∀ (x : α), R.time x ≤ C * (volume x + 1)) →
      (∀ (x : α), volume (f x) ≤ C * (volume x + 1)) →
        Linear R :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.linear_pair :
    ∀ {α β γ : Type} [inst : Coding α] [inst_1 : Coding β]
  [inst_2 : Coding γ] {f : α → β} {g : α → γ}
  {R : Realizer f} {S : Realizer g},
  Linear R →
    Linear S → Linear (R.pair S) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.linear_polynomial :
    ∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β]
  {f : α → β} {R : Realizer f},
  Linear R → PolyBound R :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.linear_snd :
    ∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β],
  Linear (Realizer.snd : Realizer (Prod.snd : α×β → β)) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.listLength_polynomial :
    ∀ {α : Type} [inst : Coding α],
  PolyBound (listLength (α:=α)) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.polynomial_choose :
    ∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β]
  {f g : α → β} {R : Realizer f} {S : Realizer g},
  PolyBound R →
    PolyBound S → PolyBound (R.choose S) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.polynomial_comp :
    ∀ {α β γ : Type} [inst : Coding α] [inst_1 : Coding β]
  [inst_2 : Coding γ] {f : α → β} {g : β → γ}
  {R : Realizer f} {S : Realizer g},
  PolyBound R →
    PolyBound S → PolyBound (R.comp S) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.polynomial_congr :
    ∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β]
  {f f' : α → β} (R : Realizer f) (hf : ∀ (x : α), f x = f' x),
  PolyBound R → PolyBound (R.congr hf) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.polynomial_iterate :
    ∀ {α : Type} [inst : Coding α] {f : α → α}
  {R : Realizer f},
  PolyBound R →
    ∀ (D : ℕ),
      (∀ (x : α), volume (f x) ≤ volume x + D) →
        PolyBound R.iterate :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.polynomial_mapEnvironment :
    ∀ {α β γ : Type} [inst : Coding α] [inst_1 : Coding β]
  [inst_2 : Coding γ] {f : α × γ → β} {R : Realizer f},
  PolyBound R →
    PolyBound (mapEnvironment R) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.polynomial_mapList :
    ∀ {α β : Type} [inst : Coding α] [inst_1 : Coding β]
  {f : α → β} {R : Realizer f},
  PolyBound R →
    PolyBound (mapList R) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.polynomial_pair :
    ∀ {α β γ : Type} [inst : Coding α] [inst_1 : Coding β]
  [inst_2 : Coding γ] {f : α → β} {g : α → γ}
  {R : Realizer f} {S : Realizer g},
  PolyBound R →
    PolyBound S → PolyBound (R.pair S) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.range_polynomial :
    PolyBound Realizer.range :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.replicateList_polynomial :
    ∀ {α : Type} [inst : Coding α],
  PolyBound (replicateList (α:=α)) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.reverse_polynomial_generic :
    ∀ {α : Type} [inst : Coding α],
  PolyBound (Realizer.reverse : Realizer (fun L : List α => L.reverse)) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RealizerBounds.tailList_linear :
    ∀ {α : Type} [inst : Coding α],
  Linear (tailList (α:=α)) :=
  BinaryTM2.polynomial_tree_realizer_combinators.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem EdgeSublinearMWIS.Main.BinaryAdder.headBit_linear :
    Linear BinaryAdder.headBit :=
  BinaryTM2.binary_natural_operations_and_cost.1
theorem EdgeSublinearMWIS.Main.BinaryAdder.tailBits_linear :
    Linear BinaryAdder.tailBits :=
  BinaryTM2.binary_natural_operations_and_cost.2.1
theorem EdgeSublinearMWIS.Main.BinaryAdder.volume_bits :
    ∀ (A : List Bool), volume A ≤ 4 * A.length + 1 :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.BinaryGcd.nat_add_polynomial :
    PolyBound Realizer.add :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.appendBits_polynomial :
    PolyBound appendBits :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.bits_length_volume :
    ∀ (L : List Bool), L.length ≤ volume L :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.boolNat_linear :
    Linear boolNat :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.divide_polynomial :
    PolyBound divideRealizer :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.divide_value :
    ∀ (A B : List Bool),
  0 < value B →
    value (divide A B).1 =
        value A / value B ∧
      value (divide A B).2 =
        value A % value B :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.lookupList_polynomial :
    ∀ {α : Type} [inst : Coding α] (a : α),
  PolyBound (lookupList a) :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.multiply_length :
    ∀ (A B : List Bool), (multiply A B).length ≤ A.length + B.length :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.multiply_polynomial :
    PolyBound multiplyRealizer :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.multiply_value :
    ∀ (A B : List Bool),
  value (multiply A B) =
    value A * value B :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.natPred_linear :
    Linear Realizer.pred :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.nonempty_linear :
    Linear nonemptyBits :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.replicateTrue_polynomial :
    PolyBound replicateTrue :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.reverse_polynomial :
    PolyBound (Realizer.reverse : Realizer (fun L : List Bool => L.reverse)) :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.succ_linear :
    Linear Realizer.succ :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.sumWords_polynomial :
    PolyBound sumWordsRealizer :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.sumWords_value :
    ∀ (A B : List Bool),
  value (sumWords A B) =
    value A + value B :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.trim_polynomial :
    PolyBound trimRealizer :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.value_natBits :
    ∀ (n : ℕ), value (natBits n) = n :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.word_polynomial :
    PolyBound BinaryAdder.wordRealizer :=
  BinaryTM2.binary_natural_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem EdgeSublinearMWIS.Main.RawStack.canonicalAdd_denpos :
    ∀ (a b : SignedWords),
  0 < value a.2.2 →
    0 < value b.2.2 →
      0 < value (canonicalAdd (a, b)).2.2 :=
  BinaryTM2.canonical_rational_operations_and_cost.1
theorem EdgeSublinearMWIS.Main.RawStack.canonicalAdd_polynomial :
    PolyBound canonicalAddRealizer :=
  BinaryTM2.canonical_rational_operations_and_cost.2.1
theorem EdgeSublinearMWIS.Main.RawStack.canonicalAdd_value :
    ∀ (a b : SignedWords),
  0 < value a.2.2 →
    0 < value b.2.2 →
      signedFractionValue (canonicalAdd (a, b)) =
        signedFractionValue a + signedFractionValue b :=
  BinaryTM2.canonical_rational_operations_and_cost.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.canonicalDiv_denpos :
    ∀ (a b : SignedWords),
  0 < value a.2.2 →
    0 < value b.2.1 →
      0 < value (canonicalDiv (a, b)).2.2 :=
  BinaryTM2.canonical_rational_operations_and_cost.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.canonicalDiv_polynomial :
    PolyBound canonicalDivRealizer :=
  BinaryTM2.canonical_rational_operations_and_cost.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.canonicalDiv_value :
    ∀ (a b : SignedWords),
  0 < value a.2.2 →
    0 < value b.2.1 →
      signedFractionValue (canonicalDiv (a, b)) =
        signedFractionValue a / signedFractionValue b :=
  BinaryTM2.canonical_rational_operations_and_cost.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.canonicalMul_denpos :
    ∀ (a b : SignedWords),
  0 < value a.2.2 →
    0 < value b.2.2 →
      0 < value (canonicalMul (a, b)).2.2 :=
  BinaryTM2.canonical_rational_operations_and_cost.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.canonicalMul_polynomial :
    PolyBound canonicalMulRealizer :=
  BinaryTM2.canonical_rational_operations_and_cost.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.canonicalMul_value :
    ∀ (a b : SignedWords),
  0 < value a.2.2 →
    0 < value b.2.2 →
      signedFractionValue (canonicalMul (a, b)) =
        signedFractionValue a * signedFractionValue b :=
  BinaryTM2.canonical_rational_operations_and_cost.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.canonicalSub_denpos :
    ∀ (a b : SignedWords),
  0 < value a.2.2 →
    0 < value b.2.2 →
      0 < value (canonicalSub (a, b)).2.2 :=
  BinaryTM2.canonical_rational_operations_and_cost.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.canonicalSub_polynomial :
    PolyBound canonicalSubRealizer :=
  BinaryTM2.canonical_rational_operations_and_cost.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.canonicalSub_value :
    ∀ (a b : SignedWords),
  0 < value a.2.2 →
    0 < value b.2.2 →
      signedFractionValue (canonicalSub (a, b)) =
        signedFractionValue a - signedFractionValue b :=
  BinaryTM2.canonical_rational_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.signedDot_ofFn :
    ∀ {n : ℕ} (a b : Fin n → SignedWords),
  (∀ (i : Fin n), 0 < value (a i).2.2) →
    (∀ (i : Fin n), 0 < value (b i).2.2) →
      0 <
          value
            (signedDot (List.ofFn a, List.ofFn b)).2.2 ∧
        signedFractionValue
            (signedDot (List.ofFn a, List.ofFn b)) =
          ∑ i : Fin n,
            signedFractionValue (a i) *
              signedFractionValue (b i) :=
  BinaryTM2.canonical_rational_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.signedDot_polynomial :
    PolyBound signedDotRealizer :=
  BinaryTM2.canonical_rational_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.signedFractionValue_code :
    ∀ (q : RationalCode),
  signedFractionValue (codeWords q) = q.value :=
  BinaryTM2.canonical_rational_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.unsignedInteger_den :
    ∀ (A : List Bool), 0 < value (unsignedIntegerWord A).2.2 :=
  BinaryTM2.canonical_rational_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.unsignedInteger_value :
    ∀ (A : List Bool),
  signedFractionValue (unsignedIntegerWord A) =
    ↑(value A) :=
  BinaryTM2.canonical_rational_operations_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem EdgeSublinearMWIS.Main.RawStack.prefix_polynomial :
    PolyBound prefixRealizer :=
  BinaryTM2.rational_vector_matrix_codecs_and_cost.1
theorem EdgeSublinearMWIS.Main.RawStack.rationalBits_correct :
    ∀ (b : Bool) (A B : List Bool),
  0 < value B →
    rationalBits (b, A, B) =
      encodeRat
        (↑(signedValue b A) / ↑(value B)) :=
  BinaryTM2.rational_vector_matrix_codecs_and_cost.2.1
theorem EdgeSublinearMWIS.Main.RawStack.rationalBits_polynomial :
    PolyBound rationalBitsRealizer :=
  BinaryTM2.rational_vector_matrix_codecs_and_cost.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.rationalCode_value :
    ∀ (q : ℚ), (rationalCode q).value = q :=
  BinaryTM2.rational_vector_matrix_codecs_and_cost.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.rationalVectorCode_bits :
    ∀ {n : ℕ} (a : Fin n → ℚ),
  List.flatMap RationalCode.bits
      (List.ofFn fun (i : Fin n) => rationalCode (a i)) =
    vectorBits a :=
  BinaryTM2.rational_vector_matrix_codecs_and_cost.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.rational_sign :
    ∀ (b : Bool) (A B : List Bool),
  0 < value B →
    rationalSign (b, A, B) =
      Decidable.decide
        (((signedValue b A : ℚ) / ↑(value B)).num < 0) :=
  BinaryTM2.rational_vector_matrix_codecs_and_cost.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.readMany_codes :
    ∀ (qs : List RationalCode) (rest : List Bool),
  readMany qs.length
      (List.flatMap RationalCode.bits qs ++ rest) =
    (List.map codeWords qs, rest) :=
  BinaryTM2.rational_vector_matrix_codecs_and_cost.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.readMany_polynomial :
    PolyBound readManyRealizer :=
  BinaryTM2.rational_vector_matrix_codecs_and_cost.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.readMatrixStep_codes :
    ∀ (n : ℕ) (rows : List (List RationalCode)),
  (∀ row ∈ rows, row.length = n) →
    ∀ (rest : List Bool) (acc : List SignedVector),
      readMatrixStep^[rows.length]
          (n,
            List.flatMap
                (fun (row : List RationalCode) =>
                  List.flatMap RationalCode.bits row)
                rows ++
              rest,
            acc) =
        (n, rest, (List.map (List.map codeWords) rows).reverse ++ acc) :=
  BinaryTM2.rational_vector_matrix_codecs_and_cost.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.readMatrix_iterate_polynomial :
    PolyBound readMatrixStepRealizer.iterate :=
  BinaryTM2.rational_vector_matrix_codecs_and_cost.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.readRational_code :
    ∀ (q : RationalCode) (rest : List Bool),
  readRational (q.bits ++ rest) =
    ((Decidable.decide (q.numerator < 0), natBits q.numerator.natAbs,
        natBits q.denominator),
      rest) :=
  BinaryTM2.rational_vector_matrix_codecs_and_cost.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.readRational_polynomial :
    PolyBound readRationalRealizer :=
  BinaryTM2.rational_vector_matrix_codecs_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.readUnboundedNatural_encoded :
    ∀ (n : ℕ) (rest : List Bool),
  readUnboundedNatural (encodeNat n ++ rest) = (n, rest) :=
  BinaryTM2.rational_vector_matrix_codecs_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.readWord_polynomial :
    PolyBound readWordRealizer :=
  BinaryTM2.rational_vector_matrix_codecs_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.readWord_prefix :
    ∀ (A rest : List Bool),
  readWord (prefixBits A ++ rest) = (A, rest) :=
  BinaryTM2.rational_vector_matrix_codecs_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.serializeRationalVector_rep :
    ∀ {n : ℕ} (xs : SignedVector) (a : Fin n → ℚ),
  RepresentsVector xs (rationalVector a) →
    serializeRow xs = vectorBits a :=
  BinaryTM2.rational_vector_matrix_codecs_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem EdgeSublinearMWIS.Main.RawStack.serializeRow_polynomial :
    PolyBound serializeRowRealizer :=
  BinaryTM2.rational_vector_matrix_codecs_and_cost.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end

section

/-! Parsing and exact rational serialization use the checked raw-stack lemmas in
the public proof of EdgeSublinearMWIS.Main.exact_binary_oracle_feasibility
(Prove2Me, Apache-2.0). Natural and rational field compatibility, framing the
matrix update, and the end-to-end Boolean tape bound are proved here. -/

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open RawStack

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinarySubtract
open RawStack

end EdgeSublinearMWIS.Main.BinarySubtract
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryEuclid

end EdgeSublinearMWIS.Main.BinaryEuclid
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack
namespace BinaryGcd

end BinaryGcd
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.BinarySubtract
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.BinarySubtract
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.BinarySubtract
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.BinarySubtract
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β : Type} [Coding α] [Coding β]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {β : Type} [Coding β]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack.BinaryGcd
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack.BinaryGcd
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β : Type} [Coding α] [Coding β]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped BigOperators
open EdgeSublinearMWIS.Main
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.EncodingBounds

end EdgeSublinearMWIS.Main.EncodingBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack

namespace EdgeSublinearMWIS.Main.RawStack
 
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem valueStep_polynomial : PolyBound valueStepRealizer := by
   unfold valueStepRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair
     (polynomial_comp (linear_polynomial (linear_pair linear_snd linear_snd)) BinaryGcd.nat_add_polynomial)
     (linear_polynomial (linear_comp linear_fst boolNat_linear))) BinaryGcd.nat_add_polynomial
 
 theorem value_drop_le (A : List Bool) (k : ℕ) : value (A.drop k)≤ value A := by
   induction k generalizing A with
   | zero => rfl
   | succ k ih =>
     cases A with
     | nil => simp [value]
     | cons b A => rw [List.drop_succ_cons]; exact (ih A).trans (by dsimp only [value]; omega)
 theorem valuePrefix (A : List Bool) (j : ℕ) :
     (A.reverse.take j).foldl (fun v b => valueStep (b,v)) 0≤ value A := by
   rw [valueFold,Nat.mul_zero,Nat.add_zero,List.reverse_take,List.reverse_reverse,List.length_reverse]
   exact value_drop_le A _

theorem valueInitial_polynomial : PolyBound valueInitial := polynomial_pair reverse_polynomial (linear_polynomial (linear_constant (0 : ℕ)))
 theorem value_time : ∃ C q : ℕ,0< C ∧ ∀ A : List Bool,
     valueRealizer.time A≤ C*(value A+A.length+1)^q := by
   obtain ⟨C,q,hC,hR⟩ := valueStep_polynomial
   obtain ⟨I,p,hI,hinit⟩ := valueInitial_polynomial
   let F := C*17^q+2000
   let e := p+q+3
   refine ⟨I*5^p+F+100,e,by dsimp [F]; positivity,?_⟩
   intro A
   let z := value A+A.length+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hL : A.length≤ z := by dsimp [z]; omega
   have hV : value A≤ z := by dsimp [z]; omega
   have hvolA := BinaryAdder.volume_bits A
   have hprefix : ∀j,j≤ A.reverse.length → volume ((A.reverse.take j).foldl (fun v b => valueStep (b,v)) 0)≤12*z := by
     intro j _
     have hh := valuePrefix A j
     simp only [volume_nat]
     omega
   have hfold := bit_fold_envelope valueStepRealizer C q (fun x => (hR x).1) A.reverse 0 z hz
     (by simpa only [List.length_reverse] using hL) (by rw [volume_reverse]; omega) hprefix
   have hp : z^p≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hq : z^(q+2)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hze : z≤ z^e := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by dsimp [e]; omega : 1≤ e)
   have hi : valueInitial.time A≤ I*5^p*z^e := by
     have hh := ((hinit A).1).trans (Nat.mul_le_mul_left I (Nat.pow_le_pow_left (show volume A+1≤5*z by omega) p))
     simp only [mul_pow] at hh
     exact hh.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (I*5^p) hp)
   have hf := hfold.trans (Nat.mul_le_mul_left F hq)
   have hcopy : 10*(volume (A.reverse,(0 : ℕ))+1)≤100*z^e := by
     simp only [volume_pair,volume_nat,volume_reverse]
     omega
   have heq : valueRealizer.time A=valueInitial.time A+valueStepRealizer.fold.time (A.reverse,0)+10*(volume (A.reverse,(0 : ℕ))+1) := by
     dsimp only [valueRealizer]
     simp only [Realizer.time_congr,Realizer.time_comp,Function.comp_apply]
   rw [heq]
   change _≤(I*5^p+F+100)*z^e
   nlinarith only [hi,hf,hcopy]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β : Type} [Coding α] [Coding β]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α γ : Type} [Coding α] [Coding γ]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack
variable {α : Type} [Coding α]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack

end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack

end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

namespace EdgeSublinearMWIS.Main.LLLBounds.GS
open LLLFactor.RedBasis LLLFactor.Reduction
section GS
variable {n : ℕ}

end GS
end EdgeSublinearMWIS.Main.LLLBounds.GS
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLFactor.RedBasis

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]
end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open LLLBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

theorem polynomial_expanded {f : α → β} {R : Realizer f} (hR : PolyBound R) (N : α → ℕ) : Expanded R N := by
   obtain ⟨C,q,hC,hR⟩ := hR
   refine ⟨C,q,hC,?_⟩
   intro x
   have hp := Nat.pow_le_pow_left (show volume x+1≤ volume x+N x+1 by omega) q
   exact ⟨(hR x).1.trans (Nat.mul_le_mul_left C hp),(hR x).2.trans (Nat.mul_le_mul_left C hp)⟩
 theorem polynomial_comp_expanded {f : α → β} {g : β → γ} {R : Realizer f} {S : Realizer g} {N : β → ℕ}
     (hR : PolyBound R) (hS : Expanded S N) : Expanded (R.comp S) (N ∘ f) := by
   obtain ⟨C,q,hC,hR⟩ := hR
   obtain ⟨D,r,hD,hS⟩ := hS
   let e := q+(q+1)*r+1
   refine ⟨C+D*(C+2)^r+10*(C+1),e,by positivity,?_⟩
   intro x
   let z := volume x+N (f x)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hN : N (f x)≤ z := by dsimp [z]; omega
   have hp := Nat.pow_le_pow_left (show volume x+1≤ z by dsimp [z]; omega) q
   have h1 := hR x
   have ht : R.time x≤ C*z^q := h1.1.trans (Nat.mul_le_mul_left C hp)
   have hv : volume (f x)≤ C*z^q := h1.2.trans (Nat.mul_le_mul_left C hp)
   have hq : z^q≤ z^(q+1) := Nat.pow_le_pow_right hz (by omega)
   have hze : z≤ z^(q+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+1)
   have hv' := hv.trans (Nat.mul_le_mul_left C hq)
   have hbase : volume (f x)+N (f x)+1≤(C+2)*z^(q+1) := by nlinarith
   have h2 := hS (f x)
   have hbp := Nat.pow_le_pow_left hbase r
   rw [mul_pow,← pow_mul] at hbp
   have hqe : z^q≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hre : z^((q+1)*r)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have ht1 := ht.trans (Nat.mul_le_mul_left C hqe)
   have ht2 := h2.1.trans (Nat.mul_le_mul_left D hbp)
   have ht2 := ht2.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+2)^r) hre)
   have ho := h2.2.trans (Nat.mul_le_mul_left D hbp)
   have ho := ho.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+2)^r) hre)
   have hv1 : volume (f x)+1≤(C+1)*z^q := by have hh := one_le_pow₀ hz (n:=q); nlinarith
   have hc := (Nat.mul_le_mul_left 10 hv1).trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (10*(C+1)) hqe)
   constructor
   · rw [Realizer.time_comp]
     change _≤(C+D*(C+2)^r+10*(C+1))*z^e
     nlinarith only [ht1,ht2,hc]
   · change volume (g (f x))≤(C+D*(C+2)^r+10*(C+1))*z^e
     have hcoef : D*(C+2)^r≤ C+D*(C+2)^r+10*(C+1) := by omega
     exact ho.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (z^e) hcoef)

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]
 theorem expanded_pair {f : α → β} {g : α → γ} {R : Realizer f} {S : Realizer g} {N : α → ℕ}
     (hR : Expanded R N) (hS : Expanded S N) : Expanded (R.pair S) N := by
   obtain ⟨C,q,hC,hR⟩ := hR
   obtain ⟨D,r,hD,hS⟩ := hS
   refine ⟨21*C+21*D+40,q+r+1,by positivity,?_⟩
   intro x
   let z := volume x+N x+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hq : z^q≤ z^(q+r+1) := Nat.pow_le_pow_right hz (by omega)
   have hr : z^r≤ z^(q+r+1) := Nat.pow_le_pow_right hz (by omega)
   have hv : volume x+1≤ z^(q+r+1) := (show volume x+1≤ z by dsimp [z]; omega).trans
     (by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+r+1))
   have h1 := hR x
   have h2 := hS x
   change R.time x≤ C*z^q ∧ volume (f x)≤ C*z^q at h1
   change S.time x≤ D*z^r ∧ volume (g x)≤ D*z^r at h2
   have ht1 := h1.1.trans (Nat.mul_le_mul_left C hq)
   have ht2 := h2.1.trans (Nat.mul_le_mul_left D hr)
   have ho1 := h1.2.trans (Nat.mul_le_mul_left C hq)
   have ho2 := h2.2.trans (Nat.mul_le_mul_left D hr)
   constructor
   · rw [Realizer.time_pair]
     change _≤(21*C+21*D+40)*z^(q+r+1)
     nlinarith only [ht1,ht2,ho1,ho2,hv]
   · change volume (f x,g x)≤(21*C+21*D+40)*z^(q+r+1)
     rw [volume_pair]
     nlinarith only [ho1,ho2,hv]
end EdgeSublinearMWIS.Main.RealizerBounds

namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]
end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem value_expanded : Expanded valueRealizer value := by
   obtain ⟨C,q,hC,hT⟩ := value_time
   refine ⟨C+3,q+1,by omega,?_⟩
   intro A
   let z := volume A+value A+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hl := bits_length_volume A
   have hbase : value A+A.length+1≤ z := by dsimp [z]; omega
   have hp : z^q≤ z^(q+1) := Nat.pow_le_pow_right hz (by omega)
   have ht := (hT A).trans ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q)).trans (Nat.mul_le_mul_left C hp))
   have hv : value A+1≤ z^(q+1) := (show value A+1≤ z by dsimp [z]; omega).trans
     (by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+1))
   constructor
   · exact ht.trans (Nat.mul_le_mul_right _ (by omega))
   · change volume (value A)≤(C+3)*z^(q+1)
     rw [volume_nat]
     nlinarith

theorem readUnboundedNatural_expanded : Expanded readUnboundedNaturalRealizer (fun L => value (readWord L).1) :=
   polynomial_comp_expanded readWord_polynomial (expanded_pair
     (polynomial_comp_expanded (linear_polynomial linear_fst) value_expanded)
     (polynomial_expanded (linear_polynomial linear_snd) (fun s : List Bool×List Bool => value s.1)))
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem rationalCode_bits (q : ℚ) : (rationalCode q).bits=encodeRat q := rfl

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical BigOperators
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open InverseMath GLS.EllipsoidSequence GLS.EllipsoidRounding GLS.Cast

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical BigOperators
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open GLS.EllipsoidSequence

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical BigOperators
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical BigOperators
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack

end EdgeSublinearMWIS.Main.RawStack
end

end

section

open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration

noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
abbrev W := List Bool
structure Fast {A B : Type} [Coding A] [Coding B] (f : A→B) where
  machine : Realizer f
  ok : PolyBound machine
def Fast.thenP {A B C : Type} [Coding A] [Coding B] [Coding C] {f : A→B} {g : B→C}
    (p : Fast f) (q : Fast g) : Fast (g ∘ f) := ⟨p.machine.comp q.machine,polynomial_comp p.ok q.ok⟩
def Fast.pairP {A B C : Type} [Coding A] [Coding B] [Coding C] {f : A→B} {g : A→C}
    (p : Fast f) (q : Fast g) : Fast (fun x=>(f x,g x)) := ⟨p.machine.pair q.machine,polynomial_pair p.ok q.ok⟩
def fstP {A B : Type} [Coding A] [Coding B] : Fast (Prod.fst : A×B→A) :=
  ⟨Realizer.fst,linear_polynomial linear_fst⟩
def sndP {A B : Type} [Coding A] [Coding B] : Fast (Prod.snd : A×B→B) :=
  ⟨Realizer.snd,linear_polynomial linear_snd⟩
def idP {A : Type} [Coding A] : Fast (id : A→A) := ⟨Realizer.id,linear_polynomial linear_id⟩
def constP {A B : Type} [Coding A] [Coding B] (b : B) : Fast (fun _ : A=>b) :=
  ⟨Realizer.constant b,linear_polynomial (linear_constant b)⟩
def Fast.selectP {A B : Type} [Coding A] [Coding B] {f g : A→B} (p : Fast f) (q : Fast g) :
    Fast (fun x : Bool×A=>if x.1 then f x.2 else g x.2) :=
  ⟨p.machine.choose q.machine,polynomial_choose p.ok q.ok⟩
def Fast.extP {A B : Type} [Coding A] [Coding B] {f g : A→B} (p : Fast f) (h : ∀ a, f a=g a) :
    Fast g := ⟨p.machine.congr h,polynomial_congr p.machine h p.ok⟩
abbrev Rep {n : ℕ} (a : SignedVector) (q : Fin n→ℚ) := RepresentsVector a (rationalVector q)

theorem dotRep {n : ℕ} {C P : SignedVector} {c p : Fin n→ℚ} (hc : Rep C c) (hp : Rep P p) :
    0 < value (signedDot (C,P)).2.2 ∧ signedFractionValue (signedDot (C,P)) = c ⬝ᵥ p := by
  obtain ⟨a,rfl,ha,va⟩:=hc
  obtain ⟨b,rfl,hb,vb⟩:=hp
  have hh:=signedDot_ofFn a b ha hb
  refine ⟨hh.1,hh.2.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg₂ (· * ·) (Rat.cast_injective (α:=ℝ) (va i)) (Rat.cast_injective (α:=ℝ) (vb i))

def signP : Fast rationalSign := by
  have h : PolyBound signRealizer := polynomial_comp
    (polynomial_pair (linear_polynomial linear_fst)
      (polynomial_comp (polynomial_comp (linear_polynomial (linear_comp linear_snd linear_fst)) trim_polynomial)
        (linear_polynomial nonempty_linear))) (linear_polynomial linear_and)
  exact ⟨_,h⟩
theorem signOK (a : SignedWords) (h : 0<value a.2.2) :
    rationalSign a=decide (signedFractionValue a<0) := by
  obtain ⟨b,N,D⟩:=a
  apply Bool.eq_iff_iff.mpr
  rw [rational_sign b N D h]
  simp [signedFractionValue,Rat.num_neg] <;> constructor
  · intro hneg; exact decide_eq_true hneg
  · intro hneg; exact of_decide_eq_true hneg

end PackingPolarBits
end

end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
lemma bitsEq (n : ℕ) : natBits n = n.bits := by
  have h : (fun b : Bool => (cond b (1:ℕ) 0 == 1)) = id := by funext b; cases b <;> rfl
  simp [natBits,Nat.digits_two_eq_bits,List.map_map,Function.comp_def,h]
lemma ratEq (x : ℚ) : EdgeSublinearMWIS.Main.encodeRat x = ExponomialAssortment.FPTAS.encodeRat x := by
  simp [EdgeSublinearMWIS.Main.encodeRat,EdgeSublinearMWIS.Main.encodeInt,EdgeSublinearMWIS.Main.encodeNat,
    ExponomialAssortment.FPTAS.encodeRat,ExponomialAssortment.FPTAS.encodeInt,ExponomialAssortment.FPTAS.encodeNat,bitsEq]
lemma vecEq {n : ℕ} (z : Fin n→ℚ) : vectorBits z = HMBinPacking.encVec z := by
  simp [vectorBits,HMBinPacking.encVec,ratEq]
def Fast.join {A : Type} [Coding A] {f g : A→W} (p : Fast f) (q : Fast g) :
    Fast (fun x=>f x++g x) := (p.pairP q).thenP ⟨appendBits,appendBits_polynomial⟩
def Fast.pushBit {A : Type} [Coding A] {f : A→W} (p : Fast f) (b : Bool) : Fast (fun x=>b::f x) :=
  ((constP b).pairP p).thenP ⟨Realizer.cons,linear_polynomial linear_cons⟩
def quote (x : W) := x.flatMap (fun b=>[true,b])++[false]
def quoteP : Fast quote := by
  let one : Fast (fun b : Bool=>[true,b]) :=
    ((idP.pairP (constP ([]:W))).thenP (⟨Realizer.cons,linear_polynomial linear_cons⟩ : Fast (fun s : Bool×W=>s.1::s.2))).pushBit true
  let mapped : Fast (fun q : W=>q.map (fun b=>[true,b])) := ⟨mapList one.machine,polynomial_mapList one.ok⟩
  exact ((mapped.thenP ⟨flattenList,flattenList_polynomial⟩).join (constP [false])).extP
    (by intro x; simp [quote,List.flatMap_def,Function.comp_def])
def vecW : Fast serializeRow := ⟨serializeRowRealizer,serializeRow_polynomial⟩
end PackingPolarBits
end

end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

abbrev encR := ExponomialAssortment.FPTAS.encodeRat
def getFlag : Fast (fun L : W => L.headD false) := ⟨BinaryAdder.headBit,linear_polynomial BinaryAdder.headBit_linear⟩
def tailP : Fast (fun L : W=> L.tail) := ⟨BinaryAdder.tailBits,linear_polynomial BinaryAdder.tailBits_linear⟩
def firstRat (w : W) := (readRational w).1
def readRatP : Fast firstRat := (⟨readRationalRealizer,readRational_polynomial⟩ : Fast readRational).thenP fstP
def rawLess (x : SignedWords×SignedWords) := rationalSign (canonicalSub x)
def ltP : Fast rawLess := (⟨canonicalSubRealizer,canonicalSub_polynomial⟩ : Fast canonicalSub).thenP signP
theorem ratRead (x : ℚ) : firstRat (encR x)=codeWords (rationalCode x) := by
  have h:=readRational_code (rationalCode x) []
  simpa [firstRat,rationalCode_bits,ratEq,codeWords] using congrArg Prod.fst h
theorem wordOK (x : ℚ) : 0<value (firstRat (encR x)).2.2 ∧ signedFractionValue (firstRat (encR x))=x := by
  rw [ratRead]; refine ⟨?_,(signedFractionValue_code _).trans (rationalCode_value _)⟩
  change 0 < value (natBits x.den);rw [value_natBits];exact x.den_pos
theorem ltOK (x y : ℚ) : rawLess (firstRat (encR x),firstRat (encR y))=decide (x<y) := by
  have hx:=wordOK x;have hy:=wordOK y
  rw [rawLess,signOK _ (canonicalSub_denpos _ _ hx.1 hy.1)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,canonicalSub_value _ _ hx.1 hy.1,hx.2,hy.2,sub_neg]
end PackingPolarBits
end

end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

def Fast.plus {A : Type} [Coding A] {f g : A→ℕ} (p : Fast f) (q : Fast g) :
    Fast (fun x=>f x+g x) := (p.pairP q).thenP ⟨Realizer.add,BinaryGcd.nat_add_polynomial⟩
theorem natProductBound : PolyBound naturalProductRealizer := by
  unfold naturalProductRealizer
  apply polynomial_congr
  exact polynomial_comp (polynomial_comp (polynomial_comp
    (polynomial_pair (linear_polynomial linear_fst) (polynomial_comp (linear_polynomial linear_snd) replicateTrue_polynomial))
    replicateList_polynomial) flattenList_polynomial) listLength_polynomial
def Fast.times {A : Type} [Coding A] {f g : A→ℕ} (p : Fast f) (q : Fast g) :
    Fast (fun x=>f x*g x) := (p.pairP q).thenP ⟨naturalProductRealizer,natProductBound⟩

def available (w : W×W) := if w.1.isEmpty then w.2 else []
def flagP : Fast (fun w : W×W=>w.1.isEmpty) := by
  let h : Fast (fun w : W=> !w.isEmpty) := ⟨nonemptyBits,linear_polynomial nonempty_linear⟩
  exact ((fstP.thenP h).thenP (⟨Realizer.not,linear_polynomial linear_not⟩ : Fast Bool.not)).extP (by simp)
def availableP : Fast available := (flagP.pairP idP).thenP (sndP.selectP (constP []))
end PackingPolarBits
end

end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

theorem natEq (n : ℕ) : EdgeSublinearMWIS.Main.encodeNat n=ExponomialAssortment.FPTAS.encodeNat n := by
  simp [EdgeSublinearMWIS.Main.encodeNat,ExponomialAssortment.FPTAS.encodeNat,bitsEq]
end PackingPolarBits
end

end

section

open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits
noncomputable section
namespace PackingInstanceTape
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
abbrev er := ExponomialAssortment.FPTAS.encodeRat
end PackingInstanceTape
end

end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

open OAI.ExactQuantumFactoring.BitStackProgram
def frame (x y : W) := quote x++y
def width (x y : W) := prefixBits x++y
def writer : Procedure (prodCode (id : W→W) (id : W→W)) (fun z : W×W=>width z.1 z.2) id := by
  let l : Procedure (prodCode (id : W→W) (id : W→W)) id (fun z=>List.replicate z.1.length true) :=
    (Procedure.length.comp (Procedure.first (id : W→W) (id : W→W))).result (fun _=>rfl)
  let pre : Procedure (id : W→W) id (fun w=>false::w) := (Procedure.prepend id [false]).result (fun _=>rfl)
  let b := pre.comp Procedure.append
  let p := Procedure.append.comp (l.pair b)
  exact p.result (fun z=>by simp [l,b,width,prefixBits,Function.comp_def,List.append_assoc])
theorem frameLengths (x y : W) : (frame x y).length=(width x y).length := by
  have h : (x.flatMap (fun b=>[true,b])).length = 2*x.length := by
    induction x with
    | nil => simp
    | cons a w ih => simp [ih]; omega
  simp [frame,width,quote,prefixBits,h]; omega
end PackingPolarBits
end

end

section
open OAI.ThreeMachine.StackCompiler OAI.ExactQuantumFactoring.BitStackProgram
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RealizerBounds EdgeSublinearMWIS.Main.RawStack PackingPolarBits
noncomputable section
namespace PackingCompiled
abbrev W := List Bool
theorem realizeFrame (controller : W→W) (magnitude : W→ℕ) (ctrlR : Realizer controller)
    (ctrlBound : Expanded ctrlR magnitude) : ∃ (C : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), ∀ (x y : W) (S : ℕ),
    (frame x y).length + magnitude (width x y) ≤ S →
    HMBinPacking.OutputsWithin C (frame x y) (controller (width x y)) (p.eval S) ∧ (controller (width x y)).length ≤ p.eval S := by
  obtain ⟨U,hu⟩:=BinaryTM2.run_bitstack_procedure writer
  obtain ⟨P,F,hF,hP⟩:=EdgeSublinearMWIS.Main.realizer_native_program controller ctrlR
  obtain ⟨C,hC⟩:=BinaryTM2.compose_outputs_within U P.machine
  obtain ⟨K,e,hK,hR⟩:=ctrlBound
  let p : Polynomial ℕ := writer.bound+1+
    Polynomial.C F*(Polynomial.C (2*K)*(4*Polynomial.X+2)^e+Polynomial.X+1)+2*(Polynomial.X+1)+Polynomial.C K*(4*Polynomial.X+2)^e
  refine ⟨C,p,?_⟩
  intro x y S hS
  let z:=width x y
  have hlen : z.length=(frame x y).length := (frameLengths x y).symm
  have hs : z.length+magnitude z ≤ S := by rwa [hlen]
  have hlen' : z.length ≤ S := by omega
  have hh:=hu (x,y)
  change HMBinPacking.OutputsWithin U (frame x y) z (writer.bound.eval (frame x y).length+1) at hh
  obtain ⟨out⟩:=hP z
  have bound:=hR z
  have hvol:=BinaryAdder.volume_bits z
  have hp : (volume z+magnitude z+1)^e ≤ (4*S+2)^e := Nat.pow_le_pow_left (by omega) e
  have ht1:=bound.1.trans (Nat.mul_le_mul_left K hp)
  have ht2:=(bits_length_volume _).trans (bound.2.trans (Nat.mul_le_mul_left K hp))
  have htime : ctrlR.time z+z.length+(controller z).length+1 ≤ 2*K*(4*S+2)^e+S+1 := by rw [Nat.mul_assoc]; omega
  have hn : HMBinPacking.OutputsWithin P.machine z (controller z) (F*(2*K*(4*S+2)^e+S+1)) :=
    ⟨{out with steps_le_m:=out.steps_le_m.trans (Nat.mul_le_mul_left F htime)}⟩
  obtain ⟨a⟩:=hC _ _ _ _ _ hh hn
  have hu' := Procedure.eval_nat_mono writer.bound (show (frame x y).length≤S by omega)
  change writer.bound.eval (frame x y).length ≤ writer.bound.eval S at hu'
  refine ⟨⟨{a with steps_le_m:=a.steps_le_m.trans ?_}⟩,?_⟩ <;>
    simp only [p,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_pow]
  · omega
  · change (controller z).length ≤ _
    omega

end PackingCompiled
end

end

section


noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem increment_value (L : List Bool) : value (increment L)=value L+1 := by
  induction L with
  | nil => rfl
  | cons b L ih => cases b <;> simp [increment,value,ih] <;> omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem canonical_value_injective (A B : List Bool) (hA : trim A=A) (hB : trim B=B) (h : value A=value B) : A=B := by
   rw [canonical_eq_natBits A hA,canonical_eq_natBits B hB,h]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem nat_le_polynomial : PolyBound Realizer.le := by
   refine ⟨1000000001,2,by omega,?_⟩
   rintro ⟨a,b⟩
   have ht := Realizer.time_le_le a b
   have hbase : a+b+1≤ volume (a,b)+1 := by simp only [volume_pair,volume_nat]; omega
   have hp := Nat.pow_le_pow_left hbase 2
   have hv := volume_bool (decide (a≤ b))
   have hz : 1≤(volume (a,b)+1)^2 := one_le_pow₀ (by omega)
   constructor
   · exact ht.trans ((Nat.mul_le_mul_left 1000000000 hp).trans (Nat.mul_le_mul_right _ (by omega)))
   · change volume (decide (a≤ b))≤ _
     omega
 
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem trim_volume (A : List Bool) : volume (trim A)≤ volume A := by
   induction A with
   | nil => rfl
   | cons b A ih =>
     by_cases ht : trim A=[]
     · cases b <;> simp [trim,ht,volume_cons] <;> have hh := volume_pos A <;> omega
     · simp only [trim,ht,if_false,volume_cons]
       omega
 theorem increment_volume (A : List Bool) : volume (increment A)≤ volume A+4 := by
   induction A with
   | nil => decide
   | cons b A ih => cases b <;> simp [increment,volume_cons] at * <;> omega

theorem nextWord_polynomial : PolyBound nextWordRealizer :=
   polynomial_comp (polynomial_comp (polynomial_pair (linear_polynomial linear_id)
     (linear_polynomial (linear_constant [true]))) word_polynomial) trim_polynomial

theorem nextWord_eq (A : List Bool) : nextWord A=trim (increment A) := by
   apply canonical_value_injective _ _ (nextWord_canonical A) (trim_idem _)
   rw [nextWord_value,trim_value,increment_value]
 theorem nextWord_volume (A : List Bool) : volume (nextWord A)≤ volume A+4 := by
   rw [nextWord_eq]
   exact (trim_volume _).trans (increment_volume A)

theorem naturalWord_polynomial : PolyBound naturalWordRealizer := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : ℕ => ([] : List Bool))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   unfold naturalWordRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair (linear_polynomial linear_id) (linear_polynomial hn))
     (polynomial_iterate nextWord_polynomial 4 nextWord_volume)
 
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

namespace EdgeSublinearMWIS.Main.LLLBounds.GS
open LLLFactor.RedBasis LLLFactor.Reduction
section GS
variable {n : ℕ}

end GS
end EdgeSublinearMWIS.Main.LLLBounds.GS
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem naturalProduct_polynomial : PolyBound naturalProductRealizer := by
   unfold naturalProductRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_comp (polynomial_comp
     (polynomial_pair (linear_polynomial linear_fst) (polynomial_comp (linear_polynomial linear_snd) replicateTrue_polynomial))
     replicateList_polynomial) flattenList_polynomial) listLength_polynomial

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem unsignedInteger_linear : Linear unsignedIntegerRealizer :=
   linear_pair (linear_constant false) (linear_pair linear_id (linear_constant [true]))

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem naturalSignedWord_polynomial : PolyBound naturalSignedWordRealizer :=
   polynomial_comp naturalWord_polynomial (linear_polynomial unsignedInteger_linear)

end EdgeSublinearMWIS.Main.RawStack
end


end

section

open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingFlatMachine
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

def mapRange {A B : Type} [Coding A] [Coding B] {n : A→ℕ} {f : ℕ×A→B}
    (pn : Fast n) (pf : Fast f) : Fast (fun a=>(List.range (n a)).map (fun i=>f (i,a))) :=
  ((pn.thenP (⟨Realizer.range,range_polynomial⟩ : Fast List.range)).pairP idP).thenP
    ⟨mapEnvironment pf.machine,polynomial_mapEnvironment pf.ok⟩
def look {A : Type} [Coding A] (fallback : A) : Fast (fun p : List A×ℕ=>(p.1.drop p.2).headD fallback) :=
  ⟨lookupList fallback,lookupList_polynomial fallback⟩
def branchP {A B : Type} [Coding A] [Coding B] {c : A→Bool} {f g : A→B} (t : Fast c) (yes : Fast f) (no : Fast g) :
    Fast (fun x=>if c x then f x else g x) := (t.pairP idP).thenP (yes.selectP no)
def natLeP : Fast (fun p : ℕ×ℕ=>decide (p.1 ≤ p.2)) := ⟨Realizer.le,nat_le_polynomial⟩
def andP : Fast (fun p : Bool×Bool=>p.1 && p.2) := ⟨Realizer.and,linear_polynomial linear_and⟩
def eqN : Fast (fun p : ℕ×ℕ=>decide (p.1=p.2)) :=
  ((natLeP.pairP ((sndP.pairP fstP).thenP natLeP)).thenP andP).extP (by intro p;apply Bool.eq_iff_iff.mpr;simp [le_antisymm_iff])
def succP : Fast Nat.succ := ⟨Realizer.succ,linear_polynomial succ_linear⟩
def wzero : SignedWords := codeWords (rationalCode 0)
def word (x : ℚ) : SignedWords := codeWords (rationalCode x)
def repr (s : SignedWords) (v : ℚ) : Prop := 0<value s.2.2 ∧ signedFractionValue s=v
theorem reprWord (q : ℚ) : repr (word q) q := by simpa [repr,word,←ratRead] using wordOK q
end PackingFlatMachine
end

end

section

open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingFlatMachine
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

theorem wordOutput {s : SignedWords} {q : ℚ} (h : repr s q) : rationalBits s=er q := by
  rcases s with ⟨f,N,D⟩
  exact ((rationalBits_correct f N D h.1).trans (ratEq _)).trans (congrArg er h.2)
end PackingFlatMachine
end

end

section
open Finset Matrix
open EdgeSublinearMWIS.Main.GLS.EllipsoidRounding
noncomputable section
namespace PackingRationalMetric
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
end PackingRationalMetric
end

end

section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

-- Solutions.GLSRationalRounding
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/RationalRounding.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-!
Computable rational rounding primitives with real error guarantees and grid
encoding bounds. These do not yet supply a RAM implementation.
-/

namespace EdgeSublinearMWIS.Main.GLS.RationalRounding





/- Reducing a grid rational can only reduce its numerator and denominator. -/
theorem grid_num_den_bound (k : ℤ) (D : ℕ) (hD : 0 < D) :
    ((k : ℚ) / D).num.natAbs ≤ k.natAbs ∧ ((k : ℚ) / D).den ≤ D := by
  obtain ⟨c, hnum, hden⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den k
    (d := (D : ℤ)) (by exact_mod_cast ne_of_gt hD)
  have hc : c ≠ 0 := by
    intro h
    rw [h, zero_mul] at hden
    have hDn : (D : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hD
    exact hDn hden
  have hcpos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have hnumAbs : k.natAbs = c.natAbs * ((k : ℚ) / D).num.natAbs := by
    simpa only [Int.natAbs_mul, Int.cast_natCast] using congrArg Int.natAbs hnum
  have hdenAbs : D = c.natAbs * ((k : ℚ) / D).den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.cast_natCast] using
      congrArg Int.natAbs hden
  constructor
  · calc
      _ ≤ c.natAbs * ((k : ℚ) / D).num.natAbs := Nat.le_mul_of_pos_left _ hcpos
      _ = _ := hnumAbs.symm
  · calc
      _ ≤ c.natAbs * ((k : ℚ) / D).den := Nat.le_mul_of_pos_left _ hcpos
      _ = _ := hdenAbs.symm

theorem roundDown_le (q : ℚ) (D : ℕ) (hD : 0 < D) : roundDown q D ≤ q := by
  unfold roundDown
  apply (div_le_iff₀ (by exact_mod_cast hD)).mpr
  exact Int.floor_le _

theorem lt_roundDown_add (q : ℚ) (D : ℕ) (hD : 0 < D) :
    q < roundDown q D + 1 / D := by
  have hp : (0 : ℚ) < D := by exact_mod_cast hD
  unfold roundDown
  rw [← add_div, lt_div_iff₀ hp]
  exact Int.lt_floor_add_one _

/- The grid error is less than one grid spacing, including negative inputs. -/
theorem roundDown_error (q : ℚ) (D : ℕ) (hD : 0 < D) :
    0 ≤ (q : ℝ) - (roundDown q D : ℝ) ∧
      (q : ℝ) - (roundDown q D : ℝ) < 1 / (D : ℝ) := by
  have h₁ : (roundDown q D : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast roundDown_le q D hD
  have h₂ : (q : ℝ) < (roundDown q D : ℝ) + 1 / (D : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (lt_roundDown_add q D hD)
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using h
  constructor <;> linarith

/- Coordinatewise grid rounding has a dimension-controlled squared error. -/
end EdgeSublinearMWIS.Main.GLS.RationalRounding
end


-- Solutions.GLSCast
noncomputable section

namespace EdgeSublinearMWIS.Main.GLS.Cast

end EdgeSublinearMWIS.Main.GLS.Cast
end


-- Solutions.GLSDeterminantBounds
noncomputable section
-- Adapted from EdouardBonnet/lax-109476, commit0a042604c7ae1ef4cd9a4c7d82eb902f313d4864.
-- Apache-2.0; original license retained in external-lp/LICENSE.

open scoped BigOperators Matrix

namespace EdgeSublinearMWIS.Main.GLS.DeterminantBounds

/- Cancellation in an integer quotient never enlarges numerator or denominator. -/
end EdgeSublinearMWIS.Main.GLS.DeterminantBounds
end


-- Solutions.GLSEllipsoidStep
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidStep.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-!
Internal lemmas for the ellipsoid algorithm. These establish the normalized
central-cut matrix update, containment, and determinant shrink factor. They do not yet
establish a rounded rational algorithm or a RAM runtime bound.
-/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidStep



/- The updated ellipsoid contains the cut half of the original unit ball. -/
open Matrix

/- A rank-one contraction of the identity stays positive definite below unit weight. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidStep
end


-- Solutions.GLSEllipsoidRounding
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidRounding.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-!
Internal shape-rounding lemmas. Entrywise rounding needs a diagonal enlargement:
entrywise inequalities alone do not imply containment of ellipsoids.
-/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidRounding

open Matrix

/- Symmetry permits exchanging the arguments of the associated bilinear form. -/
theorem symmetric_form {ι : Type} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (u v : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  have ht : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA).eq
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, ht, dotProduct_comm]

/- Uniform entrywise error controls the error in every quadratic form. -/
theorem quadratic_error_bound {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (hE : ∀ i j, |E i j| ≤ ε) (x : Fin n → ℝ) :
    |x ⬝ᵥ (E *ᵥ x)| ≤ (n : ℝ) * ε * (x ⬝ᵥ x) := by
  have hcs : (∑ i, |x i|) ^ 2 ≤ (n : ℝ) * (x ⬝ᵥ x) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1 : ℝ)) (fun i => |x i|)
    simpa [dotProduct, sq_abs, pow_two] using h
  calc
    _ = |∑ i, ∑ j, x i * E i j * x j| := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i, ∑ j, |x i * E i j * x j| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, ε * |x i| * |x j| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [abs_mul]
      calc
        _ ≤ |x i| * ε * |x j| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hE i j) (abs_nonneg _)) (abs_nonneg _)
        _ = _ := by ring
    _ = ε * (∑ i, |x i|) ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_mul, pow_two]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ε * ((n : ℝ) * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hcs hε
    _ = _ := by ring

/- Quadratic-form domination preserves positive definiteness. -/
theorem posDef_of_quadratic_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.IsHermitian)
    (hAB : ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) : B.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hB
  intro x hx
  have hpos : 0 < x ⬝ᵥ (A *ᵥ x) := by
    simpa using hA.dotProduct_mulVec_pos hx
  simpa using hpos.trans_le (hAB x)

/- Completing the square gives a variational upper bound for the inverse form. -/
theorem inverse_variational_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (x y : ι → ℝ) :
    2 * (x ⬝ᵥ y) - y ⬝ᵥ (A *ᵥ y) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := by
  have hcancel : A *ᵥ (A⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A
      ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]
  have hnonneg : 0 ≤ (y - A⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ (y - A⁻¹ *ᵥ x)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (y - A⁻¹ *ᵥ x)
  rw [Matrix.mulVec_sub, hcancel, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, symmetric_form hA.1 (A⁻¹ *ᵥ x) y, hcancel,
    dotProduct_comm y x, dotProduct_comm (A⁻¹ *ᵥ x) x] at hnonneg
  linarith

/- Enlarging a positive definite shape decreases its inverse quadratic form. -/
theorem inverse_quadratic_antitone {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : ∀ y, y ⬝ᵥ (A *ᵥ y) ≤ y ⬝ᵥ (B *ᵥ y)) (x : ι → ℝ) :
    x ⬝ᵥ (B⁻¹ *ᵥ x) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := by
  have hcancel : B *ᵥ (B⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B
      ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit), Matrix.one_mulVec]
  have hvar := inverse_variational_bound hA x (B⁻¹ *ᵥ x)
  have hle := hAB (B⁻¹ *ᵥ x)
  rw [hcancel, dotProduct_comm (B⁻¹ *ᵥ x) x] at hle
  linarith





/- The diagonal allowance dominates all entrywise rounding errors. -/
theorem enlargement_sandwich {n : ℕ} (A R : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (herr : ∀ i j, |R i j - A i j| ≤ ε)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ ((R + ((n : ℝ) * ε) • 1) *ᵥ x) ∧
      x ⬝ᵥ ((R + ((n : ℝ) * ε) • 1) *ᵥ x) ≤
        x ⬝ᵥ (A *ᵥ x) + 2 * (n : ℝ) * ε * (x ⬝ᵥ x) := by
  have h := quadratic_error_bound (R - A) ε hε herr x
  rw [Matrix.sub_mulVec, dotProduct_sub] at h
  have hh := abs_le.mp h
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  constructor <;> linarith [hh.1, hh.2]

/- Entrywise rational rounding with a diagonal allowance bounds every form. -/
theorem roundedShape_sandwich {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (D : ℕ) (hD : 0 < D) (x : Fin n → ℝ) :
    x ⬝ᵥ (realShape A *ᵥ x) ≤ x ⬝ᵥ (realShape (roundedShape A D) *ᵥ x) ∧
      x ⬝ᵥ (realShape (roundedShape A D) *ᵥ x) ≤
        x ⬝ᵥ (realShape A *ᵥ x) + (2 * (n : ℝ) / D) * (x ⬝ᵥ x) := by
  let R : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => (RationalRounding.roundDown (A i j) D : ℝ)
  have herr : ∀ i j, |R i j - realShape A i j| ≤ 1 / (D : ℝ) := by
    intro i j
    have h := RationalRounding.roundDown_error (A i j) D hD
    dsimp [R, realShape]
    rw [abs_of_nonpos (by linarith [h.1])]
    linarith [h.2]
  have hid : realShape (roundedShape A D) = R + ((n : ℝ) * (1 / D)) • 1 := by
    ext i j
    change ((RationalRounding.roundDown (A i j) D +
      ((n : ℚ) / D) * (if i = j then 1 else 0) : ℚ) : ℝ) =
      (RationalRounding.roundDown (A i j) D : ℝ) +
        ((n : ℝ) * (1 / D)) * (if i = j then 1 else 0)
    split_ifs <;> simp [div_eq_mul_inv]
  rw [hid]
  simpa only [mul_one_div] using
    enlargement_sandwich (realShape A) R (1 / D) (by positivity) herr x

/- Rounding a symmetric rational matrix preserves symmetry. -/
theorem roundedShape_relative_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (D : ℕ) (hD : 0 < D) (lowerBound η : ℝ) (hη : 0 ≤ η)
    (hlower : ∀ x : Fin n → ℝ, lowerBound * (x ⬝ᵥ x) ≤ x ⬝ᵥ (realShape A *ᵥ x))
    (hprecision : 2 * (n : ℝ) / D ≤ η * lowerBound) (x : Fin n → ℝ) :
    x ⬝ᵥ (realShape (roundedShape A D) *ᵥ x) ≤
      (1 + η) * (x ⬝ᵥ (realShape A *ᵥ x)) := by
  have hxx : 0 ≤ x ⬝ᵥ x := by
    simpa using dotProduct_star_self_nonneg x
  have herror := mul_le_mul_of_nonneg_right hprecision hxx
  have hrelative := mul_le_mul_of_nonneg_left (hlower x) hη
  have hround := (roundedShape_sandwich A D hD x).2
  nlinarith only [herror, hrelative, hround]

/- The inverse of a nonzero scalar enlargement is the reciprocal enlargement. -/
theorem inverse_smul {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (k : ℝ) (hk : k ≠ 0) :
    (k • A)⁻¹ = k⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
    inv_mul_cancel₀ hk, one_smul]

/- A lower shape bound supplies an upper bound for its inverse quadratic form. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidRounding
end


-- Solutions.GLSEllipsoidBounds
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidBounds.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! Internal conditioning and precision bounds for general central-cut shapes. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidBounds

open Matrix EllipsoidRounding

/- Cauchy–Schwarz for the bilinear form of a positive definite real matrix. -/
theorem form_cauchy_schwarz {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (a x : ι → ℝ) (ha : a ≠ 0) :
    (x ⬝ᵥ (A *ᵥ a)) ^ 2 ≤ (a ⬝ᵥ (A *ᵥ a)) * (x ⬝ᵥ (A *ᵥ x)) := by
  let q := a ⬝ᵥ (A *ᵥ a)
  let t := x ⬝ᵥ (A *ᵥ a)
  have hq : 0 < q := by simpa [q] using hA.dotProduct_mulVec_pos ha
  have hnonneg : 0 ≤ (q • x - t • a) ⬝ᵥ (A *ᵥ (q • x - t • a)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (q • x - t • a)
  have hid : (q • x - t • a) ⬝ᵥ (A *ᵥ (q • x - t • a)) =
      q * (q * (x ⬝ᵥ (A *ᵥ x)) - t ^ 2) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
      dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      symmetric_form hA.1 a x]
    dsimp [q, t]
    ring
  rw [hid] at hnonneg
  have h := nonneg_of_mul_nonneg_right hnonneg hq
  change t ^ 2 ≤ q * (x ⬝ᵥ (A *ᵥ x))
  linarith





/- Casting commutes with the rational shape update. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidBounds
end


-- Solutions.GLSEllipsoidCenter
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidCenter.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! Computable center updates and their error in the new ellipsoid's metric. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidCenter

open Matrix EllipsoidRounding EllipsoidBounds
open EdgeSublinearMWIS.Main.GLS.Cast

/- The inverse-form length of the direction in which the center is moved. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidCenter
end


-- Solutions.GLSEllipsoidPrecision
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidPrecision.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! A uniform dyadic grid for both parts of the rational center update. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision

open Matrix EllipsoidRounding EllipsoidBounds EllipsoidCenter
open EdgeSublinearMWIS.Main.GLS.Cast



theorem gridDenominator_pos (l s n : ℕ) : 0 < gridDenominator l s n := by
  unfold gridDenominator
  positivity

end EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision
end


-- Solutions.GLSEllipsoidDeterminant
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidDeterminant.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! Determinant bounds from quadratic-form comparison, used for rounded updates. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidDeterminant

open Matrix EllipsoidRounding

/- A uniform form upper bound bounds each eigenvalue, without choosing coordinates. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidDeterminant
end


-- Solutions.GLSEllipsoidIteration
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidIteration.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! Conditioning and determinant shrinkage of the same rational stored update. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidIteration

open Matrix EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidPrecision
open EllipsoidDeterminant EdgeSublinearMWIS.Main.GLS.Cast



theorem stepAccuracy_pos (n : ℕ) : 0 < stepAccuracy n := by
  unfold stepAccuracy
  positivity

/- The chosen accuracy leaves enough determinant contraction for rounding. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
end

end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine
noncomputable section
namespace PackingNativeMetric
set_option maxHeartbeats 800000
def normalize (a : SignedWords) :=firstRat (rationalBits a)
def normalizeP : Fast normalize :=(⟨rationalBitsRealizer,rationalBits_polynomial⟩ : Fast rationalBits).thenP readRatP
theorem normalizeEq {a : SignedWords} {q : ℚ} (h : repr a q) : normalize a=word q :=by
  unfold normalize;rw [wordOutput h];exact ratRead q
def mulQ (a : SignedWords×SignedWords) :=normalize (canonicalMul a)
def subQ (a : SignedWords×SignedWords) :=normalize (canonicalSub a)
def divQ (a : SignedWords×SignedWords) :=normalize (canonicalDiv a)
def mulP : Fast mulQ :=(⟨canonicalMulRealizer,canonicalMul_polynomial⟩ : Fast canonicalMul).thenP normalizeP
def subP : Fast subQ :=(⟨canonicalSubRealizer,canonicalSub_polynomial⟩ : Fast canonicalSub).thenP normalizeP
def divP : Fast divQ :=(⟨canonicalDivRealizer,canonicalDiv_polynomial⟩ : Fast canonicalDiv).thenP normalizeP
theorem mulEq (a b : ℚ) : mulQ (word a,word b)=word (a*b) :=by
  apply normalizeEq
  have ha:=reprWord a;have hb:=reprWord b
  exact ⟨canonicalMul_denpos _ _ ha.1 hb.1,by rw [canonicalMul_value _ _ ha.1 hb.1,ha.2,hb.2]⟩
theorem subEq (a b : ℚ) : subQ (word a,word b)=word (a-b) :=by
  apply normalizeEq
  have ha:=reprWord a;have hb:=reprWord b
  exact ⟨canonicalSub_denpos _ _ ha.1 hb.1,by rw [canonicalSub_value _ _ ha.1 hb.1,ha.2,hb.2]⟩
theorem divEq (a b : ℚ) (h : 0 < b) : divQ (word a,word b)=word (a/b) :=by
  apply normalizeEq
  have ha:=reprWord a;have hb:=reprWord b
  have nz : 0 < value (word b).2.1 :=by
    change 0 < value (natBits b.num.natAbs)
    rw [value_natBits];exact Int.natAbs_pos.mpr (Rat.num_pos.mpr h).ne'
  exact ⟨canonicalDiv_denpos _ _ ha.1 nz,by rw [canonicalDiv_value _ _ ha.1 nz,ha.2,hb.2]⟩

end PackingNativeMetric
end

end

section

open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingFlatMachine
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

theorem reprLT {a b : SignedWords} {s t : ℚ} (ha : repr a s) (hb : repr b t) : rawLess (a,b)=decide (s<t) := by
  change rationalSign (canonicalSub (a,b))=_
  rw [signOK _ (canonicalSub_denpos _ _ ha.1 hb.1)]
  simp [canonicalSub_value _ _ ha.1 hb.1,ha.2,hb.2]
end PackingFlatMachine
end

end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingRationalMetric
noncomputable section
namespace PackingNativeMetric
set_option maxHeartbeats 700000
attribute [local irreducible] mulQ subQ divQ
def matrixCode {n : ℕ} (A : Mat n) : SignedMatrix :=List.ofFn fun i=>List.ofFn fun j=>word (A i j)
def listSize {α : Type} [Coding α] : Fast (fun xs : List α=>xs.length) :=⟨listLength,listLength_polynomial⟩
theorem fromRange {n : ℕ} {α : Type} (f : ℕ→α) (g : Fin n→α) (h : ∀ i : Fin n,f i=g i) :
    (List.range n).map f=List.ofFn g :=by
  apply List.ext_getElem (by simp);intro i hi hj;simp [h ⟨i,by simpa using hj⟩]
end PackingNativeMetric
end

end

section

-- Solutions.PolynomialFoldPower
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β : Type} [Coding α] [Coding β]

 theorem polynomial_fold_power {f : α×β → β} {R : Realizer f}
     (hR : PolyBound R) (E r : ℕ)
     (hV : ∀ (xs : List α) b j,j≤ xs.length →
       volume ((xs.take j).foldl (fun b a => f (a,b)) b)≤ E*(volume (xs,b)+1)^r) :
     PolyBound R.fold := by
   obtain ⟨C,q,hC,hR⟩ := hR
   let F := C*(E+3)^q
   let u := (r+1)*q
   let e := u+r+2
   refine ⟨F+100*E+200,e,by dsimp [F]; positivity,?_⟩
   rintro ⟨xs,b⟩
   let z := volume (xs,b)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hlen : xs.length≤ z := by have hh:=length_volume xs; dsimp [z]; simp only [volume_pair]; omega
   have hxs : volume xs≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hv (j : ℕ) (hj : j≤ xs.length) : volume ((xs.take j).foldl (fun b a => f (a,b)) b)≤ E*z^r := hV xs b j hj
   have hzr : z≤ z^(r+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ r+1)
   have hrr : z^r≤ z^(r+1) := Nat.pow_le_pow_right hz (by omega)
   have hone : 1≤ z^(r+1) := one_le_pow₀ hz
   have ht (j : ℕ) (hj : j< xs.length) : R.time (xs[j],(xs.take j).foldl (fun b a => f (a,b)) b)≤ F*z^u := by
     have ha := volume_mem_le (List.getElem_mem hj)
     have hb := hv j hj.le
     have hbase : volume (xs[j],(xs.take j).foldl (fun b a => f (a,b)) b)+1≤(E+3)*z^(r+1) := by
       simp only [volume_pair]
       nlinarith
     have hh := ((hR _).1).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q))
     simpa only [F,u,mul_pow,← pow_mul,Nat.mul_assoc] using hh
   have hh := fold_prefix_bound R xs b (F*z^u) (E*z^r) hv ht
   have hcopy : volume xs+2*(E*z^r)+1≤(2*E+2)*z^(r+1) := by nlinarith
   have hm := Nat.mul_le_mul hlen (Nat.add_le_add_left (Nat.mul_le_mul_left 20 hcopy) (F*z^u))
   have heq : z*(F*z^u+20*((2*E+2)*z^(r+1)))=
       F*z^(u+1)+(40*E+40)*z^(r+2) := by simp only [pow_succ]; ring
   rw [heq] at hm
   have hp1 : z^(u+1)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hp2 : z^(r+2)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hpr : z^r≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hp : z≤ z^e := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by dsimp [e]; omega : 1≤ e)
   have htime := Nat.mul_le_mul_left F hp1
   have hcopies := Nat.mul_le_mul_left (40*E+40) hp2
   constructor
   · rw [Realizer.time_fold]
     change 2*volume (xs,b)+6+Realizer.foldTime R b xs≤(F+100*E+200)*z^e
     have hinput : volume (xs,b)+1=z := rfl
     nlinarith only [hh,hm,htime,hcopies,hp,hinput,hz]
   · change volume (xs.foldl (fun b a => f (a,b)) b)≤ _
     have hv' := hv xs.length le_rfl
     rw [List.take_length] at hv'
     have hout := hv'.trans (Nat.mul_le_mul_left E hpr)
     exact hout.trans (Nat.mul_le_mul_right _ (show E≤ F+100*E+200 by omega))
end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.BinaryWordProduct
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 
 
 theorem productWordStep_polynomial : PolyBound productWordStepRealizer := multiply_polynomial
 theorem productWordFold_length (xs : List (List Bool)) (b : List Bool) :
     (xs.foldl (fun b a => productWordStep (a,b)) b).length≤ b.length+(xs.map List.length).sum := by
   induction xs generalizing b with
   | nil => simp
   | cons a xs ih =>
     rw [List.foldl_cons]
     have hh := ih (productWordStep (a,b))
     have hm := multiply_length a b
     simp only [List.map_cons,List.sum_cons]
     exact hh.trans (by dsimp [productWordStep]; omega)
 theorem productWordFold_polynomial : PolyBound productWordStepRealizer.fold := by
   apply polynomial_fold_power productWordStep_polynomial 10 1
   intro xs b j hj
   clear hj
   have hs : (xs.map List.length).sum≤ volume xs := by
     induction xs with
     | nil => simp
     | cons a xs ih =>
       simp only [List.map_cons,List.sum_cons,volume_cons]
       have ha := bits_length_volume a
       omega
   have hsum : ((xs.take j).map List.length).sum≤(xs.map List.length).sum := by
     rw [List.map_take]
     have he : (((xs.map List.length).take j)++((xs.map List.length).drop j)).sum=
         ((xs.map List.length).take j).sum+((xs.map List.length).drop j).sum := List.sum_append
     rw [List.take_append_drop] at he
     omega
   have hh := productWordFold_length (xs.take j) b
   have hv := BinaryAdder.volume_bits ((xs.take j).foldl (fun b a => productWordStep (a,b)) b)
   have hb := bits_length_volume b
   simp only [pow_one,volume_pair]
   omega
 
 
 theorem wordProduct_polynomial : PolyBound wordProductRealizer :=
   polynomial_comp (polynomial_pair (linear_polynomial linear_id) (linear_polynomial (linear_constant [true]))) productWordFold_polynomial
 theorem wordProduct_value (xs : List (List Bool)) : value (wordProduct xs)=(xs.map value).prod := by
   have h (xs : List (List Bool)) (b : List Bool) :
       value (xs.foldl (fun b a => productWordStep (a,b)) b)=value b*(xs.map value).prod := by
     induction xs generalizing b with
     | nil => simp
     | cons a xs ih =>
       rw [List.foldl_cons,ih]
       simp only [productWordStep,multiply_value,List.map_cons,List.prod_cons]
       ring
   simpa [wordProduct,value] using h xs [true]

end EdgeSublinearMWIS.Main.RawStack
end


end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric
noncomputable section
namespace PackingNativeMatrices
abbrev rectangle {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℚ) : SignedMatrix := List.ofFn fun i=>List.ofFn fun j=>word (A i j)
abbrev vec {k : ℕ} (v : Fin k→ℚ) : SignedVector := List.ofFn fun j=>word (v j)
theorem repVec {k : ℕ} (v : Fin k→ℚ) : Rep (vec v) v :=
  ⟨_,rfl,fun i=>(reprWord _).1,fun i=>congrArg (fun r : ℚ => (r : ℝ)) (reprWord (v i)).2⟩
theorem repMatrix {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ) : RepresentsMatrix (rectangle A) A :=
  ⟨_,rfl,fun i=>repVec (A i)⟩
def maps {α β : Type} [Coding α] [Coding β] {f : α→β} (p : Fast f) : Fast (List.map f) :=⟨mapList p.machine,polynomial_mapList p.ok⟩
def env {α β γ : Type} [Coding α] [Coding β] [Coding γ] {f : α×β→γ} (p : Fast f) :
    Fast (fun s : List α×β=>s.1.map (fun a=>f (a,s.2))) :=⟨mapEnvironment p.machine,polynomial_mapEnvironment p.ok⟩
def normalized (M : SignedMatrix) :=M.map (List.map normalize)
def normP : Fast normalized :=maps (maps normalizeP)
theorem normVec {n : ℕ} (row : SignedVector) (v : Fin n→ℚ) (rep : Rep row v) : row.map normalize=vec v :=by
  obtain ⟨a,rfl,pos,val'⟩:=rep;rw [List.map_ofFn];congr 1;funext j
  exact normalizeEq ⟨pos j,Rat.cast_injective (α:=ℝ) (val' j)⟩
theorem normMat {n : ℕ} (rows : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ) (rep : RepresentsMatrix rows A) :
    normalized rows=rectangle A :=by
  obtain ⟨r,rfl,h⟩:=rep
  unfold normalized;rw [List.map_ofFn];congr 1;funext j;exact normVec _ _ (h j)
def column (s : ℕ×SignedMatrix) :=s.2.map fun row=>(row.drop s.1).headD wzero
def columnP : Fast column :=(sndP.pairP fstP).thenP (env (look wzero))
def transpose (s : ℕ×SignedMatrix) :=(List.range s.1).map fun j=>column (j,s.2)
def transposeP : Fast transpose :=mapRange fstP ((fstP.pairP (sndP.thenP sndP)).thenP columnP)
theorem transEq {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℚ) : transpose (k,rectangle A)=rectangle A.transpose :=by
  unfold transpose;apply fromRange;intro j
  simp [column,rectangle,List.headD_eq_head?_getD,List.head?_drop,Function.comp_def,Matrix.transpose_apply]
def dot (s : SignedVector×SignedVector) :=normalize (signedDot s)
def dotP : Fast dot :=(⟨signedDotRealizer,signedDot_polynomial⟩ : Fast signedDot).thenP normalizeP
theorem dotEq {n : ℕ} (a b : Fin n→ℚ) : dot (vec a,vec b)=word (a ⬝ᵥ b) :=normalizeEq (dotRep (repVec a) (repVec b))
def cross (s : SignedMatrix×SignedMatrix) :=s.1.map fun r=>s.2.map fun c=>dot (r,c)
def crossP : Fast cross :=env ((sndP.pairP fstP).thenP (env ((sndP.pairP fstP).thenP dotP)))
def mul (s : ℕ×(SignedMatrix×SignedMatrix)) :=cross (s.2.1,transpose (s.1,s.2.2))
def mulP : Fast mul :=((sndP.thenP fstP).pairP ((fstP.pairP (sndP.thenP sndP)).thenP transposeP)).thenP crossP
theorem mulEq {n k j : ℕ} (A : Matrix (Fin n) (Fin k) ℚ) (B : Matrix (Fin k) (Fin j) ℚ) :
    mul (j,rectangle A,rectangle B)=rectangle (A*B) :=by
  unfold mul;rw [transEq];unfold cross rectangle;rw [List.map_ofFn]
  congr 1;funext i;dsimp only [Function.comp_def];rw [List.map_ofFn]
  congr 1;funext j;exact dotEq _ _
def naturalWord (w : List Bool) :=normalize (unsignedIntegerWord w)
def naturalP : Fast naturalWord :=(⟨unsignedIntegerRealizer,linear_polynomial unsignedInteger_linear⟩ : Fast unsignedIntegerWord).thenP normalizeP
theorem naturalEq (w : List Bool) : naturalWord w=word (value w:ℚ) :=normalizeEq ⟨unsignedInteger_den _,unsignedInteger_value _⟩
def scale (s : SignedMatrix×SignedWords) :=s.1.map fun r=>r.map fun w=>PackingNativeMetric.mulQ (w,s.2)
def scaleP : Fast scale :=env (env PackingNativeMetric.mulP)
theorem scaleEq {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℚ) (v : ℚ) : scale (rectangle A,word v)=rectangle (v • A) :=by
  unfold scale rectangle;rw [List.map_ofFn];congr 1;funext i;dsimp only [Function.comp_def];rw [List.map_ofFn];congr 1;funext j
  change PackingNativeMetric.mulQ (word (A i j),word v)=word (v*(A i j))
  rw [PackingNativeMetric.mulEq];exact congrArg word (mul_comm _ _)
end PackingNativeMatrices
end

end

section
noncomputable section
open EdgeSublinearMWIS.Main.GLS.RationalRounding
namespace PackingRationalMetric
def Fits (s : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ 2^s ∧ q.den ≤ 2^s
theorem widen {s t : ℕ} {q : ℚ} (h : Fits s q) (st : s ≤ t) : Fits t q :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) st),h.2.trans (Nat.pow_le_pow_right (by decide) st)⟩
theorem quotientFits (s : ℕ) (z : ℤ) (d : ℕ) (hd : 0 < d) (hn : z.natAbs ≤ 2^s) (hb : d ≤ 2^s) :
    Fits s ((z:ℚ)/(d:ℚ)) :=by
  have h:=grid_num_den_bound z d hd
  exact ⟨h.1.trans hn,h.2.trans hb⟩
theorem productFits {s t : ℕ} {q r : ℚ} (hq : Fits s q) (hr : Fits t r) : Fits (s+t) (q*r) :=by
  let D:=q.den*r.den
  have e : (q.num*r.num:ℤ)/((D:ℕ):ℚ)=q*r :=by
    push_cast;dsimp [D];push_cast;rw [←div_mul_div_comm,q.num_div_den,r.num_div_den]
  rw [←e]
  apply quotientFits _ _ _ (Nat.mul_pos q.den_pos r.den_pos)
  · rw [Int.natAbs_mul,pow_add];exact Nat.mul_le_mul hq.1 hr.1
  · rw [pow_add];exact Nat.mul_le_mul hq.2 hr.2
theorem minusFits {s t : ℕ} {q r : ℚ} (hq : Fits s q) (hr : Fits t r) : Fits (s+t+1) (q-r) :=by
  let z:=q.num*(r.den:ℤ)-r.num*(q.den:ℤ)
  let d:=q.den*r.den
  have dQ : 0 < (q.den:ℚ) :=by exact_mod_cast q.den_pos
  have dR : 0 < (r.den:ℚ) :=by exact_mod_cast r.den_pos
  have e : (z:ℚ)/(d:ℚ)=q-r :=by
    calc
      _ = (q.num:ℚ)/q.den-(r.num:ℚ)/r.den :=by dsimp [z,d];push_cast;field_simp
      _ = _ :=by rw [q.num_div_den,r.num_div_den]
  rw [←e]
  apply quotientFits _ _ _ (Nat.mul_pos q.den_pos r.den_pos)
  · have triangle:=Int.natAbs_sub_le (q.num*r.den) (r.num*q.den)
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at triangle
    have u:=Nat.mul_le_mul hq.1 hr.2
    have v:=Nat.mul_le_mul hr.1 hq.2
    change (q.num*(r.den:ℤ)-r.num*(q.den:ℤ)).natAbs ≤ _
    rw [pow_succ,pow_add,Nat.mul_comm (2^t) (2^s)] at *
    omega
  · change q.den*r.den ≤ _;rw [pow_succ,pow_add]
    have b:=Nat.mul_le_mul hq.2 hr.2;omega
end PackingRationalMetric
end

end

section
open Matrix OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices
noncomputable section
namespace PackingBranchTape
set_option maxHeartbeats 700000
theorem floorDivision_polynomial : PolyBound floorDivisionRealizer := polynomial_comp (linear_polynomial linear_snd) divide_polynomial

theorem floorRoundUp_polynomial : PolyBound floorRoundUpRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial linear_fst)
     (polynomial_comp (polynomial_comp (polynomial_comp floorDivision_polynomial (linear_polynomial linear_snd)) trim_polynomial) (linear_polynomial nonempty_linear)))
   (linear_polynomial linear_and)

theorem floorIncrement_polynomial : PolyBound floorIncrementRealizer := polynomial_comp
   (polynomial_pair floorRoundUp_polynomial (linear_polynomial linear_id))
   (polynomial_choose (linear_polynomial (linear_constant [true])) (linear_polynomial (linear_constant ([]:List Bool))))

theorem floorMagnitude_polynomial : PolyBound floorMagnitudeRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp floorDivision_polynomial (linear_polynomial linear_fst)) floorIncrement_polynomial) sumWords_polynomial


 theorem trim_empty_iff_zero (A : List Bool) : (trim A).isEmpty=true ↔ value A=0 := by
   constructor
   · intro h
     have he : trim A=[] := List.isEmpty_iff.mp h
     have hv := trim_value A
     rw [he] at hv
     simpa only [value] using hv.symm
   · intro h
     by_contra hn
     have hne : trim A≠[] := by intro he; simp [he] at hn
     have hp := BinaryGcd.value_positive (trim A) (trim_idem A) hne
     rw [trim_value,h] at hp
     omega

 theorem floorRoundUp_iff (s : SignedWords) (hd : 0< value s.2.2) :
     floorRoundUp s=true ↔ s.1=true ∧ value s.2.1%value s.2.2≠0 := by
   simp only [floorRoundUp,Bool.and_eq_true,Bool.not_eq_true']
   have he : (trim (floorDivision s).2).isEmpty=false ↔ value s.2.1%value s.2.2≠0 := by
     rw [Bool.eq_false_iff]
     have hz : (trim (floorDivision s).2).isEmpty=true ↔ value s.2.1%value s.2.2=0 := by
       simpa only [floorDivision,(divide_value _ _ hd).2] using trim_empty_iff_zero (floorDivision s).2
     exact not_congr hz
   rw [he]

 theorem floorMagnitude_value (s : SignedWords) (hd : 0< value s.2.2) :
     value (floorMagnitude s)=value s.2.1/value s.2.2+
       if s.1=true ∧ value s.2.1%value s.2.2≠0 then 1 else 0 := by
   rw [floorMagnitude,sumWords_value,floorDivision,(divide_value _ _ hd).1]
   dsimp only [floorIncrement]
   by_cases h : floorRoundUp s=true
   · rw [if_pos h,if_pos ((floorRoundUp_iff s hd).mp h)]
     simp [value]
   · rw [if_neg h,if_neg (by intro hh; exact h ((floorRoundUp_iff s hd).mpr hh))]
     simp [value]

 theorem floor_nat_fraction (a d : ℕ) (_hd : 0< d) :
     Int.floor ((a:ℚ)/d)=(a/d:ℕ) := by
   rw [Rat.floor_natCast_div_natCast]
   rfl

 theorem floor_neg_nat_fraction (a d : ℕ) (hd : 0< d) :
     Int.floor (-(a:ℚ)/d)= -((a/d+(if a%d≠0 then 1 else 0):ℕ):ℤ) := by
   have hdZ : (0:ℤ)< d := by exact_mod_cast hd
   have hdiv : ((d:ℤ)∣(a:ℤ)) ↔ a%d=0 := by
     rw [Int.natCast_dvd_natCast,Nat.dvd_iff_mod_eq_zero]
   rw [←Int.cast_natCast a,←Int.cast_neg,Rat.floor_intCast_div_natCast,Int.neg_ediv]
   rw [Int.sign_eq_one_of_pos hdZ]
   by_cases he : a%d=0
   · simp only [hdiv,he,if_true,not_true_eq_false,if_false,Nat.add_zero,sub_zero]
     rfl
   · simp only [hdiv,he,if_false,not_false_eq_true,if_true,Nat.cast_add,Nat.cast_one]
     rw [Int.natCast_ediv]
     simp only [if_pos he,Nat.cast_one]
     ring

theorem signedFloorWords_correct (s : SignedWords) (hd : 0< value s.2.2) :
     signedFractionValue (signedFloorWords s)=(Int.floor (signedFractionValue s):ℚ) := by
   rcases s with ⟨b,N,D⟩
   rw [signedFloorWords,signedFractionValue]
   simp only [value,Bool.toNat_true,Nat.mul_zero,Nat.add_zero,Int.cast_one,div_one]
   cases b
   · rw [signedValue,floorMagnitude_value _ hd]
     simp only [Bool.false_eq_true,false_and,if_false,Nat.add_zero,signedFractionValue,signedValue,Int.cast_natCast]
     rw [floor_nat_fraction _ _ hd]
     simp only [Nat.cast_one,div_one]
     simp only [Int.cast_natCast]
   · rw [signedValue,floorMagnitude_value _ hd]
     simp only [if_true,true_and,signedFractionValue,signedValue,Int.cast_natCast,Int.cast_neg]
     rw [floor_neg_nat_fraction _ _ hd]
     simp only [Int.cast_neg,Int.cast_natCast,Nat.cast_one,div_one]


theorem powerTwoWord_polynomial : PolyBound powerTwoWordRealizer :=
   polynomial_comp (polynomial_pair (polynomial_comp (linear_polynomial
     (linear_pair linear_id (linear_constant false))) replicateList_polynomial)
       (linear_polynomial (linear_constant [true]))) appendBits_polynomial
 theorem powerTwoWord_value (k : ℕ) : value (powerTwoWord k)=2^k := by
   induction k with
   | zero => simp [powerTwoWord,value]
   | succ k ih =>
     have he : powerTwoWord (k+1)=false::powerTwoWord k := by simp only [powerTwoWord,List.replicate_succ,List.cons_append]
     rw [he,value,Bool.toNat_false,zero_add,ih,pow_succ]
     omega


theorem dyadicUnitWord_polynomial : PolyBound dyadicUnitWordRealizer := polynomial_pair
   (linear_polynomial (linear_constant false)) (polynomial_pair (linear_polynomial (linear_constant [true])) powerTwoWord_polynomial)
 theorem dyadicUnitWord_den (p : ℕ) : 0< value (dyadicUnitWord p).2.2 := by change 0< value (powerTwoWord p); rw [powerTwoWord_value]; positivity
 theorem dyadicUnitWord_value (p : ℕ) : signedFractionValue (dyadicUnitWord p)=1/(2:ℚ)^p := by
   simp [dyadicUnitWord,signedFractionValue,signedValue,powerTwoWord_value,value]


def floorCode (w : SignedWords) :=normalize (signedFloorWords w)
def floorP : Fast floorCode :=
  (fstP.pairP ((⟨floorMagnitudeRealizer,floorMagnitude_polynomial⟩ : Fast floorMagnitude).pairP (constP [true]))).thenP normalizeP
theorem floorExact (q : ℚ) : floorCode (word q)=word (⌊q⌋:ℤ) :=by
  apply normalizeEq
  refine ⟨by change 0<value [true];decide,?_⟩
  rw [signedFloorWords_correct _ (reprWord q).1,(reprWord q).2]
def add (s : SignedWords×SignedWords) :=normalize (canonicalAdd s)
def addP : Fast add :=(⟨canonicalAddRealizer,canonicalAdd_polynomial⟩ : Fast canonicalAdd).thenP normalizeP
theorem addExact (q r : ℚ) : add (word q,word r)=word (q+r) :=by
  apply normalizeEq
  have u:=reprWord q;have v:=reprWord r
  exact ⟨canonicalAdd_denpos _ _ u.1 v.1,by rw [canonicalAdd_value _ _ u.1 v.1,u.2,v.2]⟩
def dyadic (k : ℕ) :=normalize (dyadicUnitWord k)
def dyadicP : Fast dyadic :=(⟨dyadicUnitWordRealizer,dyadicUnitWord_polynomial⟩ : Fast dyadicUnitWord).thenP normalizeP
theorem dyadicExact (k : ℕ) : dyadic k=word (1/(2:ℚ)^k) :=normalizeEq ⟨dyadicUnitWord_den _,dyadicUnitWord_value _⟩
def natural (k : ℕ) :=normalize (naturalSignedWord k)
def naturalP : Fast natural :=(⟨naturalSignedWordRealizer,naturalSignedWord_polynomial⟩ : Fast naturalSignedWord).thenP normalizeP
theorem naturalExact (k : ℕ) : natural k=word (k:ℚ) :=normalizeEq ⟨unsignedInteger_den _,by rw [naturalSignedWord,Function.comp_apply,unsignedInteger_value,value_natBits]⟩
def power (k : ℕ) :=naturalWord (powerTwoWord k)
def powerP : Fast power :=(⟨powerTwoWordRealizer,powerTwoWord_polynomial⟩ : Fast powerTwoWord).thenP PackingNativeMatrices.naturalP
theorem powerExact (k : ℕ) : power k=word ((2:ℚ)^k) :=by unfold power;rw [naturalEq,powerTwoWord_value];simp
def matVec (s : SignedMatrix×SignedVector) :=s.1.map fun r=>dot (r,s.2)
def matVecP : Fast matVec :=env dotP
theorem matVecExact {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (v : Fin n→ℚ) : matVec (rectangle A,PackingNativeMatrices.vec v)=PackingNativeMatrices.vec (A *ᵥ v) :=by
  unfold matVec rectangle PackingNativeMatrices.vec;rw [List.map_ofFn];congr 1;funext j;exact dotEq _ _
def square (x : SignedWords) :=PackingNativeMetric.mulQ (x,x)
def squareP : Fast square :=(idP.pairP idP).thenP PackingNativeMetric.mulP
theorem squareExact (x : ℚ) : square (word x)=word (x^2) :=by unfold square;rw [PackingNativeMetric.mulEq,pow_two]
def epsilon (n : ℕ) :=dyadic (2*n+4)
def epsilonP : Fast epsilon :=(((constP 2).times idP).plus (constP 4)).thenP dyadicP
theorem epsilonExact (n : ℕ) : epsilon n=word (GLS.EllipsoidIteration.stepAccuracy n) :=dyadicExact _
end PackingBranchTape
end

end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds
noncomputable section
namespace PackingUniformClock
universe u
variable {ι : Type u}
def Bound (L t : ι→ℕ) :=∃ P : Polynomial ℕ,∀ i,t i ≤ P.eval (L i)
namespace Bound
variable {L t s : ι→ℕ}
theorem input (L : ι→ℕ) : Bound L L :=⟨Polynomial.X,by simp⟩
theorem const (L : ι→ℕ) (k : ℕ) : Bound L (fun _=>k) :=⟨Polynomial.C k,by simp⟩
theorem of_le (h : Bound L t) {s : ι→ℕ} (le : ∀ i,s i≤t i) : Bound L s :=by
  obtain ⟨P,p⟩:=h;exact ⟨P,fun i=>(le i).trans (p i)⟩
theorem add (h : Bound L t) (k : Bound L s) : Bound L (fun i=>t i+s i) :=by
  obtain ⟨P,p⟩:=h;obtain ⟨Q,q⟩:=k;exact ⟨P+Q,fun i=>by rw [Polynomial.eval_add];exact Nat.add_le_add (p i) (q i)⟩
theorem mul (h : Bound L t) (k : Bound L s) : Bound L (fun i=>t i*s i) :=by
  obtain ⟨P,p⟩:=h;obtain ⟨Q,q⟩:=k;exact ⟨P*Q,fun i=>by rw [Polynomial.eval_mul];exact Nat.mul_le_mul (p i) (q i)⟩
theorem pow (h : Bound L t) (k : ℕ) : Bound L (fun i=>t i^k) :=by
  obtain ⟨P,p⟩:=h;exact ⟨P^k,fun i=>by rw [Polynomial.eval_pow];exact Nat.pow_le_pow_left (p i) k⟩
theorem poly (h : Bound L t) (P : Polynomial ℕ) : Bound L (fun i=>P.eval (t i)) :=by
  obtain ⟨Q,q⟩:=h;refine ⟨P.comp Q,fun i=>?_⟩
  rw [Polynomial.eval_comp]
  induction P using Polynomial.induction_on' with
  | add p r hp hr=>simp only [Polynomial.eval_add];exact Nat.add_le_add hp hr
  | monomial n b=>simp only [Polynomial.eval_monomial];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (q i) _)
end Bound
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]
def Runs {f : α→β} (R : Realizer f) (x : ι→α) (L : ι→ℕ) :=Bound L (fun i=>R.time (x i)) ∧ Bound L (fun i=>volume (f (x i)))
namespace Runs
theorem poly {f : α→β} {R : Realizer f} (r : PolyBound R) (x : ι→α) (L : ι→ℕ)
    (v : Bound L (fun i=>volume (x i))) : Runs R x L :=by
  obtain ⟨C,e,_,clk⟩:=r
  have bound:= (Bound.const L C).mul ((v.add (Bound.const L 1)).pow e)
  exact ⟨bound.of_le (fun i=>(clk (x i)).1),bound.of_le (fun i=>(clk (x i)).2)⟩
theorem comp {f : α→β} {g : β→γ} {R : Realizer f} {S : Realizer g} {x : ι→α} {L : ι→ℕ}
    (a : Runs R x L) (b : Runs S (fun i=>f (x i)) L) : Runs (R.comp S) x L :=by
  refine ⟨?_,b.2⟩
  apply ((a.1.add b.1).add ((Bound.const L 10).mul (a.2.add (Bound.const L 1)))).of_le
  intro i;rw [Realizer.time_comp]
theorem pair {f : α→β} {g : α→γ} {R : Realizer f} {S : Realizer g} {x : ι→α} {L : ι→ℕ}
    (v : Bound L (fun i=>volume (x i))) (a : Runs R x L) (b : Runs S x L) : Runs (R.pair S) x L :=by
  constructor
  · apply ((a.1.add b.1).add ((Bound.const L 20).mul (((v.add a.2).add b.2).add (Bound.const L 1)))).of_le
    intro i;rw [Realizer.time_pair]
  · apply ((a.2.add b.2).add (Bound.const L 1)).of_le
    intro i;rw [volume_pair]
end Runs
end PackingUniformClock
end

end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingRationalMetric
noncomputable section
namespace PackingNativeMetric
def smallRows (d B : ℕ) (M : SignedMatrix) : Prop :=
  M.length ≤ d ∧ ∀ row∈M,row.length ≤ d ∧ ∀ a∈row,∃ q : ℚ,a=word q ∧ Fits B q
theorem codedSmall {n d B : ℕ} (A : Mat n) (hn : n ≤ d) (size : ∀ i j,Fits B (A i j)) : smallRows d B (matrixCode A) :=by
  refine ⟨by simpa [matrixCode] using hn,?_⟩
  intro row hr;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hr
  refine ⟨by simpa using hn,?_⟩;intro a ha;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp ha
  exact ⟨_,rfl,size i j⟩
theorem wordVolume {B : ℕ} {q : ℚ} (h : Fits B q) : volume (word q) ≤ 16*(B+2) :=by
  have sz (a : ℕ) (ha : a ≤ 2^B) : (natBits a).length ≤ B+1 :=by
    rw [bitsEq,Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    have hpos : 0 < 2^B :=by positivity
    exact ha.trans_lt (by rw [pow_succ];omega)
  have n:=BinaryAdder.volume_bits (natBits q.num.natAbs)
  have d:=BinaryAdder.volume_bits (natBits q.den)
  have b : volume (word q).1 ≤ 3 :=volume_bool _
  have ns:=sz _ h.1;have ds:=sz _ h.2
  simp only [word,codeWords,rationalCode,volume_pair] at b ⊢;omega
def cells (d B : ℕ) :=d*(d*(16*(B+2)+1)+2)+1
theorem rowsVolume {d B : ℕ} {M : SignedMatrix} (h : smallRows d B M) : volume M ≤ cells d B :=by
  have r (v : SignedVector) (hw : v∈M) : volume v ≤ d*(16*(B+2)+1)+1 :=by
    have e:=h.2 v hw
    refine (volume_list_le v (16*(B+2)) ?_).trans ?_
    · intro a ha;obtain ⟨q,rfl,b⟩:=e.2 a ha;exact wordVolume b
    · gcongr;exact e.1
  have v:=volume_list_le M _ r
  exact v.trans (by unfold cells;gcongr;exact h.1)
end PackingNativeMetric
end

end

section

open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingRationalMetric PackingUniformClock
noncomputable section
namespace PackingNativeInverse
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
abbrev MatQ (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev Height {m n : ℕ} (s : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) := ∀ i j,Fits s (A i j)
theorem negFits {t : ℕ} {r : ℚ} (h : Fits t r) : Fits t (-r) :=by simpa [Fits] using h
theorem plusFits {s t : ℕ} {q r : ℚ} (h : Fits s q) (k : Fits t r) : Fits (s+t+1) (q+r) :=by
  simpa only [sub_neg_eq_add] using minusFits h (negFits k)
theorem sumFits {ι : Type} (S : Finset ι) (f : ι→ℚ) (b : ℕ) (h : ∀ i∈S,Fits b (f i)) :
    Fits (S.card*(b+1)) (∑ i∈S,f i) :=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [Fits]
  | @insert i S hi ih=>
    rw [Finset.card_insert_of_notMem hi,Finset.sum_insert hi]
    have e:=plusFits (h i (Finset.mem_insert_self ..)) (ih (fun j m=>h j (Finset.mem_insert_of_mem m)))
    convert e using 1 <;> ring
theorem dotFits {n s t : ℕ} {a b : Fin n→ℚ} (h : ∀ i,Fits s (a i)) (k : ∀ i,Fits t (b i)) :
    Fits (n*(s+t+1)) (a ⬝ᵥ b) :=by
  simpa only [Finset.card_univ,Fintype.card_fin,dotProduct] using sumFits univ (fun i=>a i*b i) (s+t) (fun i _=>productFits (h i) (k i))
theorem mulHeight {m n k s t : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin n) (Fin k) ℚ) (a : Height s A) (b : Height t B) :
    Height (n*(s+t+1)) (A*B) :=fun i j=>dotFits (a i) (fun l=>b l j)
attribute [local irreducible] matrixInverseWords matrixInverseWordsRealizer
end PackingNativeInverse
end
end

section
open Finset Matrix HMBinPacking
noncomputable section
namespace PackingAffineSlice
def evaluate {n k : ℕ} {R : Type} [CommRing R] (U : Matrix (Fin n) (Fin k) ℤ) (v : Fin n→ℤ) (z : Fin k→R) :
    Fin n→R :=fun i=>(v i:R)+∑ j,(U i j:R)*z j
def preimage {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℤ) (v : Fin n→ℤ) (Q : Set (Fin n→ℝ)) :=
  {z : Fin k→ℝ | evaluate U v z∈Q}
def projected {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℤ) (a : Fin n→ℚ) (j : Fin k) : ℚ :=
  ∑ i,a i*(U i j:ℚ)
def offset {n : ℕ} (v : Fin n→ℤ) (a : Fin n→ℚ) : ℚ := ∑ i,a i*(v i:ℚ)
theorem atRational {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℤ) (v : Fin n→ℤ) (p : Fin k→ℚ) :
    qCast (evaluate U v p)=evaluate U v (qCast p) :=by
  ext i;simp [evaluate,qCast]
theorem atInteger {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℤ) (v : Fin n→ℤ) (p : Fin k→ℤ) :
    zCast (evaluate U v p)=evaluate U v (zCast p) :=by
  ext i;simp [evaluate,zCast]
theorem projectedDot {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℤ) (v : Fin n→ℤ) (a : Fin n→ℚ) (z : Fin k→ℝ) :
    (∑ i,(a i:ℝ)*evaluate U v z i)=(offset v a:ℝ)+∑ j,(projected U a j:ℝ)*z j :=by
  simp only [evaluate,offset,projected,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  congr 1;rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _;apply Finset.sum_congr rfl;intro i _;ring
theorem validCut {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℤ) (v : Fin n→ℤ) (Q : Set (Fin n→ℝ)) (p : Fin k→ℚ)
    (a : Fin n→ℚ) (c : ℚ) (valid : ∀ x∈Q,∑ i,(a i:ℝ)*x i ≤ (c:ℝ))
    (sep : (c:ℝ)<∑ i,(a i:ℝ)*((evaluate U v p i:ℚ):ℝ)) :
    (∀ z∈preimage U v Q,∑ j,(projected U a j:ℝ)*z j ≤ ((c-offset v a:ℚ):ℝ)) ∧
      ((c-offset v a:ℚ):ℝ)<∑ j,(projected U a j:ℝ)*(p j:ℝ) :=by
  constructor
  · intro z hz;have h:=valid (evaluate U v z) hz
    rw [projectedDot] at h
    rw [Rat.cast_sub];linarith only [h]
  · have h : (c:ℝ)<∑ i,(a i:ℝ)*qCast (evaluate U v p) i :=sep
    rw [atRational,projectedDot] at h
    rw [Rat.cast_sub];change _<∑ j,(projected U a j:ℝ)*qCast p j
    linarith only [h]

theorem recover {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℤ) (V : Matrix (Fin k) (Fin n) ℤ) (v : Fin n→ℤ) (inv : V*U=1)
    (z : Fin k→ℝ) (j : Fin k) :
    z j=∑ i,(V j i:ℝ)*(evaluate U v z i-(v i:ℝ)) :=by
  have eq : V.map (Int.castRingHom ℝ)*U.map (Int.castRingHom ℝ)=1 :=by
    rw [←Matrix.map_mul];simpa using congrArg (fun M : Matrix (Fin k) (Fin k) ℤ=>M.map (Int.castRingHom ℝ)) inv
  calc
    _ = ((V.map (Int.castRingHom ℝ)*U.map (Int.castRingHom ℝ)) *ᵥ z) j :=by rw [eq,one_mulVec]
    _ = _ :=by rw [←Matrix.mulVec_mulVec];simp [evaluate,Matrix.mulVec,dotProduct]
end PackingAffineSlice
end

end

section
open Matrix Finset
noncomputable section
namespace PackingAffineSlice
structure Frame (N k : ℕ) where
  columns : Matrix (Fin N) (Fin k) ℤ
  inverseRows : Matrix (Fin k) (Fin N) ℤ
  origin : Fin N→ℤ
  leftInverse : inverseRows*columns=1
  atOrigin : inverseRows *ᵥ origin=0
def identity (N : ℕ) : Frame N N :=⟨1,1,0,by simp,by simp⟩
def Frame.child {N k : ℕ} (F : Frame N (k+1)) (U V : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (unit : V*U=1) (t : ℤ) : Frame N k :=by
  let M:=F.columns*U
  let L:=V*F.inverseRows
  have eq : L*M=1 :=by dsimp [M,L];rw [←Matrix.mul_assoc,Matrix.mul_assoc V F.inverseRows,F.leftInverse,Matrix.mul_one,unit]
  let C:=M.submatrix id Fin.castSucc
  let J:=L.submatrix Fin.castSucc id
  let o:=F.origin+M *ᵥ Pi.single (Fin.last k) t
  refine ⟨C,J,o,?_,?_⟩
  · ext i j
    change (L*M) i.castSucc j.castSucc=_
    rw [eq];simp [Matrix.one_apply]
  · ext i
    change (L *ᵥ o) i.castSucc=0
    have lo : L *ᵥ F.origin=0 :=by dsimp [L];rw [←Matrix.mulVec_mulVec,F.atOrigin,Matrix.mulVec_zero]
    rw [show o=F.origin+M *ᵥ Pi.single (Fin.last k) t from rfl,Matrix.mulVec_add,lo,Matrix.mulVec_mulVec,eq,Matrix.one_mulVec,zero_add];simp
theorem liftChild {N k : ℕ} (F : Frame N (k+1)) (U V : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (unit : V*U=1) (t : ℤ) (y : Fin k→ℤ) :
    evaluate (F.child U V unit t).columns (F.child U V unit t).origin y =
      evaluate F.columns F.origin (U *ᵥ Fin.snoc y t) :=by
  have represent {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (v : Fin m→ℤ) (z : Fin n→ℤ) :
      evaluate A v z=v+A *ᵥ z :=rfl
  rw [represent,represent,Matrix.mulVec_mulVec]
  ext i
  change (F.origin i+((F.columns*U) *ᵥ Pi.single (Fin.last k) t) i)+
    (((F.columns*U).submatrix id Fin.castSucc) *ᵥ y) i=F.origin i+((F.columns*U) *ᵥ Fin.snoc y t) i
  rw [Matrix.mulVec_single]
  change F.origin i+(F.columns*U) i (Fin.last k)*t+ (∑ j : Fin k,(F.columns*U) i j.castSucc*y j)= F.origin i+ ∑ j,(F.columns*U) i j*(Fin.snoc y t : Fin (k+1)→ℤ) j
  have ex:=Fin.sum_univ_castSucc (fun j : Fin (k+1)=>(F.columns*U) i j*(Fin.snoc y t : Fin (k+1)→ℤ) j)
  simp only [Fin.snoc_last,Fin.snoc_castSucc] at ex
  rw [ex];ring
theorem coordinateBound {N k : ℕ} (F : Frame N k) (Q : Set (Fin N→ℝ)) (T : ℝ) (bound : ∀ x∈Q,∀ i,|x i| ≤ T)
    (y : Fin k→ℝ) (hy : y∈preimage F.columns F.origin Q) (j : Fin k) :
    |y j| ≤ ∑ i, |(F.inverseRows j i:ℝ)| * T :=by
  have drop : ∑ i,(F.inverseRows j i:ℝ)*(F.origin i:ℝ)=0 :=by
    have h:=congrFun F.atOrigin j;change ∑ i,F.inverseRows j i*F.origin i=0 at h;exact_mod_cast h
  have h:=recover F.columns F.inverseRows F.origin F.leftInverse y j
  simp only [mul_sub,Finset.sum_sub_distrib,drop,sub_zero] at h
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _=>?_);rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bound _ hy i) (abs_nonneg _)
end PackingAffineSlice
end

end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingBranchTape PackingAffineSlice
noncomputable section
namespace PackingFrameTape
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
attribute [local irreducible] PackingBranchTape.add
abbrev lift {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℚ :=A.map (Int.cast : ℤ→ℚ)
abbrev liftVec {n : ℕ} (v : Fin n→ℤ) :=fun i=>(v i:ℚ)
abbrev FrameCode:=SignedMatrix×(SignedMatrix×SignedVector)
def code {m n : ℕ} (F : Frame m n) : FrameCode :=(rectangle (lift F.columns),rectangle (lift F.inverseRows),PackingNativeMatrices.vec (liftVec F.origin))
def addVector (s : SignedVector×SignedVector) :=
  (List.range s.1.length).map fun i=>PackingBranchTape.add ((s.1.drop i).headD wzero,(s.2.drop i).headD wzero)
def addVectorP : Fast addVector :=by
  let a:Fast (fun p : ℕ×(SignedVector×SignedVector)=>(p.2.1.drop p.1).headD wzero) :=((sndP.thenP fstP).pairP fstP).thenP (look wzero)
  let b:Fast (fun p : ℕ×(SignedVector×SignedVector)=>(p.2.2.drop p.1).headD wzero) :=((sndP.thenP sndP).pairP fstP).thenP (look wzero)
  exact mapRange (fstP.thenP listSize) ((a.pairP b).thenP PackingBranchTape.addP)
theorem addVectorExact {n : ℕ} (x y : Fin n→ℚ) :
    addVector (PackingNativeMatrices.vec x,PackingNativeMatrices.vec y)=PackingNativeMatrices.vec (x+y) :=by
  unfold addVector;simp only [PackingNativeMatrices.vec,List.length_ofFn];apply fromRange
  intro i;simp [List.headD_eq_head?_getD,List.head?_drop,PackingBranchTape.addExact]
def scaled (s : SignedVector×SignedWords) :=s.1.map fun w=>mulQ (w,s.2)
def scaledP : Fast scaled :=env PackingNativeMetric.mulP
theorem scaledExact {n : ℕ} (x : Fin n→ℚ) (a : ℚ) : scaled (PackingNativeMatrices.vec x,word a)=PackingNativeMatrices.vec (a • x) :=by
  unfold scaled PackingNativeMatrices.vec;rw [List.map_ofFn];congr 1;funext j;change mulQ (word (x j),word a)=word (a*x j)
  rw [PackingNativeMetric.mulEq,mul_comm]
def omitLast {α : Type} (r : List α) :=r.reverse.tail.reverse
def omitP {α : Type} [Coding α] : Fast (omitLast (α:=α)) :=
  ((⟨Realizer.reverse,reverse_polynomial_generic⟩ : Fast (List.reverse (α:=α))).thenP (⟨tailList,linear_polynomial tailList_linear⟩ : Fast List.tail)).thenP ⟨Realizer.reverse,reverse_polynomial_generic⟩
theorem omitOfFn {α : Type} {k : ℕ} (a : Fin (k+1)→α) : omitLast (List.ofFn a)=List.ofFn (fun i=>a i.castSucc) :=by
  rw [List.ofFn_succ'];simp [omitLast]
theorem lastCol {m k : ℕ} (A : Matrix (Fin m) (Fin (k+1)) ℚ) :
    column (k,rectangle A)=PackingNativeMatrices.vec (fun i=>A i (Fin.last k)) :=by
  unfold column rectangle PackingNativeMatrices.vec
  rw [List.map_ofFn];congr 1;funext i;dsimp only [Function.comp_def]
  have h : k < (List.ofFn fun j=>word (A i j)).length :=by rw [List.length_ofFn];omega
  rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem h];exact List.getElem_ofFn _
abbrev ChildArgs := FrameCode×((SignedMatrix×SignedMatrix)×SignedWords)
abbrev FramePair := (SignedMatrix×SignedMatrix)×(SignedVector×SignedWords)
def transport (s : ChildArgs) : FramePair :=
  ((PackingNativeMatrices.mul (s.2.1.1.length,s.1.1,s.2.1.1),PackingNativeMatrices.mul (s.1.1.length,s.2.1.2,s.1.2.1)),s.1.2.2,s.2.2)
def transportP : Fast transport :=by
  let U : Fast (fun s : ChildArgs=>s.2.1.1) :=(sndP.thenP fstP).thenP fstP
  let V : Fast (fun s : ChildArgs=>s.2.1.2) :=(sndP.thenP fstP).thenP sndP
  let C : Fast (fun s : ChildArgs=>s.1.1) :=fstP.thenP fstP
  let J : Fast (fun s : ChildArgs=>s.1.2.1) :=(fstP.thenP sndP).thenP fstP
  let M:=((U.thenP listSize).pairP (C.pairP U)).thenP PackingNativeMatrices.mulP
  let L:=((C.thenP listSize).pairP (V.pairP J)).thenP PackingNativeMatrices.mulP
  exact (M.pairP L).pairP (((fstP.thenP sndP).thenP sndP).pairP (sndP.thenP sndP))
def finish (s : FramePair) : FrameCode :=(s.1.1.map omitLast,omitLast s.1.2,
  addVector (s.2.1,scaled (column (s.1.2.length.pred,s.1.1),s.2.2)))
def finishP : Fast finish :=by
  let M : Fast (fun s : FramePair=>s.1.1) :=fstP.thenP fstP
  let L : Fast (fun s : FramePair=>s.1.2) :=fstP.thenP sndP
  let lastIndex:=(L.thenP listSize).thenP (⟨Realizer.pred,linear_polynomial natPred_linear⟩ : Fast Nat.pred)
  let v:=(lastIndex.pairP M).thenP columnP
  let change:=(v.pairP (sndP.thenP sndP)).thenP scaledP
  exact (M.thenP (maps omitP)).pairP ((L.thenP omitP).pairP (((sndP.thenP fstP).pairP change).thenP addVectorP))
def child (s : ChildArgs) :=finish (transport s)
def childP : Fast child :=transportP.thenP finishP
theorem liftProduct {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin k) ℤ) : lift (A*B)=lift A*lift B :=by
  ext i j;simp [lift,Matrix.mul_apply]
theorem childExact {m k : ℕ} (F : Frame m (k+1)) (U V : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (unit : V*U=1) (t : ℤ) :
    child (code F,(rectangle (lift U),rectangle (lift V)),word t)=code (F.child U V unit t) :=by
  let M:=F.columns*U
  let L:=V*F.inverseRows
  have t0 : transport (code F,(rectangle (lift U),rectangle (lift V)),word t)=
      ((rectangle (lift M),rectangle (lift L)),PackingNativeMatrices.vec (liftVec F.origin),word t) :=by
    unfold transport;dsimp only [code];rw [show (rectangle (lift U)).length=k+1 by simp [rectangle],show (rectangle (lift F.columns)).length=m by simp [rectangle]]
    rw [PackingNativeMatrices.mulEq,PackingNativeMatrices.mulEq,←liftProduct,←liftProduct]
  unfold child;rw [t0];unfold finish;dsimp only [Prod.fst,Prod.snd]
  rw [show (rectangle (lift L)).length=k+1 by simp [rectangle],Nat.pred_succ,lastCol,scaledExact,addVectorExact]
  apply Prod.ext
  · change (List.ofFn _).map omitLast=List.ofFn _
    rw [List.map_ofFn];congr 1;funext i;exact omitOfFn _
  · apply Prod.ext
    · exact omitOfFn _
    · change PackingNativeMatrices.vec _=PackingNativeMatrices.vec _
      congr 1;funext i
      change (F.origin i:ℚ)+(t:ℚ)*(M i (Fin.last k):ℚ)= ((F.origin+M *ᵥ Pi.single (Fin.last k) t) i:ℚ)
      rw [Matrix.mulVec_single];change (F.origin i:ℚ)+t*M i (Fin.last k)=((F.origin i+M i (Fin.last k)*t:ℤ):ℚ);push_cast;ring
def project (s : FrameCode×SignedVector) :=addVector (s.1.2.2,matVec (s.1.1,s.2))
def projectP : Fast project :=(((fstP.thenP sndP).thenP sndP).pairP (((fstP.thenP fstP).pairP sndP).thenP matVecP)).thenP addVectorP
theorem projectExact {m k : ℕ} (F : Frame m k) (z : Fin k→ℤ) :
    project (code F,PackingNativeMatrices.vec (liftVec z))=PackingNativeMatrices.vec (liftVec (evaluate F.columns F.origin z)) :=by
  unfold project;dsimp only [code];rw [matVecExact,addVectorExact];congr 1;funext i
  simp [lift,liftVec,PackingAffineSlice.evaluate,Matrix.mulVec,dotProduct]
end PackingFrameTape
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingUniformClock
open EdgeSublinearMWIS.Main.LLLBounds LLLFactor.RedBasis
noncomputable section
namespace PackingDecodedLattice
set_option maxHeartbeats 600000
abbrev liftQ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :=(Int.castRingHom ℚ).mapMatrix B
attribute [local irreducible] integerLLL parseIntegerMatrix serializeMatrix integerMatrixInput
end PackingDecodedLattice
end

end

section
open Matrix OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices
noncomputable section
namespace PackingWire
set_option maxHeartbeats 750000
abbrev W:=List Bool
def join (s : W×W) :=prefixBits s.1++s.2
def joinP : Fast join :=(fstP.thenP ⟨prefixRealizer,prefix_polynomial⟩).join sndP
def splitP : Fast readWord :=⟨readWordRealizer,readWord_polynomial⟩
theorem splitJoin (a b : W) : readWord (join (a,b))=(a,b) :=readWord_prefix a b
def joinWith {α : Type} [Coding α] {f g : α→W} (a : Fast f) (b : Fast g) :=(a.pairP b).thenP joinP
structure Wire (α : Type) [Coding α] where
  put : α→W
  get : W→α
  writer : Fast put
  reader : Fast get
abbrev Good {α : Type} [Coding α] (S : Wire α) (x : α) :=S.get (S.put x)=x
def bytes : Wire W :=⟨id,id,idP,idP⟩
def unaryBits (n : ℕ) :=List.replicate n true
def unaryBitsP : Fast unaryBits :=(idP.pairP (constP true)).thenP ⟨replicateList,replicateList_polynomial⟩
def unary : Wire ℕ :=⟨unaryBits,List.length,unaryBitsP,listSize⟩
theorem unaryOK (n : ℕ) : Good unary n :=by simp [Good,unary,unaryBits]
def flag : Wire Bool :=⟨fun b=>[b],fun w=>w.headD false,(idP.pairP (constP ([]:W))).thenP (⟨Realizer.cons,linear_polynomial linear_cons⟩ : Fast (fun x : Bool×W=>x.1::x.2)),getFlag⟩
def pair {α β : Type} [Coding α] [Coding β] (A : Wire α) (B : Wire β) : Wire (α×β) :=
  ⟨fun s=>join (A.put s.1,B.put s.2),fun w=>(A.get (readWord w).1,B.get (readWord w).2),
    joinWith (fstP.thenP A.writer) (sndP.thenP B.writer),
    splitP.thenP ((fstP.thenP A.reader).pairP (sndP.thenP B.reader))⟩
theorem pairOK {α β : Type} [Coding α] [Coding β] (A : Wire α) (B : Wire β) {x : α} {y : β}
    (ha : Good A x) (hb : Good B y) : Good (pair A B) (x,y) :=by
  change (A.get (readWord (join (A.put x,B.put y))).1,B.get (readWord (join (A.put x,B.put y))).2)=(x,y)
  rw [splitJoin];exact Prod.ext ha hb
def scalar : Wire SignedWords :=pair flag (pair bytes bytes)
theorem scalarOK (x : SignedWords) : Good scalar x :=by
  exact pairOK _ _ rfl (pairOK _ _ rfl rfl)
def writeV (v : SignedVector) :=join (unaryBits v.length,serializeRow v)
def readV (w : W) :=(readMany (readWord w).1.length (readWord w).2).1
def vector : Wire SignedVector :=
  ⟨writeV,readV,joinWith (listSize.thenP unaryBitsP) vecW,splitP.thenP (((fstP.thenP listSize).pairP sndP).thenP
    (⟨readManyRealizer,readMany_polynomial⟩ : Fast (fun q : ℕ×W=>readMany q.1 q.2)) |>.thenP fstP)⟩
theorem rowPayload {n : ℕ} (v : Fin n→ℚ) : serializeRow (PackingNativeMatrices.vec v)=(List.ofFn fun i=>rationalCode (v i)).flatMap RationalCode.bits :=
  (serializeRationalVector_rep _ v (repVec v)).trans (rationalVectorCode_bits v).symm
theorem vectorOK {n : ℕ} (v : Fin n→ℚ) : Good vector (PackingNativeMatrices.vec v) :=by
  change readV (writeV _)=_
  unfold readV writeV;rw [splitJoin]
  simp only [unaryBits,List.length_replicate,PackingNativeMatrices.vec,List.length_ofFn,Prod.fst,Prod.snd]
  have t:=readMany_codes (List.ofFn (fun i=>rationalCode (v i))) []
  rw [List.length_ofFn,List.append_nil,←rowPayload] at t
  rw [t];simp [PackingNativeMatrices.vec,word,List.map_ofFn,Function.comp_def]
def payload (M : SignedMatrix) :=M.flatMap serializeRow
def payloadP : Fast payload :=(maps vecW).thenP (⟨flattenList,flattenList_polynomial⟩ : Fast (List.flatten (α:=Bool)))
def writeM (M : SignedMatrix) :=join (unaryBits M.length,join (unaryBits (M.headD []).length,payload M))
def writeMP : Fast writeM :=
  joinWith (listSize.thenP unaryBitsP) (joinWith (((idP.pairP (constP 0)).thenP (look ([] : SignedVector))).thenP listSize |>.thenP unaryBitsP) payloadP)
def unpackShape (w : W) :=let u:=readWord w;let v:=readWord u.2; (u.1.length,(v.1.length,(v.2,([]:SignedMatrix))))
def prepP : Fast unpackShape :=
  let inside:=sndP.thenP splitP
  splitP.thenP ((fstP.thenP listSize).pairP (((inside.thenP fstP).thenP listSize).pairP ((inside.thenP sndP).pairP (constP ([]:SignedMatrix)))))
def readM (w : W) :=
  let s:=unpackShape w
  ((readMatrixStep^[s.1] s.2).2.2).reverse
def matrix : Wire SignedMatrix :=
  ⟨writeM,readM,writeMP,((prepP.thenP (⟨readMatrixStepRealizer.iterate,readMatrix_iterate_polynomial⟩ :
    Fast (fun s : ℕ×(ℕ×(W×SignedMatrix))=>readMatrixStep^[s.1] s.2))).thenP (sndP.thenP sndP)).thenP ⟨Realizer.reverse,reverse_polynomial_generic⟩⟩
theorem matrixPayload {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    payload (rectangle A)=(List.ofFn fun i=>List.ofFn fun j=>rationalCode (A i j)).flatMap (fun r=>r.flatMap RationalCode.bits) :=by
  simp only [payload,rectangle,List.flatMap_def,List.map_ofFn,Function.comp_def]
  congr 1;congr 1;funext i;have h:=rowPayload (A i);simpa only [List.flatMap_def,List.map_ofFn,Function.comp_def] using h
theorem matrixOK {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : Good matrix (rectangle A) :=by
  change readM (writeM _)=_
  cases m with
  | zero=>simp [readM,writeM,unpackShape,rectangle,splitJoin,unaryBits]
  | succ m=>
    have ord : ((rectangle A).headD []).length=n :=by simp [rectangle,List.ofFn_succ]
    have trace:=readMatrixStep_codes n (List.ofFn fun i=>List.ofFn fun j=>rationalCode (A i j))
      (by intro r hr;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hr;simp) [] []
    simp only [List.length_ofFn,List.append_nil,←matrixPayload] at trace
    unfold readM unpackShape writeM
    rw [splitJoin];dsimp only [Prod.fst,Prod.snd];rw [splitJoin,ord,show (rectangle A).length=m+1 by simp [rectangle]]
    simp only [unaryBits,List.length_replicate,Prod.fst,Prod.snd]
    rw [trace];simp only [List.reverse_reverse,List.map_ofFn,rectangle,word,Function.comp_def]
end PackingWire
end

end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingBranchTape PackingFrameTape PackingAffineSlice
open HMBinPacking EdgeSublinearMWIS.Main.GLS EllipsoidIteration EllipsoidRounding
noncomputable section
namespace PackingLocalCut
set_option maxHeartbeats 700000
abbrev Word:=List Bool
def vectorDen (w : SignedVector) :=wordProduct (w.map fun a=>a.2.2)
def densP : Fast vectorDen :=(maps (sndP.thenP sndP)).thenP ⟨wordProductRealizer,wordProduct_polynomial⟩
def factor {k : ℕ} (v : Fin k→ℚ) :=∏ i,(v i).den
theorem denExact {k : ℕ} (v : Fin k→ℚ) : value (vectorDen (PackingNativeMatrices.vec v))=factor v :=by
  simp [vectorDen,factor,wordProduct_value,PackingNativeMatrices.vec,word,codeWords,rationalCode,List.prod_ofFn,Function.comp_def,value_natBits]
def normal (w : SignedVector) :=scaled (w,naturalWord (vectorDen w))
def normalP : Fast normal :=(idP.pairP (densP.thenP PackingNativeMatrices.naturalP)).thenP scaledP
def integralNormal {k : ℕ} (u : Fin k→ℚ) :=(factor u:ℚ) • u
theorem normalExact {k : ℕ} (u : Fin k→ℚ) : normal (PackingNativeMatrices.vec u)=PackingNativeMatrices.vec (integralNormal u) :=by
  unfold normal;rw [naturalEq,denExact,scaledExact];rfl
theorem positive {k : ℕ} (u : Fin k→ℚ) : 0<factor u :=Finset.prod_pos (fun i _=>(u i).den_pos)
theorem integral {k : ℕ} (u : Fin k→ℚ) (i : Fin k) : ∃ z : ℤ,integralNormal u i=z :=by
  let q:=u i
  have dd : q.den∣factor u :=Finset.dvd_prod_of_mem (fun j=>(u j).den) (Finset.mem_univ i)
  obtain ⟨r,e⟩:=dd
  refine ⟨(r:ℤ)*q.num,?_⟩;change (factor u:ℚ)*q=_
  rw [e];push_cast
  have id : (q.num:ℚ)=q*q.den :=(div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den:ℚ)≠0)).mp q.num_div_den
  rw [id];ring
theorem length_normal {k : ℕ} (u : Fin k→ℚ) (nz : u≠0) :
    1 ≤ Cast.realVector (integralNormal u) ⬝ᵥ Cast.realVector (integralNormal u) :=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp nz
  have q : integralNormal u i≠0 :=mul_ne_zero (by exact_mod_cast (positive u).ne') hi
  obtain ⟨z,e⟩:=integral u i
  have zh : z≠0 :=by intro h;rw [e,h,Int.cast_zero] at q;exact q rfl
  have big : (1:ℤ) ≤ |z| :=abs_pos.mpr zh
  have t : 1 ≤ (z:ℝ)^2 :=by simpa only [one_pow,Int.cast_abs,sq_abs] using (pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)) (by exact_mod_cast big : (1:ℝ)≤ (|z|:ℤ)) 2)
  have low:=Finset.single_le_sum (f:=fun j=>(integralNormal u j:ℝ)^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  rw [e,Rat.cast_intCast] at low
  simpa only [Cast.realVector,dotProduct,pow_two] using t.trans low
theorem separator {m k : ℕ} (F : Frame m k) (Q : Set (Fin m→ℝ)) (p : Fin k→ℚ)
    (a : Fin m→ℚ) (b : ℚ) (valid : ∀ x∈Q, ∑ i,(a i:ℝ)*x i ≤ (b:ℝ))
    (strict : (b:ℝ)<∑ i,(a i:ℝ)*((PackingAffineSlice.evaluate F.columns F.origin p i:ℚ):ℝ)) :
    ∀ z ∈ preimage F.columns F.origin Q,Cast.realVector (integralNormal (projected F.columns a)) ⬝ᵥ (z-Cast.realVector p)<0 :=by
  have h:=validCut F.columns F.origin Q p a b valid strict
  intro z hz
  let u:=projected F.columns a
  have e : Cast.realVector (integralNormal u)=(factor u:ℝ) • Cast.realVector u :=by ext i;simp [Cast.realVector,integralNormal]
  rw [e,smul_dotProduct,smul_eq_mul,dotProduct_sub]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast positive u) (sub_neg.mpr ((h.1 z hz).trans_lt h.2))
theorem empty_of_zero {m k : ℕ} (F : Frame m k) (Q : Set (Fin m→ℝ)) (p : Fin k→ℚ) (a : Fin m→ℚ)
    (strict : ∀ z ∈ preimage F.columns F.origin Q,Cast.realVector (integralNormal (projected F.columns a)) ⬝ᵥ (z-Cast.realVector p)<0)
    (h : projected F.columns a=0) : ∀ z, z∉preimage F.columns F.origin Q :=by
  intro z hz;have l:=strict z hz;rw [h] at l
  have zero : Cast.realVector (integralNormal (0 : Fin k→ℚ))=0 :=by ext i;simp [Cast.realVector,integralNormal]
  rw [zero,zero_dotProduct] at l;exact (lt_irrefl _ l)
def parse (s : ℕ×Word) :=(readMany s.1 s.2.tail).1
def parseP : Fast parse :=((fstP.pairP (sndP.thenP tailP)).thenP (⟨readManyRealizer,readMany_polynomial⟩ : Fast (fun p : ℕ×Word=>readMany p.1 p.2))).thenP fstP
theorem parseExact {m : ℕ} (u : Fin m→ℚ) (rest : Word) :
    parse (m,false::(encVec u++rest))=PackingNativeMatrices.vec u :=by
  have eq :=readMany_codes (List.ofFn fun i=>rationalCode (u i)) rest
  rw [List.length_ofFn,rationalVectorCode_bits,vecEq] at eq
  have out:=congrArg Prod.fst eq
  simpa only [parse,List.tail_cons,List.map_ofFn,Function.comp_def,PackingNativeMatrices.vec,word] using out
def rowNormal (s : (ℕ×SignedMatrix)×Word) :=
  normal (matVec (transpose (s.1.1,s.1.2),parse (s.1.2.length,s.2)))
def rowP : Fast rowNormal :=
  ((fstP.thenP transposeP).pairP ((((fstP.thenP sndP).thenP listSize).pairP sndP).thenP parseP)).thenP matVecP |>.thenP normalP
theorem rowExact {m k : ℕ} (F : Frame m k) (u : Fin m→ℚ) (rest : Word) :
    rowNormal ((k,rectangle (lift F.columns)),false::(encVec u++rest))=PackingNativeMatrices.vec (integralNormal (projected F.columns u)) :=by
  unfold rowNormal;dsimp only;rw [transEq,show (rectangle (lift F.columns)).length=m by simp [rectangle],parseExact,matVecExact,normalExact]
  congr 2;funext i;change (∑ j,(F.columns j i:ℚ)*u j)=∑ j,u j*(F.columns j i:ℚ);apply Finset.sum_congr rfl;intro j _;ring
def nonzero (v : SignedVector) :=rawLess (wzero,dot (v,v))
def nonzeroP : Fast nonzero :=((constP wzero).pairP ((idP.pairP idP).thenP dotP)).thenP ltP
theorem nonzeroExact {k : ℕ} (v : Fin k→ℚ) : nonzero (PackingNativeMatrices.vec v)=true ↔ v≠0 :=by
  unfold nonzero;rw [dotEq]
  have eq:=ltOK 0 (v ⬝ᵥ v);rw [ratRead,ratRead] at eq
  change rawLess (codeWords (rationalCode 0),codeWords (rationalCode (v ⬝ᵥ v)))=true ↔ _
  rw [eq];constructor
  · intro h z;have p : 0<v ⬝ᵥ v :=of_decide_eq_true h;rw [z,zero_dotProduct] at p;exact (lt_irrefl _ p)
  · intro h;apply decide_eq_true
    obtain ⟨i,hi⟩:=Function.ne_iff.mp h
    exact (mul_self_pos.mpr hi).trans_le (Finset.single_le_sum (f:=fun j=>v j*v j) (fun j _=>mul_self_nonneg _) (Finset.mem_univ i))
end PackingLocalCut
end

end

section
open Matrix Finset EdgeSublinearMWIS.Main.GLS
open RationalRounding EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidPrecision EllipsoidIteration
open PackingRationalMetric
noncomputable section
namespace PackingStoredShape
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
def radius (B j : ℕ) : ℝ :=2^(B+2*j)
def centerLimit (B j : ℕ) : ℝ :=2^(B+4*j+1)
def height (B j n : ℕ) :=4*B+12*j+8*n+32
def inside {n : ℕ} (A : Mat n) (c : Fin n→ℚ) (x : Fin n→ℝ) :=
  (x-Cast.realVector c) ⬝ᵥ ((realShape A)⁻¹ *ᵥ (x-Cast.realVector c)) ≤ 1
structure Stored {n : ℕ} (B j : ℕ) (A : Mat n) (c : Fin n→ℚ) : Prop where
  pd : (realShape A).PosDef
  lo : ∀ x : Fin n→ℝ,((2:ℝ)^(2*j))⁻¹*(x ⬝ᵥ x) ≤ x ⬝ᵥ (realShape A *ᵥ x)
  hi : ∀ x : Fin n→ℝ,x ⬝ᵥ (realShape A *ᵥ x) ≤ (radius B j)^2*(x ⬝ᵥ x)
  center : ∀ i,|(c i:ℝ)| ≤ centerLimit B j
  shapeBits : ∀ i l,Fits (height B j n) (A i l)
  centerBits : ∀ i,Fits (height B j n) (c i)
theorem numeratorSize (q : ℚ) (a b : ℕ) (hr : |(q:ℝ)| ≤ (2:ℝ)^a) (hd : q.den ≤ 2^b) : Fits (a+b) q :=by
  have val : (q.num:ℝ)=(q:ℝ)*(q.den:ℝ) :=by exact_mod_cast (show (q.num:ℚ)=q*q.den from (div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den:ℚ)≠0)).mp q.num_div_den)
  have dAbs : |(q.den:ℝ)|=(q.den:ℝ) :=abs_of_nonneg (Nat.cast_nonneg _)
  have n : ((q.num.natAbs:ℕ):ℝ) ≤ (2:ℝ)^(a+b) :=by
    rw [Nat.cast_natAbs,Int.cast_abs,val,abs_mul,dAbs,pow_add]
    exact mul_le_mul hr (by exact_mod_cast hd) (by positivity) (by positivity)
  exact ⟨by exact_mod_cast n,hd.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
theorem coord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (pos : A.PosDef) (r : ℝ) (hr : 0 < r)
    (upper : ∀ x,x ⬝ᵥ (A *ᵥ x) ≤ r^2*(x ⬝ᵥ x)) (x : Fin n→ℝ) (hx : x ⬝ᵥ (A⁻¹ *ᵥ x) ≤ 1) (i : Fin n) : |x i| ≤ r :=by
  let I : Matrix (Fin n) (Fin n) ℝ :=1
  have ident : I.PosDef :=Matrix.PosDef.one
  have bound:=inverse_quadratic_antitone pos (ident.smul (sq_pos_of_pos hr))
    (fun v=>by simpa [I,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] using upper v) x
  rw [inverse_smul ident (r^2) (sq_pos_of_pos hr).ne'] at bound
  simp only [I,inv_one,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul] at bound
  have whole : x ⬝ᵥ x ≤ r^2 :=by
    have v:=mul_le_mul_of_nonneg_left (bound.trans hx) (sq_nonneg r)
    simpa [←mul_assoc,(sq_pos_of_pos hr).ne'] using v
  have each : (x i)^2 ≤ x ⬝ᵥ x :=by
    rw [dotProduct];simpa only [sq] using Finset.single_le_sum (f:=fun j=>x j*x j) (fun j _=>mul_self_nonneg (x j)) (mem_univ i)
  exact (sq_le_sq₀ (abs_nonneg _) hr.le).mp (by simpa only [sq_abs] using each.trans whole)
theorem entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (pos : A.PosDef) (R : ℝ) (hr : 0 ≤ R)
    (upper : ∀ x,x ⬝ᵥ (A *ᵥ x) ≤ R*(x ⬝ᵥ x)) (i j : Fin n) : |A i j| ≤ R :=by
  let e : Fin n → Fin n → ℝ :=fun i=>Pi.single i 1
  have diag (j : Fin n) : A j j ≤ R :=by simpa [e,Matrix.mulVec_single,Matrix.col_apply] using upper (e j)
  have non (j : Fin n) : 0 ≤ A j j :=by
    have v:=pos.posSemidef.dotProduct_mulVec_nonneg (e j);simpa [e,Matrix.mulVec_single,Matrix.col_apply] using v
  have en : e j≠0 :=by intro z;have t:=congrFun z j;simp [e] at t
  have c:=form_cauchy_schwarz pos (e j) (e i) en
  have q : (A i j)^2 ≤ A j j*A i i :=by simpa [e,Matrix.mulVec_single,Matrix.col_apply] using c
  exact (sq_le_sq₀ (abs_nonneg _) hr).mp (by rw [sq_abs,pow_two R];exact q.trans (mul_le_mul (diag _) (diag _) (non _) hr))
theorem gridDen {q : ℚ} {D : ℕ} (d : 0 < D) (z : ℤ) (eq : q=(z:ℚ)/D) : q.den ≤ D :=eq ▸ (grid_num_den_bound z D d).2
theorem shapeDen {n : ℕ} (A : Mat n) (a : Fin n→ℚ) (j : ℕ) (i l : Fin n) :
    (roundedStepShape n A a (gridDenominator (2*j+2) (2*n+4) n) (stepAccuracy n) i l).den ≤ 2^(2*j+7*n+17) :=by
  let D:=gridDenominator (2*j+2) (2*n+4) n
  let F:=(2:ℕ)^(2*n+4)
  let v:=((cutShape n A a) i l)
  let z:=(⌊v*D⌋+(if i=l then (n:ℤ) else 0))*((F:ℤ)+1)^2
  have d0 : (D:ℚ)≠0 :=by exact_mod_cast (gridDenominator_pos (2*j+2) (2*n+4) n).ne'
  have f0 : (F:ℚ)≠0 :=by dsimp [F];positivity
  have eq : roundedStepShape n A a D (stepAccuracy n) i l=(z:ℚ)/(D*F^2:ℕ) :=by
    have acc : stepAccuracy n=1/(F:ℚ) :=by simp [F,stepAccuracy]
    simp only [roundedStepShape,roundedShape,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.of_apply,Matrix.one_apply,roundDown,acc,z,Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_mul,Nat.cast_pow]
    dsimp only [v];by_cases h : i=l <;> simp [h] <;> field_simp <;> ring
  have gd:=gridDen (D:=D*F^2) (by dsimp [D,F,gridDenominator];positivity) z eq
  have formula : D*F^2=2^(2*j+7*n+17) :=by dsimp [D,F,gridDenominator];rw [←pow_mul,←pow_add];congr 1;omega
  exact gd.trans_eq formula
theorem centerDen {n : ℕ} (A : Mat n) (a c : Fin n→ℚ) (j : ℕ) (i : Fin n) :
    (roundedCenter n A a c (gridDenominator (2*j+2) (2*n+4) n) i).den ≤ 2^(2*j+3*n+9) :=by
  let D:=gridDenominator (2*j+2) (2*n+4) n
  have s:=gridDen (q:=roundedCenter n A a c D i) (gridDenominator_pos (2*j+2) (2*n+4) n)
    ⌊approximateCenter n A a c D i * D⌋ rfl
  apply s.trans_eq;dsimp [gridDenominator];congr 1;omega
theorem storedNext {n B j : ℕ} (hn : 2≤n) (A : Mat n) (c p a : Fin n→ℚ) (st : Stored B j A c)
    (normal : 1 ≤ Cast.realVector a ⬝ᵥ Cast.realVector a)
    (near : (Cast.realVector c-Cast.realVector p) ⬝ᵥ ((realShape A)⁻¹ *ᵥ (Cast.realVector c-Cast.realVector p)) ≤ (stepAccuracy n:ℝ)^2) :
    let inflated:=((1+stepAccuracy n)^2) • A
    let D:=gridDenominator (2*j+2) (2*n+4) n
    let S:=roundedStepShape n inflated a D (stepAccuracy n)
    let w:=roundedCenter n inflated a p D
    Stored B (j+1) S w ∧
    (∀ x,inside A c x → Cast.realVector a ⬝ᵥ (x-Cast.realVector p) ≤ 0 → inside S w x) ∧
    Real.sqrt (realShape S).det ≤ Real.exp (-1/(8*((n:ℝ)+1)))*Real.sqrt (realShape A).det :=by
  let rb:=radius B j
  let r':=radius B (j+1)
  let R:=realShape A
  let a':=((1+stepAccuracy n)^2) • A
  let D:=gridDenominator (2*j+2) (2*n+4) n
  let S:=roundedStepShape n a' a D (stepAccuracy n)
  let w:=roundedCenter n a' a p D
  obtain ⟨pd,keep,shrink,order⟩:=RationalEllipsoid.rounded_cut_at_nearby_point n hn A st.pd a c p normal (2*j) st.lo near
  refine ⟨?_,keep,shrink⟩
  have rr : r'=4*rb :=by dsimp [r',rb,radius];rw [show B+2*(j+1)=(B+2*j)+2 by omega,pow_add];ring
  have br : 0 < rb :=by dsimp [rb,radius];positivity
  have br' : 0 < r' :=by dsimp [r',radius];positivity
  have upper (x : Fin n→ℝ) : x ⬝ᵥ (realShape S *ᵥ x) ≤ r'^2*(x ⬝ᵥ x) :=by
    have u:=(order x).2.trans (mul_le_mul_of_nonneg_left (st.hi x) (by norm_num));rw [rr];nlinarith only [u]
  have acc : (stepAccuracy n:ℝ)^2 ≤ 1 :=by
    have pos : 0 ≤ (stepAccuracy n:ℝ) :=by exact_mod_cast (stepAccuracy_pos n).le
    have s : (stepAccuracy n:ℝ) ≤ 1 :=by rw [stepAccuracy];push_cast;exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    simpa using pow_le_pow_left₀ pos s 2
  have old : inside A c (Cast.realVector p) :=by
    change (Cast.realVector p-Cast.realVector c) ⬝ᵥ ((realShape A)⁻¹ *ᵥ (Cast.realVector p-Cast.realVector c)) ≤ 1
    rw [←neg_sub (Cast.realVector c) (Cast.realVector p),Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg];exact near.trans acc
  have nw:=keep (Cast.realVector p) old (by rw [sub_self,dotProduct_zero])
  have csize (i : Fin n) : |(w i:ℝ)| ≤ centerLimit B (j+1) :=by
    have h0:=coord R st.pd rb br st.hi (Cast.realVector p-Cast.realVector c) old i
    have h1:=coord (realShape S) pd r' br' upper (Cast.realVector p-Cast.realVector w) nw i
    change |(p i:ℝ)-(c i:ℝ)| ≤ rb at h0
    change |(p i:ℝ)-(w i:ℝ)| ≤ r' at h1
    have sum:=abs_add_le ((w i:ℝ)-(p i:ℝ)) (((p i:ℝ)-(c i:ℝ))+(c i:ℝ))
    have sum2:=abs_add_le ((p i:ℝ)-(c i:ℝ)) (c i:ℝ)
    rw [abs_sub_comm] at h1
    have mag : |(w i:ℝ)| ≤ r'+rb+centerLimit B j :=by
      simp only [sub_add_cancel] at sum2 sum
      linarith only [sum2,sum,h1,h0,st.center i]
    have modest : rb ≤ centerLimit B j :=by dsimp [rb,radius,centerLimit];apply pow_le_pow_right₀ (by norm_num);omega
    have inc : centerLimit B (j+1)=16*centerLimit B j :=by dsimp [centerLimit];rw [show B+4*(j+1)+1=(B+4*j+1)+4 by omega,pow_add];ring
    rw [inc];rw [rr] at mag;nlinarith only [modest,mag,br]
  refine ⟨pd,?_,upper,csize,?_,?_⟩
  · intro x
    have h:=(mul_le_mul_of_nonneg_left (st.lo x) (by norm_num : (0:ℝ) ≤ 1/4)).trans (order x).1
    calc
      _ = (1/4:ℝ)*(((2:ℝ)^(2*j))⁻¹*(x ⬝ᵥ x)) :=by rw [show 2*(j+1)=2*j+2 by omega,pow_add,_root_.mul_inv_rev];ring
      _ ≤ _ :=h
  · intro i l
    have e:=entry _ pd _ (sq_nonneg r') upper i l
    change |(S i l:ℝ)| ≤ r'^2 at e
    have h : |(S i l:ℝ)| ≤ (2:ℝ)^(2*(B+2*(j+1))) :=by simpa only [r',radius,←pow_mul,Nat.mul_comm] using e
    exact widen (numeratorSize _ _ _ h (shapeDen a' a j i l)) (by unfold height;omega)
  · intro i
    exact widen (numeratorSize _ _ _ (csize i) (centerDen a' a p j i)) (by unfold height;omega)
end PackingStoredShape
end

end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingBranchTape
open EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidPrecision EllipsoidIteration
noncomputable section
namespace PackingNodeUpdate
set_option maxHeartbeats 650000
abbrev Input :=(ℕ×ℕ)×(SignedMatrix×(SignedVector×SignedVector))
def factor (n : ℕ) :=square (PackingBranchTape.add (word 1,epsilon n))
def factorP : Fast factor :=(((constP (word 1)).pairP epsilonP).thenP PackingBranchTape.addP).thenP squareP
theorem factorExact (n : ℕ) : factor n=word ((1+stepAccuracy n)^2) :=by unfold factor;rw [epsilonExact,addExact,squareExact]
def prepare (s : Input) : Input :=(s.1,scale (s.2.1,factor s.1.1),s.2.2)
def prepP : Fast prepare := fstP.pairP ((((sndP.thenP fstP).pairP ((fstP.thenP fstP).thenP factorP)).thenP PackingNativeMatrices.scaleP).pairP (sndP.thenP sndP))
def store (s : SignedMatrix×SignedVector) :=(normalized s.1,s.2.map normalize)
def storeP : Fast store :=(fstP.thenP PackingNativeMatrices.normP).pairP (sndP.thenP (maps normalizeP))
def update (s : Input) :=store (canonicalEllipsoidUpdate (prepare s))
def updateP : Fast update :=(prepP.thenP (⟨canonicalEllipsoidUpdateRealizer,RationalEllipsoid.canonical_update_realizer.1⟩ : Fast canonicalEllipsoidUpdate)).thenP storeP
theorem exactUpdate {n : ℕ} (hn : 2≤n) (j : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (a p : Fin n→ℚ)
    (pd : (realShape A).PosDef) (nz : a≠0) :
    let M:=((1+stepAccuracy n)^2) • A
    let D:=gridDenominator (2*j+2) (2*n+4) n
    update ((n,j),(rectangle A,(PackingNativeMatrices.vec a,PackingNativeMatrices.vec p)))=
      (rectangle (roundedStepShape n M a D (stepAccuracy n)),PackingNativeMatrices.vec (roundedCenter n M a p D)) :=by
  let M:=((1+stepAccuracy n)^2) • A
  let D:=gridDenominator (2*j+2) (2*n+4) n
  have pos : (realShape M).PosDef :=by
    have eq : realShape M=((1+(stepAccuracy n:ℝ))^2) • realShape A :=by ext i j;simp [M,realShape,Matrix.smul_apply,smul_eq_mul]
    rw [eq];apply pd.smul;have ep : 0<(stepAccuracy n:ℝ) :=by exact_mod_cast stepAccuracy_pos n
    positivity
  have v : Cast.realVector a≠0 :=by intro z;apply nz;funext i;have t:=congrFun z i;change (a i:ℝ)=0 at t;exact_mod_cast t
  have hv:=pos.dotProduct_mulVec_pos v
  have t : 0<a ⬝ᵥ (M *ᵥ a) :=by
    change 0 < star (Cast.realVector a) ⬝ᵥ (realShape M *ᵥ Cast.realVector a) at hv
    simp only [star_trivial] at hv
    have eq : ((a ⬝ᵥ (M *ᵥ a):ℚ):ℝ)=Cast.realVector a ⬝ᵥ (realShape M *ᵥ Cast.realVector a) :=by simp [dotProduct,Matrix.mulVec,realShape,Cast.realVector]
    have hR : (0:ℝ)<((a ⬝ᵥ (M *ᵥ a):ℚ):ℝ) :=by rw [eq];exact hv
    exact_mod_cast hR
  have data:=RationalEllipsoid.canonical_update_realizer.2 hn j (rectangle M) M (repMatrix M) (PackingNativeMatrices.vec a) (PackingNativeMatrices.vec p) a p (repVec a) (repVec p) t
  have prepared : prepare ((n,j),(rectangle A,(PackingNativeMatrices.vec a,PackingNativeMatrices.vec p)))=((n,j),(rectangle M,(PackingNativeMatrices.vec a,PackingNativeMatrices.vec p))) :=by
    unfold prepare;dsimp only;rw [factorExact,scaleEq]
  unfold update;rw [prepared]
  exact Prod.ext (normMat _ _ data.1) (normVec _ _ data.2.1)
def zeroVector (n : ℕ) :=List.replicate n wzero
def zeroP : Fast zeroVector :=(idP.pairP (constP wzero)).thenP ⟨replicateList,replicateList_polynomial⟩
theorem zeroExact (n : ℕ) : zeroVector n=PackingNativeMatrices.vec (0 : Fin n→ℚ) :=by simp [zeroVector,PackingNativeMatrices.vec,List.ofFn_const,wzero,word]
abbrev Diagonal:=ℕ×SignedWords
def diagonal (s : Diagonal) :=(List.range s.1).map fun i=>(List.range s.1).map fun j=>if i=j then s.2 else wzero
def diagonalP : Fast diagonal :=by
  let valP : Fast (fun s : ℕ×(ℕ×Diagonal)=>s.2.2.2) :=(sndP.thenP sndP).thenP sndP
  let flag:=((sndP.thenP fstP).pairP (fstP (A:=ℕ) (B:=ℕ×Diagonal))).thenP eqN
  exact (mapRange fstP (mapRange (sndP.thenP fstP) (branchP flag valP (constP wzero)))).extP (by intro s;simp [diagonal,Function.comp_def])
theorem diagonalExact (n : ℕ) (q : ℚ) : diagonal (n,word q)=rectangle (q • (1 : Matrix (Fin n) (Fin n) ℚ)) :=by
  unfold diagonal;apply fromRange;intro i;apply fromRange;intro j
  change (if i.val=j.val then word q else wzero)=word (q*((1 : Matrix (Fin n) (Fin n) ℚ) i j))
  by_cases h : i=j
  · subst j;simp
  · have d : i.val≠j.val :=fun e=>h (Fin.ext e)
    simp [h,d,Matrix.one_apply,wzero,word]
def rootShape (s : ℕ×ℕ) :=diagonal (s.1,power (2*s.2))
def rootP : Fast rootShape :=(fstP.pairP (((constP 2).times sndP).thenP powerP)).thenP diagonalP
def ball (n B : ℕ) :=((2:ℚ)^(2*B)) • (1 : Matrix (Fin n) (Fin n) ℚ)
theorem ballExact (n B : ℕ) : rootShape (n,B)=rectangle (ball n B) :=by unfold rootShape;rw [powerExact,diagonalExact];rfl
end PackingNodeUpdate
end

end

section
open Finset Matrix OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingBranchTape PackingNativeMatrices
noncomputable section
namespace PackingLine
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
def mid (lo hi : ℤ) :=(lo+hi)/2
def count (lo hi : ℤ) :=(hi+1-lo).toNat
def interval (lo hi : ℤ) :=Finset.Icc lo hi
def midpoint (s : SignedWords×SignedWords) :=floorCode (divQ (PackingBranchTape.add s,word 2))
def midpointP : Fast midpoint :=((PackingBranchTape.addP.pairP (constP (word 2))).thenP divP).thenP floorP
theorem midExact (lo hi : ℤ) : midpoint (word lo,word hi)=word (mid lo hi:ℚ) :=by
  unfold midpoint;rw [addExact,divEq _ _ (by norm_num),floorExact]
  congr 1;rw [←Int.cast_add];exact_mod_cast (Rat.floor_intCast_div_natCast (lo+hi) 2)
def yesPoint (s : SignedWords×SignedWords) :=[midpoint s]
def yesP : Fast yesPoint :=(midpointP.pairP (constP ([]:SignedVector))).thenP ⟨Realizer.cons,EdgeSublinearMWIS.Main.RealizerBounds.linear_polynomial EdgeSublinearMWIS.Main.RealizerBounds.linear_cons⟩
theorem pointExact (lo hi : ℤ) : yesPoint (word lo,word hi)=PackingNativeMatrices.vec (fun _ : Fin 1=>(mid lo hi:ℚ)) :=by simp [yesPoint,midExact,PackingNativeMatrices.vec]
def closed (s : SignedWords×SignedWords) :=rawLess (s.2,s.1)
def closedP : Fast closed :=(sndP.pairP fstP).thenP ltP
theorem closedExact (lo hi : ℤ) : closed (word lo,word hi)=true ↔ hi<lo :=by
  rw [closed,reprLT (reprWord _) (reprWord _)]
  constructor
  · intro h;exact_mod_cast (of_decide_eq_true h : (hi:ℚ)<lo)
  · intro h;apply decide_eq_true;exact_mod_cast h
def split (s : Bool×(SignedWords×SignedWords)) :=
  if s.1 then (s.2.1,subQ (midpoint s.2,word 1)) else (PackingBranchTape.add (midpoint s.2,word 1),s.2.2)
attribute [local irreducible] midpoint PackingBranchTape.add subQ

def splitP : Fast split :=by
  let m : Fast (fun s : Bool×(SignedWords×SignedWords)=>(midpoint s.2,word 1)) :=(sndP.thenP midpointP).pairP (constP (word 1))
  exact branchP fstP ((sndP.thenP fstP).pairP (m.thenP subP)) ((m.thenP PackingBranchTape.addP).pairP (sndP.thenP sndP))
theorem splitExact (lo hi : ℤ) (small : Bool) : split (small,word lo,word hi)=
    if small then (word lo,word ((mid lo hi-1:ℤ):ℚ)) else (word ((mid lo hi+1:ℤ):ℚ),word hi) :=by
  cases small <;> simp [split,midExact,addExact,subEq]
theorem ends (lo hi : ℤ) (h : lo≤hi) : lo≤ mid lo hi ∧ mid lo hi≤hi :=by unfold mid;omega
theorem half (lo hi : ℤ) (h : lo≤hi) :
    count lo (mid lo hi-1) ≤ count lo hi/2 ∧ count (mid lo hi+1) hi ≤ count lo hi/2 :=by unfold count mid;omega
theorem fuel {lo hi : ℤ} {j : ℕ} (h : lo≤hi) (b : count lo hi<2^j) :
    0<j ∧ count lo (mid lo hi-1)<2^(j-1) ∧ count (mid lo hi+1) hi<2^(j-1) :=by
  have a:=half lo hi h
  cases j with
  | zero=>simp [count] at b;omega
  | succ j=>rw [pow_succ] at b;simp only [Nat.succ_sub_one];omega
theorem start (B : ℕ) : count (-(2:ℤ)^B) ((2:ℤ)^B)<2^(B+2) :=by
  unfold count;rw [pow_add];push_cast;have q : (0:ℤ)<(2:ℤ)^B :=by positivity
  have cast : ((2^B:ℕ):ℤ)=(2:ℤ)^B :=by simp
  omega
theorem keep (a : Fin 1→ℚ) (x : Fin 1→ℤ) (lo hi : ℤ) (prev : x 0∈interval lo hi)
    (nc : a≠0) (cut : ((fun i=>(a i:ℝ)) ⬝ᵥ ((fun i=>(x i:ℝ))-(fun _=>(mid lo hi:ℝ))))<0) :
    if 0<a 0 then x 0∈interval lo (mid lo hi-1) else x 0∈interval (mid lo hi+1) hi :=by
  have nz : a 0≠0 :=by intro eq;apply nc;funext i;fin_cases i;exact eq
  have h : (a 0:ℝ)*((x 0:ℝ)-(mid lo hi:ℝ))<0 :=by simpa [dotProduct] using cut
  have old:=Finset.mem_Icc.mp prev
  by_cases s : 0<a 0
  · rw [if_pos s];have z : (x 0:ℝ)< mid lo hi :=by
      have n:=neg_of_mul_neg_right h (show 0 ≤ (a 0:ℝ) by exact_mod_cast s.le);linarith
    have iz : x 0< mid lo hi :=by exact_mod_cast z
    exact Finset.mem_Icc.mpr ⟨old.1,by omega⟩
  · rw [if_neg s]
    have sign : a 0<0 :=lt_of_le_of_ne (le_of_not_gt s) nz
    have z : (mid lo hi:ℝ)<x 0 :=by
      have n:=pos_of_mul_neg_right h (show (a 0:ℝ)≤0 by exact_mod_cast sign.le);linarith
    have iz : mid lo hi<x 0 :=by exact_mod_cast z
    exact Finset.mem_Icc.mpr ⟨by omega,old.2⟩
end PackingLine
end

end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingBranchTape PackingFrameTape
noncomputable section
namespace PackingJobs
set_option maxHeartbeats 800000
abbrev W:=List Bool
abbrev Parameters:=ℕ×(ℕ×(ℕ×ℕ))
abbrev Ell:=SignedMatrix×SignedVector
abbrev Interval:=SignedWords×SignedWords
abbrev Node:=Parameters×(FrameCode×(Ell×Interval))
def params : Fast (fun x : Node=>x.1) :=fstP
def frame : Fast (fun x : Node=>x.2.1) :=sndP.thenP fstP
def shape : Fast (fun x : Node=>x.2.2.1) :=(sndP.thenP sndP).thenP fstP
def bounds : Fast (fun x : Node=>x.2.2.2) :=(sndP.thenP sndP).thenP sndP
def dim : Fast (fun x : Node=>x.1.1) :=params.thenP fstP
def budget : Fast (fun x : Node=>x.1.2.1) :=(params.thenP sndP).thenP fstP
def turns : Fast (fun x : Node=>x.1.2.2.1) :=((params.thenP sndP).thenP sndP).thenP fstP
def fan : Fast (fun x : Node=>x.1.2.2.2) :=((params.thenP sndP).thenP sndP).thenP sndP
def pWire : PackingWire.Wire Parameters :=PackingWire.pair PackingWire.unary (PackingWire.pair PackingWire.unary (PackingWire.pair PackingWire.unary PackingWire.unary))
def fWire : PackingWire.Wire FrameCode :=PackingWire.pair PackingWire.matrix (PackingWire.pair PackingWire.matrix PackingWire.vector)
def eWire : PackingWire.Wire Ell :=PackingWire.pair PackingWire.matrix PackingWire.vector
def iWire : PackingWire.Wire Interval :=PackingWire.pair PackingWire.scalar PackingWire.scalar
def nodeWire : PackingWire.Wire Node :=PackingWire.pair pWire (PackingWire.pair fWire (PackingWire.pair eWire iWire))
def make (k b j H : ℕ) (F : FrameCode) (e : Ell) (iv : Interval) : Node :=((k,b,j,H),F,e,iv)
def blank (n : ℕ) :=PackingNodeUpdate.zeroVector n
def neg (w : SignedWords) :=subQ (word 0,w)
def negP : Fast neg :=((constP (word 0)).pairP idP).thenP subP
theorem negExact (q : ℚ) : neg (word q)=word (-q) :=by unfold neg;rw [subEq,zero_sub]
def initialInterval (b : ℕ) : Interval :=let x:=power (4*b);(neg x,x)
def initialIntervalP : Fast initialInterval :=(((constP 4).times idP).thenP powerP).thenP (negP.pairP idP)
abbrev Start:= (ℕ×(ℕ×ℕ))×FrameCode
def start (s : Start) : Node :=
  make s.1.1 s.1.2.1 0 s.1.2.2 s.2 (PackingNodeUpdate.rootShape (s.1.1,4*s.1.2.1),blank s.1.1) (initialInterval s.1.2.1)
def startP : Fast start :=by
  let k:Fast (fun s : Start=>s.1.1) :=fstP.thenP fstP
  let b:Fast (fun s : Start=>s.1.2.1) :=(fstP.thenP sndP).thenP fstP
  let h:Fast (fun s : Start=>s.1.2.2) :=(fstP.thenP sndP).thenP sndP
  let a:=(k.pairP ((constP 4).times b)).thenP PackingNodeUpdate.rootP
  exact (k.pairP (b.pairP ((constP 0).pairP h))).pairP (sndP.pairP ((a.pairP (k.thenP PackingNodeUpdate.zeroP)).pairP (b.thenP initialIntervalP)))
abbrev Slice:=Node×((SignedMatrix×SignedMatrix)×SignedWords)
def degree (H : ℕ) :=2*H+1
def degreeP : Fast degree :=((constP 2).times idP).plus (constP 1)
def nextBound (H b : ℕ) :=H^40*(b+1)
def fortieth : Fast (fun x : ℕ=>x^40) :=by
  let two : Fast (fun x : ℕ=>x^2) :=(idP.times idP).extP (by intro x;change x*x=x^2;ring)
  let four : Fast (fun x : ℕ=>x^4) :=(two.times two).extP (by intro x;ring)
  let eight : Fast (fun x : ℕ=>x^8) :=(four.times four).extP (by intro x;ring)
  let sixteen : Fast (fun x : ℕ=>x^16) :=(eight.times eight).extP (by intro x;ring)
  let thirtytwo : Fast (fun x : ℕ=>x^32) :=(sixteen.times sixteen).extP (by intro x;ring)
  exact (thirtytwo.times eight).extP (by intro x;ring)
def nextBoundP : Fast (fun s : ℕ×ℕ=>nextBound s.1 s.2) :=(fstP.thenP fortieth).times (sndP.plus (constP 1))
def childAt (v : ℕ×Slice) :=
  let x:=v.2.1
  let offset:=PackingBranchTape.add (subQ (v.2.2.2,natural x.1.2.2.2),natural v.1)
  let f:=PackingFrameTape.child (x.2.1,v.2.2.1,offset)
  start ((x.1.1.pred,nextBound x.1.2.2.2 x.1.2.1,x.1.2.2.2),f)
def childAtP : Fast childAt :=by
  let node : Fast (fun v : ℕ×Slice=>v.2.1) :=sndP.thenP fstP
  let H:=node.thenP fan
  let pos:=((sndP.thenP sndP).thenP sndP : Fast (fun v : ℕ×Slice=>v.2.2.2))
  let off:=(((pos.pairP (H.thenP PackingBranchTape.naturalP)).thenP subP).pairP (fstP.thenP PackingBranchTape.naturalP)).thenP PackingBranchTape.addP
  let f:=((node.thenP frame).pairP (((sndP.thenP sndP).thenP fstP).pairP off)).thenP PackingFrameTape.childP
  let n:=((node.thenP dim).thenP (⟨Realizer.pred,linear_polynomial natPred_linear⟩ : Fast Nat.pred))
  let b:=(H.pairP (node.thenP budget)).thenP nextBoundP
  exact ((n.pairP (b.pairP H)).pairP f).thenP startP
def prefixWord (x : W) :=prefixBits x
def prefixP : Fast prefixWord :=⟨prefixRealizer,prefix_polynomial⟩
def pack (x : Node) :=prefixWord (nodeWire.put x)
def packP : Fast pack :=nodeWire.writer.thenP prefixP
def generated (s : Slice) :=(List.range (degree s.1.1.2.2.2)).map (fun i=>childAt (i,s))
def generatedP : Fast generated :=mapRange ((fstP.thenP fan).thenP degreeP) childAtP
def stack (xs : List Node) :=xs.flatMap pack
def stackP : Fast stack :=(maps packP).thenP (⟨flattenList,flattenList_polynomial⟩ : Fast (List.flatten (α:=Bool)))
theorem pushed (x : Node) (xs : List Node) : stack (x::xs)=PackingWire.join (nodeWire.put x,stack xs) :=by simp [stack,PackingWire.join,pack,prefixWord]
theorem first (x : Node) (xs : List Node) : readWord (stack (x::xs))=(nodeWire.put x,stack xs) :=by rw [pushed,PackingWire.splitJoin]
theorem empty (x : Node) (xs : List Node) : stack (x::xs)≠[] :=by
  rw [pushed];simp [PackingWire.join,prefixBits]
theorem append (xs ys : List Node) : stack (xs++ys)=stack xs++stack ys :=List.flatMap_append ..
end PackingJobs
end

end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingRationalMetric PackingUniformClock
open PackingNativeInverse PackingDecodedLattice EdgeSublinearMWIS.Main.LLLBounds LLLFactor.RedBasis
noncomputable section
namespace PackingLatticeClock
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
theorem rectVolume {ι : Type} {L n s : ι→ℕ} (A : ∀ i,MatQ (n i)) (h : ∀ i,Height (s i) (A i)) (N : Bound L n) (S : Bound L s) :
    Bound L (fun i=>volume (rectangle (A i))) :=by
  have cellsB:= (N.mul ((N.mul (((Bound.const L 16).mul (S.add (Bound.const L 2))).add (Bound.const L 1))).add (Bound.const L 2))).add (Bound.const L 1)
  exact cellsB.of_le fun i=>rowsVolume (codedSmall (A i) (le_refl _) (h i))

end PackingLatticeClock
end
end

section
open Finset Matrix
noncomputable section
namespace PackingLatticeVolume
def limit (n B : ℕ) :=8*(n+1)*(n*B+1)
theorem shrinkLimit (n B : ℕ) (v : ℕ→ℝ) (start : v 0 ≤ (2:ℝ)^(n*B))
    (step : ∀ j < limit n B,v (j+1) ≤ Real.exp (-1/(8*((n:ℝ)+1)))*v j) :
    v (limit n B)<1 :=by
  let δ:= -1/(8*((n:ℝ)+1))
  have it (j : ℕ) (h : j ≤ limit n B) : v j ≤ Real.exp ((j:ℝ)*δ)*2^(n*B) :=by
    induction j with
    | zero=>simpa using start
    | succ j ih=>
      have t:=mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos δ).le
      have eq : Real.exp δ*(Real.exp ((j:ℝ)*δ)*(2:ℝ)^(n*B))=Real.exp (((j+1:ℕ):ℝ)*δ)*2^(n*B) :=by
        rw [←mul_assoc,←Real.exp_add,Nat.cast_add,Nat.cast_one];ring_nf
      exact (step j (by omega)).trans (t.trans_eq eq)
  have δeq : ((limit n B:ℕ):ℝ)*δ=-((n*B:ℕ):ℝ)-1 :=by dsimp [limit,δ];push_cast;field_simp;ring
  have two : (2:ℝ) ≤ Real.exp 1 :=by linarith only [Real.add_one_le_exp 1]
  have h:=it _ le_rfl
  rw [δeq] at h
  have e : (2:ℝ)^(n*B) ≤ Real.exp ((n*B:ℕ):ℝ) :=by simpa [←Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) two (n*B)
  refine h.trans_lt ((mul_le_mul_of_nonneg_left e (Real.exp_pos _).le).trans_lt ?_)
  rw [←Real.exp_add]
  calc
    _ < Real.exp 0 :=Real.exp_lt_exp.mpr (by linarith)
    _ = 1 :=Real.exp_zero
end PackingLatticeVolume
end

end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingRationalMetric PackingUniformClock
open PackingNativeInverse PackingDecodedLattice PackingLatticeClock PackingBranchTape
open EdgeSublinearMWIS.Main.LLLBounds LLLFactor.RedBasis EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidIteration
noncomputable section
open scoped Classical
namespace PackingNodeChoice
set_option maxHeartbeats 600000
abbrev Reply:=Bool×(SignedVector×SignedWords)
abbrev ZMat (n : ℕ) :=Matrix (Fin n) (Fin n) ℤ
abbrev coordinate {n : ℕ} (V : ZMat n) (c : Fin n→ℚ) :=liftQ V *ᵥ c
def candidate {n : ℕ} (U V : ZMat n) (c : Fin n→ℚ) :=U *ᵥ (fun i=> round ((coordinate V c) i))
def width (n : ℕ) :=n*2^(3*n+4)
end PackingNodeChoice
end
end

section
open Matrix OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingRationalMetric PackingUniformClock
open PackingNativeInverse PackingDecodedLattice PackingLatticeClock PackingNodeChoice
open EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidIteration
noncomputable section
open scoped Classical
namespace PackingPhysicalBranch
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
def levelBudget (n s : ℕ) :=2^(20*(n+2))*(s+1)
abbrev Output:=Reply×(SignedMatrix×SignedMatrix)
theorem vecVolume {ι : Type} {L n s : ι→ℕ} (v : ∀ i,Fin (n i)→ℚ) (h : ∀ i j,Fits (s i) (v i j)) (nb : Bound L n) (sb : Bound L s) :
    Bound L (fun i=>volume (PackingNativeMatrices.vec (v i))) :=by
  apply ((nb.mul (((Bound.const L 16).mul (sb.add (Bound.const L 2))).add (Bound.const L 1))).add (Bound.const L 1)).of_le
  intro i
  have len : (PackingNativeMatrices.vec (v i)).length=n i :=List.length_ofFn
  have ht:=volume_list_le (PackingNativeMatrices.vec (v i)) (16*(s i+2))
    (by intro w hw;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hw;exact wordVolume (h i j))
  simpa only [len] using ht
end PackingPhysicalBranch
end

end

section
open Matrix Finset PackingRationalMetric PackingNativeInverse PackingFrameTape PackingAffineSlice
open EdgeSublinearMWIS.Main.GLS EllipsoidRounding PackingStoredShape PackingNodeUpdate
noncomputable section
namespace PackingLayerSize
set_option maxHeartbeats 800000
abbrev FrameBits {n k : ℕ} (b : ℕ) (F : Frame n k) :=
  Height b (lift F.columns) ∧ Height b (lift F.inverseRows) ∧ ∀ i,Fits b (F.origin i:ℚ)
theorem absFits {b : ℕ} {q : ℚ} (h : Fits b q) : |(q:ℝ)| ≤ (2:ℝ)^b :=by
  have u : |(q.num:ℝ)| ≤ (2:ℝ)^b :=by
    have v : ((q.num.natAbs:ℕ):ℝ) ≤ (2:ℝ)^b :=by exact_mod_cast h.1
    simpa using v
  have de : (1:ℝ) ≤ q.den :=by exact_mod_cast q.den_pos
  have den : 0 < (q.den:ℝ) :=by exact_mod_cast q.den_pos
  have e : (q:ℝ)=(q.num:ℝ)/q.den :=by exact_mod_cast q.num_div_den.symm
  rw [e,abs_div,abs_of_pos den];exact (div_le_iff₀ den).2 (u.trans (le_mul_of_one_le_right (by positivity) de))
theorem integerFits (b : ℕ) (z : ℤ) (h : |z| ≤ (2:ℤ)^b) : Fits b (z:ℚ) :=by
  have s : ((z.natAbs:ℕ):ℤ) ≤ (2:ℤ)^b :=by simpa only [Int.natCast_natAbs] using h
  exact ⟨by simpa only [Rat.num_intCast] using (show z.natAbs ≤ 2^b by exact_mod_cast s),by simp [Nat.one_le_two_pow]⟩
theorem floorFits {b : ℕ} {q : ℚ} (h : Fits b q) : Fits (b+1) (⌊q⌋:ℤ) :=by
  have a:=abs_le.mp (absFits h)
  have lo:=Int.floor_le (q:ℝ);have hi:=Int.lt_floor_add_one (q:ℝ)
  rw [Rat.floor_cast] at lo hi
  apply integerFits
  have one : (1:ℝ) ≤ 2^b :=one_le_pow₀ (by norm_num)
  have bound : |(⌊q⌋:ℤ)| ≤ (2:ℤ)^(b+1) :=by
    apply abs_le.mpr;constructor
    · exact_mod_cast (show -((2:ℝ)^(b+1)) ≤ (⌊q⌋:ℝ) by rw [pow_succ];push_cast;nlinarith only [a.1,hi,one])
    · exact_mod_cast (show (⌊q⌋:ℝ) ≤ (2:ℝ)^(b+1) by rw [pow_succ];nlinarith only [a.2,lo,one])
  exact bound
theorem initialBits (n b : ℕ) : FrameBits b (identity n) :=by
  have h : Height b (lift (1 : Matrix (Fin n) (Fin n) ℤ)) :=by
    intro i j;by_cases e : i=j <;> simp [lift,Matrix.one_apply,e,Fits,Nat.one_le_two_pow]
  exact ⟨h,h,fun i=>by change Fits b 0;simp [Fits,Nat.one_le_two_pow]⟩
theorem coordinateBox {n k b : ℕ} (F : Frame n k) (Fsize : FrameBits b F) (nb : n≤b) (T : ℝ) (t : T ≤ (2:ℝ)^b)
    (Q : Set (Fin n→ℝ)) (box : ∀ x∈Q,∀ i,|x i| ≤ T) (y : Fin k→ℝ) (hy : y∈preimage F.columns F.origin Q) (i : Fin k) :
    |y i| ≤ (2:ℝ)^(3*b) :=by
  have coeff (j : Fin n) : |(F.inverseRows i j:ℝ)| ≤ (2:ℝ)^b :=by
    have h:=absFits (Fsize.2.1 i j);change |((F.inverseRows i j:ℚ):ℝ)| ≤ _ at h;exact_mod_cast h
  have nR : (n:ℝ) ≤ (2:ℝ)^b :=by exact_mod_cast nb.trans (Nat.lt_two_pow_self (n:=b)).le
  calc
    _ ≤ ∑ j,|(F.inverseRows i j:ℝ)| * T :=coordinateBound F Q T box y hy i
    _ ≤ ∑ _j : Fin n,(2:ℝ)^b*2^b :=Finset.sum_le_sum (fun j _=>(mul_le_mul_of_nonneg_left t (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right (coeff j) (by positivity)))
    _ = (n:ℝ)*((2:ℝ)^b*2^b) :=by simp
    _ ≤ (2:ℝ)^b*(2^b*2^b) :=mul_le_mul_of_nonneg_right nR (by positivity)
    _ = _ :=by rw [←pow_add,←pow_add];congr 1;omega
def childHeight (k f u t : ℕ) := f+(k*(f+u+1)+t)+1
theorem childBits {n k f u t : ℕ} (F : Frame n (k+1)) (old : FrameBits f F) (U V : Matrix (Fin (k+1)) (Fin (k+1)) ℤ)
    (unit : V*U=1) (hU : Height u (lift U)) (hV : Height u (lift V)) (z : ℤ) (hs : Fits t (z:ℚ)) :
    FrameBits (childHeight (k+1) f u t) (F.child U V unit z) :=by
  let M:=F.columns*U
  let L:=V*F.inverseRows
  have mh : Height ((k+1)*(f+u+1)) (lift M) :=by dsimp only [M];rw [liftProduct];exact mulHeight _ _ old.1 hU
  have lh : Height ((k+1)*(f+u+1)) (lift L) :=by dsimp only [L];rw [liftProduct,Nat.add_comm f u];exact mulHeight _ _ hV old.2.1
  refine ⟨fun i j=>widen (mh i j.castSucc) (by unfold childHeight;omega),fun i j=>widen (lh i.castSucc j) (by unfold childHeight;omega),?_⟩
  intro i
  have eq : ((F.child U V unit z).origin i:ℚ)=(F.origin i:ℚ)+(M i (Fin.last k):ℚ)*z :=by
    change (((F.origin+M *ᵥ Pi.single (Fin.last k) z) i:ℤ):ℚ)=_
    rw [Matrix.mulVec_single];change ((F.origin i+M i (Fin.last k)*z:ℤ):ℚ)=_;push_cast;rfl
  rw [eq];exact plusFits (old.2.2 i) (productFits (mh i _) hs)
def digitWidth (n : ℕ) :=6*(n+2)
theorem branchWidth (n : ℕ) : PackingNodeChoice.width n ≤ 2^(digitWidth n) :=by
  have h:=Nat.mul_le_mul_right (2^(3*n+4)) (Nat.lt_two_pow_self (n:=n)).le
  change n*2^(3*n+4) ≤ _
  apply h.trans;rw [←pow_add];apply Nat.pow_le_pow_right (by decide);unfold digitWidth;omega
theorem sliceCode {n h d : ℕ} {v : ℚ} (hb : Fits h v) (hx : d ≤ 2^(digitWidth n)) :
    Fits (h+1+digitWidth n+1+digitWidth n+1) ((⌊v⌋-(PackingNodeChoice.width n:ℤ)+(d:ℤ):ℤ):ℚ) :=by
  have wz:=integerFits (digitWidth n) (PackingNodeChoice.width n:ℤ) (by rw [abs_of_nonneg (Int.natCast_nonneg _)];exact_mod_cast branchWidth n)
  have dz:=integerFits (digitWidth n) (d:ℤ) (by rw [abs_of_nonneg (Int.natCast_nonneg _)];exact_mod_cast hx)
  push_cast
  simpa only [Int.cast_natCast] using plusFits (minusFits (floorFits hb) wz) dz
def advance (n b : ℕ) :=2^(80*(n+2))*(b+1)
theorem afterSlice {N k j b : ℕ} (kb : k+1 ≤ N) (jlim : j ≤ PackingLatticeVolume.limit (k+1) (4*b)) :
    let s:=height (4*b) j (k+1)
    let u:=PackingPhysicalBranch.levelBudget (k+1) s
    childHeight (k+1) b u ((k+1)*(u+s+1)+1+digitWidth N+1+digitWidth N+1) ≤ advance N b :=by
  let T:=2^(N+2)
  have nt : N ≤ T :=(Nat.lt_two_pow_self (n:=N)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have kT:=kb.trans nt
  have scaleK : 2^(20*(k+1+2)) ≤ T^20 :=by dsimp [T];rw [←pow_mul];apply Nat.pow_le_pow_right (by decide);omega
  have scale : T^80=2^(80*(N+2)) :=by dsimp [T];rw [←pow_mul,Nat.mul_comm]
  let S:=height (4*b) (PackingLatticeVolume.limit T (4*b)) T
  have jj : j ≤ PackingLatticeVolume.limit T (4*b) :=jlim.trans (by unfold PackingLatticeVolume.limit;gcongr)
  have small : height (4*b) j (k+1) ≤ S :=by dsimp [S,height];gcongr
  have sU:=Nat.mul_le_mul scaleK (Nat.add_le_add_right small 1)
  let U:=T^20*(S+1)
  dsimp only
  change childHeight (k+1) b _ _ ≤ advance N b
  have b0 : childHeight (k+1) b (PackingPhysicalBranch.levelBudget (k+1) (height (4*b) j (k+1)))
      ((k+1)*(PackingPhysicalBranch.levelBudget (k+1) (height (4*b) j (k+1))+height (4*b) j (k+1)+1)+1+digitWidth N+1+digitWidth N+1)
      ≤ childHeight T b U (T*(U+S+1)+1+digitWidth T+1+digitWidth T+1) :=by
    dsimp [U,childHeight,PackingPhysicalBranch.levelBudget,digitWidth] at *;gcongr
  apply b0.trans
  rw [show advance N b=T^80*(b+1) from by rw [advance,scale]]
  dsimp only [S,U,childHeight,height,PackingLatticeVolume.limit,digitWidth]
  have big : 4 ≤ T :=by dsimp [T];exact (show 2^2 ≤ 2^(N+2) by apply Nat.pow_le_pow_right (by decide);omega)
  obtain ⟨r,h⟩:=Nat.exists_eq_add_of_le big
  rw [h]
  simp only [Nat.mul_add]
  ring_nf
  omega
end PackingLayerSize
end
end

section
open Matrix Finset EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidIteration
open PackingStoredShape PackingNodeUpdate PackingRationalMetric PackingAffineSlice PackingLayerSize
noncomputable section
namespace PackingInitialBall
set_option maxHeartbeats 600000
theorem realBall (n B : ℕ) : realShape (ball n B)=((2:ℝ)^(2*B)) • (1 : Matrix (Fin n) (Fin n) ℝ) :=by
  ext i j;by_cases e : i=j <;> simp [realShape,ball,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,e]
theorem setup (n B : ℕ) : Stored B 0 (ball n B) 0 :=by
  have pos : (0:ℝ)<2^(2*B) :=by positivity
  have one : (1:ℝ)≤2^(2*B) :=one_le_pow₀ (by norm_num)
  constructor
  · rw [realBall];exact Matrix.PosDef.one.smul pos
  · intro x;rw [realBall,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
    simp only [Nat.mul_zero,pow_zero,inv_one,one_mul]
    apply le_mul_of_one_le_left _ one;exact Finset.sum_nonneg fun i _=>mul_self_nonneg _
  · intro x;rw [realBall,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
    rw [show radius B 0=(2:ℝ)^B by simp [radius],←pow_mul,show B*2=2*B by omega]
  · intro i;simp [centerLimit]
  · intro i j
    by_cases eq : i=j
    · subst j;change Fits _ (((2:ℚ)^(2*B))*((1 : Matrix (Fin n) (Fin n) ℚ) i i))
      rw [Matrix.one_apply_eq,mul_one]
      have f:=integerFits (2*B) (2^(2*B)) (by rw [abs_of_nonneg (by positivity)])
      apply widen (s:=2*B) _ (by unfold height;omega)
      simpa only [Int.cast_pow,Int.cast_ofNat] using f
    · change Fits _ (((2:ℚ)^(2*B))*((1 : Matrix (Fin n) (Fin n) ℚ) i j))
      simp [Matrix.one_apply,eq,Fits,Nat.one_le_two_pow]
  · intro i;change Fits _ 0;simp [Fits,Nat.one_le_two_pow]
theorem contains {N k b : ℕ} (F : Frame N k) (bits : FrameBits b F) (kn : k≤N) (nb : N≤b) (T : ℝ) (t : T ≤ (2:ℝ)^b)
    (Q : Set (Fin N→ℝ)) (box : ∀ x∈Q,∀ i,|x i| ≤ T) (y : Fin k→ℝ) (mem : y∈preimage F.columns F.origin Q) :
    inside (ball k (4*b)) 0 y :=by
  have coord:=coordinateBox F bits nb T t Q box y mem
  have kR : (k:ℝ) ≤ (2:ℝ)^b :=by exact_mod_cast (kn.trans nb).trans (Nat.lt_two_pow_self (n:=b)).le
  have norm : y ⬝ᵥ y ≤ (2:ℝ)^(2*(4*b)) :=by
    calc
      _ ≤ ∑ _j : Fin k,((2:ℝ)^(3*b))^2 :=Finset.sum_le_sum (fun i _=>by simpa only [←sq,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (coord i) 2)
      _ = (k:ℝ)*((2:ℝ)^(3*b))^2 :=by simp
      _ ≤ (2:ℝ)^b*((2:ℝ)^(3*b))^2 :=mul_le_mul_of_nonneg_right kR (sq_nonneg _)
      _ ≤ _ :=by rw [←pow_mul,←pow_add];apply pow_le_pow_right₀ (by norm_num);omega
  have z : Cast.realVector (0 : Fin k→ℚ)=0 :=by ext i;simp [Cast.realVector]
  unfold inside;rw [z,sub_zero,realBall,inverse_smul Matrix.PosDef.one _ (by positivity),inv_one,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left norm (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
def rate (n : ℕ) := -1/(8*((n:ℝ)+1))
def remaining (n B j : ℕ) :=Real.exp ((j:ℝ)*rate n)*2^(n*B)
theorem initialDet (n B : ℕ) : Real.sqrt (realShape (ball n B)).det=remaining n B 0 :=by
  rw [realBall,Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one,←pow_mul]
  rw [show (2:ℝ)^(2*B*n)=((2:ℝ)^(n*B))^2 by rw [←pow_mul];congr 1;ring,Real.sqrt_sq (by positivity)]
  simp [remaining]
theorem next (n B j : ℕ) : remaining n B (j+1)=Real.exp (rate n)*remaining n B j :=by
  unfold remaining;rw [←mul_assoc,←Real.exp_add,Nat.cast_add,Nat.cast_one];ring_nf
theorem endSmall (n B : ℕ) : remaining n B (PackingLatticeVolume.limit n B)<1 :=
  PackingLatticeVolume.shrinkLimit n B (remaining n B) (by simp [remaining]) (fun j _=>(next n B j).le)
theorem advancePermitted {n B j : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (clock : j ≤ PackingLatticeVolume.limit n B) (det : Real.sqrt (realShape A).det ≤ remaining n B j)
    (low : 1 ≤ Real.sqrt (realShape A).det) : j < PackingLatticeVolume.limit n B :=by
  apply lt_of_le_of_ne clock;intro eq;subst j;exact (not_lt_of_ge (low.trans det)) (endSmall n B)
end PackingInitialBall
end

end

section
open PackingFlatMachine
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs
open PackingLayerSize PackingStoredShape PackingNativeInverse PackingNativeMetric PackingNativeMatrices PackingBranchTape
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding
noncomputable section
namespace PackingSearch
set_option maxHeartbeats 650000
structure Task (N : ℕ) where
  k : ℕ
  b : ℕ
  j : ℕ
  F : Frame N k
  A : MatQ k
  c : Fin k→ℚ
  lo : ℤ
  hi : ℤ
def encoded {N : ℕ} (t : Task N) : Node :=
  make t.k t.b t.j (PackingNodeChoice.width N) (code t.F) (rectangle t.A,PackingNativeMatrices.vec t.c) (word t.lo,word t.hi)
theorem wireOK {N : ℕ} (t : Task N) : PackingWire.Good nodeWire (encoded t) :=by
  have p:=PackingWire.pairOK _ _ (PackingWire.unaryOK t.k) (PackingWire.pairOK _ _ (PackingWire.unaryOK t.b) (PackingWire.pairOK _ _ (PackingWire.unaryOK t.j) (PackingWire.unaryOK (PackingNodeChoice.width N))))
  have f:=PackingWire.pairOK _ _ (PackingWire.matrixOK (lift t.F.columns)) (PackingWire.pairOK _ _ (PackingWire.matrixOK (lift t.F.inverseRows)) (PackingWire.vectorOK (liftVec t.F.origin)))
  have e:=PackingWire.pairOK _ _ (PackingWire.matrixOK t.A) (PackingWire.vectorOK t.c)
  have iv:=PackingWire.pairOK _ _ (PackingWire.scalarOK (word t.lo)) (PackingWire.scalarOK (word t.hi))
  exact PackingWire.pairOK _ _ p (PackingWire.pairOK _ _ f (PackingWire.pairOK _ _ e iv))
def initial {N k : ℕ} (b : ℕ) (F : Frame N k) : Task N :=
  ⟨k,b,0,F,PackingNodeUpdate.ball k (4*b),0,-(2:ℤ)^(4*b),(2:ℤ)^(4*b)⟩
theorem initialCode {N k : ℕ} (b : ℕ) (F : Frame N k) :
    start ((k,b,PackingNodeChoice.width N),code F)=encoded (initial b F) :=by
  unfold start encoded initial;dsimp only
  rw [PackingNodeUpdate.ballExact,blank,PackingNodeUpdate.zeroExact]
  simp only [initialInterval,powerExact,negExact,Int.cast_neg,Int.cast_pow,Int.cast_ofNat]
def possible {N : ℕ} (Q : Set (Fin N→ℝ)) (t : Task N) := ∃ z : Fin t.k→ℤ,zCast z∈preimage t.F.columns t.F.origin Q
def grow (N b : ℕ) :=nextBound (PackingNodeChoice.width N) b
def allowance (N b0 d : ℕ) :=(grow N)^[d] b0
theorem widthPos {N : ℕ} (nn : 0<N) : 0 < PackingNodeChoice.width N :=Nat.mul_pos nn (by positivity)
theorem widthMono {k N : ℕ} (le : k≤N) : PackingNodeChoice.width k ≤ PackingNodeChoice.width N :=by
  unfold PackingNodeChoice.width;gcongr <;> omega
theorem twiceWidth (N : ℕ) : 2*PackingNodeChoice.width N ≤ 2^(digitWidth N) :=by
  unfold PackingNodeChoice.width digitWidth
  have bound:=Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2^(3*N+4)) (Nat.lt_two_pow_self (n:=N)).le)
  apply bound.trans
  rw [←pow_add,show 2*2^(N+(3*N+4))=2^(N+(3*N+4)+1) from (pow_succ' _ _).symm]
  apply Nat.pow_le_pow_right (by decide);omega
theorem growLarge {N : ℕ} (h : 0<N) (b : ℕ) : advance N b ≤ grow N b :=by
  dsimp [grow,nextBound,advance,PackingNodeChoice.width]
  apply Nat.mul_le_mul_right
  have w : 2^(3*N+4) ≤ N*2^(3*N+4) :=Nat.le_mul_of_pos_left _ h
  apply le_trans _ (Nat.pow_le_pow_left w 40)
  rw [←pow_mul];apply Nat.pow_le_pow_right (by decide);omega
theorem more {N : ℕ} (nn : 0<N) (b : ℕ) : b+1 ≤ grow N b :=by
  dsimp [grow,nextBound];apply Nat.le_mul_of_pos_left;exact pow_pos (widthPos nn) _
def Valid {N : ℕ} (b0 : ℕ) (Q : Set (Fin N→ℝ)) (t : Task N) : Prop :=
  1≤t.k ∧ t.k≤N ∧ N≤t.b ∧ b0≤t.b ∧ t.b=allowance N b0 (N-t.k) ∧ FrameBits t.b t.F ∧
  (if t.k=1 then
    t.A=PackingNodeUpdate.ball t.k (4*t.b) ∧ t.c=0 ∧ t.j≤4*t.b+2 ∧
    PackingLine.count t.lo t.hi<2^(4*t.b+2-t.j) ∧
    (∀ z : Fin t.k→ℤ,zCast z∈preimage t.F.columns t.F.origin Q → ∀ i,t.lo≤z i ∧ z i≤t.hi) ∧
    |t.lo| ≤ (2:ℤ)^(4*t.b)+t.j ∧ |t.hi| ≤ (2:ℤ)^(4*t.b)+t.j
   else Stored (4*t.b) t.j t.A t.c ∧ t.j≤PackingLatticeVolume.limit t.k (4*t.b) ∧
     Real.sqrt (realShape t.A).det ≤ PackingInitialBall.remaining t.k (4*t.b) t.j ∧
     (∀ z : Fin t.k→ℤ,zCast z∈preimage t.F.columns t.F.origin Q → inside t.A t.c (zCast z)) ∧
     t.lo= -(2:ℤ)^(4*t.b) ∧ t.hi=(2:ℤ)^(4*t.b))
theorem newValid {N k b0 b : ℕ} (F : Frame N k) (kn : 1≤k) (cap : k≤N) (nb : N≤b) (root : b0≤b)
    (depth : b=allowance N b0 (N-k)) (fs : FrameBits b F) (Q : Set (Fin N→ℝ)) (box : ∀ x∈Q,∀ i,|x i| ≤ (2:ℝ)^b0) :
    Valid b0 Q (initial b F) :=by
  refine ⟨kn,cap,nb,root,depth,fs,?_⟩
  have powle : (2:ℝ)^b0 ≤ 2^b :=pow_le_pow_right₀ (by norm_num) root
  by_cases h : (initial b F).k=1
  · rw [if_pos h];dsimp only [initial];refine ⟨rfl,rfl,by omega,by simpa using PackingLine.start (4*b),?_,?_,?_⟩
    · intro z hz i
      have bb:=coordinateBox F fs nb ((2:ℝ)^b0) powle Q box (zCast z) hz i
      have abs : |(z i:ℝ)| ≤ (2:ℝ)^(4*b) :=bb.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      exact_mod_cast abs_le.mp abs
    · rw [abs_neg,abs_of_nonneg (by positivity)];omega
    · rw [abs_of_nonneg (by positivity)];omega
  · rw [if_neg h];dsimp only [initial];exact ⟨PackingInitialBall.setup ..,Nat.zero_le _,(PackingInitialBall.initialDet ..).le,
      fun z hz=>PackingInitialBall.contains F fs cap nb _ powle Q box (zCast z) hz,rfl,rfl⟩
def taskList {N : ℕ} (ts : List (Task N)) :=stack (ts.map encoded)
theorem readFirst {N : ℕ} (t : Task N) (ts : List (Task N)) : readWord (taskList (t::ts))=(nodeWire.put (encoded t),taskList ts) :=first _ _
end PackingSearch
end

end

section
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs PackingSearch
open PackingLayerSize PackingStoredShape PackingNativeInverse PackingNativeMetric PackingNativeMatrices PackingBranchTape
open PackingFlatMachine EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding
noncomputable section
namespace PackingSlabs
set_option maxHeartbeats 680000
def layers {N k : ℕ} (b : ℕ) (F : Frame N (k+1)) (U V : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (unit : V*U=1) (h : ℤ) : List (Task N) :=
  (List.range (degree (PackingNodeChoice.width N))).map (fun (d : ℕ)=>initial (grow N b) (F.child U V unit (h-(PackingNodeChoice.width N:ℤ)+(d:ℤ))))
theorem produced {N k b j : ℕ} (F : Frame N (k+1)) (A : MatQ (k+1)) (c : Fin (k+1)→ℚ) (lo hi : ℤ)
    (U V : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (unit : V*U=1) (h : ℤ) :
    generated (encoded (⟨k+1,b,j,F,A,c,lo,hi⟩ : Task N),(rectangle (lift U),rectangle (lift V)),word h)=(layers b F U V unit h).map encoded :=by
  unfold generated layers;rw [List.map_map]
  apply List.map_congr_left;intro i _
  unfold childAt;dsimp only [encoded,make,Prod.fst,Prod.snd,Function.comp_def,Nat.pred_succ]
  rw [PackingBranchTape.naturalExact,PackingBranchTape.naturalExact,subEq,addExact]
  have q : (h:ℚ)-(PackingNodeChoice.width N:ℕ)+(i:ℕ)=((h-(PackingNodeChoice.width N:ℤ)+i:ℤ):ℚ) :=by push_cast;rfl
  rw [q,PackingFrameTape.childExact F U V unit]
  exact initialCode _ _
theorem atFrame {N k : ℕ} (F : Frame N k) (Q : Set (Fin N→ℝ)) (z : Fin k→ℤ) :
    zCast z∈preimage F.columns F.origin Q ↔ zCast (PackingAffineSlice.evaluate F.columns F.origin z)∈Q :=by
  rw [atInteger];rfl
theorem location {N k b j : ℕ} (F : Frame N (k+1)) (A : MatQ (k+1)) (c : Fin (k+1)→ℚ) (lo hi : ℤ)
    (Q : Set (Fin N→ℝ)) (U V : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (vu : V*U=1) (uv : U*V=1) (h : ℤ) (kn : k+1≤N)
    (loc : ∀ z : Fin (k+1)→ℤ,zCast (U *ᵥ z)∈preimage F.columns F.origin Q →
      z (Fin.last k)∈Finset.Icc (h-(PackingNodeChoice.width (k+1):ℤ)) (h+(PackingNodeChoice.width (k+1):ℤ))) :
    possible Q (⟨k+1,b,j,F,A,c,lo,hi⟩ : Task N) ↔ ∃ t∈layers b F U V vu h,possible Q t :=by
  constructor
  · rintro ⟨z,hz⟩
    let w:=V *ᵥ z
    have lift : U *ᵥ w=z :=by dsimp [w];rw [Matrix.mulVec_mulVec,uv,Matrix.one_mulVec]
    have range:=Finset.mem_Icc.mp (loc w (lift ▸ hz))
    have more : (PackingNodeChoice.width (k+1):ℤ)≤PackingNodeChoice.width N :=by exact_mod_cast widthMono kn
    let r:=w (Fin.last k)-(h-(PackingNodeChoice.width N:ℤ))
    have non : 0 ≤ r :=by dsimp [r];omega
    have rg : r≤2*(PackingNodeChoice.width N:ℤ) :=by dsimp [r];omega
    have val : (r.toNat:ℤ)=r :=Int.toNat_of_nonneg non
    have index : r.toNat < degree (PackingNodeChoice.width N) :=by unfold degree;omega
    let v:=fun i : Fin k=>w i.castSucc
    have position : h-(PackingNodeChoice.width N:ℤ)+(r.toNat:ℤ)=w (Fin.last k) :=by rw [val];dsimp [r];ring
    have restore : Fin.snoc v (w (Fin.last k))=w :=by funext i;refine Fin.lastCases ?_ (fun l=>?_) i <;> simp [v]
    refine ⟨_,List.mem_map.mpr ⟨r.toNat,List.mem_range.mpr index,rfl⟩,v,?_⟩
    apply (atFrame _ _ _).2
    change zCast (PackingAffineSlice.evaluate (F.child U V vu _).columns (F.child U V vu _).origin v)∈Q
    rw [liftChild F U V vu _ v,position,restore,lift]
    exact (atFrame F Q z).1 hz
  · rintro ⟨t,mem,v,hv⟩
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem
    let t:=h-(PackingNodeChoice.width N:ℤ)+(i:ℤ)
    refine ⟨U *ᵥ Fin.snoc v t,(atFrame _ _ _).2 ?_⟩
    have value:=(atFrame (F.child U V vu t) Q v).1 hv
    exact (congrArg (fun f=>zCast f∈Q) (liftChild F U V vu t v)).mp value
theorem preserve {N k b j b0 : ℕ} (F : Frame N (k+1)) (A : MatQ (k+1)) (c : Fin (k+1)→ℚ) (lo hi : ℤ)
    (Q : Set (Fin N→ℝ)) (box : ∀x∈Q,∀i,|x i| ≤ (2:ℝ)^b0) (positive : 1≤k)
    (prev : Valid b0 Q (⟨k+1,b,j,F,A,c,lo,hi⟩ : Task N))
    (U V : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (unit : V*U=1)
    (aU : Height (PackingPhysicalBranch.levelBudget (k+1) (height (4*b) j (k+1))) (lift U))
    (aV : Height (PackingPhysicalBranch.levelBudget (k+1) (height (4*b) j (k+1))) (lift V)) :
    ∀ x∈layers b F U V unit ⌊PackingNodeChoice.coordinate V c (Fin.last k)⌋,Valid b0 Q x :=by
  obtain ⟨_,cap,nb,root,depth,fb,good⟩:=prev
  change k+1≤N at cap
  change N≤b at nb
  change b0≤b at root
  change b=allowance N b0 (N-(k+1)) at depth
  change (if k+1=1 then _ else _) at good
  rw [if_neg (by omega : ¬k+1=1)] at good
  let s:=height (4*b) j (k+1)
  let u:=PackingPhysicalBranch.levelBudget (k+1) s
  have coord : Fits ((k+1)*(u+s+1)) (PackingNodeChoice.coordinate V c (Fin.last k)) :=dotFits (aV (Fin.last k)) good.1.centerBits
  have nn : 0<N :=by omega
  have big:=more nn b
  intro x hx;obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hx
  have digit : d≤2^(digitWidth N) :=by have h:=List.mem_range.mp hd;change d<2*PackingNodeChoice.width N+1 at h;exact (by omega : d≤2*PackingNodeChoice.width N).trans (twiceWidth N)
  let f:= ⌊PackingNodeChoice.coordinate V c (Fin.last k)⌋
  let h:=f-(PackingNodeChoice.width N:ℤ)+(d:ℤ)
  have slice:=sliceCode (n:=N) coord digit
  have child:=childBits F fb U V unit aU aV h slice
  have level:=(afterSlice cap good.2.1).trans (growLarge nn b)
  have size : FrameBits (grow N b) (F.child U V unit h) :=
    ⟨fun i l=>widen (child.1 i l) level,fun i l=>widen (child.2.1 i l) level,fun i=>widen (child.2.2 i) level⟩
  apply newValid _ positive (by omega) (by omega) (by omega) _ size Q box
  change grow N b=allowance N b0 (N-k)
  rw [show N-k=(N-(k+1))+1 by omega,allowance,Function.iterate_succ_apply']
  exact congrArg (grow N) depth
end PackingSlabs
end

end

section
open Matrix OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingBranchTape PackingFrameTape PackingJobs
noncomputable section
namespace PackingActions
set_option maxHeartbeats 700000
abbrev Result:=PackingPhysicalBranch.Output
abbrev Context:=Node×Result
abbrev Reaction:=Context×PackingJobs.W
def line (s : Node) :=decide (s.1.1=1)
def lineP : Fast line :=(PackingJobs.dim.pairP (constP 1)).thenP eqN
def localPoint (s : Context) :=if line s.1 then PackingLine.yesPoint s.1.2.2.2 else s.2.1.2.1
def localP : Fast localPoint :=branchP (fstP.thenP lineP) ((fstP.thenP PackingJobs.bounds).thenP PackingLine.yesP) (((sndP.thenP fstP).thenP sndP).thenP fstP)
def globalPoint (s : Context) :=PackingFrameTape.project (s.1.2.1,localPoint s)
def globalP : Fast globalPoint :=((fstP.thenP PackingJobs.frame).pairP localP).thenP projectP
def query (s : Context) :=serializeRow (globalPoint s)
def queryP : Fast query :=globalP.thenP vecW
def signedOut (s : SignedWords) :=s.1::prefixBits s.2.1
def signedP : Fast signedOut :=(fstP.pairP ((sndP.thenP fstP).thenP PackingJobs.prefixP)).thenP ⟨Realizer.cons,linear_polynomial linear_cons⟩
def integers (v : SignedVector) :=v.flatMap signedOut
def integerP : Fast integers :=(maps signedP).thenP (⟨flattenList,flattenList_polynomial⟩ : Fast (List.flatten (α:=Bool)))
theorem integerExact {N : ℕ} (v : Fin N→ℤ) : integers (PackingNativeMatrices.vec (liftVec v))=HMBinPacking.encodeIntVec v :=by
  simp only [integers,PackingNativeMatrices.vec,List.flatMap_def,List.map_ofFn,Function.comp_def,HMBinPacking.encodeIntVec]
  congr 1;congr 1;funext i
  unfold signedOut liftVec PackingFlatMachine.word codeWords rationalCode
  simp only [Rat.num_intCast,Rat.den_intCast,prefix_natBits]
  rw [PackingPolarBits.natEq];rfl
def intervalFlag (s : SignedVector) :=rawLess (wzero,s.headD wzero)
def intervalFlagP : Fast intervalFlag :=
  (constP wzero |>.pairP ((idP.pairP (constP 0)).thenP (look wzero))).thenP ltP
def pulled (s : Reaction) :=PackingLocalCut.rowNormal ((s.1.1.1.1,s.1.1.2.1.1),s.2)
def pulledP : Fast pulled :=by
  let n : Fast (fun s : Reaction=>s.1.1) :=fstP.thenP fstP
  exact (((n.thenP PackingJobs.dim).pairP ((n.thenP PackingJobs.frame).thenP fstP)).pairP sndP).thenP PackingLocalCut.rowP
def advance (s : Node×(Ell×Interval)) :=
  make s.1.1.1 s.1.1.2.1 (s.1.1.2.2.1+1) s.1.1.2.2.2 s.1.2.1 s.2.1 s.2.2
def advanceP : Fast advance :=by
  let n:=fstP (A:=Node) (B:=Ell×Interval)
  let k:=n.thenP PackingJobs.dim
  let b:=n.thenP PackingJobs.budget
  let j:=(n.thenP turns).thenP succP
  let h:=n.thenP fan
  exact (k.pairP (b.pairP (j.pairP h))).pairP ((fstP.thenP PackingJobs.frame).pairP sndP)
abbrev UpdateInput:=Node×(SignedVector×SignedVector)
def cutting (s : UpdateInput) :=PackingNodeUpdate.update ((s.1.1.1,s.1.1.2.2.1),(s.1.2.2.1.1,s.2.2,s.2.1))
def cuttingP : Fast cutting :=
  (((fstP.thenP PackingJobs.dim).pairP (fstP.thenP turns)).pairP (((fstP.thenP shape).thenP fstP).pairP ((sndP.thenP sndP).pairP (sndP.thenP fstP)))).thenP PackingNodeUpdate.updateP
def cutNode (s : Reaction) :=advance (s.1.1,cutting (s.1.1,localPoint s.1,pulled s),s.1.1.2.2.2)
def cutNodeP : Fast cutNode :=by
  let n : Fast (fun s : Reaction=>s.1.1) :=fstP.thenP fstP
  let res:=(n.pairP ((fstP.thenP localP).pairP pulledP)).thenP cuttingP
  exact (n.pairP (res.pairP (n.thenP PackingJobs.bounds))).thenP advanceP
def lineNode (s : Reaction) :=advance (s.1.1,s.1.1.2.2.1,PackingLine.split (intervalFlag (pulled s),s.1.1.2.2.2))
def lineNodeP : Fast lineNode :=by
  let n : Fast (fun s : Reaction=>s.1.1) :=fstP.thenP fstP
  let updated:=((pulledP.thenP intervalFlagP).pairP (n.thenP PackingJobs.bounds)).thenP PackingLine.splitP
  exact (n.pairP ((n.thenP shape).pairP updated)).thenP advanceP
def slices (s : Context) :=generated (s.1,s.2.2,s.2.1.2.2)
def slicesP : Fast slices :=
  (fstP.pairP ((sndP.thenP sndP).pairP (((sndP.thenP fstP).thenP sndP).thenP sndP))).thenP generatedP
def wrap {α : Type} [Coding α] : Fast (fun a : α=>[a]) :=(idP.pairP (constP ([]:List α))).thenP ⟨Realizer.cons,linear_polynomial linear_cons⟩
def replace (s : Reaction) : List Node :=
  if line s.1.1 then
    if PackingLine.closed s.1.1.2.2.2 then [] else if PackingLocalCut.nonzero (pulled s) then [lineNode s] else []
  else if s.1.2.1.1 then slices s.1 else if PackingLocalCut.nonzero (pulled s) then [cutNode s] else []
def replaceP : Fast replace :=by
  let n : Fast (fun s : Reaction=>s.1.1) :=fstP.thenP fstP
  let nz:=pulledP.thenP PackingLocalCut.nonzeroP
  let empty:=constP ([]:List Node) (A:=Reaction)
  let lineCont:=branchP nz (lineNodeP.thenP wrap) empty
  let lineWork:=branchP ((n.thenP PackingJobs.bounds).thenP PackingLine.closedP) empty lineCont
  let cutWork:=branchP nz (cutNodeP.thenP wrap) empty
  let wide:=branchP (((fstP.thenP sndP).thenP fstP).thenP fstP) (fstP.thenP slicesP) cutWork
  exact branchP (n.thenP lineP) lineWork wide
end PackingActions
end

end

section
open PackingUniformClock PackingJobs PackingSearch PackingLayerSize
noncomputable section
namespace PackingClock
def maxB (N b0 : ℕ) := (2*(PackingNodeChoice.width N)^40)^N*(b0+1)
theorem along {N : ℕ} (nn : 0<N) (b0 d : ℕ) : allowance N b0 d+1 ≤ (2*(PackingNodeChoice.width N)^40)^d*(b0+1) :=by
  induction d with
  | zero=>simp [allowance]
  | succ d ih=>
    have u : 0<(PackingNodeChoice.width N)^40 :=pow_pos (widthPos nn) _
    have v : 1 ≤ (PackingNodeChoice.width N)^40*(allowance N b0 d+1) :=Nat.mul_pos u (Nat.succ_pos _)
    have le:=Nat.mul_le_mul_left (2*(PackingNodeChoice.width N)^40) ih
    rw [show allowance N b0 (d+1)=grow N (allowance N b0 d) from Function.iterate_succ_apply' ..]
    change _ + 1 ≤ (2*PackingNodeChoice.width N^40)^(d+1)*(b0+1)
    rw [pow_succ' (2*PackingNodeChoice.width N^40) d,Nat.mul_assoc]
    apply le_trans _ le
    change PackingNodeChoice.width N ^ 40 * (allowance N b0 d + 1) + 1 ≤ _
    rw [Nat.mul_assoc];omega
theorem maxBound {N k b0 b : ℕ} (nn : 0<N) (eq : b=allowance N b0 (N-k)) : b ≤ maxB N b0 :=by
  have s:=along nn b0 (N-k)
  have one : 1≤2*(PackingNodeChoice.width N)^40 :=by have h:=pow_pos (widthPos nn) 40;omega
  exact (show b≤ _ by simpa only [eq] using (Nat.le_succ _).trans s).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right one (Nat.sub_le _ _)))
def fuel (N b0 : ℕ) :=PackingLatticeVolume.limit N (4*maxB N b0)+4*maxB N b0+4
def Wt (G H k j : ℕ) :=G*(degree H+1)^k-j
theorem positive {G H k j : ℕ} (jG : j<G) : 0<Wt G H k j :=by
  unfold Wt;have u : 1 ≤ (degree H+1)^k :=Nat.one_le_pow _ _ (by omega)
  have b:=Nat.mul_le_mul_left G u;omega
theorem cut {G H k j : ℕ} (jG : j<G) : Wt G H k (j+1)<Wt G H k j :=by
  have w:=positive (H:=H) (k:=k) jG;unfold Wt at *;omega
theorem split {G H k j : ℕ} (jG : j<G) : degree H*Wt G H k 0<Wt G H (k+1) j :=by
  have u : 1 ≤ (degree H+1)^k :=Nat.one_le_pow _ _ (by omega)
  have b:=Nat.mul_le_mul_left G u
  unfold Wt;rw [Nat.sub_zero,pow_succ]
  have eq : G*((degree H+1)^k*(degree H+1))=degree H*(G*(degree H+1)^k)+G*(degree H+1)^k :=by ring
  rw [eq];omega
theorem turnBudget {N k b0 b j : ℕ} (kn : k≤N) (cap : b ≤ maxB N b0)
    (j0 : j≤PackingLatticeVolume.limit k (4*b) ∨ j≤4*b+2) : j<fuel N b0 :=by
  have h : PackingLatticeVolume.limit k (4*b) ≤ PackingLatticeVolume.limit N (4*maxB N b0) :=by unfold PackingLatticeVolume.limit;gcongr
  unfold fuel;rcases j0 with h'|h' <;> omega
def base (N σ : ℕ) :=2^(N^3)*σ
theorem wholePowers {N : ℕ} (nn : 0<N) :
    (2*(PackingNodeChoice.width N)^40)^N ≤ (2^(N^3))^800 ∧
    (degree (PackingNodeChoice.width N)+1)^N ≤ (2^(N^3))^30 ∧
    2^(20*(N+2)) ≤ (2^(N^3))^60 :=by
  let h:=PackingNodeChoice.width N
  have h1 : 1≤h :=widthPos nn
  let d:=digitWidth N
  have he : h≤2^d :=branchWidth N
  have logN : (1+40*d)*N ≤ N^3*800 ∧ (2+d)*N ≤ N^3*30 ∧ 20*(N+2) ≤ N^3*60 :=by
    dsimp [d,digitWidth];cases N with
    | zero=>omega
    | succ N=>refine ⟨?_,?_,?_⟩ <;> ring_nf <;> omega
  constructor
  · apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left he 40)) N).trans
    have eq : 2*(2^d)^40=2^(1+40*d) :=by rw [←pow_mul,show 1+40*d=d*40+1 by omega,pow_succ']
    rw [eq,←pow_mul,←pow_mul];exact Nat.pow_le_pow_right (by decide) logN.1
  constructor
  · have bound : degree h+1≤4*2^d :=by dsimp [degree];omega
    apply (Nat.pow_le_pow_left bound N).trans
    have eq : 4*2^d=2^(2+d) :=by rw [pow_add];try rfl
    rw [eq,←pow_mul,←pow_mul];exact Nat.pow_le_pow_right (by decide) logN.2.1
  · rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) logN.2.2
theorem parameters {ι : Type} (N σ b0 : ι→ℕ) (nn : ∀ i,0<N i) (sp : ∀ i,0<σ i) (length : ∀ i,b0 i≤16*(σ i+1)) :
    let B:=fun i=>base (N i) (σ i)
    Bound B N ∧ Bound B σ ∧ Bound B b0 ∧ Bound B (fun i=>PackingNodeChoice.width (N i)) ∧
    Bound B (fun i=>maxB (N i) (b0 i)) ∧ Bound B (fun i=>fuel (N i) (b0 i)) ∧
    Bound B (fun i=>(degree (PackingNodeChoice.width (N i))+1)^(N i)) ∧ Bound B (fun i=>2^(20*(N i+2))) :=by
  let B:=fun i=>base (N i) (σ i)
  have ex : Bound B (fun i=>2^(N i^3)) :=(Bound.input B).of_le (fun i=>Nat.le_mul_of_pos_right _ (sp i))
  have sg : Bound B σ :=(Bound.input B).of_le (fun i=>Nat.le_mul_of_pos_left _ (by positivity : 0<2^(N i^3)))
  have nb : Bound B N :=ex.of_le (fun i=>(Nat.lt_two_pow_self (n:=N i)).le.trans (Nat.pow_le_pow_right (by decide) (by cases h : N i with | zero=>simp | succ v=>ring_nf;omega)))
  have bb:=((Bound.const B 16).mul (sg.add (Bound.const B 1))).of_le length
  have powers i:=wholePowers (nn i)
  have power:= (ex.pow 60).of_le (fun i=>(powers i).2.2)
  have fan : Bound B (fun i=>PackingNodeChoice.width (N i)) :=power.of_le (fun i=>(branchWidth _).trans (Nat.pow_le_pow_right (by decide) (by unfold digitWidth;omega)))
  have cap : Bound B (fun i=>maxB (N i) (b0 i)) :=((ex.pow 800).mul (bb.add (Bound.const B 1))).of_le (fun i=>Nat.mul_le_mul_right _ (powers i).1)
  have four:= (Bound.const B 4).mul cap
  have q:=((Bound.const B 8).mul (nb.add (Bound.const B 1))).mul ((nb.mul four).add (Bound.const B 1))
  exact ⟨nb,sg,bb,fan,cap,(q.add four).add (Bound.const B 4),(ex.pow 30).of_le (fun i=>(powers i).2.1),power⟩
end PackingClock
end

end

section
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs PackingSearch
open PackingLayerSize PackingStoredShape PackingFlatMachine PackingNativeInverse PackingNativeMatrices PackingBranchTape
open EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding
noncomputable section
namespace PackingExecution
set_option maxHeartbeats 750000
def age {N : ℕ} (t : Task N) :=if t.k=1 then 0 else t.j
theorem stored {N b0 : ℕ} {Q : Set (Fin N→ℝ)} {t : Task N} (v : Valid b0 Q t) :
    Stored (4*t.b) (age t) t.A t.c :=by
  have g:=v.2.2.2.2.2.2
  by_cases u:t.k=1
  · rw [if_pos u] at g;rw [age,if_pos u,g.1,g.2.1];exact PackingInitialBall.setup ..
  · rw [if_neg u] at g;rw [age,if_neg u];exact g.1
def weight {N : ℕ} (b0 : ℕ) (t : Task N) :=PackingClock.Wt (PackingClock.fuel N b0) (PackingNodeChoice.width N) t.k t.j
def total {N : ℕ} (b0 : ℕ) (ts : List (Task N)) :=(ts.map (weight b0)).sum
theorem young {N b0 : ℕ} {Q : Set (Fin N→ℝ)} {t : Task N} (v : Valid b0 Q t) : t.j<PackingClock.fuel N b0 :=by
  obtain ⟨k,kn,_,_,dep,_,g⟩:=v
  apply PackingClock.turnBudget kn (PackingClock.maxBound (by omega) dep)
  by_cases h : t.k=1
  · rw [if_pos h] at g;exact Or.inr g.2.2.1
  · rw [if_neg h] at g;exact Or.inl g.2.1
structure Reduction {N : ℕ} (b0 : ℕ) (Q : Set (Fin N→ℝ)) (t : Task N) (nodes : List Node) : Prop where
  witness : ∃ ts : List (Task N),nodes=ts.map encoded ∧ (∀ v∈ts,Valid b0 Q v) ∧
    (possible Q t ↔ ∃ v∈ts,possible Q v) ∧ total b0 ts < weight b0 t
theorem empty {N b0 : ℕ} {Q : Set (Fin N→ℝ)} {t : Task N} (v : Valid b0 Q t) (no : ¬possible Q t) :
    Reduction b0 Q t [] :=by
  refine ⟨[],rfl,by simp,by simpa using no,?_⟩
  exact PackingClock.positive (young v)
theorem one {N b0 : ℕ} {Q : Set (Fin N→ℝ)} {t u : Task N} (v : Valid b0 Q t)
    (ok : Valid b0 Q u) (same : possible Q t ↔ possible Q u) (dim : u.k=t.k) (tick : u.j=t.j+1) :
    Reduction b0 Q t [encoded u] :=by
  refine ⟨[u],rfl,by simpa using ok,by simpa using same,?_⟩
  simpa only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,weight,dim,tick] using
    (PackingClock.cut (H:=PackingNodeChoice.width N) (k:=t.k) (young v))
def global {N : ℕ} (t : Task N) (z : Fin t.k→ℤ) :=PackingAffineSlice.evaluate t.F.columns t.F.origin z
theorem castGlobal {N : ℕ} (t : Task N) (z : Fin t.k→ℤ) :
    PackingAffineSlice.evaluate t.F.columns t.F.origin (liftVec z)=liftVec (global t z) :=by
  ext i;simp [PackingAffineSlice.evaluate,liftVec,global]
theorem castPoint {k : ℕ} (p : Fin k→ℤ) : Cast.realVector (liftVec p)=zCast p :=by ext i;simp [liftVec,Cast.realVector,zCast]
theorem exactPoint {N : ℕ} (t : Task N) (r : PackingActions.Result) (z : Fin t.k→ℤ)
    (loc : PackingActions.localPoint (encoded t,r)=PackingNativeMatrices.vec (liftVec z)) :
    PackingActions.globalPoint (encoded t,r)=PackingNativeMatrices.vec (liftVec (global t z)) ∧
    PackingActions.query (encoded t,r)=encVec (liftVec (global t z)) :=by
  have g : PackingActions.globalPoint (encoded t,r)=PackingNativeMatrices.vec (liftVec (global t z)) :=by
    unfold PackingActions.globalPoint;rw [show (encoded t,r).1.2.1=code t.F from rfl,loc,projectExact];rfl
  refine ⟨g,?_⟩;unfold PackingActions.query;rw [g,PackingWire.rowPayload,EdgeSublinearMWIS.Main.RawStack.rationalVectorCode_bits,PackingPolarBits.vecEq]
theorem pulledExact {N : ℕ} (t : Task N) (r : PackingActions.Result) (u : Fin N→ℚ) (rest : List Bool) :
    PackingActions.pulled ((encoded t,r),false::(encVec u++rest))=
      PackingNativeMatrices.vec (PackingLocalCut.integralNormal (projected t.F.columns u)) :=
  PackingLocalCut.rowExact t.F u rest
theorem nzNormal {k : ℕ} (v : Fin k→ℚ) : PackingLocalCut.integralNormal v≠0 ↔ v≠0 :=by
  change (PackingLocalCut.factor v:ℚ) • v≠0 ↔ _
  rw [smul_ne_zero_iff];simp [show (PackingLocalCut.factor v:ℚ)≠0 by exact_mod_cast (PackingLocalCut.positive v).ne']
theorem strict {N : ℕ} (t : Task N) (Q : Set (Fin N→ℝ)) (p : Fin t.k→ℤ) (u : Fin N→ℚ) (α : ℚ)
    (v : ∀x∈Q,∑ i,(u i:ℝ)*x i≤(α:ℝ)) (h : (α:ℝ)<∑i,(u i:ℝ)*((liftVec (global t p) i:ℚ):ℝ)) :
    ∀x∈preimage t.F.columns t.F.origin Q,Cast.realVector (PackingLocalCut.integralNormal (projected t.F.columns u)) ⬝ᵥ (x-Cast.realVector (liftVec p))<0 :=
  PackingLocalCut.separator t.F Q (liftVec p) u α v (by rwa [castGlobal])
theorem zeroImpossible {N : ℕ} (t : Task N) (Q : Set (Fin N→ℝ)) (p : Fin t.k→ℤ) (u : Fin N→ℚ)
    (cuts : ∀x∈preimage t.F.columns t.F.origin Q,Cast.realVector (PackingLocalCut.integralNormal (projected t.F.columns u)) ⬝ᵥ (x-Cast.realVector (liftVec p))<0)
    (z : projected t.F.columns u=0) : ¬possible Q t :=by
  rintro ⟨x,hx⟩;exact PackingLocalCut.empty_of_zero t.F Q (liftVec p) u cuts z _ hx
end PackingExecution
end

end

section
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs PackingSearch
open PackingNativeInverse PackingPolarBits PackingFlatMachine PackingNativeMatrices PackingNativeMetric PackingBranchTape PackingActions PackingExecution
open EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding
noncomputable section
namespace PackingLineTransition
set_option maxHeartbeats 700000
def lower (s : Bool) (lo hi : ℤ) :=if s then lo else PackingLine.mid lo hi+1
def upper (s : Bool) (lo hi : ℤ) :=if s then PackingLine.mid lo hi-1 else hi
theorem preserved {N b0 b j : ℕ} (F : Frame N 1) (A : MatQ 1) (c : Fin 1→ℚ) (lo hi : ℤ) (Q : Set (Fin N→ℝ))
    (valid : Valid b0 Q (⟨1,b,j,F,A,c,lo,hi⟩ : Task N)) (h : lo≤hi) (a : Fin 1→ℚ) (nz : a≠0)
    (sep : ∀x∈preimage F.columns F.origin Q,Cast.realVector a ⬝ᵥ (x-Cast.realVector (liftVec (fun _ : Fin 1=>PackingLine.mid lo hi)))<0) :
    Valid b0 Q (⟨1,b,j+1,F,A,c,lower (decide (0<a 0)) lo hi,upper (decide (0<a 0)) lo hi⟩ : Task N) :=by
  obtain ⟨p,q,nb,bb,eq,fs,g⟩:=valid
  dsimp only [ite_true] at g
  obtain ⟨sh,ce,jj,ct,all,l,u⟩:=g
  have a0:=PackingLine.fuel h ct
  have ends:=PackingLine.ends lo hi h
  have absM : |PackingLine.mid lo hi| ≤ (2:ℤ)^(4*b)+j :=abs_le.mpr ⟨(abs_le.mp l).1.trans ends.1,ends.2.trans (abs_le.mp u).2⟩
  have good (x : Fin 1→ℤ) (hx : zCast x∈preimage F.columns F.origin Q) :=
    PackingLine.keep a x lo hi (Finset.mem_Icc.mpr (all x hx 0)) nz (by
      have hit:=sep (zCast x) hx
      rw [PackingExecution.castPoint] at hit
      convert! hit using 1 <;> first | rfl | (congr 2 <;> ext i <;> simp [Cast.realVector,zCast]))
  have clock : 4*b+2-(j+1)=4*b+2-j-1 :=by omega
  refine ⟨p,q,nb,bb,eq,fs,?_⟩
  dsimp only [ite_true]
  refine ⟨sh,ce,by omega,?_,?_,?_,?_⟩
  · rw [clock];by_cases s : 0<a 0 <;> simp [lower,upper,s,a0.2.1,a0.2.2]
  · intro x hx i;have t:=good x hx;have eqi : i=0 :=Subsingleton.elim _ _
    subst i;by_cases s : 0<a 0
    · rw [if_pos s] at t;simpa [lower,upper,s] using Finset.mem_Icc.mp t
    · rw [if_neg s] at t;simpa [lower,upper,s] using Finset.mem_Icc.mp t
  · by_cases s : 0<a 0 <;> simp [lower,s] <;> push_cast
    · linarith only [l]
    · have e:=abs_add_le (PackingLine.mid lo hi) (1:ℤ);norm_num at e;omega
  · by_cases s : 0<a 0 <;> simp [upper,s] <;> push_cast
    · have e:=abs_sub (PackingLine.mid lo hi) (1:ℤ);norm_num at e;omega
    · linarith only [u]
theorem step {N b0 b j : ℕ} (F : Frame N 1) (A : MatQ 1) (c : Fin 1→ℚ) (lo hi : ℤ) (Q : Set (Fin N→ℝ))
    (r : Result) (u : Fin N→ℚ) (rest : List Bool)
    (valid : Valid b0 Q (⟨1,b,j,F,A,c,lo,hi⟩ : Task N))
    (cuts : ∀x∈preimage F.columns F.origin Q,Cast.realVector (PackingLocalCut.integralNormal (projected F.columns u)) ⬝ᵥ
      (x-Cast.realVector (liftVec (fun _ : Fin 1=>PackingLine.mid lo hi)))<0) :
    let t : Task N:=⟨1,b,j,F,A,c,lo,hi⟩
    Reduction b0 Q t (replace ((encoded t,r),false::(encVec u++rest))) :=by
  let t : Task N:=⟨1,b,j,F,A,c,lo,hi⟩
  let a:=PackingLocalCut.integralNormal (projected F.columns u)
  let s:=((encoded t,r),false::(encVec u++rest))
  have proj : pulled s=PackingNativeMatrices.vec a :=pulledExact t r u rest
  have l1 : line s.1.1=true :=rfl
  have iv : s.1.1.2.2.2=(word lo,word hi) :=rfl
  change Reduction b0 Q t (replace s)
  rw [replace,if_pos l1,iv]
  by_cases closed : hi<lo
  · rw [if_pos ((PackingLine.closedExact lo hi).2 closed)]
    apply PackingExecution.empty valid
    rintro ⟨x,hx⟩
    have g:=valid.2.2.2.2.2.2;dsimp only [ite_true] at g
    have at0:=g.2.2.2.2.1 x hx 0;omega
  · have openIv : PackingLine.closed (word lo,word hi)≠true :=fun f=>closed ((PackingLine.closedExact lo hi).1 f)
    rw [if_neg openIv,proj]
    by_cases nz : a≠0
    · rw [if_pos ((PackingLocalCut.nonzeroExact a).2 nz)]
      let yes:=decide (0<a 0)
      let next : Task N:=⟨1,b,j+1,F,A,c,lower yes lo hi,upper yes lo hi⟩
      have sign : intervalFlag (PackingNativeMatrices.vec a)=yes :=by
        change rawLess (wzero,(List.ofFn (fun i=>word (a i))).headD wzero)=yes
        rw [show (List.ofFn (fun i=>word (a i))).headD wzero=word (a 0) by simp [List.ofFn_succ]]
        exact reprLT (reprWord 0) (reprWord (a 0))
      have eq : lineNode s=encoded next :=by
        unfold lineNode;rw [proj,sign,iv,PackingLine.splitExact]
        by_cases h : 0<a 0 <;> simp [next,yes,h,lower,upper,advance,encoded,make,t,s]
      rw [eq];apply one valid (preserved F A c lo hi Q valid (by omega) a nz cuts) Iff.rfl rfl rfl
    · rw [if_neg (fun f=>nz ((PackingLocalCut.nonzeroExact a).1 f))]
      exact PackingExecution.empty valid (zeroImpossible t Q _ u cuts (not_ne_iff.mp (fun h=>nz ((nzNormal _).2 h))))
end PackingLineTransition
end

end

section
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs PackingSearch
open PackingNativeInverse PackingStoredShape PackingNativeMatrices PackingActions PackingExecution
open EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidPrecision EllipsoidIteration
noncomputable section
namespace PackingWideCut
set_option maxHeartbeats 700000
theorem step {N n b0 b j : ℕ} (hn : 2≤n) (F : Frame N n) (A : MatQ n) (c : Fin n→ℚ) (lo hi : ℤ) (Q : Set (Fin N→ℝ))
    (r : Result) (u : Fin N→ℚ) (rest : List Bool) (p : Fin n→ℤ)
    (valid : Valid b0 Q (⟨n,b,j,F,A,c,lo,hi⟩ : Task N))
    (neg : r.1.1=false) (loc : localPoint (encoded (⟨n,b,j,F,A,c,lo,hi⟩ : Task N),r)=PackingNativeMatrices.vec (liftVec p))
    (near : (Cast.realVector c-zCast p) ⬝ᵥ ((realShape A)⁻¹ *ᵥ (Cast.realVector c-zCast p)) ≤ (stepAccuracy n:ℝ)^2)
    (det : 1≤Real.sqrt (realShape A).det)
    (cuts : ∀x∈preimage F.columns F.origin Q,Cast.realVector (PackingLocalCut.integralNormal (projected F.columns u)) ⬝ᵥ
      (x-Cast.realVector (liftVec p))<0) :
    let t : Task N:=⟨n,b,j,F,A,c,lo,hi⟩
    Reduction b0 Q t (replace ((encoded t,r),false::(encVec u++rest))) :=by
  let t : Task N:=⟨n,b,j,F,A,c,lo,hi⟩
  let s:=((encoded t,r),false::(encVec u++rest))
  let a:=PackingLocalCut.integralNormal (projected F.columns u)
  have proj : pulled s=PackingNativeMatrices.vec a :=pulledExact t r u rest
  have flag : line s.1.1≠true :=by change decide (n=1)≠true;simp [show n≠1 by omega]
  change Reduction b0 Q t (replace s)
  rw [replace,if_neg flag,show s.1.2.1.1=false from neg,if_neg (by decide : false≠true),proj]
  by_cases zn : projected F.columns u=0
  · have z : ¬a≠0 :=fun f=>((nzNormal _).1 f) zn
    rw [if_neg (fun h=>z ((PackingLocalCut.nonzeroExact a).1 h))]
    exact PackingExecution.empty valid (zeroImpossible t Q p u cuts zn)
  · have nz : a≠0 :=(nzNormal _).2 zn
    rw [if_pos ((PackingLocalCut.nonzeroExact a).2 nz)]
    obtain ⟨k,cap,nb,bb,d,fs,g⟩:=valid
    change (if n=1 then _ else _) at g
    rw [if_neg (by omega : n≠1)] at g
    obtain ⟨st,clock,vol,kept,elo,ehi⟩:=g
    let M:=((1+stepAccuracy n)^2) • A
    let D:=gridDenominator (2*j+2) (2*n+4) n
    let S:=roundedStepShape n M a D (stepAccuracy n)
    let w:=roundedCenter n M a (liftVec p) D
    let next : Task N:=⟨n,b,j+1,F,S,w,lo,hi⟩
    have actual : cutNode s=encoded next :=by
      unfold cutNode;rw [proj,show localPoint s.1=_ from loc]
      change advance (encoded t,PackingNodeUpdate.update ((n,j),rectangle A,PackingNativeMatrices.vec a,PackingNativeMatrices.vec (liftVec p)),_)=encoded next
      rw [PackingNodeUpdate.exactUpdate hn j A a (liftVec p) st.pd nz]
      rfl
    rw [actual]
    have new:=storedNext hn A c (liftVec p) a st (PackingLocalCut.length_normal _ zn) (by rwa [PackingExecution.castPoint])
    have budget:=PackingInitialBall.advancePermitted A clock vol det
    have good : Valid b0 Q next :=by
      refine ⟨k,cap,nb,bb,d,fs,?_⟩
      change (if n=1 then _ else _)
      rw [if_neg (by omega : n≠1)]
      refine ⟨new.1,budget,?_,fun z hz=>new.2.1 _ (kept z hz) (cuts _ hz).le,elo,ehi⟩
      change Real.sqrt (realShape S).det≤PackingInitialBall.remaining n (4*b) (j+1)
      rw [PackingInitialBall.next]
      exact new.2.2.trans (mul_le_mul_of_nonneg_left vol (Real.exp_pos _).le)
    exact one ⟨k,cap,nb,bb,d,fs,by change (if n=1 then _ else _);rw [if_neg (by omega : n≠1)];exact ⟨st,clock,vol,kept,elo,ehi⟩⟩ good Iff.rfl rfl rfl
end PackingWideCut
end

end

section
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs PackingSearch
open PackingNativeInverse PackingStoredShape PackingNativeMatrices PackingActions PackingExecution PackingNodeChoice PackingFlatMachine
open EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidIteration
noncomputable section
namespace PackingDecision
set_option maxHeartbeats 900000
def response {k : ℕ} (flag : Bool) (U V : ZMat (k+1)) (c : Fin (k+1)→ℚ) : PackingActions.Result :=
  ((flag,PackingNativeMatrices.vec (liftVec (candidate U V c)),word (⌊coordinate V c (Fin.last k)⌋:ℤ)),rectangle (lift U),rectangle (lift V))
def resultWire : PackingWire.Wire PackingActions.Result :=
  PackingWire.pair (PackingWire.pair PackingWire.flag (PackingWire.pair PackingWire.vector PackingWire.scalar)) (PackingWire.pair PackingWire.matrix PackingWire.matrix)
theorem resultGood {k : ℕ} (flag : Bool) (U V : ZMat (k+1)) (c : Fin (k+1)→ℚ) :
    PackingWire.Good resultWire (response flag U V c) :=by
  apply PackingWire.pairOK
  · apply PackingWire.pairOK (x:=flag)
    · rfl
    · exact PackingWire.pairOK _ _ (PackingWire.vectorOK _) (PackingWire.scalarOK _)
  · exact PackingWire.pairOK _ _ (PackingWire.matrixOK _) (PackingWire.matrixOK _)
def contextWire :=PackingWire.pair nodeWire resultWire
structure Ready {N : ℕ} (b0 : ℕ) (Q : Set (Fin N→ℝ)) (t : Task N) (r : PackingActions.Result) : Prop where
  wire : PackingWire.Good resultWire r
  data : ∃ z : Fin t.k→ℤ,localPoint (encoded t,r)=PackingNativeMatrices.vec (liftVec z) ∧
    ∀ (u : Fin N→ℚ) (α : ℚ), (∀x∈Q,∑ i,(u i:ℝ)*x i≤(α:ℝ)) →
      (α:ℝ)<∑ i,(u i:ℝ)*((liftVec (global t z) i:ℚ):ℝ) →
      Reduction b0 Q t (replace ((encoded t,r),false::(encVec u++ExponomialAssortment.FPTAS.encodeRat α)))
theorem split {N k b j b0 : ℕ} (F : Frame N (k+1)) (A : MatQ (k+1)) (c : Fin (k+1)→ℚ) (lo hi : ℤ) (Q : Set (Fin N→ℝ))
    (h : 1≤k) (box : ∀x∈Q,∀i,|x i|≤(2:ℝ)^b0) (valid : Valid b0 Q (⟨k+1,b,j,F,A,c,lo,hi⟩ : Task N))
    (U V : ZMat (k+1)) (uv : U*V=1) (vu : V*U=1)
    (aU : Height (PackingPhysicalBranch.levelBudget (k+1) (height (4*b) j (k+1))) (lift U))
    (aV : Height (PackingPhysicalBranch.levelBudget (k+1) (height (4*b) j (k+1))) (lift V))
    (loc : ∀ z : Fin (k+1)→ℤ,inside A c (zCast (U *ᵥ z)) →
      z (Fin.last k)∈Icc (⌊coordinate V c (Fin.last k)⌋-(width (k+1):ℤ)) (⌊coordinate V c (Fin.last k)⌋+(width (k+1):ℤ))) (ans : List Bool) :
    let t : Task N:=⟨k+1,b,j,F,A,c,lo,hi⟩
    Reduction b0 Q t (replace ((encoded t,response true U V c),ans)) :=by
  let t : Task N:=⟨k+1,b,j,F,A,c,lo,hi⟩
  let H:=width N
  let val:=⌊coordinate V c (Fin.last k)⌋
  let ls:=PackingSlabs.layers b F U V vu val
  have fl : line (encoded t)≠true :=by change decide (k+1=1)≠true;intro e;have q : k+1=1:=of_decide_eq_true e;omega
  have nodes : replace ((encoded t,response true U V c),ans)=ls.map encoded :=by
    rw [replace,if_neg fl];change (if true=true then _ else _)=_;rw [if_pos rfl]
    exact PackingSlabs.produced .. 
  have g:=valid.2.2.2.2.2.2
  change (if k+1=1 then _ else _) at g;rw [if_neg (by omega : k+1≠1)] at g
  have eq:=PackingSlabs.location (b:=b) (j:=j) F A c lo hi Q U V vu uv val valid.2.1 (fun z hz=>loc z (g.2.2.2.1 _ hz))
  refine ⟨ls,nodes,PackingSlabs.preserve F A c lo hi Q box h valid U V vu aU aV,eq,?_⟩
  let G:=PackingClock.fuel N b0
  let cost:=PackingClock.Wt G H k 0
  have times (xs : List ℕ) : (xs.map (fun _=>cost)).sum=xs.length*cost :=by induction xs with | nil=>simp | cons v vs ih=>simp [ih,Nat.add_mul,Nat.add_comm]
  have tot : total b0 ls=degree H*cost :=by
    change (((List.range (degree H)).map _).map (weight b0)).sum=_
    rw [List.map_map];exact (times (List.range (degree H))).trans (by rw [List.length_range])
  rw [tot];exact PackingClock.split (k:=k) (young valid)
abbrev Algorithm:=Ell→PackingActions.Result
def Spec (F : Algorithm) (time : Ell→ℕ) (P : Polynomial ℕ) :=
  ∀ (k s : ℕ) (A : MatQ (k+1)) (c : Fin (k+1)→ℚ),(realShape A).PosDef → Height s A → (∀i,Fits s (c i)) →
    ∃ (U V : ZMat (k+1)) (flag : Bool), U*V=1 ∧ V*U=1 ∧
      Height (PackingPhysicalBranch.levelBudget (k+1) s) (lift U) ∧ Height (PackingPhysicalBranch.levelBudget (k+1) s) (lift V) ∧
      F (rectangle A,PackingNativeMatrices.vec c)=response flag U V c ∧
      time (rectangle A,PackingNativeMatrices.vec c) ≤ P.eval (PackingPhysicalBranch.levelBudget (k+1) s) ∧
      (if flag then ∀ z : Fin (k+1)→ℤ,inside A c (zCast (U *ᵥ z)) →
         z (Fin.last k)∈Icc (⌊coordinate V c (Fin.last k)⌋-(width (k+1):ℤ)) (⌊coordinate V c (Fin.last k)⌋+(width (k+1):ℤ))
       else let p:=zCast (candidate U V c)
            (Cast.realVector c-p) ⬝ᵥ ((realShape A)⁻¹ *ᵥ (Cast.realVector c-p)) ≤ (stepAccuracy (k+1):ℝ)^2 ∧ 1≤Real.sqrt (realShape A).det)
theorem available : ∃ (F : Algorithm) (R : OAI.ThreeMachine.StackCompiler.Realizer F) (P : Polynomial ℕ),Spec F R.time P :=
  IntegerLattice.binary_ellipsoid_branch
theorem ready {alg : Algorithm} {time : Ell→ℕ} {P : Polynomial ℕ} (spec : Spec alg time P)
    {N b0 : ℕ} (Q : Set (Fin N→ℝ)) (box : ∀x∈Q,∀i,|x i|≤(2:ℝ)^b0) (t : Task N) (valid : Valid b0 Q t) :
    Ready b0 Q t (alg (encoded t).2.2.1) :=by
  obtain ⟨k,b,j,F,A,c,lo,hi⟩:=t
  cases k with
  | zero=>have h : 1≤0 :=valid.1;omega
  | succ k=>
    let t : Task N:=⟨k+1,b,j,F,A,c,lo,hi⟩
    have st:=stored valid
    obtain ⟨U,V,flag,uv,vu,hu,hv,val,clk,action⟩:=spec k _ A c st.pd st.shapeBits st.centerBits
    change Ready b0 Q t (alg (rectangle A,PackingNativeMatrices.vec c))
    rw [val];refine ⟨resultGood ..,?_⟩
    cases k with
    | zero=>
      let p:=fun _ : Fin 1=>PackingLine.mid lo hi
      have pt : localPoint (encoded t,response flag U V c)=PackingNativeMatrices.vec (liftVec p) :=PackingLine.pointExact lo hi
      refine ⟨p,pt,?_⟩;intro u α v h
      exact PackingLineTransition.step F A c lo hi Q _ u _ valid (strict t Q p u α v h)
    | succ k=>
      let p:=candidate U V c
      have pt : localPoint (encoded t,response flag U V c)=PackingNativeMatrices.vec (liftVec p) :=by
        unfold localPoint;rw [if_neg (by change decide (k+1+1=1)≠true;intro e;have q : k+1+1=1:=of_decide_eq_true e;omega : line (encoded t)≠true)];rfl
      refine ⟨p,pt,?_⟩;intro u α v h
      cases flag with
      | false=>exact PackingWideCut.step (by omega) F A c lo hi Q _ u _ p valid rfl pt action.1 action.2 (strict t Q p u α v h)
      | true=>
        have ag : age t=j :=by simp [age,t]
        change Height (PackingPhysicalBranch.levelBudget _ (height (4*b) (age t) _)) (lift U) at hu
        change Height (PackingPhysicalBranch.levelBudget _ (height (4*b) (age t) _)) (lift V) at hv
        rw [ag] at hu hv
        exact split F A c lo hi Q (by omega) box valid U V uv vu hu hv action _
end PackingDecision
end

end

section
open OAI.ThreeMachine.StackCompiler OAI.ThreeMachine.StackCompiler.Tree PackingUniformClock
noncomputable section
namespace PackingRegisterSize
theorem written {V : Type} [DecidableEq V] {p : Code V} {s t : V→Data} {n : ℕ} (ev : Eval p s t n) :
    ∀ i,(t i).size ≤ (s i).size+n :=by
  induction ev with
  | skip s=>intro i;omega
  | nil dst s=>
    intro i;by_cases h : i=dst <;> simp [h,Function.update_of_ne,Data.size_nil] <;> omega
  | pair dst a b s=>
    intro i;by_cases h : i=dst
    · subst i;simp only [Function.update_self,Data.size_pair];omega
    · rw [Function.update_of_ne h];omega
  | select head dst src s=>
    intro i;by_cases h : i=dst
    · subst i;rw [Function.update_self]
      have bound : (if head then (s src).head else (s src).tail).size ≤ (s src).size :=by
        cases head <;> cases s src <;> simp [Data.head,Data.tail,Data.size] <;> omega
      omega
    · rw [Function.update_of_ne h];omega
  | copy dst src s=>
    intro i;by_cases h:i=dst
    · subst i;rw [Function.update_self];omega
    · rw [Function.update_of_ne h];omega
  | seq h k ih ih'=>intro i;have a:=ih i;have b:=ih' i;omega
  | branch_true cond h ih=>intro i;have a:=ih i;omega
  | branch_false cond h ih=>intro i;have a:=ih i;omega
  | loop_stop cond=>intro i;omega
  | loop_step cond h k ih ih'=>intro i;have a:=ih i;have b:=ih' i;omega
theorem output {α β : Type} [Coding α] [Coding β] {f : α→β} (R : Realizer f) (x : α) :
    volume (f x) ≤ 1+R.time x :=by
  obtain ⟨n,nb,ev⟩:=R.routine.correct (enc x)
  have h:=written ev R.routine.output
  simp only [finish,start,Function.update_self,Function.update_of_ne R.routine.distinct.symm,zeroStore,Data.size_nil] at h
  rw [R.correct] at h
  exact h.trans (Nat.add_le_add_left nb _)
theorem runs {α β ι : Type} [Coding α] [Coding β] {f : α→β} (R : Realizer f) (x : ι→α) (L : ι→ℕ)
    (time : Bound L fun i=>R.time (x i)) : Runs R x L :=
  ⟨time,((Bound.const L 1).add time).of_le fun i=>output R (x i)⟩
end PackingRegisterSize
end

end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingBranchTape PackingFrameTape PackingJobs
open PackingUniformClock HMBinPacking
noncomputable section
namespace PackingInput
set_option maxHeartbeats 700000
abbrev W:=List Bool
abbrev en:=ExponomialAssortment.FPTAS.encodeNat
abbrev er:=ExponomialAssortment.FPTAS.encodeRat
def input (n : ℕ) (T : ℚ) (σ : ℕ) :=en n++er T++en σ
def rootBudget (n : ℕ) (w : W) :=n+w.length+3
theorem natLength (n : ℕ) : (en n).length=2*n.size+1 :=by
  simp [en,ExponomialAssortment.FPTAS.encodeNat,Nat.size_eq_bits_len];omega
theorem ratLength (T : ℚ) : (er T).length=2*T.num.natAbs.size+2*T.den.size+3 :=by
  simp [er,ExponomialAssortment.FPTAS.encodeRat,ExponomialAssortment.FPTAS.encodeInt,show ExponomialAssortment.FPTAS.encodeNat=en from rfl,natLength];omega
theorem rootSize (n : ℕ) (T : ℚ) (σ : ℕ) (given : n+HMBinPacking.enc T ≤ σ) :
    n ≤ rootBudget n (input n T σ) ∧ rootBudget n (input n T σ) ≤ 16*(σ+1) ∧
      (T:ℝ) ≤ (2:ℝ)^(rootBudget n (input n T σ)) :=by
  let b:=rootBudget n (input n T σ)
  have lel : (er T).length≤b :=by simp only [b,rootBudget,input,List.length_append];omega
  have szN : n.size ≤ n :=Nat.size_le.mpr Nat.lt_two_pow_self
  have szσ : σ.size ≤ σ :=Nat.size_le.mpr Nat.lt_two_pow_self
  have ns:=(natLength n);have ss:=natLength σ
  have vs:=ratLength T
  have num : T.num.natAbs.size≤b :=by change (er T).length=_ at vs;omega
  have den : T.den.size≤b :=by change (er T).length=_ at vs;omega
  have ht:=PackingLayerSize.absFits (q:=T) (b:=b) ⟨(Nat.size_le.mp num).le,(Nat.size_le.mp den).le⟩
  refine ⟨by unfold rootBudget;omega,?_,(le_abs_self _).trans ht⟩
  change n+(en n++er T++en σ).length+3≤16*(σ+1)
  simp only [List.length_append]
  change n+(er T).length≤σ at given
  change (en n).length=_ at ns;change (en σ).length=_ at ss;omega
def ordinary :=fun w : W=>(readUnboundedNatural w).1
def dimR : Realizer ordinary :=readUnboundedNaturalRealizer.comp Realizer.fst
theorem dimExact (n : ℕ) (T : ℚ) (σ : ℕ) : ordinary (input n T σ)=n :=by
  unfold ordinary input en;rw [List.append_assoc,←natEq,readUnboundedNatural_encoded]
def exponent (n : ℕ) :=3*n+4
def expP : Fast exponent :=((constP 3).times idP).plus (constP 4)
def widthWord (n : ℕ) :=powerTwoWord (exponent n)
def widthP : Fast widthWord :=expP.thenP (⟨powerTwoWordRealizer,PackingBranchTape.powerTwoWord_polynomial⟩ : Fast powerTwoWord)
def term (n : ℕ) :=value (widthWord n)
def termR : Realizer term :=widthP.machine.comp valueRealizer
def fanout (n : ℕ) :=n*term n
def fanR : Realizer fanout :=((Realizer.id (α:=ℕ)).pair termR).comp (⟨naturalProductRealizer,naturalProduct_polynomial⟩ : Fast (fun p : ℕ×ℕ=>p.1*p.2)).machine
theorem sizeTerm (n : ℕ) : term n=2^(3*n+4) :=PackingBranchTape.powerTwoWord_value _
theorem fanExact (n : ℕ) : fanout n=PackingNodeChoice.width n :=by unfold fanout PackingNodeChoice.width;rw [sizeTerm]
def idFrame (n : ℕ) : FrameCode :=let M:=PackingNodeUpdate.diagonal (n,word 1);(M,M,PackingNodeUpdate.zeroVector n)
def idFrameP : Fast idFrame :=by
  let m:=(idP.pairP (constP (word 1))).thenP PackingNodeUpdate.diagonalP
  exact m.pairP (m.pairP PackingNodeUpdate.zeroP)
theorem idExact (n : ℕ) : idFrame n=code (PackingAffineSlice.identity n) :=by
  unfold idFrame;rw [PackingNodeUpdate.diagonalExact,PackingNodeUpdate.zeroExact,one_smul]
  simp [code,PackingAffineSlice.identity,lift,liftVec,Matrix.one_apply]
def finish (s : (ℕ×ℕ)×ℕ) :=start ((s.1.1,s.1.2,s.2),idFrame s.1.1)
def finishP : Fast finish :=((fstP.thenP fstP).pairP ((fstP.thenP sndP).pairP sndP) |>.pairP ((fstP.thenP fstP).thenP idFrameP)).thenP startP
def seed (s : ℕ×W) :=(s.1,rootBudget s.1 s.2)
def seedP : Fast seed :=fstP.pairP ((fstP.plus (sndP.thenP listSize)).plus (constP 3))
def bootstrap (w : W) :=finish (seed (ordinary w,w),fanout (ordinary w))
def prepareR : Realizer (fun w=>seed (ordinary w,w)) :=(dimR.pair (Realizer.id (α:=W))).comp seedP.machine
def machine : Realizer bootstrap :=(prepareR.comp ((Realizer.id (α:=ℕ×ℕ)).pair (Realizer.fst.comp fanR))).comp finishP.machine
theorem exactStart (n : ℕ) (T : ℚ) (σ : ℕ) :
    bootstrap (input n T σ)=PackingSearch.encoded (PackingSearch.initial (rootBudget n (input n T σ)) (PackingAffineSlice.identity n)) :=by
  unfold bootstrap;rw [dimExact,fanExact];unfold finish seed;rw [idExact];exact PackingSearch.initialCode _ _
theorem expanded {α β ι : Type} [Coding α] [Coding β] {f : α→β} {R : Realizer f} {m : α→ℕ} (bound : Expanded R m)
    {L : ι→ℕ} (x : ι→α) (size : Bound L (fun i=>volume (x i))) (value : Bound L (fun i=>m (x i))) : Runs R x L :=by
  obtain ⟨C,e,_,all⟩:=bound
  have cap:=(Bound.const L C).mul (((size.add value).add (Bound.const L 1)).pow e)
  exact ⟨cap.of_le (fun i=>(all (x i)).1),cap.of_le (fun i=>(all (x i)).2)⟩
theorem cost {ι : Type} (L n : ι→ℕ) (T : ι→ℚ) (σ : ι→ℕ)
    (v : Bound L (fun i=>volume (input (n i) (T i) (σ i)))) (nb : Bound L n) (fan : Bound L (fun i=>PackingNodeChoice.width (n i))) (nn : ∀ i,0<n i) :
    Runs machine (fun i=>input (n i) (T i) (σ i)) L :=by
  let w:=fun i=>input (n i) (T i) (σ i)
  have q (i : ι) : value (readWord (w i)).1=n i :=dimExact .. 
  have r:=expanded readUnboundedNatural_expanded w v (nb.of_le (fun i=>(q i).le))
  have dim:=r.comp (Runs.poly (linear_polynomial linear_fst) _ L r.2)
  have both:=dim.pair v (Runs.poly (linear_polynomial linear_id) _ L v)
  have pre:=both.comp (Runs.poly seedP.ok _ L both.2)
  have projection:=Runs.poly (linear_polynomial (linear_fst (α:=ℕ) (β:=ℕ))) _ L pre.2
  let x : ι→ℕ:=fun i=>(seed (ordinary (w i),w i)).1
  have xd (i : ι) : x i=n i :=dimExact (n i) (T i) (σ i)
  have pv:=Runs.poly widthP.ok x L projection.2
  have vterm : Bound L (fun i=>value (widthWord (x i))) :=fan.of_le (fun i=>by
    change term (x i) ≤ PackingNodeChoice.width (n i);rw [xd,sizeTerm];apply Nat.le_mul_of_pos_left;exact nn i)
  have t:=pv.comp (expanded value_expanded _ pv.2 vterm)
  have both2:=(Runs.poly (linear_polynomial linear_id) x L projection.2).pair projection.2 t
  have fr:=both2.comp (Runs.poly naturalProduct_polynomial _ L both2.2)
  have together:=(Runs.poly (linear_polynomial linear_id) _ L pre.2).pair pre.2 (projection.comp fr)
  exact (pre.comp together).comp (Runs.poly finishP.ok _ L together.2)
end PackingInput
end

end

section
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs PackingSearch
open PackingNativeInverse PackingNativeMetric PackingStoredShape PackingNativeMatrices PackingFlatMachine PackingUniformClock PackingExecution
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding
noncomputable section
namespace PackingComplexity
set_option maxHeartbeats 850000
structure World (e : ℕ) where
  n : ℕ
  T : ℚ
  σ : ℕ
  nn : 1≤n
  large : n+HMBinPacking.enc T ≤ σ
  Q : Set (Fin n→ℝ)
  box : ∀x∈Q,∀i,|x i| ≤ (T:ℝ)
  O : List Bool→List Bool
  oracle : ∀ y : Fin n→ℚ,IsSepAnswer Q y (O (encVec y)) ∧ (O (encVec y)).length≤(σ+(encVec y).length)^e
variable {e : ℕ}
def startWord (I : World e) :=PackingInput.input I.n I.T I.σ
def b0 (I : World e) :=PackingInput.rootBudget I.n (startWord I)
def B (I : World e) :=PackingClock.base I.n I.σ
def maximum (I : World e) :=PackingClock.fuel I.n (b0 I)*(degree (PackingNodeChoice.width I.n)+1)^I.n
def root (I : World e) :=PackingSearch.initial (b0 I) (PackingAffineSlice.identity I.n)
def fitsBox (I : World e) : ∀x∈I.Q,∀i,|x i| ≤ (2:ℝ)^(b0 I) :=fun x hx i=>(I.box x hx i).trans (PackingInput.rootSize I.n I.T I.σ I.large).2.2
theorem rootValid (I : World e) : Valid (b0 I) I.Q (root I) :=by
  apply newValid _ I.nn le_rfl (PackingInput.rootSize I.n I.T I.σ I.large).1 le_rfl _ (PackingLayerSize.initialBits ..) I.Q (fitsBox I)
  simp [allowance]
theorem rootPossible (I : World e) : possible I.Q (root I) ↔ ∃ x : Fin I.n→ℤ,zCast x∈I.Q :=by
  have eq (z : Fin I.n→ℤ) : zCast z∈preimage (identity I.n).columns (identity I.n).origin I.Q ↔ zCast z∈I.Q :=by
    change (PackingAffineSlice.evaluate (1 : Matrix (Fin I.n) (Fin I.n) ℤ) 0 (zCast z))∈I.Q ↔ _
    have g : PackingAffineSlice.evaluate (1 : Matrix (Fin I.n) (Fin I.n) ℤ) 0 (zCast z)=zCast z :=by
      ext i;simp [PackingAffineSlice.evaluate,Matrix.one_apply]
    rw [g]
  exact exists_congr (fun x=>eq x)
theorem rootWeight (I : World e) : weight (b0 I) (root I)=maximum I :=Nat.sub_zero _
def worldBounds {ι : Type} (I : ι→World e) :=
  PackingClock.parameters (fun i=>(I i).n) (fun i=>(I i).σ) (fun i=>b0 (I i)) (fun i=>(I i).nn)
    (fun i=>(I i).nn.trans (Nat.le_add_right _ _ |>.trans (I i).large)) (fun i=>(PackingInput.rootSize _ _ _ (I i).large).2.1)
theorem maxClock {ι : Type} (I : ι→World e) : Bound (fun i=>B (I i)) (fun i=>maximum (I i)) :=
  (worldBounds I).2.2.2.2.2.1.mul (worldBounds I).2.2.2.2.2.2.1
theorem pairVol {ι α β : Type} [Coding α] [Coding β] {x : ι→α} {y : ι→β} {L : ι→ℕ}
    (a : Bound L fun i=>volume (x i)) (b : Bound L fun i=>volume (y i)) : Bound L fun i=>volume (x i,y i) :=
  ((a.add b).add (Bound.const L 1)).of_le fun i=>by rw [volume_pair]
theorem natVol {ι : Type} {n L : ι→ℕ} (a : Bound L n) : Bound L fun i=>volume (n i) :=
  (((Bound.const L 2).mul a).add (Bound.const L 1)).of_le fun i=>by rw [volume_nat]
theorem wordVol {ι : Type} {x : ι→ℚ} {s L : ι→ℕ} (h : ∀ i,Fits (s i) (x i)) (sb : Bound L s) :
    Bound L fun i=>volume (word (x i)) :=
  ((Bound.const L 16).mul (sb.add (Bound.const L 2))).of_le fun i=>wordVolume (h i)
theorem rectangular {ι : Type} {m n d s L : ι→ℕ} (A : ∀ i,Matrix (Fin (m i)) (Fin (n i)) ℚ) (h : ∀ i,Height (s i) (A i))
    (mm : ∀ i,m i≤d i) (nn : ∀ i,n i≤d i) (db : Bound L d) (sb : Bound L s) : Bound L fun i=>volume (rectangle (A i)) :=by
  apply ((db.mul ((db.mul (((Bound.const L 16).mul (sb.add (Bound.const L 2))).add (Bound.const L 1))).add (Bound.const L 2))).add (Bound.const L 1)).of_le
  intro i;apply rowsVolume
  refine ⟨by simpa only [rectangle,List.length_ofFn] using mm i,?_⟩
  intro row hr;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hr
  refine ⟨by simpa only [List.length_ofFn] using nn i,?_⟩
  intro c hc;obtain ⟨l,rfl⟩:=List.mem_ofFn.mp hc;exact ⟨_,rfl,h i j l⟩
def precision {N : ℕ} (t : Task N) :=height (4*t.b) (age t) t.k
theorem endpoints {N b0 : ℕ} {Q : Set (Fin N→ℝ)} {t : Task N} (v : Valid b0 Q t) :
    Fits (4*t.b+t.j+1) (t.lo:ℚ) ∧ Fits (4*t.b+t.j+1) (t.hi:ℚ) :=by
  have g:=v.2.2.2.2.2.2
  have p : (2:ℤ)^(4*t.b)+t.j ≤ (2:ℤ)^(4*t.b+t.j+1) :=by
    have pow1 : (1:ℤ) ≤ (2:ℤ)^(4*t.b) :=one_le_pow₀ (by norm_num)
    have le : (t.j:ℤ) ≤ (2:ℤ)^t.j :=by exact_mod_cast (Nat.lt_two_pow_self (n:=t.j)).le
    rw [pow_add,pow_add];norm_num;nlinarith only [pow1,le,(one_le_pow₀ (by norm_num : (1:ℤ)≤2) : (1:ℤ)≤2^t.j),mul_nonneg (sub_nonneg.mpr pow1) (sub_nonneg.mpr ((one_le_pow₀ (by norm_num : (1:ℤ)≤2) : (1:ℤ)≤2^t.j)))]
  constructor <;> apply PackingLayerSize.integerFits
  all_goals
    apply le_trans _ p
    by_cases h : t.k=1
    · rw [if_pos h] at g;first | exact g.2.2.2.2.2.1 | exact g.2.2.2.2.2.2
    · rw [if_neg h] at g;first | rw [g.2.2.2.2.1,abs_neg,abs_of_nonneg (by positivity)];omega | rw [g.2.2.2.2.2,abs_of_nonneg (by positivity)];omega
theorem sizes {ι : Type} (I : ι→World e) (t : ∀i,Task (I i).n) (v : ∀i,Valid (b0 (I i)) (I i).Q (t i)) :
    let L:=fun i=>B (I i)
    Bound L (fun i=>precision (t i)) ∧ Bound L (fun i=>PackingPhysicalBranch.levelBudget (t i).k (precision (t i))) ∧ Bound L (fun i=>volume (encoded (t i))) :=by
  let L:=fun i=>B (I i)
  let h:=worldBounds I
  have nb:=h.1
  have kb : Bound L (fun i=>(t i).k) :=nb.of_le fun i=>(v i).2.1
  have bb : Bound L (fun i=>(t i).b) :=h.2.2.2.2.1.of_le fun i=>PackingClock.maxBound (I i).nn (v i).2.2.2.2.1
  have jb : Bound L (fun i=>(t i).j) :=h.2.2.2.2.2.1.of_le fun i=>(young (v i)).le
  have ageB : Bound L (fun i=>age (t i)) :=jb.of_le fun i=>by unfold age;split <;> omega
  let d:=Bound.const L
  have four:= (d 4).mul bb
  have prec : Bound L fun i=>precision (t i) :=((((d 4).mul four).add ((d 12).mul ageB)).add ((d 8).mul kb)).add (d 32)
  have big:=h.2.2.2.2.2.2.2.of_le (s:=fun i=>2^(20*((t i).k+2))) (fun i=>Nat.pow_le_pow_right (by decide) (by have q:=(v i).2.1;omega))
  have code:=pairVol (natVol kb) (pairVol (natVol bb) (pairVol (natVol jb) (natVol h.2.2.2.1)))
  have f1:=rectangular (fun i=>lift (t i).F.columns) (fun i=>(v i).2.2.2.2.2.1.1) (fun _=>le_rfl) (fun i=>(v i).2.1) nb bb
  have f2:=rectangular (fun i=>lift (t i).F.inverseRows) (fun i=>(v i).2.2.2.2.2.1.2.1) (fun i=>(v i).2.1) (fun _=>le_rfl) nb bb
  have f3:=PackingPhysicalBranch.vecVolume (fun i=>liftVec (t i).F.origin) (fun i=>(v i).2.2.2.2.2.1.2.2) nb bb
  have sh:=PackingLatticeClock.rectVolume (fun i=>(t i).A) (fun i=>(stored (v i)).shapeBits) kb prec
  have ce:=PackingPhysicalBranch.vecVolume (fun i=>(t i).c) (fun i=>(stored (v i)).centerBits) kb prec
  have ends:=(four.add jb).add (d 1)
  have left:=wordVol (fun i=>(endpoints (v i)).1) ends
  have right:=wordVol (fun i=>(endpoints (v i)).2) ends
  exact ⟨prec,big.mul (prec.add (d 1)),pairVol code (pairVol (pairVol f1 (pairVol f2 f3)) (pairVol (pairVol sh ce) (pairVol left right)))⟩
end PackingComplexity
end

end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingJobs PackingActions PackingDecision PackingUniformClock PackingComplexity
noncomputable section
namespace PackingDriver
set_option maxHeartbeats 850000
abbrev W:=List Bool
abbrev Packet:=W×W
abbrev Reply:=Bool×W
abbrev Selection:=Reply×(Node×W)
def saved (z : Context×W) :=true::PackingWire.join (contextWire.put z.1,z.2)
def savedP : Fast saved :=(PackingWire.joinWith (fstP.thenP contextWire.writer) sndP).pushBit true
def resume (s : W) : Context×W :=let p:=readWord s.tail;(contextWire.get p.1,p.2)
def resumeP : Fast resume :=(tailP.thenP PackingWire.splitP).thenP ((fstP.thenP contextWire.reader).pairP sndP)
theorem recover (x : Context) (r : W) (hx : PackingWire.Good contextWire x) : resume (saved (x,r))=(x,r) :=by
  simp only [resume,saved,List.tail_cons,PackingWire.splitJoin,hx]
def incoming (p : Packet) :=(resume p.1,p.2)
def incomingP : Fast incoming :=(fstP.thenP resumeP).pairP sndP
abbrev Message:=(Context×W)×W
def accept (p : Message) : Reply :=(true,true::integers (globalPoint p.1.1))
def acceptP : Fast accept :=(constP true).pairP (((fstP.thenP fstP).thenP globalP |>.thenP integerP).pushBit true)
def retry (p : Message) : Reply :=(false,stack (replace (p.1.1,p.2))++p.1.2)
def retryP : Fast retry :=(constP false).pairP (((((fstP.thenP fstP).pairP sndP).thenP replaceP).thenP stackP).join (fstP.thenP sndP))
def react (p : Message) :=if p.2.headD false then accept p else retry p
def reactP : Fast react :=branchP (sndP.thenP PackingWire.flag.reader) acceptP retryP
def arrival (p : Node×Packet) : Reply :=
  if p.2.1.isEmpty then (false,stack [p.1]) else react (incoming p.2)
def arrivalP : Fast arrival :=
  branchP (sndP.thenP PackingPolarBits.flagP) ((constP false).pairP ((fstP.thenP PackingActions.wrap).thenP stackP)) (sndP.thenP incomingP |>.thenP reactP)
def dummy : Node:=make 0 0 0 0 ([],[],[]) ([],[]) (wzero,wzero)
def done (out : W) : Selection :=((true,out),dummy,[])
def doneP : Fast done :=((constP true).pairP idP).pairP ((constP dummy).pairP (constP []))
def pop (w : W) : Selection :=let p:=readWord w;((false,[]),nodeWire.get p.1,p.2)
def popP : Fast pop :=(constP (false,([]:W))).pairP (PackingWire.splitP.thenP ((fstP.thenP nodeWire.reader).pairP sndP))
def fromStack (w : W) :=if w.isEmpty then done [false] else pop w
def fromStackP : Fast fromStack :=
  branchP ((idP.pairP (constP ([]:W))).thenP PackingPolarBits.flagP) (constP (done [false])) popP
def select (p : Reply) :=if p.1 then done p.2 else fromStack p.2
def selectP : Fast select :=branchP fstP (sndP.thenP doneP) (sndP.thenP fromStackP)
def pick (p : Node×Packet) :=select (arrival p)
def pickP : Fast pick :=arrivalP.thenP selectP
def nextQuery (z : Context×W) :=false::PackingPolarBits.frame (query z.1) (saved z)
def nextQueryP : Fast nextQuery :=(((fstP.thenP queryP).thenP quoteP).join savedP).pushBit false
def emit (s : Selection×PackingActions.Result) :=
  if s.1.1.1 then true::s.1.1.2 else nextQuery ((s.1.2.1,s.2),s.1.2.2)
def emitP : Fast emit :=
  let item : Fast (fun s : Selection×PackingActions.Result=>s.1.2) :=fstP.thenP sndP
  branchP ((fstP.thenP fstP).thenP fstP) (((fstP.thenP fstP).thenP sndP).pushBit true) (((item.thenP fstP).pairP sndP |>.pairP (item.thenP sndP)).thenP nextQueryP)
def chosen (p : Selection) :=p.2.1.2.2.1
def chosenP : Fast chosen :=(sndP.thenP fstP).thenP PackingJobs.shape
def prepared (alg : Algorithm) (p : Selection) :=emit (p,alg (chosen p))
def packed (p : Packet) :=pick (PackingInput.bootstrap (PackingPolarBits.available p),p)
def command (alg : Algorithm) (w : W) :=prepared alg (packed (readWord w))
def rootR : Realizer packed :=
  ((PackingPolarBits.availableP.machine.comp PackingInput.machine).pair (Realizer.id (α:=Packet))).comp pickP.machine
def sendR {alg : Algorithm} (R : Realizer alg) : Realizer (prepared alg) :=
  ((Realizer.id (α:=Selection)).pair (chosenP.machine.comp R)).comp emitP.machine
def program {alg : Algorithm} (R : Realizer alg) : Realizer (command alg) :=(PackingWire.splitP.machine.comp rootR).comp (sendR R)
theorem framed {alg : Algorithm} (R : Realizer alg) :
    ∃ (C : Turing.TM2ComputableAux Bool Bool) (P : Polynomial ℕ),∀ (x y : W) (s : ℕ),
    (PackingPolarBits.frame x y).length+(program R).time (PackingPolarBits.width x y) ≤ s →
    HMBinPacking.OutputsWithin C (PackingPolarBits.frame x y) (command alg (PackingPolarBits.width x y)) (P.eval s) ∧
      (command alg (PackingPolarBits.width x y)).length ≤ P.eval s :=by
  apply PackingCompiled.realizeFrame _ _ (program R)
  refine ⟨1,1,by decide,fun x=>?_⟩
  have q:=PackingRegisterSize.output (program R) x
  simp only [one_mul,pow_one];constructor <;> omega
end PackingDriver
end

end

section
open HMBinPacking PackingSearch PackingExecution PackingComplexity PackingDecision PackingDriver PackingActions PackingJobs PackingFlatMachine
open PackingFrameTape PackingUniformClock PackingNativeMatrices PackingPolarBits
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
noncomputable section
namespace PackingStack
set_option maxHeartbeats 750000
variable {e : ℕ} {alg : Algorithm} {R : Realizer alg} {P : Polynomial ℕ}
def ell {N : ℕ} (t : Task N) :=(encoded t).2.2.1
def context (alg : Algorithm) {N : ℕ} (t : Task N) : Context :=(encoded t,alg (ell t))
def answer (alg : Algorithm) (I : World e) (t : Task I.n) :=I.O (query (context alg t))
def stateWord (alg : Algorithm) {N : ℕ} (t : Task N) (ts : List (Task N)) :=saved (context alg t,taskList ts)
def correct (I : World e) (w : List Bool) :=
  (∃ x : Fin I.n→ℤ,w=true::encodeIntVec x ∧ zCast x∈I.Q) ∨ (w=[false] ∧ ∀ x : Fin I.n→ℤ,zCast x∉I.Q)
theorem responseFacts (spec : Spec alg R.time P) (I : World e) (t : Task I.n) (v : Valid (b0 I) I.Q t) :
    PackingWire.Good contextWire (context alg t) ∧ (answer alg I t).length≤(I.σ+(query (context alg t)).length)^e ∧
    ((answer alg I t=[true] ∧ correct I (true::integers (globalPoint (context alg t)))) ∨
     ((answer alg I t).headD false=false ∧ Reduction (b0 I) I.Q t (replace (context alg t,answer alg I t)))) :=by
  obtain ⟨wire,z,point,cuts⟩:=ready spec I.Q (fitsBox I) t v
  have eq:=exactPoint t _ z point
  have q : query (context alg t)=encVec (liftVec (global t z)) :=eq.2
  have or:=I.oracle (liftVec (global t z));rw [←q] at or
  refine ⟨PackingWire.pairOK _ _ (wireOK t) wire,or.2,?_⟩
  rcases or.1 with ⟨ok,yes⟩ | ⟨u,a,ok,good,strict⟩
  · refine Or.inl ⟨ok,Or.inl ⟨global t z,?_,?_⟩⟩
    · exact congrArg (List.cons true) ((congrArg integers eq.1).trans (integerExact _))
    · rw [←PackingExecution.castPoint];exact yes
  · refine Or.inr ⟨by change (I.O _).headD false=false;rw [ok];rfl,?_⟩
    unfold answer;rw [ok];exact cuts u a good strict
theorem algTime (spec : Spec alg R.time P) (I : World e) (t : Task I.n) (v : Valid (b0 I) I.Q t) :
    R.time (ell t) ≤ P.eval (PackingPhysicalBranch.levelBudget t.k (precision t)) :=by
  obtain ⟨k,b,j,F,A,c,lo,hi⟩:=t;cases k with
  | zero=>have h : 1≤0:=v.1;omega
  | succ k=>
    have st:=stored v
    obtain ⟨_,_,_,_,_,_,_,_,clk,_⟩:=spec k _ A c st.pd st.shapeBits st.centerBits
    exact clk
structure Entry (e : ℕ) where
  I : World e
  t : Task I.n
  valid : Valid (b0 I) I.Q t
theorem perNode (spec : Spec alg R.time P) (e : ℕ) : ∃ A : Polynomial ℕ,∀ (I : World e) (t : Task I.n),Valid (b0 I) I.Q t →
    R.time (ell t) ≤ A.eval (B I) ∧ volume (encoded t) ≤ A.eval (B I) ∧ volume (context alg t) ≤ A.eval (B I) ∧
    (pack (encoded t)).length ≤ A.eval (B I) ∧ (query (context alg t)).length ≤ A.eval (B I) ∧ (answer alg I t).length ≤ A.eval (B I) :=by
  let L:=fun E : Entry e=>B E.I
  have sz:=sizes (fun E : Entry e=>E.I) (fun E=>E.t) (fun E=>E.valid)
  have tm : Bound L fun E=>R.time (ell E.t) :=(sz.2.1.poly P).of_le fun E=>algTime spec E.I E.t E.valid
  have out:=PackingRegisterSize.runs R (fun E : Entry e=>ell E.t) L tm
  have ctx:=pairVol sz.2.2 out.2
  let asLen {f : Entry e→List Bool} (h : Bound L fun E=>volume (f E)) : Bound L fun E=>(f E).length :=h.of_le fun E=>bits_length_volume (f E)
  have packB:=asLen (Runs.poly packP.ok (fun E : Entry e=>encoded E.t) L sz.2.2).2
  have qr:=asLen (Runs.poly queryP.ok (fun E : Entry e=>context alg E.t) L ctx).2
  have an:=(((worldBounds (fun E : Entry e=>E.I)).2.1.add qr).pow e).of_le (fun E=>(responseFacts spec E.I E.t E.valid).2.1)
  obtain ⟨A,x⟩:=(((((tm.add sz.2.2).add ctx).add packB).add qr).add an)
  refine ⟨A,fun I t v=>?_⟩;have cap:=x (⟨I,t,v⟩ : Entry e)
  change R.time (ell t)+volume (encoded t)+volume (context alg t)+(pack (encoded t)).length+(query (context alg t)).length+(answer alg I t).length ≤ A.eval (B I) at cap
  omega
def feasible (I : World e) (ts : List (Task I.n)) :=∃ t∈ts,possible I.Q t
structure StackOK (I : World e) (ts : List (Task I.n)) : Prop where
  valid : ∀ t∈ts,Valid (b0 I) I.Q t
  mass : total (b0 I) ts ≤ maximum I
theorem length_le {I : World e} {ts : List (Task I.n)} (h : ∀ t∈ts,Valid (b0 I) I.Q t) : ts.length≤total (b0 I) ts :=by
  induction ts with
  | nil=>simp [PackingExecution.total]
  | cons t ts ih=>
    have p : 0<weight (b0 I) t :=PackingClock.positive (young (h t List.mem_cons_self))
    have a:=ih (fun s hs=>h s (List.mem_cons_of_mem _ hs))
    change (t::ts).length ≤ weight (b0 I) t+total (b0 I) ts
    simp only [List.length_cons];omega
theorem stackLen {N : ℕ} (K : ℕ) (ts : List (Task N)) (bound : ∀t∈ts,(pack (encoded t)).length≤K) :
    (taskList ts).length ≤ ts.length*K :=by
  induction ts with
  | nil=>simp [taskList,stack]
  | cons t ts ih=>
    have a:=bound t List.mem_cons_self
    have b:=ih (fun x hx=>bound x (List.mem_cons_of_mem _ hx))
    change (pack (encoded t)++taskList ts).length≤(t::ts).length*K
    rw [List.length_append,List.length_cons,Nat.add_mul,one_mul];omega
theorem tails {I : World e} {t : Task I.n} {ts : List (Task I.n)} (h : StackOK I (t::ts)) : StackOK I ts :=
  ⟨fun s hs=>h.valid s (List.mem_cons_of_mem _ hs),(Nat.le_add_left _ (weight (b0 I) t)).trans h.mass⟩
theorem initial (I : World e) : StackOK I [root I] :=by
  refine ⟨by simpa using rootValid I,?_⟩
  simp only [PackingExecution.total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,rootWeight];rfl
end PackingStack
end

end

section
open HMBinPacking PackingSearch PackingExecution PackingComplexity PackingDecision PackingDriver PackingActions PackingJobs PackingStack
open PackingFrameTape PackingUniformClock PackingNativeMatrices PackingPolarBits
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
noncomputable section
namespace PackingTurns
set_option maxHeartbeats 800000
variable {e : ℕ} {alg : Algorithm} {R : Realizer alg} {P : Polynomial ℕ}
def existsPoint (I : World e) :=∃ x : Fin I.n→ℤ,zCast x∈I.Q
inductive Turn (I : World e) where
  | boot
  | reply (t : Task I.n) (ts : List (Task I.n)) (valid : StackOK I (t::ts)) (complete : feasible I (t::ts) ↔ existsPoint I)
def packet (alg : Algorithm) (I : World e) : Turn I→Packet
  | .boot=>([],startWord I)
  | .reply t ts _ _=>(stateWord alg t ts,answer alg I t)
def rank (I : World e) : Turn I→ℕ
  | .boot=>maximum I+1
  | .reply t ts _ _=>total (b0 I) (t::ts)
def pending {N : ℕ} (t : Task N) (ts : List (Task N)) : Selection :=((false,[]),encoded t,taskList ts)
theorem popTask {N : ℕ} (t : Task N) (ts : List (Task N)) : fromStack (taskList (t::ts))=pending t ts :=by
  have nz : (taskList (t::ts)).isEmpty=false :=List.isEmpty_eq_false_iff.mpr (PackingJobs.empty (encoded t) (ts.map encoded))
  rw [fromStack,nz,if_neg (by decide : false≠true),pop,readFirst]
  change ((false,[]),nodeWire.get (nodeWire.put (encoded t)),taskList ts)=pending t ts
  have eq : nodeWire.get (nodeWire.put (encoded t))=encoded t:=wireOK t
  rw [eq];rfl
theorem packedBoot (alg : Algorithm) (I : World e) : packed (packet alg I .boot)=pending (root I) [] :=by
  simp only [packet,packed,pick,arrival,PackingPolarBits.available,List.isEmpty_nil,if_true,select,Bool.false_eq_true,if_false]
  rw [show PackingInput.bootstrap (startWord I)=encoded (root I) from PackingInput.exactStart ..]
  exact popTask (root I) []
theorem packedReply (alg : Algorithm) (I : World e) (t : Task I.n) (ts : List (Task I.n)) (ans : List Bool)
    (wire : PackingWire.Good contextWire (context alg t)) :
    packed (stateWord alg t ts,ans)=select (react ((context alg t,taskList ts),ans)) :=by
  change select (react (resume (saved (context alg t,taskList ts)),ans))=_
  rw [recover _ _ wire]
theorem next (spec : Spec alg R.time P) (I : World e) (v : Turn I) :
    (∃w,packed (packet alg I v)=done w ∧ correct I w) ∨
    ∃ (t : Task I.n) (ts : List (Task I.n)) (ok : StackOK I (t::ts)) (eq : feasible I (t::ts) ↔ existsPoint I),
      packed (packet alg I v)=pending t ts ∧ rank I (.reply t ts ok eq)<rank I v :=by
  cases v with
  | boot=>
    have eq : feasible I [root I] ↔ existsPoint I :=by simpa [feasible,existsPoint] using rootPossible I
    refine Or.inr ⟨root I,[],PackingStack.initial I,eq,packedBoot alg I,?_⟩
    change weight (b0 I) (root I)+0 < maximum I+1
    rw [rootWeight];omega
  | reply t ts all complete=>
    have pos:=all.valid t List.mem_cons_self
    obtain ⟨wire,limit,act⟩:=responseFacts spec I t pos
    change (∃_,packed (stateWord alg t ts,answer alg I t)=_ ∧ _) ∨ _
    rcases act with ⟨a,correct⟩ | ⟨a,neg⟩
    · refine Or.inl ⟨_,?_,correct⟩;rw [packedReply _ _ _ _ _ wire,a];rfl
    · obtain ⟨children,code,ok,equiv,less⟩:=neg.witness
      have rr : packed (stateWord alg t ts,answer alg I t)=fromStack (taskList (children++ts)) :=by
        rw [packedReply _ _ _ _ _ wire,react,show (((context alg t,taskList ts),answer alg I t)).2.headD false=false from a,if_neg (by decide : false≠true)]
        change fromStack (stack (replace (context alg t,answer alg I t))++taskList ts)=_
        rw [code];congr 1;unfold taskList;rw [List.map_append,PackingJobs.append]
      have new : feasible I (children++ts) ↔ feasible I (t::ts) :=by
        simp only [feasible,List.mem_append,List.mem_cons,or_and_right,exists_or,exists_eq_left',exists_eq_left]
        simpa only [feasible,exists_and_right] using (or_congr equiv.symm (Iff.rfl : feasible I ts ↔ feasible I ts))
      have lower : total (b0 I) (children++ts)<total (b0 I) (t::ts) :=by
        simpa only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons] using Nat.add_lt_add_right less (total (b0 I) ts)
      have newOK : StackOK I (children++ts) :=by
        refine ⟨?_,lower.le.trans all.mass⟩;intro u hu;rcases List.mem_append.mp hu with hx|hx
        · exact ok u hx
        · exact all.valid u (List.mem_cons_of_mem _ hx)
      cases hs : children++ts with
      | nil=>
        refine Or.inl ⟨[false],?_,Or.inr ⟨rfl,?_⟩⟩
        · rw [rr,hs];rfl
        · intro x hx;have f:=(new.trans complete).2 ⟨x,hx⟩;rw [hs] at f;simpa [feasible] using f
      | cons u us=>
        have o : StackOK I (u::us):=hs ▸ newOK
        have c : feasible I (u::us) ↔ existsPoint I :=hs ▸ (new.trans complete)
        refine Or.inr ⟨u,us,o,c,?_,?_⟩
        · change packed (stateWord alg t ts,answer alg I t)=_;rw [rr,hs,popTask]
        · change total (b0 I) (u::us)<total (b0 I) (t::ts)
          rwa [hs] at lower
end PackingTurns
end

end

section
open HMBinPacking PackingSearch PackingExecution PackingComplexity PackingDecision PackingDriver PackingActions PackingJobs PackingStack PackingTurns
open PackingFrameTape PackingUniformClock PackingNativeMatrices PackingPolarBits
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
noncomputable section
namespace PackingRuntime
set_option maxHeartbeats 950000
variable {e : ℕ} {alg : Algorithm} {R : Realizer alg} {P : Polynomial ℕ}
structure Moment (e : ℕ) where
  I : World e
  turn : Turn I
def L (m : Moment e) :=B m.I
def args (alg : Algorithm) (m : Moment e) :=packet alg m.I m.turn
def storedPair (alg : Algorithm) (I : World e) : Turn I → Context×List Bool
  | .boot=>(default,[])
  | .reply t ts _ _=>(context alg t,taskList ts)
theorem byteVolume {ι : Type} {z : ι→List Bool} {base : ι→ℕ} (s : Bound base fun i=>(z i).length) : Bound base fun i=>volume (z i) :=
  (((Bound.const base 4).mul s).add (Bound.const base 1)).of_le fun i=>EdgeSublinearMWIS.Main.BinaryAdder.volume_bits (z i)
theorem givenVolume {ι : Type} (I : ι→World e) : Bound (fun i=>B (I i)) (fun i=>volume (startWord (I i))) :=
  byteVolume ((worldBounds I).2.2.1.of_le (fun i=>by unfold b0 PackingInput.rootBudget;omega))
theorem clocks (spec : Spec alg R.time P) (e : ℕ) :
    ∃ S : Polynomial ℕ,∀ (I : World e) (v : Turn I),
      let p:=packet alg I v
      (PackingPolarBits.frame p.1 p.2).length+(program R).time (PackingPolarBits.width p.1 p.2) ≤ S.eval (B I) :=by
  obtain ⟨A,all⟩:=perNode spec e
  let I:=fun m : Moment e=>m.I
  let av:=(Bound.input (L (e:=e))).poly A
  let c:=Bound.const (L (e:=e))
  have mx:=maxClock I
  let stored:=fun m : Moment e=>storedPair alg m.I m.turn
  have left : Bound L fun m : Moment e=>volume (stored m).1 :=(av.add (c (volume (default:Context)))).of_le fun m=>by
    obtain ⟨I,v⟩:=m;cases v with
    | boot=>exact Nat.le_add_left _ _
    | reply t ts ok eq=>exact (all I t (ok.valid _ List.mem_cons_self)).2.2.1.trans (Nat.le_add_right _ _)
  have right : Bound L fun m : Moment e=>(stored m).2.length :=(mx.mul av).of_le fun m=>by
    obtain ⟨I,v⟩:=m;cases v with
    | boot=>exact Nat.zero_le _
    | reply t ts ok eq=>
      have h:=tails ok
      exact (stackLen _ ts (fun u hu=>(all I u (h.valid u hu)).2.2.2.1)).trans
        (Nat.mul_le_mul_right _ ((length_le h.valid).trans h.mass))
  have sp:=pairVol left (byteVolume right)
  have savedB:=(Runs.poly savedP.ok stored L sp).2
  have state : Bound L fun m : Moment e=>volume (args alg m).1 :=(savedB.add (c 1)).of_le fun m=>by
    obtain ⟨I,v⟩:=m;cases v with
    | boot=>exact Nat.le_add_left _ _
    | reply t ts ok eq=>exact Nat.le_add_right _ _
  have inp:=givenVolume I
  have answerB : Bound L fun m : Moment e=>(args alg m).2.length :=(inp.add av).of_le fun m=>by
    obtain ⟨I,v⟩:=m;cases v with
    | boot=>exact (bits_length_volume _).trans (Nat.le_add_right _ _)
    | reply t ts ok eq=>exact (all I t (ok.valid _ List.mem_cons_self)).2.2.2.2.2.trans (Nat.le_add_left _ _)
  have pairs:=pairVol state (byteVolume answerB)
  have raw:=(Runs.poly PackingWire.joinP.ok (args alg) L pairs).2
  let w:=fun m : Moment e=>PackingPolarBits.width (args alg m).1 (args alg m).2
  have decoded (m : Moment e) : readWord (w m)=args alg m :=PackingWire.splitJoin .. 
  have read:=Runs.poly PackingWire.splitP.ok w L raw
  have inputCost:=PackingInput.cost L (fun m : Moment e=>m.I.n) (fun m=>m.I.T) (fun m=>m.I.σ) inp (worldBounds I).1 (worldBounds I).2.2.2.1 (fun m=>m.I.nn)
  have rootClk : Bound L fun m : Moment e=>PackingInput.machine.time (PackingPolarBits.available (args alg m)) :=
    (inputCost.1.add (c (PackingInput.machine.time []))).of_le fun m=>by
      obtain ⟨I,v⟩:=m;cases v with
      | boot=>exact Nat.le_add_right _ _
      | reply t ts ok eq=>exact Nat.le_add_left _ _
  have avail:=Runs.poly PackingPolarBits.availableP.ok (args alg) L pairs
  have rt:=(avail.comp (PackingRegisterSize.runs _ _ _ rootClk)).pair pairs (Runs.poly (linear_polynomial linear_id) _ L pairs)
  have picked : Runs PackingDriver.rootR (args alg) L :=rt.comp (Runs.poly pickP.ok _ L rt.2)
  let sel:=fun m : Moment e=>packed (args alg m)
  have rc : Bound L fun m : Moment e=>R.time (chosen (sel m)) :=(av.add (c (R.time (chosen (done []))))).of_le fun m=>by
    rcases next spec m.I m.turn with ⟨out,eq,_⟩ | ⟨t,ts,ok,_,eq,_⟩
    · change R.time (chosen (packed (packet alg m.I m.turn)))≤_;rw [eq];exact Nat.le_add_left _ _
    · change R.time (chosen (packed (packet alg m.I m.turn)))≤_;rw [eq]
      exact (all m.I t (ok.valid _ List.mem_cons_self)).1.trans (Nat.le_add_right _ _)
  have choice:=Runs.poly chosenP.ok sel L picked.2
  have cv:=(Runs.poly (linear_polynomial linear_id) sel L picked.2).pair picked.2 (choice.comp (PackingRegisterSize.runs _ _ _ rc))
  have sent : Runs (sendR R) sel L :=cv.comp (Runs.poly emitP.ok _ L cv.2)
  have rr : Runs PackingDriver.rootR (fun m=>readWord (w m)) L :=by simpa only [decoded] using picked
  have ss : Runs (sendR R) (fun m=>packed (readWord (w m))) L :=by simpa only [decoded] using sent
  have run : Runs (program R) w L :=(read.comp rr).comp ss
  have fl : Bound L fun m : Moment e=>(PackingPolarBits.frame (args alg m).1 (args alg m).2).length :=
    raw.of_le fun m=>(frameLengths ..).le.trans (bits_length_volume _)
  obtain ⟨S,both⟩:=fl.add run.1
  exact ⟨S,fun I v=>both ⟨I,v⟩⟩
end PackingRuntime
end

end

section
open HMBinPacking
noncomputable section
namespace PackingTrace
abbrev W:=List Bool
abbrev frame:=PackingPolarBits.frame
inductive Trace (M : Turing.TM2ComputableAux Bool Bool) (O : W→W) (T Q S : ℕ) : W→W→ℕ→Prop where
  | halt {x w : W} (out : OutputsWithin M x (true::w) T) : Trace M O T Q S x w 0
  | ask {x w q st : W} {r : ℕ} (out : OutputsWithin M x (false::frame q st) T)
      (ql : q.length≤Q) (sl : st.length≤S) (al : (O q).length≤S)
      (tail : Trace M O T Q S (frame st (O q)) w r) : Trace M O T Q S x w (r+1)
def prepend (x : W) (xs : ℕ→W) : ℕ→W | 0=>x | i+1=>xs i
theorem stream {M O T Q S x w r} (h : Trace M O T Q S x w r) :
    ∃ (a q s : ℕ→W), a 0=x ∧ (∀i<r,OutputsWithin M (a i) (false::frame (q i) (s i)) T ∧
      (q i).length≤Q ∧ (s i).length≤S ∧ (O (q i)).length≤S ∧ a (i+1)=frame (s i) (O (q i))) ∧ OutputsWithin M (a r) (true::w) T :=by
  induction h with
  | halt out=>exact ⟨fun _=>_,fun _=>[],fun _=>[],rfl,by omega,out⟩
  | @ask x w q st r out ql sl al nx ih=>
    obtain ⟨aa,qq,ss,zero,run,finish⟩:=ih
    refine ⟨prepend x aa,prepend q qq,prepend st ss,rfl,?_,finish⟩
    intro i hi;cases i with
    | zero=>exact ⟨out,ql,sl,al,zero⟩
    | succ i=>exact run i (by omega)
theorem transform (M : Turing.TM2ComputableAux Bool Bool) : ∃ OM : OracleMachine,∀(O : W→W) (inp w : W) (T Q S r : ℕ),
    Trace M O T Q S (false::inp) w r → ORunsWithin OM O inp w ((r+1)*(T+3*Q+4*S+12)+1) Q :=by
  obtain ⟨OM,apply⟩:=BinaryTM2.compile_adaptive_oracle_dialogue M
  refine ⟨OM,?_⟩;intro O inp w T Q S r trace
  obtain ⟨a,q,s,zero,run,finish⟩:=stream trace
  have same (x y : W) : frame x y=x.flatMap (fun b=>[true,b])++false::y :=by simp [frame,PackingPolarBits.frame,PackingPolarBits.quote,List.append_assoc]
  exact apply O inp w r T Q S a q s zero (by simpa only [same] using run) finish
end PackingTrace
end

end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

open EdgeSublinearMWIS.Main.GLS
open EllipsoidRounding EllipsoidSequence EllipsoidStateSize EllipsoidBounds Cast
open HMBinPacking


theorem polyPower (p : Polynomial ℕ) : ∃ k : ℕ, ∀ s : ℕ, 2 ≤ s → p.eval s ≤ s^k := by
  induction p using Polynomial.induction_on' with
  | monomial i c =>
    refine ⟨c+i,?_⟩; intro s hs
    have hc : c ≤ s^c := (Nat.le_of_lt (Nat.lt_two_pow_self)).trans (Nat.pow_le_pow_left hs _)
    simpa [Polynomial.eval_monomial,pow_add] using Nat.mul_le_mul_right (s^i) hc
  | add p q hp hq =>
    obtain ⟨i,hi⟩:=hp;obtain ⟨j,hj⟩:=hq
    refine ⟨max i j+1,?_⟩; intro s hs
    have a := (hi s hs).trans (Nat.pow_le_pow_right (by omega : 1 ≤ s) (le_max_left i j))
    have b := (hj s hs).trans (Nat.pow_le_pow_right (by omega : 1 ≤ s) (le_max_right i j))
    rw [Polynomial.eval_add,pow_succ]
    exact (Nat.add_le_add a b).trans (by simpa [Nat.mul_two] using Nat.mul_le_mul_left (s^max i j) hs)

end PackingPolarBits
end

end

section
open HMBinPacking PackingSearch PackingExecution PackingComplexity PackingDecision PackingDriver PackingActions PackingJobs PackingStack PackingTurns
open PackingFrameTape PackingUniformClock PackingNativeMatrices PackingPolarBits
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
noncomputable section
namespace PackingFinal
set_option maxHeartbeats 850000
variable {e : ℕ} {alg : Algorithm} {R : Realizer alg} {P : Polynomial ℕ}
abbrev W:=List Bool
def arrivalWord (alg : Algorithm) (I : World e) (v : Turn I) :=let p:=packet alg I v;PackingPolarBits.frame p.1 p.2
theorem envelope (spec : Spec alg R.time P) (e : ℕ) :
    ∃ (C : Turing.TM2ComputableAux Bool Bool) (P : Polynomial ℕ),∀ (I : World e) (v : Turn I),
      let p:=packet alg I v
      OutputsWithin C (arrivalWord alg I v) (prepared alg (packed p)) (P.eval (B I)) ∧
         (prepared alg (packed p)).length ≤ P.eval (B I) :=by
  obtain ⟨C,H,real⟩:=framed R
  obtain ⟨S,clk⟩:=PackingRuntime.clocks spec e
  refine ⟨C,H.comp S,?_⟩;intro I v
  have r:=real _ _ _ (clk I v)
  have eq : command alg (PackingPolarBits.width (packet alg I v).1 (packet alg I v).2)=prepared alg (packed (packet alg I v)) :=by
    unfold command;rw [show readWord (PackingPolarBits.width (packet alg I v).1 (packet alg I v).2)=packet alg I v from PackingWire.splitJoin ..]
  rw [eq] at r;simpa only [arrivalWord,Polynomial.eval_comp] using r
theorem queryLengths (q st : W) : q.length≤(false::PackingPolarBits.frame q st).length ∧ st.length≤(false::PackingPolarBits.frame q st).length :=by
  rw [List.length_cons,frameLengths]
  simp only [PackingPolarBits.width,List.length_append,EdgeSublinearMWIS.Main.RawStack.prefixBits,List.length_replicate,List.length_cons];omega
theorem walk (spec : Spec alg R.time P) (I : World e) (C : Turing.TM2ComputableAux Bool Bool) (T : ℕ)
    (machine : ∀v : Turn I,OutputsWithin C (arrivalWord alg I v) (prepared alg (packed (packet alg I v))) T ∧
         (prepared alg (packed (packet alg I v))).length≤T) (v : Turn I) :
    ∃ (w : W) (r : ℕ), r≤rank I v ∧ correct I w ∧
      PackingTrace.Trace C I.O T T (T+(I.σ+T)^e) (arrivalWord alg I v) w r :=by
  generalize hr : rank I v=j
  induction j using Nat.strong_induction_on generalizing v with
  | h j ih=>
    obtain ⟨m,len⟩:=machine v
    rcases next spec I v with ⟨w,state,wok⟩ | ⟨t,ts,ok,eq,st,lt⟩
    · rw [state] at m
      exact ⟨w,0,Nat.zero_le _,wok,PackingTrace.Trace.halt m⟩
    · let new:=Turn.reply t ts ok eq
      have l : rank I new<j :=hr ▸ lt
      obtain ⟨w,r,cap,correct,more⟩:=ih _ l new rfl
      let q:=query (context alg t)
      let saved:=stateWord alg t ts
      have word : prepared alg (packed (packet alg I v))=false::PackingPolarBits.frame q saved :=by rw [st];rfl
      rw [word] at m len
      have key:=queryLengths q saved
      have ql:=key.1.trans len;have sl:=key.2.trans len
      have ac:=(responseFacts spec I t (ok.valid _ List.mem_cons_self)).2.1
      have ar : (I.O q).length≤(I.σ+T)^e :=ac.trans (Nat.pow_le_pow_left (Nat.add_le_add_left ql _) _)
      refine ⟨w,r+1,by omega,correct,PackingTrace.Trace.ask m ql (sl.trans (Nat.le_add_right _ _)) (ar.trans (Nat.le_add_left _ _)) more⟩
theorem run (e : ℕ) : ∃ (OM : OracleMachine) (K : Polynomial ℕ),∀ I : World e,∃ w : W,
    ORunsWithin OM I.O (startWord I) w (K.eval (B I)) (K.eval (B I)) ∧ correct I w :=by
  obtain ⟨alg,R,P,spec⟩:=PackingDecision.available
  obtain ⟨C,H,real⟩:=envelope spec e
  obtain ⟨OM,execute⟩:=PackingTrace.transform C
  let L:=B (e:=e)
  let time:=fun I : World e=>H.eval (B I)
  have hb:=(Bound.input L).poly H
  have mb:=maxClock (id : World e→World e)
  have sg:=(worldBounds (id : World e→World e)).2.1
  let c:=Bound.const L
  have overhead:=(hb.add ((c 3).mul hb)).add ((c 4).mul (hb.add ((sg.add hb).pow e))) |>.add (c 12)
  obtain ⟨K,clock⟩:=((((mb.add (c 2)).mul overhead).add (c 1)).add hb)
  refine ⟨OM,K,?_⟩;intro I
  obtain ⟨w,r,cap,ok,tr⟩:=walk spec I C (time I) (real I) .boot
  have native:=execute I.O (startWord I) w _ _ _ r tr
  obtain ⟨steps,tm,halt,query⟩:=native
  have total:=clock I
  change (maximum I+2)*(time I+3*time I+4*(time I+(I.σ+time I)^e)+12)+1+time I≤K.eval (B I) at total
  change r ≤ maximum I+1 at cap
  have lift:=Nat.mul_le_mul_right (time I+3*time I+4*(time I+(I.σ+time I)^e)+12) (show r+1 ≤ maximum I+2 by omega)
  refine ⟨w,⟨steps,by omega,halt,?_⟩,ok⟩
  intro j hj c h h';exact (query j hj c h h').trans (by omega)
theorem bounded (e : ℕ) : ∃ (k : ℕ) (OM : OracleMachine),∀ I : World e,∃w : W,
    ORunsWithin OM I.O (startWord I) w (2^(k*I.n^3)*I.σ^k) (2^(k*I.n^3)*I.σ^k) ∧ correct I w :=by
  obtain ⟨OM,P,all⟩:=run e
  obtain ⟨k,pow⟩:=PackingPolarBits.polyPower P
  refine ⟨k,OM,?_⟩;intro I
  have sp : 0<I.σ :=I.nn.trans ((Nat.le_add_right _ _).trans I.large)
  have n3 : 1≤I.n^3 :=Nat.one_le_pow _ _ I.nn
  have base : 2≤B I :=(show 2≤2^(I.n^3) from (show 2^1≤2^(I.n^3) from Nat.pow_le_pow_right (by decide) n3)).trans (Nat.le_mul_of_pos_right _ sp)
  have h:=pow (B I) base
  rw [B,PackingClock.base,mul_pow,←pow_mul,Nat.mul_comm (I.n^3) k] at h
  obtain ⟨w,⟨steps,tm,halt,q⟩,ok⟩:=all I
  exact ⟨w,⟨steps,tm.trans h,halt,fun j hj c hh ha=>(q j hj c hh ha).trans h⟩,ok⟩
end PackingFinal
end

end


open HMBinPacking ExponomialAssortment.FPTAS
theorem solution :
    ∀ e : ℕ, ∃ (c : ℕ) (OM : OracleMachine),
      ∀ (n : ℕ), 1 ≤ n → ∀ (T : ℚ), 1 ≤ T → ∀ (σ : ℕ), n + enc T ≤ σ →
      ∀ Q : Set (Fin n → ℝ), IsClosed Q → Convex ℝ Q → (∀ x ∈ Q, ∀ i, |x i| ≤ (T : ℝ)) →
      ∀ O : List Bool → List Bool,
        (∀ y : Fin n → ℚ, IsSepAnswer Q y (O (encVec y)) ∧
          (O (encVec y)).length ≤ (σ + (encVec y).length) ^ e) →
        ∃ w : List Bool,
          ORunsWithin OM O (encodeNat n ++ encodeRat T ++ encodeNat σ) w
            (2 ^ (c * n ^ 3) * σ ^ c) (2 ^ (c * n ^ 3) * σ ^ c) ∧
          ((∃ x : Fin n → ℤ, w = true :: encodeIntVec x ∧ zCast x ∈ Q) ∨
            (w = [false] ∧ ∀ x : Fin n → ℤ, zCast x ∉ Q)) := by
  intro e
  obtain ⟨k,OM,run⟩:=PackingFinal.bounded e
  refine ⟨k,OM,?_⟩
  intro n nn T _ σ sz Q _ _ box O oracle
  let I : PackingComplexity.World e:=⟨n,T,σ,nn,sz,Q,box,O,oracle⟩
  exact run I
