-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.Generator.Staged.arenaPrograms_effective_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:31.799676+00:00
-- url     : https://prove2.me/submissions/fcd2a381-4fd4-4b01-851c-ea4fd40022a5

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_0e.hex_dc.Def_OAIQ684N026
import Theorems.hex_6c.hex_a3.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_ArenaFiles_digits_q684

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorCode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective generation of a finite ROM word

A computable family of finite words has one index-to-word program in the
list instruction language compiled by Mathlib's Turing-machine construction.
The emitted list contains the symbols of the word in order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator

open Turing.ToPartrec

private theorem scalar_code (f : ℕ → ℕ) (hf : Computable f) :
    ∃ c : Code, ∀ i, c.eval [i] = Part.some [f i] := by
  obtain ⟨c, hc⟩ := Code.exists_code (Nat.Partrec'.part_iff₁.mpr hf)
  exact ⟨c, fun i => hc (List.Vector.cons i List.Vector.nil)⟩

private theorem scalar_code₂ (f : ℕ → ℕ → ℕ) (hf : Computable₂ f) :
    ∃ c : Code, ∀ i j, c.eval [i,j] = Part.some [f i j] := by
  obtain ⟨c,hc⟩ := Code.exists_code
    ((Nat.Partrec'.part_iff₂ (f := fun i j => Part.some (f i j))).mpr hf)
  exact ⟨c, fun i j => hc (List.Vector.cons i (List.Vector.cons j List.Vector.nil))⟩

private theorem listStep_zero (element : Code) (i : ℕ) (suffix : List ℕ) :
    (listStep element).eval (0 :: i :: suffix) = Part.some (0 :: suffix) := by
  simp [listStep]

set_option backward.isDefEq.respectTransparency false in
private theorem listStep_succ (f : ℕ → ℕ → ℕ) (element : Code)
    (he : ∀ j i, element.eval [j,i] = Part.some [f j i])
    (j i : ℕ) (suffix : List ℕ) :
    (listStep element).eval ((j+1) :: i :: suffix) =
      Part.some (1 :: j :: i :: f j i :: suffix) := by
  simp [listStep,he,Bind.bind,Part.bind_some,Part.pure_eq_some]

private theorem fill_suffix (f : ℕ → List ℕ) (element : Code)
    (he : ∀ j i, element.eval [j,i] = Part.some [(f i).getD j 0])
    (i j : ℕ) (hj : j ≤ (f i).length) :
    (Code.fix (listStep element)).eval (j :: i :: (f i).drop j) = Part.some (f i) := by
  rw [Part.eq_some_iff,Code.fix_eval]
  induction j with
  | zero =>
    apply PFun.mem_fix_iff.mpr (Or.inl ?_)
    rw [listStep_zero]
    simp
  | succ j ih =>
    have hj' : j < (f i).length := hj
    refine PFun.mem_fix_iff.mpr (Or.inr ⟨j :: i :: (f i).drop j, ?_, ih hj'.le⟩)
    rw [listStep_succ _ _ he]
    simp only [Part.map_some,List.headI_cons,one_ne_zero,ite_false, if_false,List.tail_cons,
      Part.mem_some_iff,Sum.inr.injEq,List.cons.injEq,true_and]
    rw [List.drop_eq_getElem_cons hj']
    simp [List.getD,hj']

set_option backward.isDefEq.respectTransparency false in
/-- The single compiled program emits the full generated record stream for any index. -/
theorem exists_list_code (f : ℕ → List ℕ) (hf : Computable f) :
    ∃ c : Code, ∀ i, c.eval [i] = Part.some (f i) := by
  obtain ⟨len, hlen⟩ := scalar_code _ (Computable.list_length.comp hf)
  have indexed : Computable₂ (fun j i => (f i).getD j 0) :=
    ((Primrec.list_getD 0).to_comp.comp (hf.comp Computable.snd) Computable.fst).to₂
  obtain ⟨elt, helt⟩ := scalar_code₂ _ indexed
  refine ⟨.comp (.fix (listStep elt)) (.cons len .id), fun i => ?_⟩
  have h := fill_suffix f elt helt i (f i).length le_rfl
  simpa [hlen,Bind.bind,Part.bind_some,Part.pure_eq_some] using h

private theorem countStep_stop (acc : ℕ) :
    countStep.eval [acc,1] = Part.some [0,acc] := by
  simp [countStep]

private theorem countStep_more (acc : ℕ) (rest : List ℕ) :
    countStep.eval (acc :: 0 :: rest) = Part.some (1 :: (acc+1) :: rest) := by
  simp [countStep]

private theorem count_unary (i acc : ℕ) :
    (Code.fix countStep).eval (acc :: unaryInput i) = Part.some [acc + i] := by
  rw [Part.eq_some_iff,Code.fix_eval]
  induction i generalizing acc with
  | zero =>
    apply PFun.mem_fix_iff.mpr (Or.inl ?_)
    rw [show acc :: unaryInput 0 = [acc,1] from rfl,countStep_stop]
    simp
  | succ j ih =>
    refine PFun.mem_fix_iff.mpr (Or.inr ⟨(acc+1) :: unaryInput j, ?_, ?_⟩)
    · rw [show unaryInput (j+1) = 0 :: unaryInput j by simp [unaryInput,List.replicate_succ],
        countStep_more]
      simp
    · simpa only [show acc + 1 + j = acc + (j+1) by omega] using ih (acc+1)

set_option backward.isDefEq.respectTransparency false in
/-- One list program reads the scheduler's unary index, converts it to the scalar
index, and emits its whole generated ROM word. -/
theorem exists_unary_list_code (f : ℕ → List ℕ) (hf : Computable f) :
    ∃ c : Code, ∀ i, c.eval (unaryInput i) = Part.some (f i) := by
  obtain ⟨gen,hgen⟩ := exists_list_code f hf
  refine ⟨.comp gen (.comp (.fix countStep) .zero'), fun i => ?_⟩
  simp only [Code.comp_eval,Code.zero'_eval,Part.pure_eq_some,Part.bind_eq_bind,
    Part.bind_some,count_unary,Nat.zero_add,hgen]

end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective serialization of interpreter transition tables

A computable state count and computable entries on valid rows suffice to emit
the entire interpreter ROM. The list of read tuples and the numbering of tags
are fixed across the family.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator

open IntegerMultiplication Universal

private theorem computable_range_flatMap (width : ℕ → ℕ) (rows : ℕ → ℕ → List ℕ)
    (hw : Computable width) (hr : Computable₂ rows) :
    Computable fun i => (List.range (width i)).flatMap (rows i) := by
  have h := Computable.nat_rec (σ := List ℕ) hw (Computable.const [])
    (Computable.list_append.comp (Computable.snd.comp Computable.snd)
      (hr.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  apply h.of_eq
  intro i
  induction width i with
  | zero => rfl
  | succ n ih => simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]

private theorem computable_fixed_flatMap {R : Type} (rs : List R)
    (f : R → ℕ → ℕ → List ℕ) (hf : ∀ r ∈ rs, Computable₂ (f r)) :
    Computable₂ fun i q => rs.flatMap (fun r => f r i q) := by
  induction rs with
  | nil => exact Computable.const []
  | cons r rest ih =>
    exact Computable.list_append.comp (hf r (by simp))
      (ih fun s hs => hf s (by simp [hs]))

/-- Serialize a family of finite rules whose numeric transition entries are uniformly
computable in the family index and row address, for each fixed read tuple. -/
theorem computable_program {A I : Type} {M : ℕ} (rs : List (I → A))
    (states : ℕ → ℕ) (machine : ∀ i, TM.Rule A (Fin (states i)) I)
    (enum : Tag A I ≃ Fin (M + 1))
    (next branch : (I → A) → ℕ → ℕ → ℕ) (hstates : Computable states)
    (hnext : ∀ r ∈ rs, Computable₂ (next r)) (hbranch : ∀ r ∈ rs, Computable₂ (branch r))
    (next_eq : ∀ r ∈ rs, ∀ i (q : Fin (states i)), next r i q.val = target (machine i q r))
    (branch_eq : ∀ r ∈ rs, ∀ i (q : Fin (states i)), branch r i q.val =
      (enum (.branch r (commands (machine i q r)))).val) :
    Computable fun i => (program (machine i) rs).map (fun a => (enum a).val) := by
  let digit (a : Tag A I) := (enum a).val
  let entry (r : I → A) (i q : ℕ) := branch r i q :: List.replicate (next r i q) (digit .tick)
  let row (i q : ℕ) := digit .row :: rs.flatMap (fun r => entry r i q)
  have hticks : Computable fun n : ℕ => List.replicate n (digit .tick) := by
    simpa using (Primrec.list_map Primrec.list_range
      ((Primrec.const (digit .tick)).to₂ : Primrec₂ fun (_ _ : ℕ) => digit .tick)).to_comp
  have he (r) (hr : r ∈ rs) : Computable₂ (entry r) :=
    Computable.list_cons.comp (hbranch r hr) (hticks.comp (hnext r hr))
  have hrow : Computable₂ row :=
    Computable.list_cons.comp (Computable.const _) (computable_fixed_flatMap rs entry he)
  have hcode := Computable.list_cons.comp (Computable.const (digit .origin))
    (Computable.list_append.comp (computable_range_flatMap states row hstates hrow)
      (Computable.const [digit .endCode]))
  apply hcode.of_eq
  intro i
  have indices : (List.finRange (states i)).map Fin.val = List.range (states i) := by
    apply List.ext_getElem <;> simp
  simp only [program, List.map_cons, List.map_append, List.map_nil, List.map_flatMap]
  rw [← indices, List.flatMap_map]
  congr 2
  apply List.flatMap_congr
  intro q _
  simp only [row, rowCode, List.map_cons, List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro r hr
  simp [entry, entryCode, branch_eq r hr, next_eq r hr, digit]

end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorNumberedTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective ROM serialization with numbered states, letters, and tracks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator

open IntegerMultiplication CommonAlphabet Universal

private theorem primrec_swapEntry : Primrec₂ swapEntry :=
  Primrec.ite (Primrec.eq.comp Primrec.snd Primrec.fst) (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) Primrec.fst Primrec.snd)

private theorem swapEntry_twice (e n : ℕ) : swapEntry e (swapEntry e n) = n := by
  by_cases h : n = e <;> by_cases z : n = 0 <;> simp [swapEntry, h, z]

private theorem numbering_val {Q : Type} (q : CNumbering Q) (entry s : Q) :
    (Reindex.numbering q.equiv entry s).val = swapEntry (q.equiv entry).val (q.equiv s).val := by
  simp only [Reindex.numbering, Equiv.trans_apply, Equiv.swap_apply_def, swapEntry, Fin.ext_iff]
  split
  · rfl
  · split <;> rfl

private theorem branchTable_get {A I : Type} {M : ℕ} (ops : CNumbering (I → A × TM.Move))
    (enum : Tag A I ≃ Fin (M + 1)) (r : I → A) (op : I → A × TM.Move) :
    (branchTable ops enum r).getD (ops.equiv op).val 0 = (enum (.branch r (some op))).val := by
  simp [branchTable, List.getD_eq_getElem?_getD]

/-- Computable ranked transitions and a computable entry address suffice to serialize
a family of pointed machines, including the permutation putting its entry in row zero. -/
theorem computable_numbered_program {A I : Type} {Q : ℕ → Type} {M : ℕ}
    (a : CNumbering A) (i : CNumbering I) (q : ∀ j, CNumbering (Q j)) (entry : ∀ j, Q j)
    (m : ∀ j, TM.Rule A (Q j) I) (reads : List (I → A)) (enum : Tag A I ≃ Fin (M + 1))
    (rows : ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    (hsize : Computable fun j => (q j).size)
    (hentry : Computable fun j => ((q j).equiv (entry j)).val)
    (hrows : Computable₂ rows)
    (correct : ∀ j state read,
      rows j (((q j).equiv state).val, ((i.arrow a).equiv read).val) =
        (m j state read).map fun p =>
          (((q j).equiv p.1).val, ((i.arrow (a.prod CNumbering.move)).equiv p.2).val)) :
    Computable fun j => (Reindex.encode (q j).equiv (entry j) (m j) reads).map
      (fun t => (enum t).val) := by
  let start j := ((q j).equiv (entry j)).val
  let e j := Reindex.numbering (q j).equiv (entry j)
  let ops := i.arrow (a.prod CNumbering.move)
  let row (r : I → A) (j k : ℕ) := rows j (swapEntry (start j) k, ((i.arrow a).equiv r).val)
  have hr r : Computable₂ (row r) := hrows.comp Computable.fst
    ((primrec_swapEntry.to_comp.comp (hentry.comp Computable.fst) Computable.snd).pair
      (Computable.const _))
  let next (r : I → A) (j k : ℕ) :=
    ((row r j k).map fun p => swapEntry (start j) p.1).getD 0
  let branch (r : I → A) (j k : ℕ) :=
    ((row r j k).map fun p => (branchTable ops enum r).getD p.2 0).getD
      (enum (.branch r none)).val
  have hn r : Computable₂ (next r) := Computable.option_getD
    (Computable.option_map (hr r) (primrec_swapEntry.to_comp.comp
      (hentry.comp (Computable.fst.comp Computable.fst)) (Computable.fst.comp Computable.snd)))
    (Computable.const _)
  have hb r : Computable₂ (branch r) := Computable.option_getD
    (Computable.option_map (hr r) ((Primrec.list_getD 0).to_comp.comp (Computable.const _)
      (Computable.snd.comp Computable.snd))) (Computable.const _)
  have row_eq (r) (j) (s : Q j) : row r j (e j s).val =
      (m j s r).map (fun p => (((q j).equiv p.1).val, (ops.equiv p.2).val)) := by
    simpa only [row, e, start, numbering_val, swapEntry_twice, ops] using correct j s r
  apply computable_program reads (fun j => (q j).size) (fun j => Reindex.rule (e j) (m j))
    enum next branch hsize (fun r _ => hn r) (fun r _ => hb r)
  · intro r _ j k
    obtain ⟨s, rfl⟩ := (e j).surjective k
    simp only [next, row_eq, Reindex.rule, Equiv.symm_apply_apply, target]
    cases m j s r <;> simp [e, start, numbering_val]
  · intro r _ j k
    obtain ⟨s, rfl⟩ := (e j).surjective k
    simp only [branch, row_eq, Reindex.rule, Equiv.symm_apply_apply, commands]
    cases m j s r with
    | none => rfl
    | some p => exact branchTable_get ops enum r p.2

end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorPublicRoute
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective transition rows under a fixed physical tape route

A routed read vector is restricted to its active coordinates. Each action
on an inactive tape writes back that coordinate's read symbol and keeps its
head still. Both operations on tuple ranks are fixed finite tables, also
when the original control varies with the candidate index.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Routing

open CommonAlphabet IntegerMultiplication TM

variable {G H A I J : Type}

theorem lookup₂_rank (g : CNumbering G) (h : CNumbering H) (f : G → H → ℕ) (x : G) (y : H) :
    lookup₂ g h f (g.equiv x).val (h.equiv y).val = f x y := by
  simp [lookup₂,List.getD_eq_getElem?_getD]

theorem primrec_lookup₂ (g : CNumbering G) (h : CNumbering H) (f : G → H → ℕ) :
    Primrec₂ (lookup₂ g h f) :=
  (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp (Primrec.const _) Primrec.fst) Primrec.snd

variable (r : Pipeline.Route I J) (a : CNumbering A) (i : CNumbering I) (k : CNumbering J)

theorem computable_rows (localRows : Rows) (h : Computable₂ localRows) :
    Computable₂ (rows r a i k localRows) := by
  have restricted : Computable (restrictRead r a i k) := (primrec_lookup _ _).to_comp
  have extended : Computable₂ (extendAction r a i k) := (primrec_lookup₂ _ _ _).to_comp
  exact Computable.option_map (h.comp Computable.fst
    ((Computable.fst.comp Computable.snd).pair (restricted.comp (Computable.snd.comp Computable.snd))))
    ((Computable.fst.comp Computable.snd).pair (extended.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst)) (Computable.snd.comp Computable.snd)))

/-- The computed row is exactly the action emitted by the physical routed
machine at every legal state and tuple of head symbols. -/
theorem rows_correct {Q : ℕ → Type} (localRows : Rows) (q : ∀ j, CNumbering (Q j))
    (m : ∀ j, Rule A (Q j) I)
    (correct : ∀ j s read, localRows j (((q j).equiv s).val, ((i.arrow a).equiv read).val) =
      (m j s read).map fun p => (((q j).equiv p.1).val, ((i.arrow (a.prod CNumbering.move)).equiv p.2).val))
    (j : ℕ) (s : Q j) (read : J → A) :
    rows r a i k localRows j (((q j).equiv s).val,((k.arrow a).equiv read).val) =
      (r.rule (m j) s read).map fun p =>
        (((q j).equiv p.1).val, ((k.arrow (a.prod CNumbering.move)).equiv p.2).val) := by
  simp only [rows,restrictRead,lookup_rank,correct,Pipeline.Route.rule,Option.map_map]
  cases v : m j s (read ∘ r.index) with
  | none => rfl
  | some cmd =>
    obtain ⟨state,op⟩ := cmd
    simp [extendAction,lookup₂_rank]

end Generator.Routing

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorSequenceRows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform transition rows for physical sequencing and alphabet extension -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator
open CommonAlphabet IntegerMultiplication TM

namespace EffectiveRows
variable {A I J : Type} {Q R : ℕ → Type}
variable {a : CNumbering A} {i : CNumbering I} {q : ∀ j, CNumbering (Q j)}
  {r : ∀ j, CNumbering (R j)} {m : ∀ j, Rule A (Q j) I} {n : ∀ j, Rule A (R j) I}

theorem route (h : EffectiveRows a i q m) (θ : Pipeline.Route I J) (k : CNumbering J) :
    EffectiveRows a k q (fun j => θ.rule (m j)) := by
  obtain ⟨f,hf,hf'⟩ := h
  exact ⟨Routing.rows θ a i k f,Routing.computable_rows _ _ _ _ _ hf,
    Routing.rows_correct θ a i k f q m hf'⟩

set_option maxHeartbeats 1200000 in
theorem computable_sequence (count entry : ℕ → ℕ) (f g : Routing.Rows)
    (hc : Computable count) (he : Computable entry) (hf : Computable₂ f) (hg : Computable₂ g) :
    Computable₂ (sequence a i count entry f g) := by
  let X := ℕ × (ℕ × ℕ)
  have idx : Computable (fun x : X => x.1) := Computable.fst
  have state : Computable (fun x : X => x.2.1) := Computable.fst.comp Computable.snd
  have read : Computable (fun x : X => x.2.2) := Computable.snd.comp Computable.snd
  have num := hc.comp idx
  have held : Computable (holdRank a i) := (Routing.primrec_lookup _ _).to_comp
  have fallback : Computable fun x : X => (count x.1 + entry x.1, holdRank a i x.2.2) :=
    (Primrec.nat_add.to_comp.comp num (he.comp idx)).pair (held.comp read)
  have firstPhase : Computable fun x : X => some ((f x.1 x.2).getD (count x.1 + entry x.1, holdRank a i x.2.2)) :=
    Computable.option_some.comp (Computable.option_getD hf fallback)
  have call : Computable fun x : X => g x.1 (x.2.1-count x.1,x.2.2) :=
    hg.comp idx ((Primrec.nat_sub.to_comp.comp state num).pair read)
  have shift : Computable₂ fun (x : X) (z : ℕ × ℕ) => (count x.1+z.1,z.2) :=
    (Primrec.nat_add.to_comp.comp (num.comp Computable.fst) (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd)
  exact (Computable.cond (Primrec.nat_lt.decide.to_comp.comp state num) firstPhase
    (Computable.option_map call shift)).to₂

theorem seq (left : EffectiveRows a i q m) (right : EffectiveRows a i r n)
    (size : Computable fun j => (q j).size) (entry : ∀ j, R j)
    (he : Computable fun j => ((r j).equiv (entry j)).val) :
    EffectiveRows a i (fun j => (q j).sum (r j)) (fun j => TapeSequence.rule (m j) (n j) (entry j)) := by
  obtain ⟨f,hf,fc⟩ := left
  obtain ⟨g,hg,gc⟩ := right
  refine ⟨sequence a i _ _ f g, computable_sequence _ _ _ _ size he hf hg, ?_⟩
  intro j s h
  cases s with
  | inl x =>
    have sx : (((q j).sum (r j)).equiv (.inl x)).val = ((q j).equiv x).val := rfl
    simp only [sequence,sx,((q j).equiv x).isLt,decide_true,Bool.cond_true,fc,TapeSequence.rule]
    cases run : m j x h with
    | none => simp [holdRank,Routing.lookup_rank]; rfl
    | some z => rfl
  | inr x =>
    have sx : (((q j).sum (r j)).equiv (.inr x)).val = (q j).size + ((r j).equiv x).val := rfl
    simp only [sequence,sx,Nat.not_lt_of_ge (Nat.le_add_right _ _),decide_false,Bool.cond_false,
      Nat.add_sub_cancel_left,gc,TapeSequence.rule]
    cases n j x h <;> rfl

end EffectiveRows
end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingCore
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective transitions for fixed controllers and repeated digit calls -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.EffectiveRows
open CommonAlphabet IntegerMultiplication TM

variable {A I C V : Type} {D : ℕ → Type}

theorem finiteTable₂_eq [Inhabited V] (s : CNumbering C) (a : CNumbering A) (f : C → A → V)
    (u : C) (v : A) : finiteTable₂ s a f (s.equiv u).val (a.equiv v).val = f u v := by
  simp [finiteTable₂,List.getD_eq_getElem?_getD]

theorem primrec_finiteTable₂ [Inhabited V] [Primcodable V]
    (s : CNumbering C) (a : CNumbering A) (f : C → A → V) : Primrec₂ (finiteTable₂ s a f) :=
  (Primrec.list_getD default).comp ((Primrec.list_getD []).comp (Primrec.const _) Primrec.fst) Primrec.snd

/-- A physically fixed controller contributes a constant table independent of the family index. -/
theorem constant (a : CNumbering A) (i : CNumbering I) (s : CNumbering C) (m : Rule A C I) :
    EffectiveRows a i (fun _ => s) (fun _ => m) := by
  let row := fun q h => (m q h).map fun z => ((s.equiv z.1).val,((i.arrow (a.prod CNumbering.move)).equiv z.2).val)
  refine ⟨fun _ p => finiteTable₂ s (i.arrow a) row p.1 p.2,
    (primrec_finiteTable₂ _ _ _).to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd),?_⟩
  exact fun _ _ _ => finiteTable₂_eq _ _ _ _ _

/-- The fixed caller can issue arbitrarily many calls into one indexed digit machine.
The return address and tape moves agree with the physical staging driver. -/
theorem cycle (a : CNumbering A) (i : CNumbering I) (c : CNumbering C)
    (q : ∀ j, CNumbering (D j)) (m : Rule A C I) (callee : ∀ j, Rule A (D j) I)
    (start : ∀ j, D j) (resume : C) (paused : C → Bool)
    (entry : Computable fun j => ((q j).equiv (start j)).val)
    (h : EffectiveRows a i q callee) :
    EffectiveRows a i (fun j => c.sum (q j))
      (fun j => (StagingCycle.Driver.mk m (callee j) paused (start j) resume).rule) := by
  obtain ⟨f,hf,fc⟩ := h
  let out := fun s r => (m s r).map fun z => ((c.equiv z.1).val,((i.arrow (a.prod CNumbering.move)).equiv z.2).val)
  let call := Routing.lookup c fun s => (paused s).toNat
  let row (j : ℕ) (p : ℕ × ℕ) :=
    bif decide (p.1 < c.size) then
      bif decide (call p.1 = 1) then
        some ((finiteTable₂ c (i.arrow a) out p.1 p.2).getD
          (c.size+((q j).equiv (start j)).val,holdRank a i p.2))
      else finiteTable₂ c (i.arrow a) out p.1 p.2
    else
      some (((f j (p.1-c.size,p.2)).map (fun z => (c.size+z.1,z.2))).getD
        ((c.equiv resume).val,holdRank a i p.2))
  let X := ℕ × (ℕ × ℕ)
  have state : Computable fun x : X => x.2.1 := Computable.fst.comp Computable.snd
  have read : Computable fun x : X => x.2.2 := Computable.snd.comp Computable.snd
  have hold := (Routing.primrec_lookup (i.arrow a) (fun r => ((i.arrow (a.prod CNumbering.move)).equiv
    (fun k => (r k,Move.stay))).val)).to_comp.comp read
  have localRow := (primrec_finiteTable₂ c (i.arrow a) out).to_comp.comp state read
  have test := (Primrec.eq.decide.to_comp.comp ((Routing.primrec_lookup c _).to_comp.comp state)
    (Computable.const 1) : Computable fun x : X => decide (call x.2.1 = 1))
  have fallback := (Primrec.nat_add.to_comp.comp (Computable.const c.size) (entry.comp Computable.fst)).pair hold
  have first := Computable.cond test (Computable.option_some.comp (Computable.option_getD localRow fallback)) localRow
  have inner := hf.comp (Computable.fst (α:=ℕ) (β:=ℕ × ℕ))
      ((Primrec.nat_sub.to_comp.comp state (Computable.const c.size)).pair read)
  have shift : Computable₂ fun (_ : X) (z : ℕ × ℕ) => (c.size+z.1,z.2) :=
    (Primrec.nat_add.to_comp.comp (Computable.const c.size) (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd)
  have second := Computable.option_some.comp (Computable.option_getD (Computable.option_map inner shift)
    ((Computable.const (c.equiv resume).val).pair hold))
  refine ⟨row,(Computable.cond (Primrec.nat_lt.decide.to_comp.comp state (Computable.const c.size))
    first second).to₂,?_⟩
  intro j s r
  cases s with
  | inl s =>
    have rank : ((c.sum (q j)).equiv (.inl s)).val = (c.equiv s).val := rfl
    simp only [row,rank,(c.equiv s).isLt,decide_true,Bool.cond_true,finiteTable₂_eq,call,
      Routing.lookup_rank,StagingCycle.Driver.rule,holdRank,out]
    cases m s r with
    | none => cases paused s <;> rfl
    | some z => cases paused s <;> rfl
  | inr s =>
    have rank : ((c.sum (q j)).equiv (.inr s)).val = c.size+((q j).equiv s).val := rfl
    simp only [row,rank,Nat.not_lt_of_ge (Nat.le_add_right _ _),decide_false,Bool.cond_false,
      Nat.add_sub_cancel_left,fc,holdRank,Routing.lookup_rank,StagingCycle.Driver.rule]
    cases callee j s r <;> rfl

end Generator.EffectiveRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingDigit
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective physical digit-call rows on the staging bank -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator
open CommonAlphabet IntegerMultiplication TM

namespace EffectiveRows
variable {A B I : Type} {Q : ℕ → Type}
variable (a : CNumbering A) (b : CNumbering B) (i : CNumbering I)
    (q : ∀ j, CNumbering (Q j)) (m : ∀ j, Rule A (Q j) I)

/-- Apply a fixed read/write track translation, preserving the current head symbol's auxiliary tracks. -/
theorem symbols (track : StagingBank.Track A B) (base : EffectiveRows a i q m) :
    EffectiveRows b i q (fun j => StagingBank.symbols track (m j)) := by
  obtain ⟨f,hf,correct⟩ := base
  let read := Routing.lookup (i.arrow b) fun h => ((i.arrow a).equiv (track.read ∘ h)).val
  let write := Routing.lookup₂ (i.arrow b) (i.arrow (a.prod CNumbering.move)) fun h op =>
    ((i.arrow (b.prod CNumbering.move)).equiv (fun k => (track.write (h k) (op k).1,(op k).2))).val
  let row (j : ℕ) (p : ℕ × ℕ) := (f j (p.1,read p.2)).map (fun z => (z.1,write p.2 z.2))
  have hr : Computable read := (Routing.primrec_lookup _ _).to_comp
  have hw : Computable₂ write := (Routing.primrec_lookup₂ _ _ _).to_comp
  refine ⟨row,Computable.option_map (hf.comp Computable.fst
    ((Computable.fst.comp Computable.snd).pair (hr.comp (Computable.snd.comp Computable.snd))))
    ((Computable.fst.comp Computable.snd).pair (hw.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst)) (Computable.snd.comp Computable.snd))),?_⟩
  intro j s h
  simp only [row,read,Routing.lookup_rank,correct,StagingBank.symbols]
  cases m j s (track.read ∘ h) with
  | none => rfl
  | some z => simp [write,Routing.lookup₂_rank]

end EffectiveRows

namespace StagedDigit
open StagingPorts

variable {X J I : Type} {Q : ℕ → Type} [DecidableEq J] [DecidableEq X] [Fintype I]
variable (q : ∀ j, CNumbering (Q j))

theorem size (eff : Computable fun j => (q j).size) :
    Computable fun j => (states (I:=I) q j).size :=
  Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (Computable.const _) eff) (Computable.const _)

theorem start : Computable fun j => ((states (I:=I) q j).equiv StagingDigit.start).val :=
  Computable.const ((fixed StagingCopy.Phase).equiv .start).val

/-- The reset and copy routines have fixed tables. The indexed source table is
executed on a fixed route between them, with its actual entry rank. -/
theorem rows (a : CNumbering (StagingReset.Symbol X)) (i : CommonAlphabet.CNumbering I) (bank : CNumbering (Bank J I))
    (one : J) (e : Encoding X) (s : X) (hs : ∀ t, s ≠ e.embed t)
    (m : ∀ j, Rule Public.Letter (Q j) (Pipeline.Index I)) (entry : ∀ j, Q j)
    (eff : EffectiveRows CNumbering.publicLetter (CNumbering.publicIndex i) q m)
    (count : Computable fun j => (q j).size)
    (beginEff : Computable fun j => ((q j).equiv (entry j)).val) :
    EffectiveRows a bank (states q) (fun j => StagingDigit.rule one e s hs (m j) (entry j)) := by
  have call := (EffectiveRows.symbols _ a _ q m (markTrack e.read e.embed) eff).route (publicRoute one) bank
  have first := EffectiveRows.constant a bank (fixed StagingCopy.Phase) (StagingOffer.rule one e s hs)
  have mid := first.seq call (Computable.const _) entry beginEff
  have clear := EffectiveRows.constant a bank (fixed (Option I → Reset.Phase))
      (StagingPrivate.working_rule J I (e.embed none))
  exact mid.seq clear (Primrec.nat_add.to_comp.comp (Computable.const _) count)
    (fun _ _ => Reset.Phase.seekLeft) (Computable.const _)

end StagedDigit
end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingOutput
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective transition tables for publication, fencing and output mirroring

These operations use fixed finite tables to transform the head symbols and commands.
Only the program-counter rank and the index of the source machine vary. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.EffectiveRows

open CommonAlphabet IntegerMultiplication TM Routing
variable {A I : Type} {Q : ℕ → Type} {a : CNumbering A} {i : CNumbering I}
    {q : ∀ j, CNumbering (Q j)} {m : ∀ j, Rule A (Q j) I}

/-- The additional publication phase begins after the source program halts. -/
theorem publish [DecidableEq I] (eff : EffectiveRows a i q m) (src : I)
    (decode : A → Option Bool) (bit : Bool → A) :
    EffectiveRows a i.option (fun j => (q j).option)
      (fun j => StagingPublish.rule (m j) src decode bit) := by
  obtain ⟨rows,hr,rc⟩ := eff
  let outer := i.option.arrow a
  let inner := i.arrow (a.prod CNumbering.move)
  let actions := i.option.arrow (a.prod CNumbering.move)
  let narrow := lookup outer fun h => ((i.arrow a).equiv fun k => h (some k)).val
  let live := lookup outer fun h => (decode (h (some src))).isSome.toNat
  let copy := lookup outer fun h => (actions.equiv
    (copyingMoves src bit ((decode (h (some src))).getD false) h)).val
  let extend := lookup₂ outer inner fun h op => (actions.equiv fun
    | none => (h none, Move.stay)
    | some k => op k).val
  let eval (j : ℕ) (p : ℕ × ℕ) :=
    bif decide (p.1 = 0) then
      bif decide (live p.2 = 0) then none else some (0,copy p.2)
    else
      some (((rows j (p.1-1,narrow p.2)).map (fun z => (z.1+1,extend p.2 z.2))).getD
        (0,holdRank a i.option p.2))
  refine ⟨eval,?_,?_⟩
  · have nar : Computable narrow := (primrec_lookup _ _).to_comp
    have li : Computable live := (primrec_lookup _ _).to_comp
    have cp : Computable copy := (primrec_lookup _ _).to_comp
    have ext : Computable₂ extend := (primrec_lookup₂ _ _ _).to_comp
    have stay : Computable (holdRank a i.option) := (primrec_lookup _ _).to_comp
    have call := hr.comp idx ((Primrec.nat_sub.to_comp.comp state (Computable.const 1)).pair (nar.comp heads))
    have put : Computable (fun x : X => (rows x.1 (x.2.1-1,narrow x.2.2)).map (fun z => (z.1+1,extend x.2.2 z.2))) := Computable.option_map call
      ((Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)).pair
        (ext.comp (heads.comp Computable.fst) (Computable.snd.comp Computable.snd)))
    apply Computable.cond (Primrec.eq.decide.to_comp.comp state (Computable.const 0))
    · exact Computable.cond (Primrec.eq.decide.to_comp.comp (li.comp heads) (Computable.const 0))
        (Computable.const none) (Computable.option_some.comp ((Computable.const 0).pair (cp.comp heads)))
    · exact Computable.option_some.comp (Computable.option_getD put ((Computable.const 0).pair (stay.comp heads)))
  · intro j s h
    cases s with
    | none =>
      simp only [eval,StackRows.option_none,decide_true,Bool.cond_true,live,copy,outer,lookup_rank,StagingPublish.rule]
      cases decode (h (some src)) with
      | none => rfl
      | some b =>
        simp only [Option.isSome_some, Bool.toNat_true, Nat.one_ne_zero, decide_false,
          Bool.cond_false, Option.getD_some, Option.map_some, Option.some.injEq, Prod.mk.injEq,
          StackRows.option_none, true_and]
        apply congrArg (fun t => ((i.option.arrow (a.prod CNumbering.move)).equiv t).val)
        funext k
        cases k <;> rfl
    | some s =>
      simp only [eval,StackRows.option_some,Nat.add_one_ne_zero,decide_false,Bool.cond_false,Nat.add_sub_cancel,
        narrow,outer,lookup_rank,rc,StagingPublish.rule]
      cases m j s (fun k => h (some k)) with
      | none => simp [holdRank,lookup_rank]
      | some z =>
        simp [extend,outer,inner,lookup₂_rank,actions]
        apply congrArg (fun t => ((i.option.arrow (a.prod CNumbering.move)).equiv t).val)
        funext k
        cases k <;> rfl

/-- The active and aborted halves of the guarded state numbering have equal length. -/
theorem guard_false_rank {T : Type} (r : CNumbering T) (t : T) :
    ((CNumbering.bool.prod r).equiv (false,t)).val = (r.equiv t).val := by
  change (r.equiv t).val + r.size * 0 = _
  simp

theorem guard_true_rank {T : Type} (r : CNumbering T) (t : T) :
    ((CNumbering.bool.prod r).equiv (true,t)).val = (r.equiv t).val + r.size := by
  change (r.equiv t).val + r.size * 1 = _
  simp

/-- Fence checks use the source action and read vector, both over fixed finite banks. -/
theorem fence [Fintype I] (eff : EffectiveRows a i q m)
    (letters : CNumbering (Uniform.Fence.Symbol A)) (size : Computable fun j => (q j).size) :
    EffectiveRows letters i (fun j => CNumbering.bool.prod (q j)) (fun j => Uniform.Fence.guard (m j)) := by
  obtain ⟨rows,hr,rc⟩ := eff
  let outer := i.arrow letters
  let inner := i.arrow (a.prod CNumbering.move)
  let actions := i.arrow (letters.prod CNumbering.move)
  let narrow := lookup outer fun h => ((i.arrow a).equiv fun k => (h k).1).val
  let permit := lookup₂ outer inner fun h op => (decide (∀ k, Uniform.Fence.permits (h k).2 (op k).2 = true)).toNat
  let emit := lookup₂ outer inner fun h op => (actions.equiv fun k => (((op k).1,(h k).2),(op k).2)).val
  let eval (j : ℕ) (p : ℕ × ℕ) :=
    bif decide (p.1 < (q j).size) then
      (rows j (p.1,narrow p.2)).map fun z =>
        bif decide (permit p.2 z.2 = 0) then (p.1 + (q j).size,holdRank letters i p.2)
        else (z.1,emit p.2 z.2)
    else none
  refine ⟨eval,?_,?_⟩
  · have nar : Computable narrow := (primrec_lookup _ _).to_comp
    have chk : Computable₂ permit := (primrec_lookup₂ _ _ _).to_comp
    have put : Computable₂ emit := (primrec_lookup₂ _ _ _).to_comp
    have stay : Computable (holdRank letters i) := (primrec_lookup _ _).to_comp
    have call := hr.comp idx (state.pair (nar.comp heads))
    have num := size.comp idx
    have mask : Computable (fun t : X × (ℕ × ℕ) => permit t.1.2.2 t.2.2) := chk.comp (heads.comp Computable.fst) (Computable.snd.comp Computable.snd)
    apply Computable.cond (Primrec.nat_lt.decide.to_comp.comp state num) _ (Computable.const none)
    apply Computable.option_map call
    exact Computable.cond (Primrec.eq.decide.to_comp.comp mask (Computable.const 0))
      ((Primrec.nat_add.to_comp.comp (state.comp Computable.fst) (num.comp Computable.fst)).pair
        (stay.comp (heads.comp Computable.fst)))
      ((Computable.fst.comp Computable.snd).pair (put.comp (heads.comp Computable.fst)
        (Computable.snd.comp Computable.snd)))
  · rintro j ⟨flag,s⟩ h
    cases flag with
    | true =>
      simp [eval,guard_true_rank,Nat.not_lt_of_ge (Nat.le_add_left _ _),Uniform.Fence.guard]
    | false =>
      simp only [eval,guard_false_rank,((q j).equiv s).isLt,decide_true,Bool.cond_true,
        narrow,outer,lookup_rank,rc,Uniform.Fence.guard,Bool.false_eq_true,ite_false, if_false]
      cases ev : m j s (fun k => (h k).1) with
      | none => rfl
      | some z =>
        rcases z with ⟨target,op⟩
        by_cases ok : ∀ k, Uniform.Fence.permits (h k).2 (op k).2 = true
        · simp [permit,emit,outer,inner,actions,lookup₂_rank,ok,guard_false_rank]
        · simp [permit,outer,inner,lookup₂_rank,ok,guard_true_rank,holdRank,lookup_rank]

theorem size_fenced_publication (size : Computable fun j => (q j).size) :
    Computable fun j => (CNumbering.bool.prod (q j).option).size :=
  Primrec.nat_mul.to_comp.comp (Computable.const 2) (Primrec.succ.to_comp.comp size)

theorem entry_fenced_publication (entry : ∀ j, Q j)
    (start : Computable fun j => ((q j).equiv (entry j)).val) :
    Computable fun j => ((CNumbering.bool.prod (q j).option).equiv (false,some (entry j))).val := by
  simpa only [guard_false_rank,StackRows.option_some] using (Primrec.succ.to_comp.comp start)

end Generator.EffectiveRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStaged
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal transition-table generation for protected split candidates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Staged
open CommonAlphabet IntegerMultiplication TM ChunkControl

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {Q : ℕ → Type} (d : Driver)

variable (i : CommonAlphabet.CNumbering I) (q : ∀ j, CNumbering (Q j))
    (g : ∀ j, Rule Public.Letter (Q j) (Pipeline.Index I)) (e : ∀ j, Q j)

omit [DecidableEq I] in
theorem size (hq : Computable fun j => (q j).size) :
    Computable fun j => (states (I:=I) d q j).size :=
  EffectiveRows.size_fenced_publication <|
    Primrec.nat_add.to_comp.comp (Computable.const _) (StagedDigit.size (I:=I) q hq)

omit [DecidableEq I] in
theorem start : Computable fun j => ((states d q j).equiv (entry (I:=I) d (Q j))).val :=
  EffectiveRows.entry_fenced_publication _ (Computable.const _)

/-- The protected stage's actual transition function has uniformly computable numerical rows.
The controller axis and cell alphabet depend on the fixed driver alone. -/
theorem rows (hq : Computable fun j => (q j).size)
    (he : Computable fun j => ((q j).equiv (e j)).val)
    (hg : EffectiveRows CNumbering.publicLetter (CNumbering.publicIndex i) q g) :
    EffectiveRows (num (StagingProtection.Cell d)) (num (StagingOuter.Axis d I)).option.option
      (states d q) (fun j => StagingProduct.guarded d (g j) (e j)) := by
  let : DecidableEq (StagingControl.Letter d) := Classical.decEq _
  let : Fintype (StagingOuter.Axis d I) := Fintype.ofFinite _
  let al := num (StagingOuter.Letter d)
  let ix := num (StagingOuter.Axis d I)
  let ct := num (StagingControl.State d)
  let dt := StagedDigit.states (I:=I) q
  let digit := fun j => StagingProduct.digit d (g j) (e j)
  have digitRows : EffectiveRows al ix dt digit := StagedDigit.rows q al i ix (StagingOpen.one d)
    (StagingLetters.encoding d) (StagingLetters.sentinel d) (StagingLetters.reserved d) g e hg hq he
  have cycle := EffectiveRows.cycle al ix ct dt (StagingOuter.controller d) digit
    (fun _ => StagingDigit.start) (.inl (ChunkDispatch.start (StagingOpen.cmd d) .collect))
    (StagingControl.digit d) (StagedDigit.start q) digitRows
  have pub := cycle.publish (StagingOuterOutput.source d) (StagingOuterOutput.decode d) (StagingOuterOutput.bit d)
  have fullSize : Computable fun j => ((ct.sum (dt j)).option).size :=
    Primrec.succ.to_comp.comp (Primrec.nat_add.to_comp.comp (Computable.const _) (StagedDigit.size q hq))
  exact (pub.fence (num (StagingProtection.Cell d)) fullSize).mirror (StagingProtection.clean d) none

end
end Generator.Staged

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingReject
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective rows for the retry-on-rejection rule -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.EffectiveRows

open CommonAlphabet IntegerMultiplication TM

variable {A I : Type} {Q : ℕ → Type} {a : CNumbering A} {i : CNumbering I}
    {q : ∀ j, CNumbering (Q j)} {m : ∀ j, Rule A (Q j) I}

/-- A rejected state repeats its current head letters without moving. -/
theorem reject (eff : EffectiveRows a i q m) (rejects : ∀ j, Q j → Bool)
    (flag : ℕ → ℕ → Bool) (hf : Computable₂ flag)
    (correct : ∀ j s, flag j ((q j).equiv s).val = rejects j s) :
    EffectiveRows a i q (fun j => StagingReject.rule (rejects j) (m j)) := by
  obtain ⟨rows,hr,rc⟩ := eff
  let full (j : ℕ) (p : ℕ × ℕ) :=
    bif flag j p.1 then some (p.1,holdRank a i p.2) else rows j p
  refine ⟨full,?_,?_⟩
  · let X := ℕ × (ℕ × ℕ)
    have state : Computable (fun x : X => x.2.1) := Computable.fst.comp Computable.snd
    have head : Computable (fun x : X => x.2.2) := Computable.snd.comp Computable.snd
    have held : Computable (holdRank a i) := (Routing.primrec_lookup _ _).to_comp
    exact (Computable.cond (hf.comp Computable.fst state)
      (Computable.option_some.comp (state.pair (held.comp head))) hr).to₂
  · intro j s h
    simp only [full,correct,StagingReject.rule]
    cases rejects j s with
    | false => exact rc j s h
    | true => simp [holdRank,Routing.lookup_rank]

theorem computable_boolFirst (count : ℕ → ℕ) (h : Computable count) : Computable₂ (boolFirst count) :=
  (Primrec.nat_le.decide.to_comp.comp (h.comp Computable.fst) Computable.snd).to₂

theorem boolFirst_correct {T : Type} (r : CNumbering T) (z : Bool × T) :
    decide (r.size ≤ ((CNumbering.bool.prod r).equiv z).val) = z.1 := by
  rcases z with ⟨b,t⟩
  cases b with
  | false => simp [guard_false_rank,Nat.not_le_of_gt (r.equiv t).isLt]
  | true => simp [guard_true_rank]

/-- Self-loops on aborted runs are effective for a varying family of guarded controllers. -/
theorem reject_boolFirst {prog : ∀ j, Rule A (Bool × Q j) I}
    (eff : EffectiveRows a i (fun j => CNumbering.bool.prod (q j)) prog)
    (size : Computable fun j => (q j).size) :
    EffectiveRows a i (fun j => CNumbering.bool.prod (q j))
      (fun j => StagingReject.rule Prod.fst (prog j)) :=
  eff.reject (fun _ => Prod.fst) (boolFirst fun j => (q j).size) (computable_boolFirst _ size)
    (fun j s => boolFirst_correct (q j) s)

end Generator.EffectiveRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagedAttempt
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective rows and emitted ROMs for complete split attempts -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator

open CommonAlphabet IntegerMultiplication TM
variable {A I : Type} {Q : ℕ → Type}

theorem EffectiveRows.reindex {a : CNumbering A} {i : CommonAlphabet.CNumbering I}
    {q : ∀ j, CNumbering (Q j)} {m : ∀ j, Rule A (Q j) I}
    (h : EffectiveRows a i q m) (j : ℕ → ℕ) (hj : Computable j) :
    EffectiveRows (Q:=fun l => Q (j l)) a i (fun l => q (j l)) (fun l => m (j l)) := by
  obtain ⟨r,hr,rc⟩ := h
  exact ⟨fun l => r (j l),hr.comp (hj.comp Computable.fst) Computable.snd, fun l => rc (j l)⟩

namespace Staged
open ChunkControl
noncomputable section

variable [Fintype I] [DecidableEq I] (d : Driver)
variable (i : CommonAlphabet.CNumbering I) (q : ∀ j, CNumbering (Q j))
    (g : ∀ j, Rule Public.Letter (Q j) (Pipeline.Index I)) (e : ∀ j, Q j)

/-- A rejected guard sticks forever, so only completed products are observable halts. -/
theorem successful_rows (hq : Computable fun j => (q j).size)
    (he : Computable fun j => ((q j).equiv (e j)).val)
    (hg : EffectiveRows CNumbering.publicLetter (CNumbering.publicIndex i) q g) :
    EffectiveRows (num (StagingProtection.Cell d)) (num (StagingOuter.Axis d I)).option.option
      (states d q) (fun j => StagingReject.successful d (g j) (e j)) := by
  have inner : Computable fun j => (((num (StagingControl.State d)).sum
    (StagedDigit.states (I:=I) q j)).option).size := Primrec.succ.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.const _) (StagedDigit.size q hq))
  exact (rows d i q g e hq he hg).reject_boolFirst inner

end
end Staged
end Generator

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorIndexedRules
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed fallback and all split candidates share one ROM generator -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.IndexedRules
open CommonAlphabet IntegerMultiplication TM Universal

theorem computable_template : Computable template :=
  Primrec.succ.to_comp.comp (Computable.fst.comp Primrec.unpair.to_comp)

theorem computable_split : Computable split :=
  Computable.snd.comp Primrec.unpair.to_comp

variable {A I F : Type} {Q : ℕ → Type}
variable (fallback : Rule A F I) (fast : ∀ i, Rule A (Q i) I)

/-- At index zero the finite schoolbook table is a literal constant. All positive indices
use the real rows and state numbering of their split candidates. -/
theorem emit {M : ℕ} (enum : Tag A I ≃ Fin (M+1)) (reads : List (I → A))
    (s : CNumbering F) (q : ∀ i, CNumbering (Q i)) (f : F) (e : ∀ i, Q i)
    (h : Computable fun i => GeneratorPipeline.symbolWord enum
      (Reindex.encode (q i).equiv (e i) (fast i) reads)) :
    let out := fun i => GeneratorPipeline.symbolWord enum
      (Reindex.encode ((states s q i).equiv) (entry f e i) (rule fallback fast i) reads)
    Computable out ∧ ∃ c : Turing.ToPartrec.Code, ∀ i, out i ∈ c.eval (unaryInput i) := by
  let out := fun i => GeneratorPipeline.symbolWord enum
      (Reindex.encode ((states s q i).equiv) (entry f e i) (rule fallback fast i) reads)
  have raw := Computable.cond (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const 0))
    (Computable.const (out 0)) (h.comp (Primrec.nat_sub.to_comp.comp Computable.id (Computable.const 1)))
  have eff : Computable out := raw.of_eq fun i => by cases i <;> simp [out,states,entry,rule]
  obtain ⟨c,hc⟩ := exists_unary_list_code _ eff
  exact ⟨eff,c,fun i => by rw [hc]; exact Part.mem_some _⟩

end Generator.IndexedRules

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingSerializeRowsStates
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # State addresses of the two-tape staged operand serializer -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.SerializeRows

open CommonAlphabet StagingSerialize

theorem size : Computable fun k => (states k).size := by
  change Computable fun k : ℕ => 9+(2^k+(header k).length)
  simp only [header_length]
  exact Primrec.nat_add.to_comp.comp (Computable.const 9) (Primrec.nat_add.to_comp.comp
    (KernelComputableAddress.primrec_pow (Primrec.const 2) Primrec.id).to_comp
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id) (Computable.const 3)))

end Generator.SerializeRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagedPrelude
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective numerical rows of the routed public startup -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Staged
open CommonAlphabet IntegerMultiplication TM ChunkControl
noncomputable section

variable {I P : Type} [Fintype I] [DecidableEq I] [Finite P] (d : Driver)
    [DecidableEq (StagingControl.Letter d)]

theorem preSize : Computable fun k => (preNum P k).size :=
  Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp SerializeRows.size (Computable.const _))
    (Computable.const _)

/-- All startup operations other than the varying split counter belong to fixed finite controls.
The rejected serialization state is identified by its literal code before sequencing. -/
theorem preRows (a : CNumbering (StagingProtection.Cell d))
    (sr : EffectiveRows a CNumbering.bool SerializeRows.states (StagingSerialize.rule d))
    (wd : Rule (StagingProtection.Cell d) P Bool) (ws : P) (sep : StagingControl.Letter d) :
    EffectiveRows a (tapeNum d I) (preNum P)
      (fun k => StagingStartup.prelude_ d k wd ws sep) := by
  let r := fun (_ k : ℕ) => decide (k=8)
  have hr : Computable₂ r := (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 8)).to₂
  have rc (k) (s : StagingSerialize.Phase k) :
      r k ((SerializeRows.states k).equiv s).val = StagingStartup.rejected k s := by
    change decide (SerializeRows.rank s = 8) = _
    rw [← SerializeRows.rank_rejected k]
    have eqr : SerializeRows.rank s = SerializeRows.rank (.rejected : StagingSerialize.Phase k) ↔ s = .rejected :=
      Fin.val_inj.trans (SerializeRows.states k).equiv.injective.eq_iff
    simp only [eqr]
    cases s <;> rfl
  let stages := tapeNum d I
  have first := (EffectiveRows.reject sr StagingStartup.rejected r hr rc).route
    (Pipeline.inputRoute (StagingStartup.inputReg d)) stages
  have width := (EffectiveRows.constant a CNumbering.bool (num P) wd).route
    (StagingStartup.publicRoute _) stages
  have mark := (EffectiveRows.constant a (num (StagingMarks.W d I)) (num (Option Uniform.FenceInit.Control))
    (StagingMarks.rule d sep)).route (StagingStartup.markRoute d) stages
  exact (first.seq width SerializeRows.size (fun _ => ws) (Computable.const _)).seq mark
    (Primrec.nat_add.to_comp.comp SerializeRows.size (Computable.const _)) (fun _ => none) (Computable.const _)

end
end Generator.Staged

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingSerializeRowsHeader
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the literal letters of a staged serialization header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.SerializeRows

open IntegerMultiplication.Code

private theorem tallyBytes_primrec : Primrec tallyBytes :=
  Primrec.nat_rec' Primrec.id (Primrec.const [1])
    (Primrec.list_cons.comp (Primrec.const 0) (Primrec.list_cons.comp (Primrec.const 1)
      (Primrec.snd.comp Primrec.snd))).to₂

private theorem tallyBytes_eq (k : ℕ) : tallyBytes k = (send (tally k)).spell.map codeLetter := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tally_succ]
    change 0::1::tallyBytes k = 0::1::((send (tally k)).spell.map codeLetter)
    rw [ih]

theorem computable_headerLetter : Computable₂ headerLetter :=
  ((Primrec.list_getD 0).comp (Primrec.list_cons.comp (Primrec.const 0)
    (Primrec.list_append.comp (tallyBytes_primrec.comp Primrec.fst) (Primrec.const [0]))) Primrec.snd).to_comp.to₂

theorem headerLetter_get (k : ℕ) (j : Fin (StagingSerialize.header k).length) :
    headerLetter k j.val = codeLetter (StagingSerialize.header k)[j] := by
  have eq : 0::tallyBytes k ++ [0] = (StagingSerialize.header k).map codeLetter := by
    simp [StagingSerialize.header,tallyBytes_eq,codeLetter]
  have hj : j.val < ((StagingSerialize.header k).map codeLetter).length := by simpa using j.isLt
  rw [headerLetter,eq,List.getD_eq_getElem _ 0 hj,List.getElem_map]
  simp only [Fin.getElem_fin]

end Generator.SerializeRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingSerializeRowsTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_none _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.option_some _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_rank _root_.OAI.Computability.NearSquareRoot.Generator.SyntaxAddress.numbering_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Padding.fixed_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingFallback.read_embed _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed instruction cases and counter destinations of the staged serializer -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.SerializeRows

open CommonAlphabet IntegerMultiplication TM Code StagingSerialize
open ChunkControl (Driver)
open StagingProtection (Cell)

theorem resolves (d : Driver) (a : CommonAlphabet.CNumbering (Cell d)) (k : ℕ) (s : Phase k) (h : Bool → Cell d) :
    resolve k (rank s) (instruction d a (phaseMode s) h) =
      (StagingSerialize.rule d k s h).map fun z =>
        (rank z.1,((CNumbering.bool.arrow (a.prod CNumbering.move)).equiv z.2).val) := by
  cases s with
  | turn | ready | rejected => rfl
  | payload b => cases b <;> rfl
  | back =>
    cases hh : (read d (h false)).isSome <;>
      simp [phaseMode,instruction,StagingSerialize.rule,resolve,destination,hh]
  | returnIn =>
    cases hh : (read d (h false)).isSome <;>
      simp [phaseMode,instruction,StagingSerialize.rule,resolve,destination,hh]
  | returnOut =>
    cases hh : (read d (h true)).isSome <;>
      simp [phaseMode,instruction,StagingSerialize.rule,resolve,destination,hh]
  | scan =>
    rcases hh : read d (h false) with _ | ((_ | _) | _ | _) <;>
      simp [phaseMode,instruction,StagingSerialize.rule,resolve,destination,hh]
  | check j =>
    rcases hh : read d (h false) with _ | ((_ | _) | _ | _) <;>
      simp [phaseMode,instruction,StagingSerialize.rule,resolve,destination,hh]
  | header j =>
    rcases hh : (header k)[j] with (_ | _) | _ | _ <;>
      simp [phaseMode,headerMode,instruction,StagingSerialize.rule,resolve,destination,hh]

end Generator.SerializeRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagingSerializeRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable physical transition rows for the staged operand serializer -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.SerializeRows

open CommonAlphabet IntegerMultiplication StagingSerialize
open ChunkControl (Driver)
open StagingProtection (Cell)

private theorem headerMode_val (l : Code.Ltr) : (headerMode l).val = 10+codeLetter l := by
  rcases l with (_|_)|_|_ <;> rfl

private theorem mode_rank (k : ℕ) (s : Phase k) : mode k (rank s) = (phaseMode s).val := by
  cases s with
  | turn | back | scan | returnIn | returnOut | ready | rejected => rfl
  | payload b => cases b <;> rfl
  | check j =>
    have bound := j.isLt
    simp [mode,phaseMode,show 9+j.val < 9+2^k by omega]
  | header j =>
    simp [mode,phaseMode,headerMode_val,headerLetter_get,
      show ¬9+2^k+j.val < 9 from not_lt_of_ge ((Nat.le_add_right 9 (2^k)).trans (Nat.le_add_right _ j.val)),
      show ¬9+2^k+j.val < 9+2^k from not_lt_of_ge (Nat.le_add_right _ _)]

private theorem compIf {X Y : Type} [Primcodable X] [Primcodable Y] {p : X → Prop}
    [DecidablePred p] {f g : X → Y} (hp : Computable fun x => decide (p x)) (hf : Computable f)
    (hg : Computable g) : Computable fun x => if p x then f x else g x :=
  (Computable.cond hp hf hg).of_eq fun _ => by simp

private theorem power : Computable fun k : ℕ => 2^k :=
  (KernelComputableAddress.primrec_pow (Primrec.const 2) Primrec.id).to_comp

private theorem compMode {X : Type} [Primcodable X] {k q : X → ℕ}
    (hk : Computable k) (hq : Computable q) : Computable fun x => mode (k x) (q x) := by
  have off := Primrec.nat_add.to_comp.comp (Computable.const 9) (power.comp hk)
  exact compIf (Primrec.nat_lt.decide.to_comp.comp hq (Computable.const 9)) hq
    (compIf (Primrec.nat_lt.decide.to_comp.comp hq off) (Computable.const 9)
      (Primrec.nat_add.to_comp.comp (Computable.const 10)
        (computable_headerLetter.comp hk (Primrec.nat_sub.to_comp.comp hq off))))

private theorem compDestination {X : Type} [Primcodable X] {k q t : X → ℕ}
    (hk : Computable k) (hq : Computable q) (ht : Computable t) :
    Computable fun x => destination (k x) (q x) (t x) := by
  have threshold := power.comp hk
  have off := Primrec.nat_add.to_comp.comp (Computable.const 9) threshold
  have len := Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) hk) (Computable.const 3)
  have jc := Computable.succ.comp (Primrec.nat_sub.to_comp.comp hq (Computable.const 9))
  have jh := Computable.succ.comp (Primrec.nat_sub.to_comp.comp hq off)
  exact compIf (Primrec.eq.decide.to_comp.comp ht (Computable.const 9))
    (compIf (Primrec.nat_lt.decide.to_comp.comp jc threshold)
      (Primrec.nat_add.to_comp.comp (Computable.const 9) jc) (Computable.const 0))
    (compIf (Primrec.eq.decide.to_comp.comp ht (Computable.const 10)) off
      (compIf (Primrec.eq.decide.to_comp.comp ht (Computable.const 11))
        (compIf (Primrec.nat_lt.decide.to_comp.comp jh len)
          (Primrec.nat_add.to_comp.comp off jh) (Computable.const 2)) ht))

variable (d : Driver) (a : CommonAlphabet.CNumbering (Cell d))

private theorem field_eq (get : ℕ × ℕ → ℕ) (m : Fin 14) (h : Bool → Cell d) :
    field d a get m.val ((CNumbering.bool.arrow a).equiv h).val = get (instruction d a m h) :=
  Routing.lookup₂_rank _ _ _ m h

private theorem field_eff (get : ℕ × ℕ → ℕ) : Computable₂ (field d a get) :=
  (Routing.primrec_lookup₂ _ _ _).to_comp

private theorem computable_eval : Computable₂ (eval d a) := by
  let X := ℕ × (ℕ × ℕ)
  have hk : Computable fun x : X => x.1 := Computable.fst
  have hq : Computable fun x : X => x.2.1 := Computable.fst.comp Computable.snd
  have hr : Computable fun x : X => x.2.2 := Computable.snd.comp Computable.snd
  have hm := compMode hk hq
  have token := (field_eff d a Prod.fst).comp hm hr
  have action := (field_eff d a Prod.snd).comp hm hr
  exact (compIf (Primrec.eq.decide.to_comp.comp token (Computable.const 12)) (Computable.const none)
    (Computable.option_some.comp ((compDestination hk hq token).pair action))).to₂

/-- Every numerical row agrees with both physical writes and head moves,
including halt at the accepting and rejecting controls. -/
theorem rows : EffectiveRows a CNumbering.bool states (StagingSerialize.rule d) := by
  refine ⟨eval d a,computable_eval d a,fun k s h => ?_⟩
  change resolve k (rank s) (field d a Prod.fst (mode k (rank s)) _,field d a Prod.snd (mode k (rank s)) _) = _
  rw [mode_rank,field_eq,field_eq]
  exact resolves d a k s h

end Generator.SerializeRows

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagedPositive
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective rows of the complete positive branch with the paper's index convention -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Staged
open CommonAlphabet IntegerMultiplication TM ChunkControl
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {Q : ℕ → Type} (d : Driver)
    [DecidableEq (StagingControl.Letter d)] (C : ℕ)
variable (i : CommonAlphabet.CNumbering I) (q : ∀ j, CNumbering (Q j))
    (g : ∀ j, Rule Public.Letter (Q j) (Pipeline.Index I)) (e : ∀ j, Q j)

omit [DecidableEq I] [DecidableEq (StagingControl.Letter d)] in
theorem positive_size (hq : Computable fun j => (q j).size) :
    Computable fun l => (positiveStates (I:=I) d C q l).size :=
  Primrec.nat_add.to_comp.comp (preSize.comp IndexedRules.computable_split)
    ((size d q hq).comp IndexedRules.computable_template)

omit [DecidableEq I] [DecidableEq (StagingControl.Letter d)] in
theorem positive_start :
    Computable fun l => ((positiveStates (I:=I) d C q l).equiv (positiveStart (I:=I) (Q:=Q) d C l)).val :=
  (Computable.const 9).of_eq fun l => by
    change 9 = SerializeRows.rank (StagingSerialize.start (IndexedRules.split l))
    exact (SerializeRows.rank_start _).symm

/-- The serializer checks the exponent on the literal operand, constructs its register
stream, paints the fences, then hands off to the repeated guarded digit calls. -/
theorem positive_rows (hq : Computable fun j => (q j).size)
    (he : Computable fun j => ((q j).equiv (e j)).val)
    (hg : EffectiveRows CNumbering.publicLetter (CNumbering.publicIndex i) q g) :
    EffectiveRows (num (StagingProtection.Cell d)) (tapeNum d I) (positiveStates d C q)
      (positive d C g e) := by
  let a := num (StagingProtection.Cell d)
  have prep := (preRows (I:=I) d a (SerializeRows.rows d a) (StagingWidth.rule d C)
    (StagingWidth.start C) (StagingWidth.delimiter d)).reindex _ IndexedRules.computable_split
  have run := ((successful_rows d i q g e hq he hg).route (Pipeline.coreRoute _) (tapeNum d I)).reindex _
    IndexedRules.computable_template
  exact prep.seq run (preSize.comp IndexedRules.computable_split)
    (fun l => entry (I:=I) d (Q (IndexedRules.template l))) ((start d q).comp IndexedRules.computable_template)

end
end Generator.Staged

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagedPrograms
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The indexed candidate source consumed by the physical race -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Staged
open CommonAlphabet IntegerMultiplication TM ChunkControl GeneratorInputRun
noncomputable section

variable {I F : Type} [Fintype I] [DecidableEq I] [Finite F] {Q : ℕ → Type}
    (d : Driver) [DecidableEq (StagingControl.Letter d)] (C : ℕ)
variable (i : CommonAlphabet.CNumbering I) (q : ∀ j, CNumbering (Q j))
    (g : ∀ j, Rule Public.Letter (Q j) (Pipeline.Index I)) (e : ∀ j, Q j)
    (fallback : Rule (StagingProtection.Cell d) F (StagingFallback.Axes d I)) (f : F)

theorem effective_withFallback {M : ℕ}
    (enum : Universal.Tag (StagingProtection.Cell d) (StagingFallback.Axes d I) ≃ Fin (M+1))
    (hq : Computable fun j => (q j).size) (he : Computable fun j => ((q j).equiv (e j)).val)
    (hg : EffectiveRows CNumbering.publicLetter (CNumbering.publicIndex i) q g) :
    Computable fun l => GeneratorPipeline.symbolWord enum ((withFallback d C q g e fallback f).code l) := by
  let a := num (StagingProtection.Cell d)
  let k := num (StagingFallback.Axes d I)
  let rs := (k.arrow a).all
  let count := positiveStates (I:=I) d C q
  let begin := positiveStart (I:=I) (Q:=Q) d C
  let fast := fullFast d C g e
  obtain ⟨r,hr,correct⟩ := (positive_rows d C i q g e hq he hg).route (StagingFallback.positiveRoute d I) k
  have eff := computable_numbered_program a k count begin fast rs enum r (positive_size d C q hq)
    (positive_start (I:=I) d C q) hr correct
  exact (IndexedRules.emit fallback fast enum rs (num F) count f begin eff).1

end
end Generator.Staged

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagedFinal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal programs for the fallback and every positive pair of parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Staged
open CommonAlphabet IntegerMultiplication TM ChunkControl GeneratorInputRun
noncomputable section

attribute [local instance] OAI.Computability.NearSquareRoot.Generator.Staged.instFinitePC
variable {I : Type} [Fintype I] [DecidableEq I] {Q : ℕ → Type}
    (d : Driver) (C : ℕ)
variable (i : CommonAlphabet.CNumbering I) (q : ∀ j, CNumbering (Q j))
    (g : ∀ j, Rule Public.Letter (Q j) (Pipeline.Index I)) (e : ∀ j, Q j)

attribute [local instance] OAI.Computability.NearSquareRoot.Generator.Staged.instDecidableEqLetter
theorem effective_programs {M : ℕ}
    (enum : Universal.Tag (StagingProtection.Cell d) (StagingFallback.Axes d I) ≃ Fin (M+1))
    (hq : Computable fun j => (q j).size) (he : Computable fun j => ((q j).equiv (e j)).val)
    (hg : EffectiveRows CNumbering.publicLetter (CNumbering.publicIndex i) q g) :
    Computable fun l => GeneratorPipeline.symbolWord enum ((programs d C q g e).code l) :=
  effective_withFallback d C i q g e (StagingFallback.machine d I) StagingFallback.start enum hq he hg

variable {T : ℕ → ℕ → ℕ}

theorem arenaPrograms_effective_q684_oai {S : ℕ → ℕ → ℕ} (f : FixedCandidate.ArenaFiles T S) (d : Driver) (C : ℕ)
    {M : ℕ} (enum : Universal.Tag (StagingProtection.Cell d)
      (StagingFallback.Axes d (Option (GeneratorSyntax.Pack.FixedTapes f.registers))) ≃ Fin (M+1)) :
    Computable fun l => GeneratorPipeline.symbolWord enum ((arenaPrograms f d C).code l) := by
  obtain ⟨hq,he,hg,_⟩ := f.digits_q684
  exact effective_programs d C f.digitBank _ _ _ enum hq he hg

end
end Generator.Staged

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.Generator.Staged.arenaPrograms_effective_q684_oai := @OAI.Computability.NearSquareRoot.Generator.Staged.arenaPrograms_effective_q684_oai
