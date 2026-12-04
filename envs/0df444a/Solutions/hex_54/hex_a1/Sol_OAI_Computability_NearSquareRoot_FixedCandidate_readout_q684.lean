-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.readout_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:15.239419+00:00
-- url     : https://prove2.me/submissions/8dc39910-8ecb-4614-89b5-4f42a018d2b8

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Prog_Compile
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.idx_size _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.ptr_size _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Prog

variable {A : Type} [Fintype A]

variable (U : List (Loc A))


/-- Encapsulate all lists-on-stacks computation as genuine TM computation with alphabet
containing A. Given a successful run from data on stack 0, finish with exactly the
absolute output tape requested (contents of stack 0 at return). Costs linear overhead,
uniform in run despite recursion.
-/
theorem release (p : Prog A) :
    ∃ (X Q I : Type) (_ : Finite X) (_ : Finite Q) (_ : Finite I)
      (sym : A → X) (blank : X) (inp out : I) (_ : inp ≠ out)
      (q : Q) (m : TM.Rule X Q I),
      Function.Injective sym ∧ (∀ a, sym a ≠ blank) ∧
      ∀ (s : List A) (n : ℕ) (r : Reg A), Run [] p (fun i => if i=0 then s else []) n r →
        ∃ finish initTape,
          initTape inp = TM.Tape.loaded blank (s.map sym) ∧
          (∀ i, i ≠ inp → initTape i = TM.Tape.loaded blank []) ∧
          Trace (TM.advance m) ⟨q, initTape⟩ (2*n+1+(r 0).length) finish ∧
          TM.advance m finish = none ∧ TM.whole blank ((r 0).map sym) (finish.tape out) := by
  classical
  let U := sites [] p
  have : Fintype (Ptr U) := Fintype.subtype U.toFinset (by simp)
  have : Fintype (Idx U) := Fintype.subtype (used U).toFinset (by simp)
  refine ⟨Option (Sym U), Option (SM.PC (Sym U) (Pc U) (Ix U)), Option (Ix U), inferInstance, inferInstance, inferInstance,
    fun a => some (.inl a), none, some (some (ix U 0)), none, by simp, some (.inl (pc U [] p)),
    SM.complete (some (ix U 0)) (compile U),
    fun a b e => by simpa using e, by simp, ?_⟩
  intro s n r h
  have hr := Run.compile_ok U h (fun _ e => e) (fun i => by simp) []
  have hi : machine U (pc U [] p) (fun i => if i=0 then s else []) [] =
      SM.origin (pc U [] p) (some (ix U 0)) (s.map Sum.inl) := by
    unfold machine SM.origin
    congr
    funext l
    have hz : (ix U 0).val = 0 := ix_val U _ (by simp [used])
    cases l with
    | none => simp
    | some j =>
      by_cases hj : j=ix U 0
      · subst j
        simp [hz]
      · have e : j.val ≠ 0 := fun hx => hj (Subtype.ext (hx.trans hz.symm))
        simp [e, hj]
  rw [hi] at hr
  obtain ⟨done, ht, hh, hw⟩ := SM.complete_run (k := some (ix U 0)) hr
    (show SM.advance (compile U) (machine U none r []) = none from rfl)
  have hz := ix_val U 0 (by simp [used])
  dsimp [machine] at ht hh hw
  simp only [hz, List.length_map] at ht
  simp only [hz, List.map_map, Function.comp_def] at hw
  refine ⟨done, fun i => if i=some (some (ix U 0)) then TM.Tape.loaded none
      ((s.map Sum.inl).map some) else TM.Tape.loaded none [], ?_, ?_, ht, hh, hw⟩
  · simp [Function.comp_def]
  · intro i e
    simp [e]

end Prog

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxShape
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The remainder axis of a densely occupied coprime box

A list of odd coprime moduli occupies the axes with a common padded width. The
address bits left over from division by that width form one fully occupied
power-of-two axis. Widths precede moduli in the resulting pairs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxShape

/-- With `k = ⌈log₂(4h)⌉` there is room for every coefficient of the ordinary
product of two `h`-digit polynomials. -/
theorem Valid.capacity {k l h : ℕ} {box : List (ℕ × ℕ)}
    (hbox : Valid k l box) (hk : 4 * h ≤ 2 ^ k) : 2 * h ≤ (box.map Prod.snd).prod := by
  have := hbox.density
  omega

end BoxShape

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxFin
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite cyclic and padded coordinates of a valid coprime box -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

variable (box : List (ℕ × ℕ))

variable {box} {k l : ℕ}

theorem prod_modulus : (∏ i, modulus box i) = (box.map Prod.snd).prod :=
  Fin.prod_univ_fun_getElem box Prod.snd

theorem capacity (hb : BoxShape.Valid k l box) {h : ℕ} (hk : 4 * h ≤ 2 ^ k) :
    2 * h ≤ ∏ i, modulus box i := by
  rw [prod_modulus]
  exact hb.capacity hk

/-- In `ZMod a ⊕ Fin b`, the left summand enumerates the valid axis coordinates and
the right summand enumerates the padding, giving exactly one slot per binary address. -/
theorem card_padded (hb : BoxShape.Valid k l box) [∀ i, NeZero (modulus box i)] :
    Fintype.card ((i : Fin box.length) → ZMod (modulus box i) ⊕ Fin (padding box i)) = 2 ^ k := by
  classical
  have h (i : Fin box.length) : modulus box i + padding box i = 2 ^ (box.get i).1 := by
    exact Nat.add_sub_of_le (hb.axisBounds _ (List.get_mem box i)).2.2.2
  rw [Fintype.card_pi]
  simp only [Fintype.card_sum, ZMod.card, Fintype.card_fin, h]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact (Fin.sum_univ_fun_getElem box Prod.fst).trans hb.widthSum

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTIsomorphism
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scaled residues of mixed-radix addresses

Axis zero varies fastest. The scaled Chinese remainder isomorphism is additive, and its
coordinate of a mixed-radix rank is the original digit translated by a function of
strictly earlier digits. Composite, pairwise coprime radices are allowed.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRT

open Finset
variable {d : ℕ}

variable (a : Fin d → ℕ) (h : Pairwise (fun i j => (a i).Coprime (a j)))

theorem scaled_apply (x : ZMod (∏ i, a i)) (i : Fin d) :
    scaled a h x i = weight a i * ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) _ x := by
  change weight a i * (ZMod.prodEquivPi a h x i) = _
  rw [ZMod.prodEquivPi_apply]

@[simp] theorem scaled_natCast (r : ℕ) (i : Fin d) :
    scaled a h (r : ZMod (∏ j, a j)) i = weight a i * (r : ZMod (a i)) := by
  rw [scaled_apply, map_natCast]

/-- Adding a more significant digit contributes a multiple of every earlier axis length. -/
theorem dvd_prefix {i j : Fin d} (hij : i < j) : a i ∣ «prefix» a j :=
  dvd_prod_of_mem _ (mem_Iio.mpr hij)

/-- Triangular formula `yᵢ = tᵢ + μᵢ ∑_{j < i} Pⱼ tⱼ` on every address. -/
theorem scaled_rank (t : Fin d → ℕ) (i : Fin d) :
    scaled a h (rank a t : ZMod (∏ j, a j)) i =
      (t i : ZMod (a i)) + weight a i * ((∑ j ∈ Iio i, «prefix» a j * t j : ℕ) : ZMod (a i)) := by
  rw [scaled_natCast]
  unfold rank
  push_cast
  have hrestrict : (∑ j, («prefix» a j : ZMod (a i)) * (t j : ZMod (a i))) =
      ∑ j ∈ insert i (Iio i), («prefix» a j : ZMod (a i)) * (t j : ZMod (a i)) := by
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    have hij : i < j := by
      simp only [mem_insert, mem_Iio, not_or] at hj
      exact lt_of_le_of_ne (le_of_not_gt hj.2) (Ne.symm hj.1)
    rw [(ZMod.natCast_eq_zero_iff ..).mpr (dvd_prefix a hij), zero_mul]
  rw [hrestrict, sum_insert (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top), mul_add, ← mul_assoc, weight_mul_prefix a h, one_mul]

end CRT

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxRank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Mixed-radix rank of a slowest-axis-first traversal -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxRank

private theorem prefix_last {n : ℕ} (rad : Fin (n + 1) → ℕ) :
    CRT.«prefix» rad (Fin.last n) = ∏ i : Fin n, rad i.castSucc := by
  classical
  have h : (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb = Finset.Iio (Fin.last n) := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [Finset.mem_map]
    | cast i => simp [Finset.mem_map]
  rw [CRT.«prefix», ← h, Finset.prod_map]
  rfl

private theorem prefix_castSucc {n : ℕ} (rad : Fin (n + 1) → ℕ) (i : Fin n) :
    CRT.«prefix» rad i.castSucc = CRT.«prefix» (fun j : Fin n => rad j.castSucc) i := by
  unfold CRT.«prefix»
  rw [← Fin.map_castSuccEmb_Iio, Finset.prod_map]
  rfl

theorem position_ofFn_rev {d : ℕ} (rad t : Fin d → ℕ) :
    position (List.ofFn rad).reverse (List.ofFn t).reverse = CRT.rank rad t := by
  induction d with
  | zero => simp [position, CRT.rank]
  | succ n ih =>
    rw [List.ofFn_succ' rad, List.ofFn_succ' t]
    simp only [List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, position, List.prod_reverse, Fin.prod_ofFn, ih]
    conv_rhs => rw [CRT.rank, Fin.sum_univ_castSucc, prefix_last]
    simp only [prefix_castSucc, CRT.rank]
    ring

/-- Reversing the fastest-first axis list gives the scan order, with exactly the
same place values used by the scaled CRT permutation. -/
theorem position_eq_rank {α : Type*} (box : List α) (rad : α → ℕ) (t : Fin box.length → ℕ) :
    position (box.map rad).reverse (List.ofFn t).reverse =
      CRT.rank (fun i => rad (box.get i)) t := by
  simpa only [List.ofFn_comp', List.ofFn_get] using
    position_ofFn_rev (fun i => rad (box.get i)) t

end BoxRank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxOrder
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The validity mask in tape order

The box directory lists the fastest axis first. The mask builder traverses the
axes in reverse, making a row of the faster axes for each valid digit and
inserting a row of zeros for each unused digit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxOrder

private theorem shape_total {k l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k l box) :
    (shape box).map total = (box.map (fun p => 2 ^ p.1)).reverse := by
  simp only [shape, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact Nat.add_sub_of_le (hb.axisBounds p hp).2.2.2

theorem length_shape {k l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k l box) :
    (expand (shape box)).length = 2 ^ k := by
  rw [length_expand, shape_total hb, List.prod_reverse, ← hb.widthSum]
  clear hb
  induction box with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    congr 1

theorem count_shape (box : List (ℕ × ℕ)) :
    (expand (shape box)).count true = (box.map Prod.snd).prod := by
  simp [shape, List.map_map, Function.comp_def]

private theorem aligned (box : List (ℕ × ℕ)) (t : Fin box.length → ℕ)
    (P : ℕ → (ℕ × ℕ) → Prop) :
    List.Forall₂ P (List.ofFn t).reverse (shape box) ↔
      ∀ i, P (t i) (BoxFin.modulus box i, BoxFin.padding box i) := by
  rw [shape, List.forall₂_reverse_iff, List.forall₂_map_right_iff, List.forall₂_iff_get]
  constructor
  · intro h i
    simpa [BoxFin.modulus, BoxFin.padding] using h.2 i.val (by simp) i.isLt
  · intro h
    refine ⟨by simp, fun i _ hi => ?_⟩
    simpa [BoxFin.modulus, BoxFin.padding] using h ⟨i, hi⟩

/-- An arbitrary binary address is marked if and only if all of its digits are
valid. This includes the unused space on every partially occupied axis. -/
theorem at_rank_iff {k l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k l box)
    (t : Fin box.length → ℕ) (ht : ∀ i, t i < 2 ^ (box.get i).1) :
    (expand (shape box))[CRT.rank (fun i => 2 ^ (box.get i).1) t]? = some true ↔
      ∀ i, t i < BoxFin.modulus box i := by
  have hp : List.Forall₂ (fun d p => d < total p) (List.ofFn t).reverse (shape box) := by
    apply (aligned ..).2
    intro i
    simpa only [total, BoxFin.modulus, BoxFin.padding,
      Nat.add_sub_of_le (hb.axisBounds _ (List.get_mem box i)).2.2.2] using ht i
  have h := (padded_position hp).2
  rw [shape_total hb, BoxRank.position_eq_rank, aligned] at h
  exact h

end BoxOrder

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxMask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Building the dense validity mask in linear output time

The table for a slower axis repeats the mask of the faster axes. Each nontrivial
axis at least doubles the size, so summing over all intermediate tables costs
a constant times the final mask. The input directory contains unary counts of
valid and invalid slots on each axis, slowest first.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxMask
open IntegerMultiplication Code BoxOrder

theorem shape_legal {k l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k l box) :
    ∀ p ∈ shape box, 2 ≤ total p := by
  intro p hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
  have h := (hb.axisBounds a ha).2.2
  exact h.1.trans (Nat.le_add_right ..)

theorem of_valid {X : Type} (k l : X → ℕ) (box : X → List (ℕ × ℕ))
    (hb : ∀ x, BoxShape.Valid (k x) (l x) (box x)) :
    Task (fun x => 2 ^ k x) (fun x => send (header (shape (box x))))
      (fun x => send (expand (shape (box x)))) := by
  have h := task.on fun x : X => ⟨shape (box x), shape_legal (hb x)⟩
  exact h.conform (fun x => length_shape (hb x)) (fun _ => rfl) (fun _ => rfl)

end BoxMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSplitVisits
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_zero _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_succ _root_.OAI.Computability.NearSquareRoot.Generator.Staged.programs_zero _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Space charge for linear-time scans

Across `t` transitions a tape contributes at most one cell at each of the
`t+1` instants. Summing this bound over the fixed family of tapes applies to
the complete run, including setup, rewinds, and cleanup.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication

/-- Each tape contributes at most one visited cell per instant. -/
theorem visitsAtMost_of_step_count {A Q I : Type} [Fintype I] (m : TM.Rule A Q I)
    (init : TM.Config A Q I) (steps : ℕ) :
    VisitsAtMost m init steps (Fintype.card I * (steps + 1)) := by
  classical
  let endpoint (u : Fin (steps + 1)) : TM.Config A Q I :=
    if h : ∃ c, Trace (TM.advance m) init u.val c then h.choose else init
  let position (p : I × Fin (steps + 1)) := (p.1, ((endpoint p.2).tape p.1).pos)
  refine ⟨Finset.univ.image position, ?_, ?_⟩
  · simpa using Finset.card_image_le (s := Finset.univ) (f := position)
  · intro u hu c hc i
    let v : Fin (steps + 1) := ⟨u, by omega⟩
    have h : ∃ d, Trace (TM.advance m) init v.val d := ⟨c, hc⟩
    have he : endpoint v = c := by
      dsimp only [endpoint]
      rw [dite_eq_left h]
      exact trace_endpoint_unique h.choose_spec hc
    exact Finset.mem_image.mpr ⟨(i, v), Finset.mem_univ _, by simp [position, he]⟩

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxMaskHeader
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physically constructing the local validity counts in tape order

The full axes share the padded ceiling `span k`. A tally cut computes each
unused count. The optional remainder axis is fully occupied. Reversing the
result gives the slowest-first directory consumed by the mask generator.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxMaskHeader

open IntegerMultiplication.Code BoxScale BoxParameterTask CoprimeBox

private theorem full_counts : Poly (fun t : Tally => (fullAxes t.length (count t.length)).map
    fun a => (tally a, tally (span t.length - a))) := by
  let f (p : Tally × Tally) := (p.2, (cutLists p.swap).2)
  have ef : Easy f := Easy.snd.pair (easy_cut Easy.exchange).sndCompose
  have h := (span_poly.pair BoxProgram.full_poly).compose (Poly.push [] [] (f := f) ef.poly)
  simpa only [polyPush, List.map_map, Function.comp_def, f, Prod.swap_prod_mk,
    cutLists, tally_length, tally, List.length_replicate, List.drop_replicate] using h

private theorem tail_counts : Poly (fun t : Tally =>
    if t.length % width t.length = 0 then ([] : List (Tally × Tally))
    else [(tally (2 ^ (t.length % width t.length)), [])]) := by
  let empty : Tally → Bool := List.isEmpty
  have he : Easy empty := by
    have eq : empty = (fun t : Tally => List.casesOn t true (fun _ _ => false)) := by
      funext t; cases t <;> rfl
    rw [eq]; exact Easy.listCase true (Easy.const false)
  have hsing := (remainderSpan_poly.pair (IntegerMultiplication.Code.Poly.const ([] : Tally))).pair
    (IntegerMultiplication.Code.Poly.const ([] : List (Tally × Tally))) |>.compose Poly.cons
  have h := Poly.choose (remainder_poly.compose he.poly) (IntegerMultiplication.Code.Poly.const []) hsing
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  by_cases hz : t.length % width t.length = 0 <;> simp [empty, tally, hz]

theorem encoded_poly : Poly encoded := by
  convert (full_counts.app tail_counts).rev using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  simp only [encoded, BoxOrder.shape, box, BoxShape.axes, List.map_append, List.map_map,
    List.map_reverse, Function.comp_def, List.reverse_append, span]
  split <;> simp [tally]

end BoxMaskHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxMaskProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-tape linear-time generation of the entire validity mask

Starting from the unary address width, perform the polynomial gcd search for the
CRT directory and expand it into the physical array's Boolean mask. The finite
exception in the Jacobsthal proof concerns the assurance of a valid directory;
its nonconstructive threshold is absent from the command the compiler runs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxMaskProgram

open IntegerMultiplication Code BoxScale CoprimeBox

/-- Polynomial setup in the address width is linear in the number of array cells,
with one coefficient for all `k` (including small address widths). -/
theorem tally_setup {A : Type} [Codec A] (f : Tally → A) (hf : Poly f) :
    Task (fun k : ℕ => 2 ^ k) (fun k => send (tally k)) (fun k => send (f (tally k))) := by
  have hw : Dom (fun k : ℕ => k) (fun k => size (tally k)) := by
    exact ⟨1, 2, fun k => by simp [size_tally]⟩
  obtain ⟨b, ⟨d, C, hb⟩, hprog⟩ := hf.on hw
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (eventually_polynomial_le_array_length (C : ℝ) (by positivity) d)
  apply hprog.bound (C * (K+1)^d + 1)
  intro k
  have hpool := hb k
  by_cases hk : K ≤ k
  · have hlarge : C * (1+k)^d ≤ (2:ℕ)^k := by exact_mod_cast hK k hk
    rw [Nat.add_comm 1 k] at hlarge
    calc
      _ ≤ 2^k+1 := Nat.succ_le_succ (hpool.trans hlarge)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  · have hsmall : C * (k+1)^d ≤ C * (K+1)^d := by gcongr; omega
    exact (Nat.succ_le_succ (hpool.trans hsmall)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

/-- The conditional input domain permits direct attachment of a small-input fallback. -/
theorem task {X : Type} (k : X → ℕ) (valid : ∀ x, BoxShape.Valid (k x) (width (k x)) (box (k x))) :
    Task (fun x => 2 ^ k x) (fun x => send (tally (k x))) (fun x => send (mask (k x))) := by
  have setup := (tally_setup BoxMaskHeader.encoded BoxMaskHeader.encoded_poly).on k
  have s : ∀ x, BoxMaskHeader.encoded (tally (k x)) = BoxMask.header (BoxOrder.shape (box (k x))) := by
    intro x; simp only [BoxMaskHeader.encoded, tally_length]; rfl
  simp only [s] at setup
  exact (setup.compose (BoxMask.of_valid k (width ∘ k) (box ∘ k) valid)).bound 2
    (by intro x; omega)

end BoxMaskProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTBalanced
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembly of the padded CRT routing tree -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRT
open CRTTree

variable {d : ℕ} {a : Fin d → ℕ} {E : Fin d → Type} [∀ i, NeZero (a i)]

theorem paddedPermutation_valid (h : Pairwise (fun i j => (a i).Coprime (a j)))
    (t : ∀ i, ZMod (a i)) : paddedPermutation a E (fun i => Sum.inl (t i)) =
      fun i => Sum.inl (scaled a h (rank a (fun j => (t j).val)) i) := by
  let p := build (a := a) (E := E) (Nat.clog 2 d) (List.finRange d) (List.sortedLT_finRange d).pairwise
    (by simpa using Nat.le_pow_clog (by decide : 1 < 2) d)
  funext i
  have h' := p.property (fun j => Sum.inl (t j)) t (fun _ _ => rfl) i (by simp)
  have fi : ((List.finRange d).toFinset.filter (· < i)) = Finset.Iio i := by ext; simp
  rw [scaled_rank a h]
  simpa only [p, paddedPermutation, partialRank, fi, ZMod.natCast_zmod_val] using h'

end CRT

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDiagonal
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euclidean error in a streamed phase diagonal

The input is the represented vector at the beginning of the layer. Coefficient
errors scale with its Euclidean norm, whereas scalar rounding errors accrue in
quadrature over the array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

variable {ι : Type*} [Fintype ι]

/-- Uniform per-record errors in a complex array accumulate in quadrature. -/
theorem euclidean_norm_le_of_coordinates (z : EuclideanSpace ℂ ι) {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ i, ‖z i‖ ≤ u) :
    ‖z‖ ≤ Real.sqrt (Fintype.card ι) * u := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    ∑ i, ‖z i‖ ^ 2 ≤ ∑ _i : ι, u ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _
    _ = _ := by simp

/-- Coordinatewise relative errors carry no dimension-dependent factor in ℓ². -/
theorem euclidean_norm_le_mul_of_coordinates (z x : EuclideanSpace ℂ ι) {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ i, ‖z i‖ ≤ u * ‖x i‖) :
    ‖z‖ ≤ u * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h i) 2

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDigitBounds
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit array sizes for fixed-point convolution

With the parameters of the integer multiplication algorithm the packed array
has bit volume between `n` and `48*n`. These estimates include the partial
last digit, all invalid box addresses, and padding to a power of two.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace DigitPacking

theorem count_le_radix {n : ℕ} (hn : 2 ≤ n) : count n ≤ 2 ^ width n :=
  (count_le hn).trans (Nat.le_pow_clog (by decide) n)

/-- Any permutation or zero-padding of unsigned radix digits is an admissible
input to the forward transform's Euclidean norm estimate. -/
theorem digit_array_norm {ι : Type*} [Fintype ι] {n : ℕ} (hn : 2 ≤ n)
    (hcard : Fintype.card ι = capacity n)
    (z : EuclideanSpace ℂ ι) (hz : ∀ i, ‖z i‖ ≤ (2 : ℝ) ^ width n) :
    ‖z‖ ≤ (2 : ℝ) ^ (4*addressBits n) := by
  have hw := width_le_twice_addressBits hn
  have hcap : (Fintype.card ι : ℝ) = (2 : ℝ)^addressBits n := by
    rw [hcard, capacity, Nat.cast_pow, Nat.cast_ofNat]
  calc
    ‖z‖ ≤ Real.sqrt (Fintype.card ι) * (2 : ℝ)^width n :=
      NearSquareRoot.euclidean_norm_le_of_coordinates _ (by positivity) hz
    _ ≤ (2 : ℝ)^addressBits n * 2^width n := by
      rw [hcap]
      gcongr
      exact Real.sqrt_le_self_iff.mpr (.inr (one_le_pow₀ (by norm_num)))
    _ = (2 : ℝ)^(addressBits n + width n) := (pow_add ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

end DigitPacking

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGrid
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width and accuracy of complex record multiplication

A complex record uses P192's signed pair of fixed-width words. Its multiplication
forms four full signed integer products, adds and subtracts them in pairs,
shifts both components towards zero, and re-encodes at the original width.
The integer headroom below covers products of two represented operands of norm
up to `2^(13k)`, including before the fractional bits are discarded.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

private theorem product_norm_le {x y : ℂ} {k : ℕ}
    (hx : ‖x‖ ≤ (2 : ℝ) ^ (13 * k)) (hy : ‖y‖ ≤ (2 : ℝ) ^ (13 * k)) :
    ‖x * y‖ ≤ (2 : ℝ) ^ (26 * k) := by
  rw [norm_mul, show 26 * k = 13 * k + 13 * k by omega, pow_add]
  exact mul_le_mul hx hy (norm_nonneg _) (by positivity)

/-- Linear width suffices before returning the product to the stored grid. -/
theorem product_fits {x y : ℂ} {k : ℕ}
    (hx : ‖x‖ ≤ (2 : ℝ) ^ (13 * k)) (hy : ‖y‖ ≤ (2 : ℝ) ^ (13 * k)) :
    ‖x * y‖ * (2 : ℝ) ^ fractionBits k + 2 < (2 : ℝ) ^ componentBits k := by
  calc
    _ ≤ (2 : ℝ) ^ (26 * k) * 2 ^ fractionBits k + 2 := by
      gcongr; exact product_norm_le hx hy
    _ = (2 : ℝ) ^ (96 * k) * 2 + 2 := by
      rw [← pow_add, show 26 * k + fractionBits k = 96 * k + 1 by
        unfold fractionBits; omega, pow_succ]
    _ < (2 : ℝ) ^ componentBits k := by
      rw [componentBits, pow_add]
      norm_num
      linarith [show 1 ≤ (2 : ℝ) ^ (96 * k) from one_le_pow₀ (by norm_num)]

/-- Includes truncation of both signed components. -/
theorem multiply_error {k : ℕ} (x y : Record k)
    (hx : ‖value k x‖ ≤ (2 : ℝ) ^ (13 * k))
    (hy : ‖value k y‖ ≤ (2 : ℝ) ^ (13 * k)) :
    ‖value k (multiply k x y) - value k x * value k y‖ ≤ 1 / (2 : ℝ) ^ (70 * k) := by
  refine (Grid.confident (fractionBits k) x y (product_fits hx hy)).trans ?_
  rw [fractionBits, pow_succ]
  exact le_of_eq (by field_simp)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCarryConvolution
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering ordinary radix coefficients from cyclic convolution

The transform on the occupied addresses computes a cyclic sum. When each
operand occupies its first `h` positions and the cycle has at least `2*h`
positions, each contributing pair has its ordinary sum as residue. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

open Finset

/-- For a sufficiently padded product the cyclic difference lookup computes
the ordinary coefficient, including at positions in the zero tail. -/
theorem ordinaryCoefficient_eq_cyclic {S h : ℕ} [NeZero S]
    (x y : Fin S → ℕ) (hx : ∀ i, h ≤ i.val → x i = 0)
    (hy : ∀ j, h ≤ j.val → y j = 0) (hS : 2*h ≤ S) (t : Fin S) :
    ordinaryCoefficient x y t = ∑ i, x i * y (t - i) := by
  unfold ordinaryCoefficient
  refine sum_congr rfl fun i _ => ?_
  have he (j : Fin S) :
      (if i.val + j.val = t.val then x i * y j else 0) =
      (if j = t - i then x i * y j else 0) := by
    rcases lt_or_ge i.val h with hi | hi
    · rcases lt_or_ge j.val h with hj | hj
      · have hn : i.val + j.val < S := by omega
        have hiff : i.val + j.val = t.val ↔ j = t - i := by
          rw [eq_sub_iff_add_eq, add_comm j, Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt hn]
        simp only [hiff]
      · simp [hy j hj]
    · simp [hx i hi]
  simp_rw [he]
  simp

/-- The complex sum delivered by the Fourier convolution has a natural
coefficient as its exact value. -/
theorem cyclicDigit_convolution {S h : ℕ} [NeZero S]
    (x y : Fin S → ℕ) (hx : ∀ i, h ≤ i.val → x i = 0)
    (hy : ∀ j, h ≤ j.val → y j = 0) (hS : 2*h ≤ S) (t : Fin S) :
    (∑ u : ZMod S, cyclicDigit x u * cyclicDigit y (ZMod.finEquiv S t - u)) =
      (ordinaryCoefficient x y t : ℂ) := by
  rw [ordinaryCoefficient_eq_cyclic x y hx hy hS]
  push_cast
  symm
  exact Fintype.sum_equiv (ZMod.finEquiv S).toEquiv _ _ fun i => by simp [cyclicDigit]

/-- Each coefficient is a sum of at most `h` products of two `b`-bit
digits, including on the zero-padded part of the cycle. -/
theorem ordinaryCoefficient_lt {S h b : ℕ} [NeZero S] (hh : 0 < h)
    (x y : Fin S → ℕ) (hx : ∀ i, h ≤ i.val → x i = 0)
    (hy : ∀ j, h ≤ j.val → y j = 0) (hS : 2*h ≤ S)
    (hxb : ∀ i, x i < 2^b) (hyb : ∀ j, y j < 2^b) (t : Fin S) :
    ordinaryCoefficient x y t < h * 2^(2*b) := by
  rw [ordinaryCoefficient_eq_cyclic x y hx hy hS]
  let stop : Fin S := ⟨h, by omega⟩
  let f (i : Fin S) := x i * y (t-i)
  have hsum : (∑ i ∈ Iio stop, f i) = ∑ i, f i := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hle : h ≤ i.val := by simpa [stop, Fin.lt_def] using hi
    simp [f, hx i hle]
  change (∑ i, f i) < _
  rw [← hsum]
  calc
    _ < ∑ _i ∈ Iio stop, 2^(2*b) :=
      sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mem_Iio.mpr hh⟩ fun i _ => by
        dsimp [f]
        rw [two_mul, pow_add]
        exact Nat.mul_lt_mul_of_lt_of_le (hxb i) (hyb _).le (by positivity)
    _ = _ := by simp [stop]

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCarryMachine
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateBool _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_cons _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_map _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_nil _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Release an encoded arithmetic packet with plain bit output

P192's stack-program compiler supplies the physical machine. The final
recursive scan strips the list constructors and leaves only bit letters before
the output tape is written. Its continuation stack is part of the compiled run.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication IntegerMultiplication.Code

private theorem strip_run (bs : List Bool) (env : Env) (r : Deck) :
    Fits (stripBody :: env) stripBody (pile 0 (send bs) r) (bitPile bs r)
      (12*bs.length+5) := by
  induction bs with
  | nil => exact fits_bit (Fits.pass _)
  | cons b bs ih =>
    change Fits _ (splitRoot 0 _ _) (pile 0 (.fork (.atom b) (send bs)) r) _ _
    apply (fits_pair (fits_bit ((Fits.again0 ih).join (fits_give b _ 0 _)))).mono
    simp only [List.length_cons]
    omega

private theorem input_frame (x : Tree) :
    letters (pile 0 x (fun _ => [])) = raw x.spell := by
  funext i
  by_cases hi : i=0
  · subst i; simp [raw, letters]
  · simp [raw, letters, hi]

private theorem plain_frame (w : List Bool) :
    letters (bitPile w (fun _ => [])) = raw (w.map Ltr.bit) := by
  induction w with
  | nil => funext i; simp [letters,bitPile,raw]
  | cons b bs ih =>
    rw [bitPile,letters_pile,ih]
    funext i
    by_cases hi : i=0
    · subst i; simp [raw, Tree.spell]
    · simp [raw,hi]

/-- Convert a compositional `Code.Task` on an encoded packet to an actual
halting deterministic tape execution. The overhead includes the conversion
and copying of the whole output. -/
theorem treeToPlainBits_of_task {Y : Type*} {b : Y → ℕ} {query : Y → Tree}
    {reply : Y → List Bool} (h : Task b query (fun y => send (reply y))) :
    TreeToPlainBits query reply (fun y => b y + (reply y).length) := by
  classical
  obtain ⟨c, C, hc⟩ := h
  obtain ⟨A,Q,I,_,_,_,sym,blank,inp,out,different,start,m,hinj,hblank,release⟩ :=
    Prog.release (c.join (.tie stripBody))
  let _ := Fintype.ofFinite I
  refine ⟨A,Q,I,inferInstance,inferInstance,inferInstance,sym,blank,inp,out,start,m,
    2*C+32, Fintype.card I * (2*C+33), different,hinj,hblank,fun y => ?_⟩
  obtain ⟨u,hu,run⟩ := hc y [] (fun _ => [])
  obtain ⟨v,hv,strip⟩ := strip_run (reply y) [] (fun _ => [])
  have wholeRun := run.join strip.tie
  rw [input_frame,plain_frame] at wholeRun
  obtain ⟨finish,initTape,loaded,spare,trace,halt,written⟩ := release _ _ _ wholeRun
  simp only [raw, ite_true, if_true, List.length_map] at trace written
  refine ⟨initTape,finish,_,loaded,spare,trace,halt,?_,?_,?_⟩
  · simpa only [List.map_map] using written
  · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at hu ⊢
    omega
  · obtain ⟨cover, hc, hcover⟩ := visitsAtMost_of_step_count m ⟨start,initTape⟩ _
    refine ⟨cover, hc.trans ?_, hcover⟩
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at hu ⊢
    omega

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCarryCost
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Bits.add_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Bits.sub_length _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Encoded size of the carry pass

The input tree of the P192 carry/output pass includes a unary ruler for the
output width and one unary radix-width ruler for each coefficient. This bound
charges all those symbols and all list and product constructors.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication.Code IntegerMultiplication.Bits

private theorem sizeListLe {α : Type*} [Codec α] (xs : List α) (w : ℕ)
    (h : ∀ x ∈ xs, size x ≤ w) :
    size xs ≤ xs.length * (w+1) + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    rw [size_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Size of the exact tuple consumed by the P192 carry pass, including every
unary ruler. Each coefficient word is allowed its own length. -/
theorem carryInputSize {m n b d : ℕ} (x : Fin m → Word)
    (hw : ∀ i, (x i).length ≤ d*b) :
    size (tally (2*n), List.ofFn x, List.replicate m (tally b), tally b) ≤
      4*n + m*(2*(d*b)+2) + m*(2*b+2) + 2*b + 7 := by
  have hx := sizeListLe (List.ofFn x) (2*(d*b)+1) (by
    rw [List.forall_mem_ofFn_iff]
    intro i
    rw [size_word]
    have h := hw i
    omega)
  have hr := sizeListLe (List.replicate m (tally b)) (2*b+1) (by
    intro r h
    obtain rfl := List.eq_of_mem_replicate h
    simp [size_tally, tally_length])
  simp only [List.length_ofFn, List.length_replicate, Nat.add_assoc, Nat.reduceAdd] at hx hr
  simp only [size_prod, size_tally, tally_length]
  omega

/-- The manuscript's bounds `m ≤ N`, `b ≤ 2k` and `n ≤ Nk` give a linear
bound in the physical volume of the padded stream. The constant depends only
on the fixed number of radix digits allowed per coefficient. -/
theorem carryInputSize_le_volume {m n b d N k : ℕ} (x : Fin m → Word)
    (hw : ∀ i, (x i).length ≤ d*b) (hm : m ≤ N) (hb : b ≤ 2*k)
    (hn : n ≤ N*k) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    size (tally (2*n), List.ofFn x, List.replicate m (tally b), tally b) ≤
      (4*d+23) * (N*k) := by
  apply (carryInputSize x hw).trans
  have hvol : 1 ≤ N*k := Nat.mul_pos hN hk
  have hwidth : k ≤ N*k := Nat.le_mul_of_pos_left _ hN
  have hcount : N ≤ N*k := Nat.le_mul_of_pos_right _ hk
  have h1 := Nat.mul_le_mul hm hb
  have h2 := Nat.mul_le_mul_left d h1
  nlinarith

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCarrySetup
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Bits.add_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Bits.sub_length _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing the carry packet on the stacks

Starting with one radix ruler and one length ruler, the stream pass obtains the
number of coefficient words from the stream, duplicates the radix ruler once
per word, and doubles the length ruler for the output. All traversals are
charged in the P192 command language.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication Code Bits

/-- Setup of the full P192 carry-packet representation from two shared rulers
and a compact list of little-endian coefficient words. -/
theorem prepareCarry {I : Type*} (n b m N k : I → ℕ) (words : (i : I) → Fin (m i) → Word)
    (hw : ∀ i j, (words i j).length ≤ 3*b i) (hm : ∀ i, m i ≤ N i)
    (hb : ∀ i, b i ≤ 2*k i) (hn : ∀ i, n i ≤ N i*k i)
    (hN : ∀ i, 1 ≤ N i) (hk : ∀ i, 1 ≤ k i) :
    Task (fun i => N i*k i)
      (fun i => send (tally (n i), tally (b i), List.ofFn (words i)))
      (fun i => send (tally (2*n i), List.ofFn (words i), List.replicate (m i) (tally (b i)),
        tally (b i))) := by
  let input (i : I) : CarrySource := (tally (n i), tally (b i), List.ofFn (words i))
  let args (i : I) := (rulers (input i)).1
  let repeated (i : I) := List.replicate (args i).1.length (args i).2
  have before : Easy rulers := by unfold rulers; fun_prop
  have after : Easy orderCarry := by unfold orderCarry; fun_prop
  have dup := ((Code.generate (X := Tally)).on args).left (fun i => send (input i))
  have first := before.on input
  have join : Task (fun i => size (input i) + ((args i).1.length+1)*size (args i).2)
      (fun i => send (input i)) (fun i => send (repeated i, input i)) := first.compose dup
  have all := join.compose (after.on fun i => (repeated i, input i))
  have len (i) : (args i).1.length = m i := by simp [args,rulers,input]
  have expansion (i) : repeated i = List.replicate (m i) (tally (b i)) := by
    dsimp only [repeated]
    rw [len]
    rfl
  refine (all.conform (fun _ => rfl) (fun _ => rfl) (fun i => ?_)).bound 120 ?_
  · change send (tally (n i) ++ tally (n i), List.ofFn (words i), repeated i, tally (b i)) = _
    rw [expansion]
    simp only [tally, ← List.replicate_add, two_mul]
  · intro i
    have S := carryInputSize_le_volume (words i) (hw i) (hm i) (hb i) (hn i) (hN i) (hk i)
    have count : m i ≤ N i*k i := (hm i).trans (Nat.le_mul_of_pos_right _ (hk i))
    have w : k i ≤ N i*k i := Nat.le_mul_of_pos_left _ (hN i)
    have mb : m i*b i ≤ 2*(N i*k i) := by
      calc
        m i*b i ≤ N i*(2*k i) := Nat.mul_le_mul (hm i) (hb i)
        _ = _ := by ring
    dsimp only [input]
    rw [len, expansion]
    simp only [args, rulers, input, size_prod, size_tally, tally_length] at S ⊢
    have B := hb i
    nlinarith

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCarry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From recovered coefficients to the fixed-width binary product

In radix `2^b`, the carry pass needs just three layers of the P192
`harvest` algorithm when each recovered coefficient fits into `3*b`
bits. The same three-layer program handles every operand and radix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication Code Bits Finset

theorem unpackDigits_lt (b m : ℕ) (x : Word) (i : Fin m) :
    unpackDigits b m x i < 2^b := by
  simpa [unpackDigits, (Lea.crop_ b m x.reverse).1 i] using value_lt (Lea.crop b m x.reverse i)

theorem unpackDigits_eq_zero {b m h : ℕ} (x : Word) (hx : x.length ≤ b*h) (hm : h ≤ m)
    (i : Fin m) (hi : h ≤ i.val) : unpackDigits b m x i = 0 := by
  apply Lea.emptyCrop b m x.reverse h _ _ i hi
  · simpa using hx
  · simpa [Nat.mul_comm m b] using hx.trans (Nat.mul_le_mul_left b hm)

theorem score_unpackDigits {b m : ℕ} (x : Word) (hx : x.length ≤ m*b) :
    Cap.score (2^b) (unpackDigits b m x) = bitValue x := by
  rw [endianness]
  exact Lea.scoreV b m _ (by simpa using hx)

/-- P192's radix evaluation theorem specialized to a plain coefficient array of any length. -/
theorem ordinaryCoefficient_score {m : ℕ} (R : ℕ) (x y : Fin m → ℕ) (h : ℕ)
    (hx : ∀ i, h ≤ i.val → x i = 0) (hy : ∀ i, h ≤ i.val → y i = 0) (hm : 2*h ≤ m) :
    Cap.score R (ordinaryCoefficient x y) = Cap.score R x * Cap.score R y := by
  let s : Cap.Bounds 1 := fun _ => m
  have aux : ∀ (x y : Fin (Cap.space s) → ℕ), (∀ i, h ≤ i.val → x i = 0) →
      (∀ i, h ≤ i.val → y i = 0) → 2*h ≤ Cap.space s →
      Cap.score R (ordinaryCoefficient x y) = Cap.score R x * Cap.score R y :=
    fun x y => Cap.scoreboard (s := s) R x y h
  rw [show Cap.space s = m by simp [Cap.space, s]] at aux
  exact aux x y hx hy hm

theorem finishCarry_easy : Easy finishCarry :=
  (easy_resize (Easy.fst.pair (Easy.snd.compose (Lea.harvestE 3)))).compose Easy.reverse

/-- Exact MSF output for the natural-order coefficient stream returned from inverse CRT. -/
theorem finishCarry_product {n b h m : ℕ} (x y : Word) (hx : x.length = n) (hy : y.length = n)
    (hn : n ≤ b*h) (hm : 2*h ≤ m) (words : Fin m → Word)
    (width : ∀ i, (words i).length ≤ 3*b)
    (coeff : ∀ i, value (words i) = ordinaryCoefficient (unpackDigits b m x) (unpackDigits b m y) i) :
    let z := finishCarry (carryPacket n b words)
    z.length = 2*n ∧ bitValue z = bitValue x * bitValue y := by
  have hhm : h ≤ m := by omega
  have cover : n ≤ m*b := by rw [mul_comm m]; exact hn.trans (Nat.mul_le_mul_left _ hhm)
  have low (t : Word) (ht : t.length = n) : bitValue t < 2^n := by
    simpa [endianness, ht] using value_lt t.reverse
  have fits : bitValue x * bitValue y < 2^(2*n) := by
    rw [two_mul, pow_add]
    exact (Nat.mul_le_mul_right _ (low x hx).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (low y hy) (Nat.pow_pos (by decide)))
  change (sized (2*n) _).reverse.length = _ ∧ bitValue (sized (2*n) _).reverse = _
  constructor
  · simp
  · rw [endianness, List.reverse_reverse, sized_low]
    change value (Lea.harvest 3 (List.ofFn words, Lea.scale0 m b)) % 2^(2*n) = _
    rw [Lea.savored b 3 words width]
    rw [show value ∘ words = ordinaryCoefficient (unpackDigits b m x) (unpackDigits b m y) by
      funext i; exact coeff i]
    rw [ordinaryCoefficient_score _ _ _ h
      (unpackDigits_eq_zero _ (hx ▸ hn) hhm) (unpackDigits_eq_zero _ (hy ▸ hn) hhm) hm,
      show Lea.radix b = 2^b from rfl,
      score_unpackDigits x (hx ▸ cover), score_unpackDigits y (hy ▸ cover), Nat.mod_eq_of_lt fits]

/-- Three radix blocks suffice for the recovered integer coefficient. -/
theorem unpackedCoefficient_lt {n b h m : ℕ} (x y : Word) (hx : x.length = n) (hy : y.length = n)
    (hn : n ≤ b*h) (hm : 2*h ≤ m) (hh : 0 < h) (hbits : h ≤ 2^b) (i : Fin m) :
    ordinaryCoefficient (unpackDigits b m x) (unpackDigits b m y) i < 2^(3*b) := by
  let : NeZero m := ⟨by omega⟩
  have hhm : h ≤ m := by omega
  apply (ordinaryCoefficient_lt hh _ _
    (unpackDigits_eq_zero x (hx ▸ hn) hhm) (unpackDigits_eq_zero y (hy ▸ hn) hhm)
    hm (unpackDigits_lt b m x) (unpackDigits_lt b m y) i).trans_le
  rw [show 3*b = b + 2*b by omega, pow_add]
  exact Nat.mul_le_mul_right _ hbits

/-- The compact-packet subroutine charges generation of the coefficient-specific
radix rulers, carry propagation, resizing, and reversal. -/
theorem finishCarry_compact {I : Type*} (n b m N k : I → ℕ) (words : (i : I) → Fin (m i) → Word)
    (hw : ∀ i j, (words i j).length ≤ 3*b i) (hm : ∀ i, m i ≤ N i)
    (hb : ∀ i, b i ≤ 2*k i) (hn : ∀ i, n i ≤ N i*k i)
    (hN : ∀ i, 1 ≤ N i) (hk : ∀ i, 1 ≤ k i) :
    Task (fun i => N i*k i)
      (fun i => send (tally (n i), tally (b i), List.ofFn (words i)))
      (fun i => send (finishCarry (carryPacket (n i) (b i) (words i)))) := by
  have build := prepareCarry n b m N k words hw hm hb hn hN hk
  have run := finishCarry_easy.on (fun i => carryPacket (n i) (b i) (words i))
  apply (build.compose run).bound 36
  intro i
  have bound : size (carryPacket (n i) (b i) (words i)) ≤ 35*(N i*k i) :=
    carryInputSize_le_volume _ (hw i) (hm i) (hb i) (hn i) (hN i) (hk i)
  omega

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridRecover
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Brief.timeV _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading integral coefficients out of fixed-point records

The signed-magnitude calculation adds a dyadic offset to twice the magnitude
and drops the low bits. This works at zero fractional precision too.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

private theorem roundedWord_easy : Easy roundedWord := by
  unfold roundedWord
  apply Easy.sndCompose
  apply easy_cut
  fun_prop

private theorem value_drop (p : ℕ) (w : Word) :
    _root_.OAI.Computability.IntegerMultiplication.Bits.value (w.drop p) = _root_.OAI.Computability.IntegerMultiplication.Bits.value w / 2 ^ p := by
  induction p generalizing w with
  | zero => simp
  | succ p ih =>
    cases w with
    | nil => simp
    | cons b w =>
      change _root_.OAI.Computability.IntegerMultiplication.Bits.value (w.drop p) = _
      simp only [pow_succ', ← Nat.div_div_eq_div_mul, value_half, ih]

private theorem roundedWord_value (p : ℕ) (w : Word) :
    _root_.OAI.Computability.IntegerMultiplication.Bits.value (roundedWord (tally p, w)) = (2 * _root_.OAI.Computability.IntegerMultiplication.Bits.value w + 2 ^ p) / 2 ^ (p+1) := by
  simp [roundedWord, cutLists, value_drop, add_val, value_append, fill_eq]

private theorem roundedWord_length (p : ℕ) (w : Word) :
    (roundedWord (tally p, w)).length = w.length + 2 := by
  simp [roundedWord, cutLists, fill_eq]
  omega

private theorem roundedMagnitude_eq (m p : ℕ) (z : ℤ)
    (h : |(m : ℝ) / (2 : ℝ)^p - (z : ℝ)| < 1/2) :
    (((2*m + 2^p) / (2^(p+1)) : ℕ) : ℤ) = z := by
  have hp : 0 < (2 : ℝ)^p := by positivity
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  have hlo : ((z : ℝ) - 1/2) * 2^p < m :=
    (lt_div_iff₀ hp).mp (by linarith)
  have hhi : (m : ℝ) < ((z : ℝ) + 1/2) * 2^p :=
    (div_lt_iff₀ hp).mp (by linarith)
  have hlo' : (z : ℝ) * 2^(p+1) ≤ 2*m + 2^p := by
    rw [pow_succ]; linarith
  have hhi' : (2 : ℝ)*m + 2^p < ((z : ℝ)+1)*2^(p+1) := by
    rw [pow_succ]; linarith
  rw [Int.natCast_ediv]
  have hd : 0 < ((2^(p+1) : ℕ) : ℤ) := by positivity
  have hl' : z ≤ ((2*m + 2^p : ℕ) : ℤ) / (2^(p+1) : ℕ) :=
    (Int.le_ediv_iff_mul_le hd).mpr (by exact_mod_cast hlo')
  have hu' : ((2*m + 2^p : ℕ) : ℤ) / (2^(p+1) : ℕ) < z+1 :=
    (Int.ediv_lt_iff_lt_mul hd).mpr (by exact_mod_cast hhi')
  omega

/-- The coefficient reader is a single stack program with a linear time bound
in the size of the marked record and its fractional-bit ruler. -/
theorem readCoefficient_easy : Easy readCoefficient := by
  have hp : Easy (fun i : Tally × Dusk.Pair => Grid.pull i.2.1) := by fun_prop
  unfold readCoefficient
  exact hp.fstCompose.pair ((Easy.fst.pair hp.sndCompose).compose roundedWord_easy)

private theorem roundedSigned_exact (p : ℕ) (x : Grid.S) (z : ℤ)
    (h : |(Grid.whole x : ℝ) / (2 : ℝ)^p - (z : ℝ)| < 1/2) :
    Grid.whole (x.1, roundedWord (tally p, x.2)) = z := by
  obtain ⟨b,w⟩ := x
  cases b with
  | false =>
    simp [Grid.whole, Grid.tag] at h ⊢
    rw [roundedWord_value]
    exact roundedMagnitude_eq _ _ _ (by simpa only [one_div] using h)
  | true =>
    simp [Grid.whole, Grid.tag] at h ⊢
    have h' : |(_root_.OAI.Computability.IntegerMultiplication.Bits.value w : ℝ) / (2 : ℝ)^p - ((-z : ℤ) : ℝ)| < 1/2 := by
      rw [Int.cast_neg]
      rw [← abs_neg ((_root_.OAI.Computability.IntegerMultiplication.Bits.value w : ℝ) / (2 : ℝ)^p - -(z : ℝ))]
      convert h using 2 <;> first | (with_reducible_and_instances rfl) | ring
    rw [roundedWord_value, roundedMagnitude_eq _ _ (-z) h', neg_neg]

/-- A marked record within half a unit of an integer in its real coordinate
decodes to that integer, including when the coefficient is negative. -/
theorem readCoefficient_eq {p k : ℕ} (x : Dusk.Grain k) (z : ℤ)
    (h : |(Grid.meaning p k x).re - (z : ℝ)| < 1/2) :
    Grid.whole (readCoefficient (tally p, Dusk.mark x)) = z := by
  apply roundedSigned_exact
  have hre : (Grid.meaning p k x).re = ((Grid.aspect x).re : ℝ) / (2 : ℝ)^p := by
    unfold Grid.meaning
    rw [show (2 : ℂ)^p = Complex.ofReal ((2 : ℝ)^p) by push_cast; rfl, Complex.div_ofReal_re]
    simp [Grid.toC]
  simpa only [hre, Dusk.mark, Grid.lifted, Grid.aspect] using h

/-- The magnitude word that proceeds to the carries has the exact
nonnegative coefficient and a width independent of the fractional precision. -/
theorem readCoefficient_nat {p k : ℕ} (x : Dusk.Grain k) (n : ℕ)
    (h : |(Grid.meaning p k x).re - (n : ℝ)| < 1/2) :
    let w := (readCoefficient (tally p, Dusk.mark x)).2
    _root_.OAI.Computability.IntegerMultiplication.Bits.value w = n ∧ w.length = k + 3 := by
  obtain he := readCoefficient_eq x (n : ℤ) (by exact_mod_cast h)
  constructor
  · rw [← Grid.normal, he]
    simp
  · change (roundedWord (tally p, (Grid.pull (Dusk.trip x.re)).2)).length = _
    rw [roundedWord_length, show (Grid.pull (Dusk.trip x.re)).2.length = k+1 from Grid.pull_len _]

theorem readCoefficientWord_easy : Easy readCoefficientWord := by
  have hr := readCoefficient_easy
  unfold readCoefficientWord
  fun_prop

theorem readCoefficientWord_spec {p k b : ℕ} (x : Dusk.Grain k) (n : ℕ)
    (hn : n < 2^b) (h : |(Grid.meaning p k x).re - (n : ℝ)| < 1/2) :
    let w := readCoefficientWord (Dusk.mark x, tally p, tally b)
    w.length = b ∧ _root_.OAI.Computability.IntegerMultiplication.Bits.value w = n := by
  exact ⟨sized_length _ _, by
    change _root_.OAI.Computability.IntegerMultiplication.Bits.value (sized b _) = n
    rw [sized_low, (readCoefficient_nat x n h).1, Nat.mod_eq_of_lt hn]⟩

/-- Euclidean error estimates supply a complex absolute error per coordinate;
projection onto the real coordinate preserves the strict half-unit margin. -/
theorem readCoefficientWord_of_norm {p k b : ℕ} (x : Dusk.Grain k) (n : ℕ)
    (hn : n < 2^b) (h : ‖Grid.meaning p k x - (n : ℂ)‖ < 1/2) :
    let w := readCoefficientWord (Dusk.mark x, tally p, tally b)
    w.length = b ∧ _root_.OAI.Computability.IntegerMultiplication.Bits.value w = n := by
  apply readCoefficientWord_spec x n hn
  simpa only [Complex.sub_re, Complex.natCast_re] using (Complex.abs_re_le_norm _).trans_lt h

/-- Encoded size of a stream of marked complex records. -/
theorem markedListSize {k : ℕ} (s : List (Dusk.Grain k)) :
    size (s.map Dusk.mark) = s.length * (4*(k+1)+4) + 1 := by
  induction s with
  | nil => simp
  | cons x s ih =>
    simp only [List.map_cons, size_cons, Dusk.volume, ih, List.length_cons, Nat.succ_mul]
    omega

/-- Broadcast one pair of rulers across a whole stream. This linear charge
includes copying the parameters and traversing and rounding every record. -/
theorem readCoefficientStream {I : Type} {J : I → Type}
    (s : (i : I) → Strip.Series (J i)) (k p b : I → ℕ)
    (x : (i : I) → J i → Dusk.Grain (k i)) :
    let cost := fun i => ((s i).count + 1 : ℝ) * ((k i + p i + b i : ℕ) + 1 : ℝ)
    Carries cost
      (fun i => Tree.fork (send (tally (p i), tally (b i)))
        (Loom.strip (s i) (fun j => Dusk.mark (x i j))))
      (fun i => Loom.strip (s i) (fun j =>
        readCoefficientWord (Dusk.mark (x i j), tally (p i), tally (b i)))) := by
  let W := fun i => k i + p i + b i
  let hdr := fun i => (tally (p i), tally (b i))
  let row := fun i j => Dusk.mark (x i j)
  have hr : ∀ i j, size (row i j) ≤ 8 * (W i + 1) := by
    intro i j
    simp only [row, Dusk.volume, W]
    omega
  have hh : ∀ i, size (hdr i) ≤ 3 * (W i + 1) := by
    intro i
    simp only [hdr, size_prod, size_tally, tally_length, W]
    omega
  have oneRecord : Carries (fun i : Sigma J => ((W i.1 : ℝ) + 1)*1)
      (fun i => send (row i.1 i.2, hdr i.1))
      (fun i => send (readCoefficientWord (row i.1 i.2, hdr i.1))) := by
    apply Carries.func (y := fun i : Sigma J => (row i.1 i.2, hdr i.1))
    · intro i
      simp
    · refine ⟨12, fun i => ?_⟩
      change (size (row i.1 i.2, hdr i.1) : ℝ) ≤ _
      simp only [mul_one]
      exact_mod_cast (show size (row i.1 i.2, hdr i.1) ≤ 12*(W i.1 + 1) by
        change size (row i.1 i.2) + size (hdr i.1) + 1 ≤ _
        have := hr i.1 i.2
        have := hh i.1
        omega)
    · exact readCoefficientWord_easy
  simpa only [mul_one] using Ask.weight (w := W) (f := fun _ => 1) s row hdr
    (fun _ => readCoefficientWord) ⟨8, hr⟩ ⟨3, hh⟩ oneRecord (fun _ => le_rfl)


/-- A single stack command reads a natural-order array and leaves the list of
width-limited words consumed by the carry pass. Its time bound is the number
of records times their combined record and ruler widths. -/
theorem readCoefficientList {I : Type} (m k p b : I → ℕ)
    (x : (i : I) → Fin (m i) → Dusk.Grain (k i)) :
    Task (fun i => (m i + 1) * (k i + p i + b i + 1))
      (fun i => send ((tally (p i), tally (b i)), List.ofFn (fun j => Dusk.mark (x i j))))
      (fun i => send (List.ofFn (fun j =>
        readCoefficientWord (Dusk.mark (x i j), tally (p i), tally (b i))))) := by
  have h := (readCoefficientStream (fun i => Strip.Series.natural (m i)) k p b x).runs.release
  have hs {A : Type} [Codec A] {n : ℕ} (f : Fin n → A) :
      Loom.strip (Strip.Series.natural n) f = send (List.ofFn f) := by
    unfold Loom.strip
    rw [Strip.stripe_eq']
    change send (List.map _ (List.finRange _)) = _
    simp [List.finRange, Function.comp_def]
  refine h.conform (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · simp only [Strip.Series.count_natural, ← Nat.cast_one (R := ℝ),
      ← Nat.cast_add, ← Nat.cast_mul, Nat.ceil_natCast]
  · rw [hs]
    rfl
  · exact hs _

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridCarry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing a recovered coefficient stream to the carry program

The shared natural input length, radix and fractional precision are given as
unary rulers. The scan recovers and resizes each coefficient to three radix
blocks before the carry pass. Its two carried parameters are preserved.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

private theorem setWidths_easy : Easy setWidths := by
  unfold setWidths
  fun_prop

private theorem setWidths_decodePacket {m w : ℕ} (n b p : ℕ) (x : Fin m → Dusk.Grain w) :
    setWidths (decodePacket n b p x) =
      (tally n, tally b, (tally p, tally (3*b)), List.ofFn (fun j => Dusk.mark (x j))) := by
  have hb : tally b ++ tally b ++ tally b = tally (3*b) := by
    rw [← recover_tally (tally b ++ tally b ++ tally b)]
    congr 1
    simp
    omega
  simp only [decodePacket, setWidths, hb]

theorem decodePacketSize {m w : ℕ} (n b p : ℕ) (x : Fin m → Dusk.Grain w) :
    size (decodePacket n b p x) = 2*n + 2*b + 2*p + m*(4*(w+1)+4) + 7 := by
  have hs := markedListSize (List.ofFn x)
  rw [List.map_ofFn, List.length_ofFn] at hs
  simp only [Function.comp_def] at hs
  simp only [decodePacket, size_prod, size_tally, tally_length]
  rw [hs]
  omega

/-- One command performs the coefficient scan and leaves the input and radix
widths beside its output. Every ruler and every grid record is read from the
input packet. -/
theorem decodeToCarryInput {I : Type} (m w n b p : I → ℕ)
    (x : (i : I) → Fin (m i) → Dusk.Grain (w i)) :
    Task (fun i => n i + (m i + 1) * (w i + p i + b i + 1))
      (fun i => send (decodePacket (n i) (b i) (p i) (x i)))
      (fun i => send (tally (n i), tally (b i), List.ofFn (coefficientWords (b i) (p i) (x i)))) := by
  let pkt i := decodePacket (n i) (b i) (p i) (x i)
  have prep := setWidths_easy.on pkt
  have read := readCoefficientList m w p (fun i => 3*b i) x
  have read' := (read.right (fun i => send (tally (b i)))).right (fun i => send (tally (n i)))
  have run := prep.compose (e := read'.conform (fun _ => rfl)
    (fun i => by rw [show pkt i = decodePacket (n i) (b i) (p i) (x i) from rfl, setWidths_decodePacket]; rfl)
    (fun _ => rfl))
  apply run.bound 20
  intro i
  change size (decodePacket (n i) (b i) (p i) (x i)) +
    (size (tally (n i)) + (size (tally (b i)) +
      (m i + 1)*(w i + p i + 3*b i + 1))) + 1 ≤ _
  rw [decodePacketSize, size_tally, size_tally, tally_length, tally_length]
  nlinarith


theorem decodeBudget {m w n b p N k D : ℕ} (hm : m ≤ N) (hb : b ≤ 2*k)
    (hn : n ≤ N*k) (hword : w+p ≤ D*k) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    n + (m+1) * (w+p+b+1) + 1 ≤ (2*D+8) * (N*k + 1) := by
  have h₁ : m+1 ≤ 2*N := by omega
  have h₂ : w+p+b+1 ≤ (D+3)*k := by rw [Nat.add_mul]; omega
  have h := Nat.mul_le_mul h₁ h₂
  calc
    n + (m+1) * (w+p+b+1) + 1 ≤ N*k + 2*N*((D+3)*k) + 1 := by omega
    _ ≤ (2*D+8) * (N*k + 1) := by nlinarith


/-- Compose rounding, narrowing, carry propagation, reversal and exact-width
output padding into one stack task. No numerical correctness hypothesis is
needed to bound the cost of this code. -/
theorem decodeAndFinish {I : Type} (m w n b p N k : I → ℕ) (D : ℕ)
    (x : (i : I) → Fin (m i) → Dusk.Grain (w i)) (hm : ∀ i, m i ≤ N i)
    (hb : ∀ i, b i ≤ 2*k i) (hn : ∀ i, n i ≤ N i*k i)
    (hword : ∀ i, w i+p i ≤ D*k i) (hN : ∀ i, 1 ≤ N i) (hk : ∀ i, 1 ≤ k i) :
    Task (fun i => N i*k i)
      (fun i => send (decodePacket (n i) (b i) (p i) (x i)))
      (fun i => send (finishCarry (carryPacket (n i) (b i)
        (coefficientWords (b i) (p i) (x i))))) := by
  let words i := coefficientWords (b i) (p i) (x i)
  have decode := (decodeToCarryInput m w n b p x).bound (b' := fun i => N i*k i)
    (2*D+8) fun i => decodeBudget (hm i) (hb i) (hn i) (hword i) (hN i) (hk i)
  have finish := finishCarry_compact n b m N k words
    (fun i j => (coefficientWords_length (b i) (p i) (x i) j).le) hm hb hn hN hk
  exact (decode.compose finish).bound 2 (fun i => by omega)

/-- Accuracy of the final numerical grid implies correctness of the rounded,
carried and padded word. -/
theorem finishGrid_product {n b h m w p : ℕ} (a c : Word) (x : Fin m → Dusk.Grain w)
    (ha : a.length = n) (hc : c.length = n) (hcap : n ≤ b*h) (hslots : 2*h ≤ m)
    (hh : 0 < h) (hd : h ≤ 2^b)
    (herr : ∀ j, ‖Grid.meaning p w (x j) -
      (ordinaryCoefficient (unpackDigits b m a) (unpackDigits b m c) j : ℂ)‖ < 1/2) :
    let z := finishCarry (carryPacket n b (coefficientWords b p x))
    z.length = 2*n ∧ bitValue z = bitValue a * bitValue c := by
  apply finishCarry_product a c ha hc hcap hslots (coefficientWords b p x)
  · exact fun j => (coefficientWords_length b p x j).le
  · intro j
    exact (readCoefficientWord_of_norm (x j) _
      (unpackedCoefficient_lt a c ha hc hcap hslots hh hd j) (herr j)).2

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_Precision
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-point convolution and exact recovery

We use the Euclidean norm on an entire array, including its padded coordinates.
The scale `q` in the manuscript is `2^k`. The individual complex products and
the final rescaling may each introduce an error of up to `q ^ (-70 : ℤ)`
per coordinate. Both forward transforms and the adjoint are rounded as well.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

variable {ι : Type*} [Fintype ι]

theorem norm_pointwiseProduct_le (x y : EuclideanSpace ℂ ι) :
    ‖pointwiseProduct x y‖ ≤ ‖x‖ * ‖y‖ := by
  apply euclidean_norm_le_mul_of_coordinates _ y (norm_nonneg x)
  intro i
  change ‖x i * y i‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (norm_nonneg _)

theorem pointwiseProduct_error (x y x' y' : EuclideanSpace ℂ ι) :
    ‖pointwiseProduct x' y' - pointwiseProduct x y‖ ≤
      ‖x' - x‖ * ‖y'‖ + ‖x‖ * ‖y' - y‖ := by
  have eqn : pointwiseProduct x' y' - pointwiseProduct x y =
      pointwiseProduct (x' - x) y' + pointwiseProduct x (y' - y) := by
    ext i
    change x' i * y' i - x i * y i = (x' i - x i) * y' i + x i * (y' i - y i)
    ring
  rw [eqn]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_pointwiseProduct_le ..) (norm_pointwiseProduct_le ..))

private theorem addDyadic {q x y : ℝ} (hq : 2 ≤ q) {e : ℤ}
    (hx : x ≤ q ^ e) (hy : y ≤ q ^ e) : x + y ≤ q ^ (e + 1) := by
  have hq' : 0 < q := by linarith
  rw [zpow_add₀ hq'.ne', zpow_one]
  calc
    _ ≤ q ^ e + q ^ e := add_le_add hx hy
    _ = q ^ e * 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (zpow_nonneg hq'.le _)

private theorem mulDyadic {q x y : ℝ} (hq : 0 < q) {a b : ℤ} (hy : 0 ≤ y)
    (hx : x ≤ q ^ a) (hy' : y ≤ q ^ b) : x * y ≤ q ^ (a + b) := by
  rw [zpow_add₀ hq.ne']
  exact mul_le_mul hx hy' hy (zpow_nonneg hq.le _)

private theorem dyadicMono {q : ℝ} (hq : 2 ≤ q) {a b : ℤ} (h : a ≤ b) :
    q ^ a ≤ q ^ b := zpow_le_zpow_right₀ (by linarith) h

/-- Entrywise grid errors on all padded records, measured in the Euclidean norm. -/
private theorem arrayRoundoff {q : ℝ} (hq : 2 ≤ q) (hdim : (Fintype.card ι : ℝ) ≤ q)
    (x y : EuclideanSpace ℂ ι) (h : ∀ i, ‖x i - y i‖ ≤ q ^ (-70 : ℤ)) :
    ‖x - y‖ ≤ q ^ (-69 : ℤ) := by
  have hq' : 0 < q := by linarith
  have hs : Real.sqrt (Fintype.card ι) ≤ q := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hq'.le, hdim.trans (by nlinarith)⟩
  have he := euclidean_norm_le_of_coordinates (x - y) (zpow_nonneg hq'.le (-70)) h
  apply he.trans
  apply mulDyadic (a := 1) (b := -70) hq' (zpow_nonneg hq'.le _)
  · simpa using hs
  · rfl

/-- Bounds on the stored pointwise product, including rounding each complex
record after multiplication. The second bound admits this array as an input
to the rounded adjoint. -/
theorem roundedProductBounds {q : ℝ} (hq : 2 ≤ q) (hdim : (Fintype.card ι : ℝ) ≤ q)
    {x y x' y' p : EuclideanSpace ℂ ι}
    (hx : ‖x‖ ≤ q ^ (4 : ℤ)) (hy : ‖y‖ ≤ q ^ (4 : ℤ))
    (hex : ‖x' - x‖ ≤ q ^ (-40 : ℤ)) (hey : ‖y' - y‖ ≤ q ^ (-40 : ℤ))
    (hp : ∀ i, ‖p i - x' i * y' i‖ ≤ q ^ (-70 : ℤ)) :
    ‖p - pointwiseProduct x y‖ ≤ q ^ (-30 : ℤ) ∧ ‖p‖ ≤ q ^ (12 : ℤ) := by
  have hq' : 0 < q := by linarith
  have hy' : ‖y'‖ ≤ q ^ (5 : ℤ) := by
    calc
      ‖y'‖ ≤ ‖y' - y‖ + ‖y‖ := by simpa using norm_add_le (y' - y) y
      _ ≤ _ := addDyadic hq (hey.trans (dyadicMono hq (by decide : (-40 : ℤ) ≤ 4))) hy
  have hxy := mulDyadic hq' (norm_nonneg _) hex hy'
  have hyx := mulDyadic hq' (norm_nonneg _) hx hey
  have habs : ‖pointwiseProduct x' y' - pointwiseProduct x y‖ ≤ q ^ (-34 : ℤ) :=
    (pointwiseProduct_error ..).trans (addDyadic hq hxy
      (hyx.trans (dyadicMono hq (by decide : (4 : ℤ) + -40 ≤ -40 + 5))))
  have hr := arrayRoundoff hq hdim p (pointwiseProduct x' y') hp
  have herr : ‖p - pointwiseProduct x y‖ ≤ q ^ (-30 : ℤ) := by
    calc
      _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub p (pointwiseProduct x' y') _
      _ ≤ q ^ (-33 : ℤ) := addDyadic hq (hr.trans (dyadicMono hq (by decide))) habs
      _ ≤ _ := dyadicMono hq (by decide)
  have hprod : ‖pointwiseProduct x y‖ ≤ q ^ (8 : ℤ) :=
    (norm_pointwiseProduct_le ..).trans (mulDyadic hq' (norm_nonneg _) hx hy)
  refine ⟨herr, ?_⟩
  calc
    _ ≤ ‖p - pointwiseProduct x y‖ + ‖pointwiseProduct x y‖ := by
      simpa using norm_add_le (p - pointwiseProduct x y) (pointwiseProduct x y)
    _ ≤ q ^ (9 : ℤ) := addDyadic hq (herr.trans (dyadicMono hq (by decide))) hprod
    _ ≤ _ := dyadicMono hq (by decide)

/-- With the manuscript's precision allowances, the rounded product, adjoint,
rescaling and output rounding recover every integral real component of the
ideal convolution. The adjoint implementation need only meet its accuracy
bound on inputs of norm at most `q ^ 12`. -/
theorem roundedConvolutionRecovers {q : ℝ} (hq : 2 ≤ q) (hdim : (Fintype.card ι : ℝ) ≤ q)
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    {a b x' y' p w out : EuclideanSpace ℂ ι} {s s' : ℝ}
    (hadjoint : ‖p‖ ≤ q ^ (12 : ℤ) → ‖w - U.symm p‖ ≤ q ^ (-40 : ℤ))
    (ha : ‖a‖ ≤ q ^ (4 : ℤ)) (hb : ‖b‖ ≤ q ^ (4 : ℤ))
    (hex : ‖x' - U a‖ ≤ q ^ (-40 : ℤ)) (hey : ‖y' - U b‖ ≤ q ^ (-40 : ℤ))
    (hp : ∀ i, ‖p i - x' i * y' i‖ ≤ q ^ (-70 : ℤ))
    (hs : |s| ≤ q) (hes : |s' - s| ≤ q ^ (-70 : ℤ))
    (hout : ∀ i, ‖out i - s' • w i‖ ≤ q ^ (-70 : ℤ)) :
    let exactOutput := s • U.symm (pointwiseProduct (U a) (U b))
    ‖out - exactOutput‖ ≤ 1 / 4 ∧
      ∀ (i : ι) (z : ℤ), (exactOutput i).re = z → round (out i).re = z := by
  let v := pointwiseProduct (U a) (U b)
  have hq' : 0 < q := by linarith
  obtain ⟨he, hpm⟩ := roundedProductBounds hq hdim (by simpa using ha)
    (by simpa using hb) hex hey hp
  have hw : ‖w - U.symm v‖ ≤ q ^ (-29 : ℤ) := by
    calc
      _ ≤ ‖w - U.symm p‖ + ‖U.symm p - U.symm v‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ = ‖w - U.symm p‖ + ‖p - v‖ := by rw [← map_sub, U.symm.norm_map]
      _ ≤ _ := addDyadic hq ((hadjoint hpm).trans (dyadicMono hq (by decide))) he
  have hm : ‖w‖ ≤ q ^ (13 : ℤ) := by
    calc
      _ ≤ ‖w - U.symm p‖ + ‖U.symm p‖ := by simpa using norm_add_le (w - U.symm p) (U.symm p)
      _ ≤ _ := addDyadic hq ((hadjoint hpm).trans (dyadicMono hq (by decide : (-40 : ℤ) ≤ 12))) (by simpa using hpm)
  have hscale : s' • w - s • U.symm v = (s' - s) • w + s • (w - U.symm v) := by
    rw [sub_smul, smul_sub]
    abel
  have hse : ‖s' • w - s • U.symm v‖ ≤ q ^ (-27 : ℤ) := by
    rw [hscale]
    apply (norm_add_le ..).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have ha' := mulDyadic hq' (norm_nonneg _) hes hm
    have hb' := mulDyadic (a := 1) hq' (norm_nonneg _) (by simpa using hs) hw
    exact addDyadic hq (ha'.trans (dyadicMono hq (by decide))) hb'
  have hfinal : ‖out - s • U.symm v‖ ≤ 1 / 4 := by
    have hr := arrayRoundoff hq hdim out (s' • w) hout
    calc
      _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub out (s' • w) _
      _ ≤ q ^ (-26 : ℤ) := addDyadic hq (hr.trans (dyadicMono hq (by decide))) hse
      _ ≤ q ^ (-2 : ℤ) := dyadicMono hq (by decide)
      _ ≤ 1 / 4 := by rw [zpow_neg, zpow_ofNat, inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨hfinal, ?_⟩
  intro i z hz
  have h := (Complex.abs_re_le_norm ((out - s • U.symm v) i)).trans
    (PiLp.norm_apply_le (out - s • U.symm v) i)
  have h' : |(out i).re - (z : ℝ)| < 1 / 2 := by
    change ((s • U.symm v) i).re = (z : ℝ) at hz
    simpa only [PiLp.sub_apply, Complex.sub_re, hz] using h.trans_lt (hfinal.trans_lt (by norm_num : (1 : ℝ) / 4 < 1 / 2))
  rw [round_eq_iff]
  obtain ⟨h₁,h₂⟩ := abs_sub_lt_iff.mp h'
  exact ⟨by linarith, by linarith⟩

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPadding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.SynchronizedPadding.tensorMatrix_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Zero padding for the synchronized product of cyclic-axis transforms.
The occupied coordinates on axis `i` are the left summand of `A i ⊕ B i`.
On its complement each local transform is the identity, as in the
exact-restoration construction in the integer multiplication algorithm. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPadding

open Finset Matrix

variable {ι R : Type*} {A : ι → Type*} (B : ι → Type*)

theorem occupied_injective : Function.Injective (occupied (A := A) B) :=
  fun _ _ h ↦ funext fun i ↦ Sum.inl.inj (congrFun h i)

@[simp] theorem zeroExtend_occupied [Zero R] (f : (∀ i, A i) → R) (x : ∀ i, A i) :
    zeroExtend B f (occupied B x) = f x :=
  (occupied_injective B).extend_apply ..

theorem zeroExtend_off [Zero R] (f : (∀ i, A i) → R) {y : ∀ i, A i ⊕ B i}
    (hy : y ∉ Set.range (occupied B)) : zeroExtend B f y = 0 :=
  Function.extend_apply' _ _ _ hy

/-- The spectral product of two zero-padded arrays is zero-padded. -/
theorem zeroExtend_mul [MulZeroClass R] (f g : (∀ i, A i) → R) :
    zeroExtend B f * zeroExtend B g = zeroExtend B (f * g) := by
  classical
  funext y
  by_cases h : y ∈ Set.range (occupied B)
  · obtain ⟨x, rfl⟩ := h
    simp
  · simp [zeroExtend_off B _ h]

private theorem exists_unused {y : ∀ i, A i ⊕ B i} (hy : y ∉ Set.range (occupied B)) :
    ∃ i, ∃ b, y i = Sum.inr b := by
  classical
  by_contra! h
  have hleft (i : ι) : ∃ a, y i = Sum.inl a := by
    cases he : y i with
    | inl a => exact ⟨a, rfl⟩
    | inr b => exact False.elim (h i b he)
  exact hy ⟨fun i ↦ (hleft i).choose, funext fun i ↦ (hleft i).choose_spec.symm⟩

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (B i)] [CommSemiring R]

/-- The tensor of the actual padded matrices returns exactly the zero-extended
tensor transform. In particular every address with an unused digit is zero. -/
theorem tensorMatrix_axisPadding_mulVec (U : ∀ i, Matrix (A i) (A i) R)
    (f : (∀ i, A i) → R) :
    tensorMatrix (fun i ↦ axisPadding (b := B i) (U i)) *ᵥ zeroExtend B f =
      zeroExtend B (tensorMatrix U *ᵥ f) := by
  classical
  funext y
  let K := tensorMatrix (fun i ↦ axisPadding (b := B i) (U i))
  have reduce : (K *ᵥ zeroExtend B f) y = ∑ x, K y (occupied B x) * f x := by
    symm
    apply Fintype.sum_of_injective (occupied B) (occupied_injective B) _ _
    · intro i hi
      simp [zeroExtend_off B f hi]
    · simp
  change (K *ᵥ zeroExtend B f) y = _
  rw [reduce]
  by_cases hy : y ∈ Set.range (occupied B)
  · obtain ⟨z, rfl⟩ := hy
    rw [zeroExtend_occupied]
    rfl
  · rw [zeroExtend_off B _ hy]
    obtain ⟨i, b, hi⟩ := exists_unused B hy
    apply sum_eq_zero
    intro x _
    have zeroAt : K y (occupied B x) = 0 := by
      apply Finset.prod_eq_zero (mem_univ i)
      simp [hi, occupied, axisPadding]
    simp [zeroAt]

/-- Zero extension also commutes with the adjoint tensor used after pointwise
multiplication. Both adjoints here are matrix conjugate transposes. -/
theorem tensorMatrix_axisPadding_conjTranspose_mulVec [StarRing R]
    (U : ∀ i, Matrix (A i) (A i) R) (f : (∀ i, A i) → R) :
    (tensorMatrix (fun i ↦ axisPadding (b := B i) (U i)))ᴴ *ᵥ zeroExtend B f =
      zeroExtend B ((tensorMatrix U)ᴴ *ᵥ f) := by
  simp only [tensorMatrix_conjTranspose, axisPadding, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one]
  exact tensorMatrix_axisPadding_mulVec B (fun i ↦ (U i)ᴴ) f

/-- The three transforms and the spectral product performed on the full padded
tensor agree with the same computation restricted to the occupied box. -/
theorem paddedSpectralProduct [StarRing R] (U : ∀ i, Matrix (A i) (A i) R)
    (f g : (∀ i, A i) → R) :
    let P := tensorMatrix (fun i ↦ axisPadding (b := B i) (U i))
    let T := tensorMatrix U
    Pᴴ *ᵥ ((P *ᵥ zeroExtend B f) * (P *ᵥ zeroExtend B g)) =
      zeroExtend B (Tᴴ *ᵥ ((T *ᵥ f) * (T *ᵥ g))) := by
  dsimp only
  rw [tensorMatrix_axisPadding_mulVec, tensorMatrix_axisPadding_mulVec, zeroExtend_mul,
    tensorMatrix_axisPadding_conjTranspose_mulVec]

end SynchronizedPadding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedConvolution
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact normalized transform of the occupied residue box

The frequency kernel is a product of the positive-sign standard characters of its cyclic
axes. Two normalized forward transforms, a pointwise product, the adjoint, and the final
square-root factor recover cyclic convolution in the product group.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ResidueFourier

noncomputable section
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} [∀ i, NeZero (a i)]

omit [DecidableEq ι] in
private theorem phase_add_left (x y z : Box a) : phase (x + y) z = phase x z * phase y z := by
  simp [phase, add_mul, AddChar.map_add_eq_mul, prod_mul_distrib]

theorem phase_orthogonality (x : Box a) :
    ∑ y, phase x y = if x = 0 then (Fintype.card (Box a) : ℂ) else 0 := by
  classical
  have axis (i : ι) : ∑ t : ZMod (a i), ZMod.stdAddChar (x i * t) =
      if x i = 0 then (a i : ℂ) else 0 := by
    split_ifs with h
    · simp [h]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar _ h)
  unfold phase
  rw [← Fintype.prod_sum (fun i (t : ZMod (a i)) => ZMod.stdAddChar (x i * t))]
  simp_rw [axis]
  split_ifs with h
  · subst x
    simp [Box, Fintype.card_pi]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! hn
      exact h (funext hn)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem scale_sq : (scale a)^2 = (Fintype.card (Box a) : ℂ) := by
  unfold scale
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Fintype.card (Box a)) : (0 : ℝ) ≤ _)

theorem scale_ne_zero : scale a ≠ 0 := by
  unfold scale
  exact_mod_cast Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- A CRT additive isomorphism transports cyclic convolution in both directions. -/
theorem convolution_reindex {G H : Type*} [Fintype G] [Fintype H] [AddGroup G] [AddGroup H]
    (e : G ≃+ H) (f g : H → ℂ) (x : G) :
    convolution (f ∘ e) (g ∘ e) x = convolution f g (e x) := by
  unfold convolution
  exact Fintype.sum_equiv e.toEquiv _ _ fun y => by simp

/-- Character multiplication converts a cyclic convolution to coordinatewise multiplication. -/
theorem transform_convolution (f g : Box a → ℂ) (k : Box a) :
    transform (convolution f g) k = transform f k * transform g k := by
  unfold transform convolution
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun z => by
    simp only [Equiv.subRight_apply]
    rw [show phase z k = phase y k * phase (z-y) k by
      rw [← phase_add_left]; congr 1; abel]
    ring

theorem inverse_sum (f : Box a → ℂ) (x : Box a) :
    ∑ k, phase (-x) k * transform f k = (Fintype.card (Box a) : ℂ) * f x := by
  unfold transform
  simp_rw [mul_sum, ← mul_assoc, ← phase_add_left]
  rw [sum_comm]
  simp_rw [← sum_mul, phase_orthogonality]
  simp [neg_add_eq_zero, ite_mul]

/-- The unitary convolution algorithm in `integers.tex`, including its final scaling. -/
theorem recover_convolution (f g : Box a → ℂ) (x : Box a) :
    scale a * adjoint (fun k => forward f k * forward g k) x = convolution f g x := by
  have h (k : Box a) : phase (-x) k * (forward f k * forward g k) =
      ((scale a)^2)⁻¹ * (phase (-x) k * transform (convolution f g) k) := by
    rw [transform_convolution]
    simp only [forward, pow_two, mul_inv_rev]
    ring
  unfold adjoint
  simp_rw [h]
  rw [← mul_sum, inverse_sum, ← scale_sq]
  field_simp [scale_ne_zero]

end
end ResidueFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedTensor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.SynchronizedPadding.tensorMatrix_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The synchronized padded transform realizes residue-box convolution

The individual cyclic matrices have normalization `1/√aᵢ`. Their tensor consequently has
normalization `1/√S`, where `S` counts the valid addresses. The conjugate transpose
of the padded tensor gives the correctly normalized negative-sign transform on valid inputs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ResidueFourier

open Matrix Finset SynchronizedPadding
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} [∀ i, NeZero (a i)]

private theorem prod_sqrt : (∏ i, (Real.sqrt (a i) : ℂ)) = scale a := by
  unfold scale
  simp only [Box, Fintype.card_pi, ZMod.card, Nat.cast_prod]
  rw [Real.sqrt_prod univ (fun i _ => Nat.cast_nonneg (a i)), Complex.ofReal_prod]

theorem tensorMatrix_axisMatrix_apply (x y : Box a) :
    tensorMatrix (fun i => axisMatrix (a i)) x y = (scale a)⁻¹ * phase y x := by
  simp [tensorMatrix, axisMatrix, phase, prod_mul_distrib, prod_inv_distrib, prod_sqrt]

theorem tensorMatrix_forward (f : Box a → ℂ) :
    tensorMatrix (fun i => axisMatrix (a i)) *ᵥ f = forward f := by
  funext k
  simp [Matrix.mulVec, dotProduct, tensorMatrix_axisMatrix_apply, forward, transform,
    mul_assoc, mul_sum]

theorem tensorMatrix_adjoint (f : Box a → ℂ) :
    (tensorMatrix (fun i => axisMatrix (a i)))ᴴ *ᵥ f = adjoint f := by
  funext x
  have h (k : Box a) : star (phase x k) = phase (-x) k := by
    simp [phase, star_prod, star_stdAddChar]
  simp only [Matrix.mulVec, dotProduct, conjTranspose_apply, tensorMatrix_axisMatrix_apply,
    star_mul', star_inv₀, h]
  have hs : star (scale a) = scale a := by simp [scale]
  simp [adjoint, hs, mul_sum, mul_assoc]

/-- The exact three-transform computation on the full padded array yields the
digit convolution on the valid addresses, with every unused address zero. -/
theorem padded_recover (b : ι → ℕ) (f g : Box a → ℂ) :
    let P := tensorMatrix (fun i => axisPadding (b := Fin (b i)) (axisMatrix (a i)))
    let extend := zeroExtend (fun i => Fin (b i)) (R := ℂ) (A := fun i => ZMod (a i))
    (fun x => scale a * (Pᴴ *ᵥ ((P *ᵥ extend f) * (P *ᵥ extend g))) x) =
      extend (convolution f g) := by
  dsimp only
  rw [paddedSpectralProduct, tensorMatrix_forward, tensorMatrix_forward, tensorMatrix_adjoint]
  funext y
  by_cases hy : y ∈ Set.range (occupied (A := fun i => ZMod (a i)) (fun i => Fin (b i)))
  · obtain ⟨x, rfl⟩ := hy
    simp only [zeroExtend_occupied]
    exact recover_convolution f g x
  · simp [zeroExtend_off _ _ hy]

end
end ResidueFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRecovery
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovery on the padded product of cyclic axes

Instantiate the fixed-point error analysis with the exact padded residue-box transform.
On valid addresses, nearest-integer recovery then returns the integer cyclic convolution.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ResidueFourier

open SynchronizedPadding Matrix WithLp
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℕ) [∀ i, NeZero (a i)]

theorem paddedIsometry_spectral_product (f g : Box a → ℂ) :
    let U := paddedIsometry a b
    Real.sqrt (Fintype.card (Box a)) •
      U.symm (pointwiseProduct (U (paddedArray a b f)) (U (paddedArray a b g))) =
      paddedArray a b (convolution f g) := by
  dsimp only
  simp only [paddedIsometry, paddedArray, matrixIsometry_apply, pointwiseProduct,
    matrixIsometry_symm_apply]
  ext i
  have h := congrFun (padded_recover (a := a) b f g) i
  exact h

/-- After both CRT permutations, padded spectral multiplication gives the ordinary coefficient
of a nonaliased pair of digit lists at its original rank. -/
theorem paddedIsometry_ordinary {S h : ℕ} [NeZero S] (e : ZMod S ≃+ Box a)
    (f g : Fin S → ℕ) (hf : ∀ i, h ≤ i.val → f i = 0) (hg : ∀ i, h ≤ i.val → g i = 0)
    (hS : 2*h ≤ S) (t : Fin S) :
    let U := paddedIsometry a b
    let x := paddedArray a b (cyclicDigit f ∘ e.symm)
    let y := paddedArray a b (cyclicDigit g ∘ e.symm)
    let i := occupied (fun j => Fin (b j)) (e (ZMod.finEquiv S t))
    ((Real.sqrt (Fintype.card (Box a)) • U.symm (pointwiseProduct (U x) (U y))) i) =
      (ordinaryCoefficient f g t : ℂ) := by
  dsimp only
  rw [paddedIsometry_spectral_product]
  change zeroExtend _ _ (occupied _ _) = _
  rw [zeroExtend_occupied, convolution_reindex, e.symm_apply_apply]
  exact cyclicDigit_convolution f g hf hg hS t

theorem scale_le_capacity {k : ℕ} (hcard : Fintype.card (PaddedBox a b) ≤ 2^k) :
    |Real.sqrt (Fintype.card (Box a))| ≤ (2 : ℝ)^k := by
  have h := Fintype.card_le_of_injective _ (occupied_injective (A := fun i => ZMod (a i))
    (fun j => Fin (b j)))
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    Real.sqrt _ ≤ (Fintype.card (Box a) : ℝ) := Real.sqrt_le_self_iff.mpr
      (Or.inr (by exact_mod_cast Fintype.card_pos (α := Box a)))
    _ ≤ _ := by exact_mod_cast h.trans hcard

/-- The input norm bound follows from the maximum input digit and the size
of the physical (padded) array. -/
theorem paddedDigit_norm {S : ℕ} [NeZero S] {n : ℕ} (hn : 2 ≤ n)
    (e : ZMod S ≃+ Box a) (f : Fin S → ℕ) (hf : ∀ i, f i < 2^DigitPacking.width n)
    (hcard : Fintype.card (PaddedBox a b) = DigitPacking.capacity n) :
    ‖paddedArray a b (cyclicDigit f ∘ e.symm)‖ ≤ (2 : ℝ)^(4*DigitPacking.addressBits n) := by
  apply DigitPacking.digit_array_norm hn hcard
  intro x
  by_cases hx : x ∈ Set.range (occupied (A := fun i => ZMod (a i)) (fun i => Fin (b i)))
  · obtain ⟨y, rfl⟩ := hx
    simp [paddedArray, cyclicDigit, zeroExtend_occupied]
    exact_mod_cast (hf _).le
  · simp [paddedArray, zeroExtend_off _ _ hx]

end
end ResidueFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lexicographic tape addresses for the padded residue tensor

Axis zero varies fastest. Encoding a valid coordinate places its residue before
the padded tail. The inverse extracts the coordinate's contiguous bit field by a
division and a reduction modulo the axis's power of two.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)
    [∀ i, NeZero (modulus box i)]

theorem field_inl (i : Fin box.length) (x : ZMod (modulus box i)) :
    (field hb i (.inl x)).val = ((ZMod.finEquiv _).symm x).val := rfl

theorem field_inr (i : Fin box.length) (t : Fin (padding box i)) :
    (field hb i (.inr t)).val = modulus box i + t.val := rfl

/-- The record belongs to the occupied tensor exactly when all extracted
fields are smaller than their local moduli. -/
theorem occupied_iff (t : Fin (2^k)) :
    (recordIndex hb).symm t ∈ Set.range
      (SynchronizedPadding.occupied (A := fun i => ZMod (modulus box i)) (fun i => Fin (padding box i))) ↔
    ∀ i : Fin box.length, (t.val / 2^(offset i)) % 2^(box.get i).1 < modulus box i := by
  simp_rw [← extract_field hb t]
  constructor
  · rintro ⟨x, hx⟩ i
    rw [← hx]
    exact ((ZMod.finEquiv _).symm (x i)).isLt
  · intro H
    have h (i : Fin box.length) : ∃ z, ((recordIndex hb).symm t i) = Sum.inl z := by
      cases he : (recordIndex hb).symm t i with
      | inl z => exact ⟨z, rfl⟩
      | inr z =>
        have h' := H i
        rw [he, field_inr] at h'
        omega
    exact ⟨fun i => (h i).choose, funext fun i => (h i).choose_spec.symm⟩

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAddressOrder
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Occupied tape addresses are traversed in mixed-radix order

Widen each axis digit from its actual cyclic range to its padded dyadic range.
This preserves the ordering of the mixed-radix rank. Thus a streaming filter
testing axis validity visits the digits in their original order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

theorem widenRank_strictMono {d : ℕ} (a b : Fin d → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, a i ≤ b i) : StrictMono (widenRank d a b) := by
  induction d with
  | zero => exact fun _ _ h => h
  | succ d ih =>
    intro x y hxy
    have ih' := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha i.succ) (fun i => hb i.succ)
    simp only [widenRank]
    have hdiv := Nat.div_le_div_right (c := a 0) hxy.le
    rcases hdiv.eq_or_lt with he | he
    · rw [he]
      exact Nat.add_lt_add_right (by
        have hx := Nat.mod_add_div x (a 0)
        have hy := Nat.mod_add_div y (a 0)
        rw [he] at hx; omega) _
    · have hm := Nat.mod_lt x (ha 0)
      have ht := Nat.mul_le_mul_left (b 0) (ih' he : _ + 1 ≤ _)
      rw [Nat.mul_succ] at ht
      have h₀ := hb 0
      omega

private theorem rank_head {d : ℕ} {a : Fin (d+1) → ℕ} (x : (i : Fin (d+1)) → Fin (a i)) :
    (finPiFinEquiv x).val = (x 0).val + a 0 * (finPiFinEquiv (fun i => x i.succ)).val := by
  simp only [finPiFinEquiv_apply]
  rw [Fin.sum_univ_succ]
  apply congrArg₂ Nat.add
  · change (x 0).val * (∏ j : Fin 0, a (Fin.castLE (by omega) j)) = _
    simp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (x i.succ).val * (∏ j : Fin (i.val+1), a (Fin.castLE i.succ.isLt.le j)) = _
  rw [Fin.prod_univ_succ]
  change (x i.succ).val * (a 0 * _) = a 0 * ((x i.succ).val * _)
  rw [Nat.mul_left_comm]
  congr 1

theorem widenRank_val {d : ℕ} (a b : Fin d → ℕ) (hb : ∀ i, a i ≤ b i)
    (x : (i : Fin d) → Fin (a i)) :
    widenRank d a b (finPiFinEquiv x).val =
      (finPiFinEquiv (fun i => Fin.castLE (hb i) (x i))).val := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [widenRank, rank_head]
    have h₀ := (x 0).isLt
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₀,
      Nat.add_mul_div_left _ _ (by omega : 0 < a 0), Nat.div_eq_of_lt h₀, Nat.zero_add]
    rw [ih (fun i => a i.succ) (fun i => b i.succ) (fun i => hb i.succ) (fun i => x i.succ)]
    rfl


variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)
    [∀ i, NeZero (modulus box i)]

theorem digitSlot_val (t : Fin (∏ i, modulus box i)) : (digitSlot hb t).val =
    widenRank box.length (modulus box) (fun i => 2^(box.get i).1) t.val := by
  let u := finPiFinEquiv.symm t
  have H (i : Fin box.length) : modulus box i ≤ 2^(box.get i).1 :=
    (hb.axisBounds _ (List.get_mem _ i)).2.2.2
  have he (i : Fin box.length) :
      field hb i (Sum.inl (ZMod.finEquiv _ (u i))) = Fin.castLE (H i) (u i) := by
    apply Fin.ext
    rw [field_inl hb i, RingEquiv.symm_apply_apply]; rfl
  have valEq := widenRank_val (modulus box) _ H u
  change (finPiFinEquiv (fun i => field hb i (Sum.inl (ZMod.finEquiv _ (u i))))).val = _
  simp_rw [he]
  simpa only [u, Equiv.apply_symm_apply] using valEq.symm

theorem digitSlot_strictMono : StrictMono (digitSlot hb) := by
  intro i j hij
  rw [Fin.lt_def, digitSlot_val, digitSlot_val]
  exact widenRank_strictMono _ _ (fun t => NeZero.pos (modulus box t))
    (fun t => (hb.axisBounds _ (List.get_mem _ t)).2.2.2) hij

/-- A left-to-right scan that emits precisely the valid slots encounters them in
mixed-radix rank order. The test is the comparison of each binary field to its modulus. -/
theorem filter_valid_slots :
    (List.finRange (2^k)).filter (fun t => decide (∀ i : Fin box.length,
      (t.val / 2^(offset i)) % 2^(box.get i).1 < modulus box i)) = List.ofFn (digitSlot hb) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact ((List.sortedLT_finRange _).pairwise).filter _
  · exact List.pairwise_ofFn.mpr (digitSlot_strictMono hb)
  intro t
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_ofFn]
  rw [← occupied_iff hb t]
  constructor
  · rintro ⟨x, hx⟩
    let u (i : Fin box.length) := (ZMod.finEquiv _).symm (x i)
    use finPiFinEquiv u
    apply (recordIndex hb).symm.injective
    simpa [digitSlot, u] using hx
  · rintro ⟨p, rfl⟩
    exact ⟨_, ((recordIndex hb).symm_apply_apply _).symm⟩

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRecordStream
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Record streams for the padded tensor

The mask produced by the shape recursion agrees position by position with the
occupied tensor. The linear-time record expansion and compacting passes can
therefore consume and return the dense mixed-radix digit list in order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)
    [∀ i, NeZero (modulus box i)]

include hb in
theorem physical_mask :
    BoxOrder.expand (BoxOrder.shape box) = List.ofFn (validSlot (box := box) (k := k)) := by
  apply List.ext_getElem
  · simp [BoxOrder.length_shape hb]
  · intro i hi _
    let t : Fin (2^k) := ⟨i, by rwa [BoxOrder.length_shape hb] at hi⟩
    let u := (recordIndex hb).symm t
    let q (j : Fin box.length) := field hb j (u j)
    have hpos : CRT.rank (fun j => 2^(box.get j).1) (fun j => (q j).val) = i := by
      rw [CRT.rank_eq_finPiFinEquiv]
      change (recordIndex hb ((recordIndex hb).symm t)).val = i
      rw [Equiv.apply_symm_apply]
    have H := BoxOrder.at_rank_iff hb (fun j => (q j).val) (fun j => (q j).isLt)
    rw [hpos, List.getElem?_eq_getElem hi, Option.some.injEq] at H
    simp only [List.getElem_ofFn, validSlot]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq, q, u, extract_field] using H

include hb in
private theorem tagged_mask {A : Type} (g : Fin (2^k) → A) :
    (tagged (box := box) g).map Prod.fst = BoxOrder.expand (BoxOrder.shape box) := by
  rw [physical_mask hb, tagged, List.map_map, List.ofFn_eq_map]
  rfl

omit [∀ i, NeZero (modulus box i)] in
private theorem tagged_payload {A : Type} (g : Fin (2^k) → A) :
    (tagged (box := box) g).map Prod.snd = List.ofFn g := by
  rw [tagged, List.map_map, List.ofFn_eq_map]
  rfl

theorem selected_tagged {A : Type} (g : Fin (2^k) → A) :
    BoxMaskedRecords.selected (tagged (box := box) g) = List.ofFn (g ∘ digitSlot hb) := by
  simp only [BoxMaskedRecords.selected, tagged, List.filter_map, List.map_map]
  change ((List.finRange (2^k)).filter (validSlot (box := box))).map g = _
  rw [show (List.finRange (2^k)).filter (validSlot (box := box)) = List.ofFn (digitSlot hb) from
    filter_valid_slots hb, List.map_ofFn]

/-- Compacting an arbitrary physical stream reads exactly the valid digit slots. -/
theorem compress_dense {A : Type} (dummy : A) (g : Fin (2^k) → A) :
    BoxMaskedRecords.compress dummy (BoxOrder.expand (BoxOrder.shape box), List.ofFn g) =
      List.ofFn (g ∘ digitSlot hb) := by
  rw [← tagged_mask hb g, ← tagged_payload (box := box) g, BoxMaskedRecords.compress_tagged,
    selected_tagged]

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedCRTStream
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Routing dense streams into the padded Fourier array and back

The CRT permutation here is the balanced recursive construction. Conjugating by
the physical tape address equivalence relates the mask and record scans to the
tensor's residue coordinates on both the occupied and unoccupied slots.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open SynchronizedPadding ResidueFourier
noncomputable section

variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)
    [∀ i, NeZero (modulus box i)] [NeZero (∏ i, modulus box i)]

private theorem finEquiv_val {n : ℕ} [NeZero n] (i : Fin n) : (ZMod.finEquiv _ i).val = i.val := by
  cases n <;> first | exact Fin.elim0 i | rfl

private theorem finEquiv_cast {n : ℕ} [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  apply ZMod.val_injective
  rw [finEquiv_val, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]

theorem crtSlotPerm_digitSlot (t : Fin (∏ i, modulus box i)) :
    crtSlotPerm hb (digitSlot hb t) = residueSlot hb t := by
  let u := finPiFinEquiv.symm t
  change recordIndex hb (CRT.paddedPermutation _ _ ((recordIndex hb).symm ((recordIndex hb)
    (fun i => Sum.inl (ZMod.finEquiv _ (u i)))))) = _
  rw [Equiv.symm_apply_apply, CRT.paddedPermutation_valid (pairwise hb)]
  have castRank : (CRT.rank (modulus box) (fun i => (ZMod.finEquiv _ (u i)).val) : ZMod _) =
      ZMod.finEquiv (∏ i, modulus box i) t := by
    simp only [finEquiv_val]
    rw [CRT.rank_eq_finPiFinEquiv, finEquiv_cast t]
    simp [u]
  rw [castRank]
  rfl

end
end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionMaskPacket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the occupied coefficients from a padded result tape

The command reconstructs the validity mask from the address-width ruler,
then scans it beside the inverse-CRT output. Padding cells may contain arbitrary
rounded data. Only positions marked valid become inputs to coefficient recovery.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

private theorem compactPacket_easy : Easy compactPacket := by
  have h := BoxMaskedRecords.compress_easy (A := Dusk.Pair) ([], [])
  unfold compactPacket
  fun_prop

/-- Number of actual coefficients never exceeds the padded tape length. -/
theorem boxVolume_le {k l : ℕ} {box : List (ℕ × ℕ)} (hv : BoxShape.Valid k l box) :
    boxVolume box ≤ 2^k := by
  rw [boxVolume, BoxFin.prod_modulus, ← BoxOrder.count_shape,
    ← BoxOrder.length_shape hv]
  exact List.count_le_length

private theorem compactPacket_eq {k w l : ℕ} {box : List (ℕ × ℕ)} (hv : BoxShape.Valid k l box)
    (n b p : ℕ) (v : Fin (2^k) → Dusk.Grain w) :
    compactPacket (BoxOrder.expand (BoxOrder.shape box), tally n, tally b, tally p,
        List.ofFn (fun j => Dusk.mark (v j))) =
      (tally n, tally b, tally p, List.ofFn (fun j => Dusk.mark (occupiedRecords hv v j))) := by
  let := BoxFin.modulus_neZero hv
  unfold compactPacket
  change (_, _, _, BoxMaskedRecords.compress _ (BoxOrder.expand (BoxOrder.shape _), _)) = _
  rw [BoxFin.compress_dense hv]
  rfl

/-- The input supplies compact unary rulers and an array of marked post-inverse
CRT records. The same command handles every valid generated box. -/
theorem recoverOccupiedStream {I : Type} (k w n b p l : I → ℕ) (box : I → List (ℕ × ℕ))
    (hv : ∀ i, BoxShape.Valid (k i) (l i) (box i)) (v : (i : I) → Fin (2^(k i)) → Dusk.Grain (w i))
    (generate : Task (fun i => 2^(k i)) (fun i => send (tally (k i)))
      (fun i => send (BoxOrder.expand (BoxOrder.shape (box i))))) :
    Task (fun i => n i + (2^(k i)+1)*(w i+p i+b i+1))
      (fun i => send (tally (k i), tally (n i), tally (b i), tally (p i),
        List.ofFn (fun j => Dusk.mark (v i j))))
      (fun i => send (tally (n i), tally (b i), tally (p i),
        List.ofFn (fun j => Dusk.mark (occupiedRecords (hv i) (v i) j)))) := by
  let rows i := List.ofFn (fun j => Dusk.mark (v i j))
  let rest i := (tally (n i), tally (b i), tally (p i), rows i)
  have mask := generate.left (fun i => send (rest i))
  have scan := compactPacket_easy.on (fun i => (BoxOrder.expand (BoxOrder.shape (box i)), rest i))
  have run := mask.compose scan
  have hout i : compactPacket (BoxOrder.expand (BoxOrder.shape (box i)), rest i) =
      (tally (n i), tally (b i), tally (p i),
        List.ofFn (fun j => Dusk.mark (occupiedRecords (hv i) (v i) j))) :=
    compactPacket_eq _ _ _ _ _
  simp only [hout] at run
  apply run.bound 20
  intro i
  have hr := markedListSize (List.ofFn (v i))
  rw [List.map_ofFn, List.length_ofFn] at hr
  simp only [Function.comp_def] at hr
  simp only [rest, rows, size_prod, size_word, size_tally, tally_length]
  rw [show (BoxOrder.expand (BoxOrder.shape (box i))).length = 2^(k i) from BoxOrder.length_shape (hv i), hr]
  nlinarith

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionMaskedCarry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-tape output from the padded inverse-CRT grid

For each valid generated box, a common program rebuilds the mask, discards the
padding cells, rounds the valid coefficients, propagates carries, and emits the
complete plain bit string. The incoming grid is in the order returned by the
inverse CRT permutation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
noncomputable section

theorem occupied_afterInverseCRT {k w : ℕ} (hv : ValidDirectory k)
    (x : Fin (2^k) → Dusk.Grain w) :
    occupiedRecords hv (afterInverseCRT hv x) = atResidue hv x := by
  let := BoxFin.modulus_neZero hv
  let : NeZero (directoryVolume k) :=
    ⟨Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne (BoxFin.modulus _ i)⟩
  funext j
  exact congrArg x (BoxFin.crtSlotPerm_digitSlot hv j)

/-- The complete post-inverse-routing stack program includes a mask reconstructed
from the unary address width. Its bound is linear in the padded grid volume. -/
theorem decodePaddedGrid {I : Type} (k w n b p : I → ℕ) (D : ℕ)
    (hv : ∀ i, ValidDirectory (k i)) (v : (i : I) → Fin (2^(k i)) → Dusk.Grain (w i))
    (hk : ∀ i, 1 ≤ k i) (hb : ∀ i, b i ≤ 2*k i) (hn : ∀ i, n i ≤ 2^(k i)*k i)
    (hword : ∀ i, w i+p i ≤ D*k i) :
    Task (fun i => 2^(k i)*k i)
      (fun i => send (tally (k i), decodePacket (n i) (b i) (p i) (v i)))
      (fun i => send (finishCarry (carryPacket (n i) (b i)
        (coefficientWords (b i) (p i) (occupiedRecords (hv i) (v i)))))) := by
  have hN i : 1 ≤ 2^(k i) := Nat.one_le_pow _ _ (by decide)
  have comp := (recoverOccupiedStream k w n b p (BoxScale.width ∘ k)
    (CoprimeBox.box ∘ k) hv v (BoxMaskProgram.task k hv)).bound
    (b' := fun i => 2^(k i)*k i) (2*D+8) fun i =>
      decodeBudget le_rfl (hb i) (hn i) (hword i) (hN i) (hk i)
  have fin := decodeAndFinish (fun i => directoryVolume (k i)) w n b p
    (fun i => 2^(k i)) k D (fun i => occupiedRecords (hv i) (v i))
    (fun i => boxVolume_le (hv i)) hb hn hword hN hk
  exact (comp.compose fin).bound 2 (fun _ => by omega)

/-- A fixed physical machine from padded, inverse-routed records to plain output.
The numerical hypothesis concerns only the scaled residue positions corresponding
to the true coefficients. Errors in all padding cells are unrestricted. -/
theorem inverseGridToProduct {I : Type} (k w n b p h : I → ℕ) (D : ℕ)
    (hv : ∀ i, ValidDirectory (k i)) (a c : I → Word)
    (v : (i : I) → Fin (2^(k i)) → Dusk.Grain (w i))
    (hk : ∀ i, 1 ≤ k i) (hb : ∀ i, b i ≤ 2*k i) (hn : ∀ i, n i ≤ 2^(k i)*k i)
    (hword : ∀ i, w i+p i ≤ D*k i)
    (ha : ∀ i, (a i).length = n i) (hc : ∀ i, (c i).length = n i)
    (hcap : ∀ i, n i ≤ b i*h i) (hslots : ∀ i, 4*h i ≤ 2^(k i))
    (hh : ∀ i, 0 < h i) (hd : ∀ i, h i ≤ 2^(b i))
    (herr : ∀ i j, ‖Grid.meaning (p i) (w i) (atResidue (hv i) (v i) j) -
      (ordinaryCoefficient (unpackDigits (b i) (directoryVolume (k i)) (a i))
        (unpackDigits (b i) (directoryVolume (k i)) (c i)) j : ℂ)‖ < 1/2) :
    ∃ z : I → Word, (∀ i, (z i).length = 2*n i ∧ bitValue (z i) = bitValue (a i)*bitValue (c i)) ∧
      Task (fun i => 2^(k i)*k i)
        (fun i => send (tally (k i), decodePacket (n i) (b i) (p i) (afterInverseCRT (hv i) (v i))))
        (fun i => send (z i)) ∧
      TreeToPlainBits (fun i => send (tally (k i), decodePacket (n i) (b i) (p i)
        (afterInverseCRT (hv i) (v i)))) z (fun i => 2^(k i)*k i + 2*n i) := by
  let data i := afterInverseCRT (hv i) (v i)
  let out i := finishCarry (carryPacket (n i) (b i)
    (coefficientWords (b i) (p i) (occupiedRecords (hv i) (data i))))
  have ho i : (out i).length = 2*n i ∧ bitValue (out i) = bitValue (a i)*bitValue (c i) := by
    apply finishGrid_product (a i) (c i) _ (ha i) (hc i) (hcap i)
      (BoxFin.capacity (hv i) (hslots i)) (hh i) (hd i)
    simpa only [data, occupied_afterInverseCRT] using herr i
  have task := decodePaddedGrid k w n b p D hv data hk hb hn hword
  refine ⟨out, ho, task, ?_⟩
  have run := treeToPlainBits_of_task (reply := out) task
  simpa only [fun i => (ho i).1] using run

private theorem releaseBound {I : Type} {q : I → Tree} {z : I → Word} {B n : I → ℕ}
    (run : TreeToPlainBits q z B) (h : ∀ i, B i + 1 ≤ 50*(n i + 1)) :
    TreeToPlainBits q z n := by
  obtain ⟨A,Q,J,fa,fq,fj,sym,blank,inp,out,start,m,C,S,diff,inj,nonblank,r⟩ := run
  refine ⟨A,Q,J,fa,fq,fj,sym,blank,inp,out,start,m,C*50,S*50,diff,inj,nonblank,fun i => ?_⟩
  obtain ⟨tape,finish,t,load,spare,trace,halt,written,time,cells,card,membership⟩ := r i
  refine ⟨tape,finish,t,load,spare,trace,halt,written,?_,cells,?_,membership⟩
  · exact time.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C (h i))
  · exact card.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left S (h i))

open DigitPacking

set_option maxHeartbeats 1200000 in
/-- With the logarithmic digit and precision parameters, the complete readout
uses linear time and visits linearly many physical cells in the original input
length. The accuracy assumption addresses only actual scaled-residue records. -/
theorem packedInverseGridToProduct {I : Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i)
    (hv : ∀ i, ValidDirectory (addressBits (n i))) (a c : I → Word)
    (v : (i : I) → Fin (capacity (n i)) → Record (addressBits (n i)))
    (ha : ∀ i, (a i).length = n i) (hc : ∀ i, (c i).length = n i)
    (herr : ∀ i j, ‖FixedPoint.value (addressBits (n i)) (atResidue (hv i) (v i) j) -
      (ordinaryCoefficient (unpackDigits (width (n i)) (directoryVolume (addressBits (n i))) (a i))
        (unpackDigits (width (n i)) (directoryVolume (addressBits (n i))) (c i)) j : ℂ)‖ < 1/2) :
    ∃ z : I → Word, (∀ i, (z i).length = 2*n i ∧ bitValue (z i) = bitValue (a i)*bitValue (c i)) ∧
      Task n (fun i => send (tally (addressBits (n i)), decodePacket (n i) (width (n i))
        (fractionBits (addressBits (n i))) (afterInverseCRT (hv i) (v i)))) (fun i => send (z i)) ∧
      TreeToPlainBits (fun i => send (tally (addressBits (n i)), decodePacket (n i) (width (n i))
        (fractionBits (addressBits (n i))) (afterInverseCRT (hv i) (v i)))) z n := by
  let k i := addressBits (n i)
  have hk i : 1 ≤ k i := by
    have := width_le_twice_addressBits (hn i)
    have := width_pos (hn i)
    dsimp [k]; omega
  have hw i : componentBits (k i) + fractionBits (k i) ≤ 171 * k i := by
    have := hk i
    unfold componentBits fractionBits; omega
  obtain ⟨z,hz,task,run⟩ := inverseGridToProduct k (componentBits ∘ k) n (width ∘ n) (fractionBits ∘ k)
    (count ∘ n) 171 hv a c v hk (fun i => width_le_twice_addressBits (hn i))
    (fun i => (packed_volume (hn i)).1) hw ha hc (fun i => (count_mul_width (hn i)).1)
    (fun i => (capacity_bounds (hn i)).1) (fun i => count_pos (hn i))
    (fun i => count_le_radix (hn i)) herr
  refine ⟨z,hz,task.bound 50 (fun i => ?_),releaseBound run fun i => ?_⟩
  · change capacity (n i) * addressBits (n i) + 1 ≤ 50*(n i+1)
    have := (packed_volume (hn i)).2
    omega
  change capacity (n i) * addressBits (n i) + 2*n i + 1 ≤ 50*(n i+1)
  have := (packed_volume (hn i)).2
  omega

end
end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridDigits
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact digit records and the phase-stream seed -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

private theorem scaled_digit_lt {k n : ℕ} (h : n ≤ 2 ^ (13 * k)) :
    n * 2 ^ fractionBits k < 2 ^ componentBits k := by
  calc
    _ ≤ 2 ^ (13 * k) * 2 ^ fractionBits k := Nat.mul_le_mul_right _ h
    _ < _ := by
      rw [← pow_add]
      apply Nat.pow_lt_pow_right (by decide)
      unfold fractionBits componentBits
      omega

theorem value_digit {k n : ℕ} (h : n ≤ 2 ^ (13 * k)) :
    value k (digitRecord k n) = (n : ℂ) := by
  let a : Grid.Cell := ⟨(n * 2 ^ fractionBits k : ℕ), 0⟩
  have ha : Grid.focus (componentBits k) a := by
    change |((n * 2 ^ fractionBits k : ℕ) : ℤ)| < (2 : ℤ) ^ _ ∧ |(0 : ℤ)| < 2 ^ _
    rw [Int.abs_natCast, abs_zero]
    exact ⟨by exact_mod_cast scaled_digit_lt h, by positivity⟩
  change Grid.toC (Grid.aspect (Grid.wrapMap _ a)) / _ = _
  rw [Grid.recovers _ ha]
  simp [a, Grid.toC]

@[simp]
theorem value_seed (k : ℕ) : value k (digitRecord k 1) = 1 := by
  simpa using value_digit (k := k) (n := 1) (Nat.one_le_pow _ _ (by decide))

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionRecordArithmetic
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FixedPoint.value_seed _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering digit convolution in fixed-width records

The two coordinatewise multiplies below are P192's signed encoded complex
multiplication with its actual truncating shifts. The resulting norm bound supplies the quarter-unit margin used by the
add-half-then-shift routine in `PrecisionRecovery`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

variable {ι : Type*} [Fintype ι]

private theorem subarray_bound {q : ℝ} (hq : 2 ≤ q) (x y : EuclideanSpace ℂ ι)
    {a b : ℤ} (h : a ≤ b) (herr : ‖x - y‖ ≤ q ^ a) (hn : ‖y‖ ≤ q ^ b) :
    ‖x‖ ≤ q ^ (b+1) := by
  have hq' : 0 < q := by linarith
  have h₂ := (zpow_le_zpow_right₀ (by linarith : 1 ≤ q) h)
  calc
    _ ≤ ‖x-y‖ + ‖y‖ := norm_le_norm_sub_add _ _
    _ ≤ q^b + q^b := add_le_add (herr.trans h₂) hn
    _ ≤ _ := by rw [zpow_add₀ hq'.ne', zpow_one]; nlinarith [zpow_pos hq' b]

private theorem powerScale (k t : ℕ) :
    ((2 : ℝ)^k) ^ (t : ℤ) = (2 : ℝ)^(t*k) := by rw [zpow_natCast, ← pow_mul, Nat.mul_comm]

private theorem inverseScale (k t : ℕ) :
    ((2 : ℝ)^k) ^ (-(t : ℤ)) = 1 / (2 : ℝ)^(t*k) := by
  rw [zpow_neg, powerScale, one_div]

/-- Simultaneous local rounding and headroom of the actual pointwise product. -/
private theorem productArray_estimates {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card ι ≤ 2^k)
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (a b : EuclideanSpace ℂ ι) (x y : ι → Record k)
    (ha : ‖a‖ ≤ (2 : ℝ)^(4*k)) (hb : ‖b‖ ≤ (2 : ℝ)^(4*k))
    (hx : ‖recordArray x - U a‖ ≤ 1 / (2 : ℝ)^(40*k))
    (hy : ‖recordArray y - U b‖ ≤ 1 / (2 : ℝ)^(40*k)) :
    (∀ j, ‖recordArray (productArray x y) j - recordArray x j * recordArray y j‖ ≤ 1 / (2:ℝ)^(70*k)) ∧
      ‖recordArray (productArray x y)‖ ≤ (2:ℝ)^(12*k) := by
  let q := (2 : ℝ)^k
  let p := recordArray (productArray x y)
  have hq : 2 ≤ q := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have hm : (Fintype.card ι : ℝ) ≤ q := by
    dsimp [q]
    exact_mod_cast hcard
  have pos (t : ℕ) : q^(t : ℤ) = (2 : ℝ)^(t*k) := powerScale k t
  have neg (t : ℕ) : q^(-(t : ℤ)) = 1 / (2 : ℝ)^(t*k) := inverseScale k t
  have e4 : q^(4 : ℤ) = (2 : ℝ)^(4*k) := pos 4
  have e12 : q^(12 : ℤ) = (2 : ℝ)^(12*k) := pos 12
  have e13 : q^(13 : ℤ) = (2 : ℝ)^(13*k) := pos 13
  have e40 : q^(-40 : ℤ) = 1 / (2 : ℝ)^(40*k) := neg 40
  have e70 : q^(-70 : ℤ) = 1 / (2 : ℝ)^(70*k) := neg 70
  have input (u : EuclideanSpace ℂ ι) (v : ι → Record k)
      (hu : ‖u‖ ≤ q^(4 : ℤ)) (hv : ‖recordArray v - U u‖ ≤ q^(-40 : ℤ))
      (j : ι) : ‖value k (v j)‖ ≤ (2 : ℝ)^(13*k) := by
    rw [← e13]
    exact (PiLp.norm_apply_le (recordArray v) j).trans <|
      (subarray_bound hq _ _ (by decide) hv (by simpa using hu)).trans
        (zpow_le_zpow_right₀ (by linarith) (by decide : (4 : ℤ) + 1 ≤ 13))
  rw [← e4] at ha hb
  rw [← e40] at hx hy
  have hp (j : ι) : ‖p j - (recordArray x) j * (recordArray y) j‖ ≤ q^(-70 : ℤ) := by
    rw [e70]
    exact multiply_error _ _ (input a x ha hx j) (input b y hb hy j)
  exact ⟨fun j => (hp j).trans_eq e70, (roundedProductBounds hq hm (by simpa using ha)
    (by simpa using hb) hx hy hp).2.trans_eq e12⟩

/-- Error accounting through both rounded transforms, encoded pointwise
products, a rounded adjoint, and encoded rescaling. -/
theorem recordConvolution_error {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card ι ≤ 2^k)
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (a b : EuclideanSpace ℂ ι) (x y w : ι → Record k) (scale : Record k)
    (s s' : ℝ) (hscale : value k scale = (s' : ℂ)) (hs : |s| ≤ (2 : ℝ)^k)
    (heScale : |s' - s| ≤ 1 / (2 : ℝ)^(70*k))
    (ha : ‖a‖ ≤ (2 : ℝ)^(4*k)) (hb : ‖b‖ ≤ (2 : ℝ)^(4*k))
    (hx : ‖recordArray x - U a‖ ≤ 1 / (2 : ℝ)^(40*k))
    (hy : ‖recordArray y - U b‖ ≤ 1 / (2 : ℝ)^(40*k))
    (hAdj : let p := recordArray (productArray x y)
            ‖p‖ ≤ (2 : ℝ)^(12*k) → ‖recordArray w - U.symm p‖ ≤ 1 / (2 : ℝ)^(40*k))
    : ‖recordArray (fun i => multiply k scale (w i)) -
        s • U.symm (pointwiseProduct (U a) (U b))‖ ≤ 1 / 4 := by
  let q := (2 : ℝ)^k
  let p := recordArray (productArray x y)
  let out := recordArray (fun j => multiply k scale (w j))
  have hq : 2 ≤ q := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have hm : (Fintype.card ι : ℝ) ≤ q := by
    dsimp [q]
    exact_mod_cast hcard
  have pos (t : ℕ) : q^(t : ℤ) = (2 : ℝ)^(t*k) := powerScale k t
  have neg (t : ℕ) : q^(-(t : ℤ)) = 1 / (2 : ℝ)^(t*k) := inverseScale k t
  have e4 : q^(4 : ℤ) = (2 : ℝ)^(4*k) := pos 4
  have e12 : q^(12 : ℤ) = (2 : ℝ)^(12*k) := pos 12
  have e13 : q^(13 : ℤ) = (2 : ℝ)^(13*k) := pos 13
  have e40 : q^(-40 : ℤ) = 1 / (2 : ℝ)^(40*k) := neg 40
  have e70 : q^(-70 : ℤ) = 1 / (2 : ℝ)^(70*k) := neg 70
  have est := productArray_estimates hk hcard U a b x y ha hb hx hy
  have hp (j : ι) : ‖p j - (recordArray x) j * (recordArray y) j‖ ≤ q^(-70 : ℤ) := (est.1 j).trans_eq e70.symm
  have hpm : ‖p‖ ≤ q^(12 : ℤ) := est.2.trans_eq e12.symm
  rw [← e4] at ha hb
  rw [← e40] at hx hy
  have hj : ‖p‖ ≤ q^(12 : ℤ) → ‖recordArray w - U.symm p‖ ≤ q^(-40 : ℤ) := by
    rw [e12, e40]
    exact hAdj
  have hw : ‖recordArray w‖ ≤ (2 : ℝ)^(13*k) := by
    rw [← e13]
    exact subarray_bound hq _ _ (by decide : (-40 : ℤ) ≤ 12) (hj hpm) (by simpa using hpm)
  have hsc : ‖value k scale‖ ≤ (2 : ℝ)^(13*k) := by
    rw [hscale, Complex.norm_real, Real.norm_eq_abs, ← e13]
    calc
      |s'| ≤ |s'-s|+|s| := by simpa using abs_add_le (s'-s) s
      _ ≤ q+q := by
        apply add_le_add _ hs
        rw [← e70] at heScale
        exact heScale.trans (by
          simpa using zpow_le_zpow_right₀ (by linarith : 1 ≤ q) (by decide : (-70 : ℤ) ≤ 1))
      _ ≤ q^(2 : ℤ) := by rw [zpow_ofNat]; nlinarith
      _ ≤ _ := zpow_le_zpow_right₀ (by linarith) (by decide)
  have ho (j : ι) : ‖out j - s' • (recordArray w) j‖ ≤ q^(-70 : ℤ) := by
    rw [e70]
    have he := multiply_error scale (w j) hsc ((PiLp.norm_apply_le (recordArray w) j).trans hw)
    rwa [hscale, ← Complex.real_smul] at he
  rw [← e70] at heScale
  exact (roundedConvolutionRecovers hq hm U hj ha hb hx hy hp hs heScale ho).1

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductMatrixLayers
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological execution of a fixed-point transform

A factorization lists its leftmost factor first. Matrix-vector execution applies
its factors from right to left. For the adjoint transform the order reverses and
each individual matrix is replaced by its conjugate transpose.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductRecovery

open IntegerMultiplication FixedPoint
noncomputable section
variable {ι : Type} [Fintype ι]

namespace Layers

variable {k : ℕ}

/-- The accumulated error of all completed layers. -/
theorem Approximates.error {p : Layers ι k} {U : Space ι →ₗᵢ[ℂ] Space ι}
    (h : p.Approximates U) (hk : 1 ≤ k) (r : ι → Record k)
    (hr : ‖recordArray r‖ ≤ (2 : ℝ)^(12*k)) :
    ‖recordArray (p.run r p.count) - U (recordArray r)‖ ≤ 1 / (2 : ℝ)^(40*k) := by
  let v j := recordArray (p.run r j)
  have he := (transformLayerPrecision p.ideal v hk h.depth hr
    (fun j hj => h.localError j hj _) (le_refl p.count)).1
  simpa only [v, run, h.factorization] using he

end Layers

end
end ProductRecovery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridQuantization
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Quantizing rational complex coefficients for the signed P192 record format

The source of a table entry is a pair of rationals, so component quantization is
executable even for a table prepared by a sequence approximation to a root of unity.
The separate comparison with the target coefficient accounts for that approximation.
For the final convolution scale, an encoded integer square-root program constructs
the signed record directly and incurs polynomial setup cost.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

/-- Dividing the square root of the scaled natural input by the scale recovers
the target to within one unit in the last place, also on perfect squares. -/
theorem sqrtNumerator_error (S p : ℕ) :
    |(sqrtNumerator S p : ℝ) / 2 ^ p - Real.sqrt S| < 1 / (2 : ℝ) ^ p := by
  have hpos : 0 < (2 : ℝ) ^ p := by positivity
  obtain ⟨hl, hu⟩ := sqrtNumerator_interval S p
  have hv := (div_le_iff₀ hpos).mpr hl
  rw [abs_of_nonpos (sub_nonpos.mpr hv), neg_sub, sub_lt_iff_lt_add, ← add_div]
  exact (lt_div_iff₀ hpos).mpr (by linarith)

theorem meaning_encodeNumerator {w a : ℕ} (p : ℕ) (ha : a < 2 ^ w) :
    Grid.meaning p w (encodeNumerator w a) = (a : ℂ) / 2 ^ p := by
  have hf : Grid.focus w (⟨a, 0⟩ : Grid.Cell) := by
    constructor
    · change |(a : ℤ)| < (2 : ℤ) ^ w
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast ha
    · change |(0 : ℤ)| < (2 : ℤ) ^ w
      rw [abs_zero]
      positivity
  rw [Grid.meaning, encodeNumerator, Grid.recovers _ hf]
  simp [Grid.toC]


/-- The scale record is exactly real. -/
theorem sqrtRecord_value {S k w : ℕ} (p : ℕ) (hS : S ≤ 2 ^ k) (hw : p + k + 1 ≤ w) :
    Grid.meaning p w (sqrtRecord p w S) = (((sqrtNumerator S p : ℝ) / 2 ^ p : ℝ) : ℂ) := by
  have fit : sqrtNumerator S p < 2 ^ w :=
    (sqrtNumerator_lt_pow p hS).trans_le (Nat.pow_le_pow_right (by decide) hw)
  rw [sqrtRecord, meaning_encodeNumerator p fit]
  push_cast
  rfl

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedProductWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.value_seed _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The fixed-point arithmetic and the binary product

Given the actual fixed-width forward and adjoint transform records to the stated
accuracy, all remaining functions in the product stage are fixed-width arithmetic
functions. Their returned most-significant-first word has the correct length and value,
including for inputs with leading zeroes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ResidueFourier

open IntegerMultiplication SynchronizedPadding DigitPacking FixedPoint

noncomputable section
variable {d : ℕ}

set_option maxHeartbeats 1400000 in
/-- Every scaled adjoint record at an occupied residue address lies within a
quarter unit of its natural integer convolution coefficient. -/
theorem productRecord_error (a b : Fin d → ℕ) [∀ i, NeZero (a i)] [NeZero (∏ i, a i)]
    (cop : Pairwise fun i j => (a i).Coprime (a j)) {n : ℕ} (hn : 2 ≤ n)
    (hcard : Fintype.card (PaddedBox a b) = capacity n) (hvol : 2*count n ≤ ∏ i, a i)
    (x y : Bits.Word) (hx : x.length = n) (hy : y.length = n)
    (fx fy adj : PaddedBox a b → Record (addressBits n))
    (hfx : ‖recordArray fx - paddedIsometry a b (residueOperand a b cop n x)‖
      ≤ 1/(2:ℝ)^(40*addressBits n))
    (hfy : ‖recordArray fy - paddedIsometry a b (residueOperand a b cop n y)‖
      ≤ 1/(2:ℝ)^(40*addressBits n))
    (hAdj : let p := recordArray (productArray fx fy)
            ‖p‖ ≤ (2:ℝ)^(12*addressBits n) →
              ‖recordArray adj - (paddedIsometry a b).symm p‖ ≤ 1/(2:ℝ)^(40*addressBits n)) (t : Fin (∏ i, a i)) :
    let k := addressBits n
    let S := ∏ i, a i
    let s := sqrtRecord (fractionBits k) (componentBits k) S
    let atRank := occupied (fun j => Fin (b j)) (CRT.scaled a cop (ZMod.finEquiv S t))
    ‖value k (multiply k s (adj atRank)) -
      (ordinaryCoefficient (unpackDigits (width n) S x) (unpackDigits (width n) S y) t : ℂ)‖ ≤ 1/4 := by
  let k := addressBits n
  let S := ∏ i, a i
  let e := CRT.scaled a cop
  have hScard : Fintype.card (Box a) = S := by simp [Box, S, Fintype.card_pi]
  have hcap : Fintype.card (PaddedBox a b) ≤ 2^k := hcard.le
  have hS : S ≤ 2^k := by
    rw [← hScard]
    exact (Fintype.card_le_of_injective _ (occupied_injective (A := fun i => ZMod (a i))
      (fun j => Fin (b j)))).trans hcap
  have hk : 1 ≤ k := by
    have H := width_le_twice_addressBits hn
    have := width_pos hn
    dsimp [k]; omega
  have fits : fractionBits k + k + 1 ≤ componentBits k := by
    unfold fractionBits componentBits; omega
  let s := sqrtRecord (fractionBits k) (componentBits k) S
  let s' : ℝ := (sqrtNumerator S (fractionBits k)) / 2^(fractionBits k)
  have scaleValue : value k s = (s' : ℂ) := sqrtRecord_value _ hS fits
  have scaleErr : |s' - Real.sqrt S| ≤ 1 / (2 : ℝ)^(70*k) := by
    calc
      _ ≤ 1 / (2 : ℝ)^(fractionBits k) := (sqrtNumerator_error S _).le
      _ ≤ _ := by
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (by unfold fractionBits; omega)
  have inputNorm (z : Bits.Word) :
      ‖residueOperand a b cop n z‖ ≤ (2 : ℝ)^(4*k) :=
    paddedDigit_norm a b hn e _ (unpackDigits_lt _ _ z) hcard
  have cover := (count_mul_width hn).1
  have nz (z : Bits.Word) (hz : z.length = n) := unpackDigits_eq_zero (m := S) z (show z.length ≤ width n * count n by simpa only [hz] using cover)
    (show count n ≤ S by dsimp [S]; omega)
  let atRank (t : Fin S) := occupied (fun j => Fin (b j)) (e (ZMod.finEquiv S t))
  let target := ordinaryCoefficient (unpackDigits (width n) S x) (unpackDigits (width n) S y)
  have scaleBound := scale_le_capacity a b hcap
  rw [hScard] at scaleBound
  have he := recordConvolution_error hk hcap (paddedIsometry a b) (residueOperand a b cop n x)
    (residueOperand a b cop n y) fx fy adj s (Real.sqrt S) s' scaleValue scaleBound scaleErr
    (inputNorm x) (inputNorm y) hfx hfy hAdj
  have hi := (PiLp.norm_apply_le _ (atRank t)).trans he
  have hc : ((Real.sqrt S) • (paddedIsometry a b).symm (pointwiseProduct
      (paddedIsometry a b (residueOperand a b cop n x))
      (paddedIsometry a b (residueOperand a b cop n y)))) (atRank t) = (target t : ℂ) := by
    rw [← hScard]
    exact paddedIsometry_ordinary a b e _ _ (nz x hx) (nz y hy) hvol t
  rwa [PiLp.sub_apply, hc] at hi

end
end ResidueFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductRecovery
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From input digits through rounded transform layers to output bits

The input and output of each numerical instruction are arrays of finite P192 records.
For a given forward and adjoint layer program, the per-layer Euclidean error bound
implies correctness of the whole multiplication calculation on each accepted box.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductRecovery

open IntegerMultiplication ResidueFourier SynchronizedPadding FixedPoint DigitPacking

noncomputable section
variable {d : ℕ} (a b : Fin d → ℕ) [∀ i, NeZero (a i)] [NeZero (∏ i, a i)]
variable (cop : Pairwise fun i j => (a i).Coprime (a j))

theorem decode_inputRecords {n : ℕ} (hn : 2 ≤ n) (x : Bits.Word) :
    recordArray (inputRecords a b cop n x) = residueOperand a b cop n x := by
  ext i
  change value (addressBits n) (digitRecord _ _) =
    zeroExtend (fun j => Fin (b j)) _ i
  by_cases hi : i ∈ Set.range (occupied (A := fun j => ZMod (a j)) (fun j => Fin (b j)))
  · obtain ⟨v, rfl⟩ := hi
    simp only [zeroExtend_occupied]
    apply value_digit
    apply (unpackDigits_lt _ _ x _).le.trans
    exact Nat.pow_le_pow_right (by decide) (by have := width_le_twice_addressBits hn; omega)
  · rw [zeroExtend_off _ _ hi, zeroExtend_off _ _ hi, value_digit (Nat.zero_le _)]
    simp

/-- Accumulated forward error for the exact fixed-point encoding of an input word. -/
theorem forwardInput_error {n : ℕ} (hn : 2 ≤ n)
    (hcap : Fintype.card (PaddedBox a b) = capacity n) (F : Layers (PaddedBox a b) (addressBits n))
    (hf : F.Approximates (paddedIsometry a b).toLinearIsometry) (z : Bits.Word) :
    ‖recordArray (F.run (inputRecords a b cop n z) F.count) -
      paddedIsometry a b (residueOperand a b cop n z)‖ ≤ 1 / (2 : ℝ)^(40*addressBits n) := by
  let k := addressBits n
  have hk : 1 ≤ k := by
    have := width_le_twice_addressBits hn
    have := width_pos hn
    dsimp [k]; omega
  rw [← decode_inputRecords a b cop hn]
  apply hf.error hk
  rw [decode_inputRecords a b cop hn]
  apply (paddedDigit_norm a b hn (CRT.scaled a cop) _ (unpackDigits_lt _ _ z) hcap).trans
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end
end ProductRecovery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionLayerReadout
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical output of the scaled adjoint transform

A forward layer program acts on the two encoded input words. The adjoint acts on
their pointwise fixed-point product, and a fixed-point multiplication rescales
its records by the computed dyadic approximation to the square root of the box
volume. On this bank of records the mask, rounding and carry machine writes the
full binary product.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication Code Bits DigitPacking ResidueFourier SynchronizedPadding
noncomputable section
set_option maxHeartbeats 1400000

section Records

variable {n l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid (addressBits n) l box)
  [∀ i, NeZero (BoxFin.modulus box i)] [NeZero (∏ i, BoxFin.modulus box i)]

/-- The quarter-unit numerical bound holds at every occupied physical residue
slot of the actual scaled, rounded adjoint run. -/
theorem scaledLayerRecords_error (hn : 2 ≤ n)
    (F J : ProductRecovery.Layers (PaddedBox (BoxFin.modulus box) (BoxFin.padding box)) (addressBits n))
    (hf : F.Approximates (paddedIsometry _ _).toLinearIsometry)
    (hj : J.Approximates (paddedIsometry _ _).symm.toLinearIsometry)
    (x y : Word) (hx : x.length = n) (hy : y.length = n) (t : Fin (boxVolume box)) :
    ‖FixedPoint.value (addressBits n) (scaledLayerRecords hb F J x y (BoxFin.residueSlot hb t)) -
      (ordinaryCoefficient (unpackDigits (width n) (boxVolume box) x)
        (unpackDigits (width n) (boxVolume box) y) t : ℂ)‖ ≤ 1/4 := by
  let k := addressBits n
  let forward z := F.run (ProductRecovery.inputRecords (BoxFin.modulus box) (BoxFin.padding box) (BoxFin.pairwise hb) n z) F.count
  let product := productArray (forward x) (forward y)
  have hk : 1 ≤ k := by
    have := width_pos hn
    have := width_le_twice_addressBits hn
    dsimp [k]; omega
  have h := productRecord_error (BoxFin.modulus box) (BoxFin.padding box) (BoxFin.pairwise hb) hn (BoxFin.card_padded hb)
    (BoxFin.capacity hb (capacity_bounds hn).1) x y hx hy (forward x) (forward y)
    (J.run product J.count)
    (ProductRecovery.forwardInput_error (BoxFin.modulus box) (BoxFin.padding box) (BoxFin.pairwise hb) hn (BoxFin.card_padded hb) F hf x)
    (ProductRecovery.forwardInput_error (BoxFin.modulus box) (BoxFin.padding box) (BoxFin.pairwise hb) hn (BoxFin.card_padded hb) F hf y)
    (hj.error hk _) t
  simpa only [scaledLayerRecords, BoxFin.residueSlot, Equiv.symm_apply_apply, forward, product] using h

end Records

/-- One finite tape machine performs the full post-inverse-CRT readout of the
specified layer runs on the given input words. Its time and total visited tape
cells are linear in the input length, uniformly over words and valid boxes. -/
theorem packedLayerToProduct {I : Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i)
    (hv : ∀ i, ValidDirectory (addressBits (n i))) (x y : I → Word)
    (v : (i : I) → Fin (capacity (n i)) → Record (addressBits (n i)))
    (hx : ∀ i, (x i).length = n i) (hy : ∀ i, (y i).length = n i)
    (layers : ∀ i,
      let box := CoprimeBox.box (addressBits (n i))
      letI := BoxFin.modulus_neZero (hv i)
      letI : NeZero (boxVolume box) := ⟨Finset.prod_ne_zero_iff.mpr fun j _ => NeZero.ne (BoxFin.modulus box j)⟩
      ∃ F J : ProductRecovery.Layers (PaddedBox (BoxFin.modulus box) (BoxFin.padding box)) (addressBits (n i)),
        F.Approximates (paddedIsometry _ _).toLinearIsometry ∧
        J.Approximates (paddedIsometry _ _).symm.toLinearIsometry ∧
        v i = scaledLayerRecords (hv i) F J (x i) (y i)) :
    ∃ z : I → Word, (∀ i, (z i).length = 2*n i ∧ bitValue (z i) = bitValue (x i)*bitValue (y i)) ∧
      Task n (fun i => send (tally (addressBits (n i)), decodePacket (n i) (width (n i))
        (fractionBits (addressBits (n i))) (afterInverseCRT (hv i) (v i)))) (fun i => send (z i)) ∧
      TreeToPlainBits (fun i => send (tally (addressBits (n i)), decodePacket (n i) (width (n i))
        (fractionBits (addressBits (n i))) (afterInverseCRT (hv i) (v i)))) z n := by
  apply packedInverseGridToProduct n hn hv x y v hx hy
  intro i t
  let := BoxFin.modulus_neZero (hv i)
  let : NeZero (directoryVolume (addressBits (n i))) :=
    ⟨Finset.prod_ne_zero_iff.mpr fun j _ => NeZero.ne _⟩
  obtain ⟨F,J,hf,hj,he⟩ := layers i
  rw [he]
  exact (scaledLayerRecords_error (hv i) (hn i) F J hf hj (x i) (y i) (hx i) (hy i) t).trans_lt
    (by norm_num)

end
end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateReadout
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Readout from the original length ruler and the inverse-routed grid

The length header is re-encoded in binary to calculate the logarithmic radix
and address widths. All four readout rulers are produced in the linear budget,
with the array parked alongside the operation. The same program then compacts
the grid and emits the exact fixed-width product.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Bits Brief DigitPacking FixedPoint
open ResidueFourier SynchronizedPadding

noncomputable section

/-- The stack cost and the serialized input volume together bound stack height
and frame depth throughout a linear-time readout. -/
private theorem linearBounded {I : Type} (n : I → ℕ) {q r : I → Tree}
    (h : Carries (measure n) q r) : Space.BoundedTask n n q r := by
  obtain ⟨_,b,run,C,hC⟩ := h.runs
  have task := run.bound (b' := n) C fun i => by
    have hh := hC i
    change (b i : ℝ)+1 ≤ C*((n i : ℝ)+1) at hh
    exact_mod_cast hh
  obtain ⟨D,hD⟩ := h.small
  apply (Space.BoundedTask.of_time task).bound 1 (D+1)
  · intro i; simp
  · intro i
    have hh := hD i
    change ((q i).count : ℝ) ≤ D*((n i : ℝ)+1) at hh
    have hh' : (q i).count ≤ D*(n i+1) := by exact_mod_cast hh
    rw [Nat.add_mul]; omega

private theorem makeRulers {I : Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i) :
    Carries (measure n) (fun i => send (tally (n i))) (fun i => send (rulers (n i))) := by
  have volume : Volume (measure n) (fun i => send (tally (n i))) := by
    refine ⟨3, fun i => ?_⟩
    change (size (tally (n i)) : ℝ) ≤ 3*((n i : ℝ)+1)
    rw [size_tally,tally_length]
    push_cast <;> linarith
  have binary : Carries (measure n) (fun i => send (tally (n i))) (journals n).header := by
    have h := Carries.func (y := fun i => tally (n i)) (here n) volume _ Carry.easy_chart
    change Carries _ _ (fun i => send (Carry.born (n i)))
    simpa only [tally_length] using h
  have radix := Strip.Regime.Small.cooked (wealthy n) (guide_city n).amount_.short_log
  have radix' := radix.times (here n) 8 (fun i => by
    have h := Param.load_below (n i)
    have g := Param.amount_l (n i)
    change ((Param.load (n i) : ℕ) : ℝ) ≤ 8*((n i : ℝ)+1)
    exact_mod_cast (by omega : Param.load (n i) ≤ 8*(n i+1)))
  have b : Carries (measure n) (fun i => send (tally (n i))) (fun i => send (tally (width (n i)))) :=
    binary.chain radix'
  have k := binary.chain (header_addressBits n hn)
  have p := k.chain (Carries.func (y := fun i => tally (addressBits (n i))) (here n) k.out
    _ (easyAffine 70 1))
  simp only [affine_tally] at p
  exact k.twice ((Carries.idles (here n) volume).twice (b.twice p))

private theorem rowsVolume {I : Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i)
    (v : (i : I) → Fin (capacity (n i)) → Record (addressBits (n i))) :
    Volume (measure n) (fun i => send (List.ofFn (fun j => Dusk.mark (v i j)))) := by
  refine ⟨20000,fun i => ?_⟩
  change (size _ : ℝ) ≤ 20000*((n i : ℝ)+1)
  have sizeRows := markedListSize (List.ofFn (v i))
  rw [List.map_ofFn, List.length_ofFn] at sizeRows
  simp only [Function.comp_def] at sizeRows
  rw [sizeRows]
  have hk : 1 ≤ addressBits (n i) := by
    have := width_pos (hn i)
    have := width_le_twice_addressBits (hn i)
    omega
  have hc := (packed_volume (hn i)).2
  have hs := (Nat.mul_le_mul_left (capacity (n i)) hk : _)
  rw [Nat.mul_one] at hs
  exact_mod_cast (show capacity (n i)*(4*(componentBits (addressBits (n i))+1)+4)+1 ≤
      20000*(n i+1) by unfold componentBits; nlinarith)

/-- Compute and attach all rulers from the input length while retaining the
complete marked inverse-routed record list. -/
theorem prepareReadout {I : Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i)
    (v : (i : I) → Fin (capacity (n i)) → Record (addressBits (n i))) :
    Carries (measure n) (fun i => send (tally (n i), List.ofFn (fun j => Dusk.mark (v i j))))
      (fun i => send (tally (addressBits (n i)), decodePacket (n i) (width (n i))
        (fractionBits (addressBits (n i))) (v i))) := by
  let data i := List.ofFn (fun j => Dusk.mark (v i j))
  have hdr := (makeRulers n hn).first (rowsVolume n hn v)
  have pack : Easy attachRecords := by unfold attachRecords; fun_prop
  exact hdr.chain (Carries.func (y := fun i => (rulers (n i), data i)) (here n) hdr.out _ pack)

/-- One bounded readout command uses only the unary input length and the
post-inverse-routing grid. The word is in most-significant-first order. -/
theorem readout_q684_oai {I : Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i)
    (hv : ∀ i, ValidDirectory (addressBits (n i))) (x y : I → Word)
    (v : (i : I) → Fin (capacity (n i)) → Record (addressBits (n i)))
    (hx : ∀ i, (x i).length = n i) (hy : ∀ i, (y i).length = n i)
    (layers : ∀ i,
      let box := CoprimeBox.box (addressBits (n i))
      letI := BoxFin.modulus_neZero (hv i)
      letI : NeZero (boxVolume box) := ⟨Finset.prod_ne_zero_iff.mpr fun j _ => NeZero.ne (BoxFin.modulus box j)⟩
      ∃ F J : ProductRecovery.Layers (PaddedBox (BoxFin.modulus box) (BoxFin.padding box)) (addressBits (n i)),
        F.Approximates (paddedIsometry _ _).toLinearIsometry ∧
        J.Approximates (paddedIsometry _ _).symm.toLinearIsometry ∧
        v i = scaledLayerRecords (hv i) F J (x i) (y i)) :
    ∃ z : I → Word, (∀ i, (z i).length = 2*n i ∧ bitValue (z i) = bitValue (x i)*bitValue (y i)) ∧
      Space.BoundedTask n n
        (fun i => send (tally (n i), List.ofFn (fun j => Dusk.mark (afterInverseCRT (hv i) (v i) j))))
        (fun i => send (z i)) := by
  obtain ⟨z,hz,task,_⟩ := packedLayerToProduct n hn hv x y v hx hy layers
  refine ⟨z,hz,linearBounded n ?_⟩
  apply (prepareReadout n hn (fun i => afterInverseCRT (hv i) (v i))).sequence
  refine ⟨here n, n, task, 1, fun i => ?_⟩
  simp [Brief.measure]

end
end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.FixedCandidate.readout_q684_oai := @OAI.Computability.NearSquareRoot.FixedCandidate.readout_q684_oai
