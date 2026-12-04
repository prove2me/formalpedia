-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedLayer.effectiveWalshProfile_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:35.419021+00:00
-- url     : https://prove2.me/submissions/9325d6ce-51e8-44f6-aedc-59c456a36012

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.InjSurj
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
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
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
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_b6.hex_78.Def_OAIQ684N028
import Theorems.hex_dc.hex_89.Thm_OAI_Computability_NearSquareRoot_FixedLayer_effectiveWalsh_of_selectedFamilyAt_q684
import Theorems.hex_cf.hex_a7.Thm_OAI_Computability_NearSquareRoot_FixedLayer_selectedFactor_q684
import Theorems.hex_ca.hex_f6.Thm_OAI_Computability_NearSquareRoot_FixedLayer_walshRawArgument_size_q684
import Theorems.hex_9b.hex_94.Thm_OAI_Computability_NearSquareRoot_FixedLayer_walshRawReply_size_q684
import Theorems.hex_e6.hex_6b.Thm_OAI_Computability_NearSquareRoot_FixedLayer_walshSource_sparse_q684
import Theorems.hex_bb.hex_ec.Thm_OAI_Computability_NearSquareRoot_FixedLayer_walshSource_total_q684
import Theorems.hex_fc.hex_f7.Thm_OAI_Computability_NearSquareRoot_PhysicalWalsh_GatherProgram_planCmd_effective_q684
import Theorems.hex_64.hex_66.Thm_OAI_Computability_NearSquareRoot_PhysicalWalsh_GatherProgram_planCmd_within_q684
import Theorems.hex_f2.hex_27.Thm_OAI_Computability_NearSquareRoot_PhysicalWalshCompile_Dispatch_primrec_dimensions_q684

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerWalshProfile
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 2000000

/-! # Walsh row execution under a guessed machine cost

Each guess uses its compiled recursive piece and position router. Their
termination ensures finite physical costs on every operand. The fast bounds
for a correct guess recover the sparse clock and an operand-linear arena for
the very same program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1800000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code Space FixedPoint FixedCandidate DigitPacking
open FixedLayerTickets ShortFourier.BatchWord
open PhysicalWalsh PhysicalWalsh.GatherProgram PhysicalWalshNode
open KernelPass KernelPass.ComputableSyntax PhysicalWalshCompile.Dispatch
open EffectiveBoundedTask CommonRegisters GeneratorSyntax

private theorem fits_of_named_run {I : Type} {c : Cmd} {t s : I → ℕ} {u v : I → Tree}
    (h : Runs c t s u v) (i : I) : ∃ T, ∀ env r, Fits env c (pile 0 (u i) r) (pile 0 (v i) r) T := by
  have H : ∃ C : ℕ, ∀ i env, Fits.value env c 0 (u i) (v i) (C*(t i+1)) :=
    (
        @Exists.intro Nat
          (fun (C : Nat) =>
            ∀ (x : I) (env : Env),
              Fits.value env c (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u x) (v x)
                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) C
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t x)
                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
          (@Classical.choose Nat
            (fun (x : Nat) =>
              ∀ (i : I) (env : Env) (r : Deck) (base : Nat),
                (∀ (a : Nat), @LE.le Nat instLENat (@List.length Ltr (letters r a)) base) →
                  BoundedFits env c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                    (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) base
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
            h)
          fun (x : I) (env : Env) (r : Deck) =>
          @Fits.weaken (@List.nil (Prog Ltr)) c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u x) r)
            (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v x) r)
            (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
              (@Classical.choose Nat
                (fun (x : Nat) =>
                  ∀ (i : I) (env : Env) (r : Deck) (base : Nat),
                    (∀ (a : Nat), @LE.le Nat instLENat (@List.length Ltr (letters r a)) base) →
                      BoundedFits env c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                        (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) base
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                h)
              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t x)
                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
            ((fun (i : I) (r : Deck) =>
                let this :=
                  @Fintype.mk Ltr
                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                          (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                    fun (a : Ltr) =>
                    @Ltr.casesOn
                      (fun (t : Ltr) =>
                        @Eq Ltr a t →
                          @Membership.mem Ltr (Finset Ltr) (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                            (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                              (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                  (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                            a)
                      a
                      (fun (a_1 : Bool) (h : @Eq Ltr a (Ltr.bit a_1)) =>
                        @Eq.ndrec Ltr (Ltr.bit a_1)
                          (fun (a : Ltr) =>
                            @Membership.mem Ltr (Finset Ltr)
                              (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                              (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                  (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                    (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                              a)
                          (@Bool.casesOn
                            (fun (t : Bool) =>
                              @Eq Bool a_1 t →
                                @Membership.mem Ltr (Finset Ltr)
                                  (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                  (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                        (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                                  (Ltr.bit a_1))
                            a_1
                            (fun (h : @Eq Bool a_1 false) =>
                              @Eq.ndrec Bool false
                                (fun (a : Bool) =>
                                  @Membership.mem Ltr (Finset Ltr)
                                    (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                          (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                                    (Ltr.bit a))
                                (@of_eq_true
                                  (@Membership.mem Ltr (Finset Ltr)
                                    (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                          (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                                    (Ltr.bit false))
                                  (@Eq.trans Prop
                                    (@Membership.mem Ltr (Finset Ltr)
                                      (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                            (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                                      (Ltr.bit false))
                                    (Or (@Eq Ltr (Ltr.bit false) Ltr.node)
                                      (@Membership.mem Ltr (Finset Ltr)
                                        (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                            (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                        (Ltr.bit false)))
                                    True
                                    (@propext
                                      (@Membership.mem Ltr (Finset Ltr)
                                        (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                            (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                              (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                                        (Ltr.bit false))
                                      (Or (@Eq Ltr (Ltr.bit false) Ltr.node)
                                        (@Membership.mem Ltr (Finset Ltr)
                                          (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                            (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                              (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                          (Ltr.bit false)))
                                      (@Finset.mem_insert Ltr instDecidableEqLtr
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                            (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                        (Ltr.bit false) Ltr.node))
                                    (@Eq.trans Prop
                                      (Or (@Eq Ltr (Ltr.bit false) Ltr.node)
                                        (@Membership.mem Ltr (Finset Ltr)
                                          (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                            (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                              (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                          (Ltr.bit false)))
                                      (Or False True) True
                                      (@congr Prop Prop (Or (@Eq Ltr (Ltr.bit false) Ltr.node)) (Or False)
                                        (@Membership.mem Ltr (Finset Ltr)
                                          (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                            (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                              (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                          (Ltr.bit false))
                                        True
                                        (@congrArg Prop (Prop → Prop) (@Eq Ltr (Ltr.bit false) Ltr.node) False Or
                                          (@eq_false' (@Eq Ltr (Ltr.bit false) Ltr.node)
                                            fun (h : @Eq Ltr (Ltr.bit false) Ltr.node) =>
                                            @False.elim False (@noConfusion_of_Nat Ltr Ltr.ctorIdx (Ltr.bit false) Ltr.node h)))
                                        (@Eq.trans Prop
                                          (@Membership.mem Ltr (Finset Ltr)
                                            (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                            (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                              (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                (Ltr.bit true)
                                                (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                            (Ltr.bit false))
                                          (Or (@Eq Ltr (Ltr.bit false) Ltr.sep)
                                            (@Membership.mem Ltr (Finset Ltr)
                                              (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                              (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                (Ltr.bit true)
                                                (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                              (Ltr.bit false)))
                                          True
                                          (@propext
                                            (@Membership.mem Ltr (Finset Ltr)
                                              (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                              (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                                (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                  (Ltr.bit true)
                                                  (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                              (Ltr.bit false))
                                            (Or (@Eq Ltr (Ltr.bit false) Ltr.sep)
                                              (@Membership.mem Ltr (Finset Ltr)
                                                (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                  (Ltr.bit true)
                                                  (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                                (Ltr.bit false)))
                                            (@Finset.mem_insert Ltr instDecidableEqLtr
                                              (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                (Ltr.bit true)
                                                (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                              (Ltr.bit false) Ltr.sep))
                                          (@Eq.trans Prop
                                            (Or (@Eq Ltr (Ltr.bit false) Ltr.sep)
                                              (@Membership.mem Ltr (Finset Ltr)
                                                (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                  (Ltr.bit true)
                                                  (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                                (Ltr.bit false)))
                                            (Or False True) True
                                            (@congr Prop Prop (Or (@Eq Ltr (Ltr.bit false) Ltr.sep)) (Or False)
                                              (@Membership.mem Ltr (Finset Ltr)
                                                (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                  (Ltr.bit true)
                                                  (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                                (Ltr.bit false))
                                              True
                                              (@congrArg Prop (Prop → Prop) (@Eq Ltr (Ltr.bit false) Ltr.sep) False Or
                                                (@eq_false' (@Eq Ltr (Ltr.bit false) Ltr.sep)
                                                  fun (h : @Eq Ltr (Ltr.bit false) Ltr.sep) =>
                                                  @False.elim False
                                                    (@noConfusion_of_Nat Ltr Ltr.ctorIdx (Ltr.bit false) Ltr.sep h)))
                                              (@Eq.trans Prop
                                                (@Membership.mem Ltr (Finset Ltr)
                                                  (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                  (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                    (Ltr.bit true)
                                                    (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                                  (Ltr.bit false))
                                                (Or (@Eq Ltr (Ltr.bit false) (Ltr.bit true))
                                                  (@Membership.mem Ltr (Finset Ltr)
                                                    (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                    (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                    (Ltr.bit false)))
                                                True
                                                (@propext
                                                  (@Membership.mem Ltr (Finset Ltr)
                                                    (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                      (Ltr.bit true)
                                                      (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                                    (Ltr.bit false))
                                                  (Or (@Eq Ltr (Ltr.bit false) (Ltr.bit true))
                                                    (@Membership.mem Ltr (Finset Ltr)
                                                      (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                      (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                      (Ltr.bit false)))
                                                  (@Finset.mem_insert Ltr instDecidableEqLtr
                                                    (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                    (Ltr.bit false) (Ltr.bit true)))
                                                (@Eq.trans Prop
                                                  (Or (@Eq Ltr (Ltr.bit false) (Ltr.bit true))
                                                    (@Membership.mem Ltr (Finset Ltr)
                                                      (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                      (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                      (Ltr.bit false)))
                                                  (Or False True) True
                                                  (@congr Prop Prop (Or (@Eq Ltr (Ltr.bit false) (Ltr.bit true))) (Or False)
                                                    (@Membership.mem Ltr (Finset Ltr)
                                                      (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                      (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                      (Ltr.bit false))
                                                    True
                                                    (@congrArg Prop (Prop → Prop) (@Eq Ltr (Ltr.bit false) (Ltr.bit true)) False
                                                      Or
                                                      (@Eq.trans Prop (@Eq Ltr (Ltr.bit false) (Ltr.bit true))
                                                        (@Eq Bool false true) False (Ltr.bit.injEq false true)
                                                        Bool.false_eq_true))
                                                    (@Eq.trans Prop
                                                      (@Membership.mem Ltr (Finset Ltr)
                                                        (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                        (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr)
                                                          (Ltr.bit false))
                                                        (Ltr.bit false))
                                                      (@Eq Ltr (Ltr.bit false) (Ltr.bit false)) True
                                                      (@propext
                                                        (@Membership.mem Ltr (Finset Ltr)
                                                          (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                          (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr)
                                                            (Ltr.bit false))
                                                          (Ltr.bit false))
                                                        (@Eq Ltr (Ltr.bit false) (Ltr.bit false))
                                                        (@Finset.mem_singleton Ltr (Ltr.bit false) (Ltr.bit false)))
                                                      (@eq_self Ltr (Ltr.bit false))))
                                                  (or_true False))))
                                            (or_true False))))
                                      (or_true False))))
                                a_1 (@Eq.symm Bool a_1 false h))
                            (fun (h : @Eq Bool a_1 true) =>
                              @Eq.ndrec Bool true
                                (fun (a : Bool) =>
                                  @Membership.mem Ltr (Finset Ltr)
                                    (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                          (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                                    (Ltr.bit a))
                                (@of_eq_true
                                  (@Membership.mem Ltr (Finset Ltr)
                                    (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                          (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                                    (Ltr.bit true))
                                  (@Eq.trans Prop
                                    (@Membership.mem Ltr (Finset Ltr)
                                      (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                            (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                                      (Ltr.bit true))
                                    (Or (@Eq Ltr (Ltr.bit true) Ltr.node)
                                      (@Membership.mem Ltr (Finset Ltr)
                                        (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                            (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                        (Ltr.bit true)))
                                    True
                                    (@propext
                                      (@Membership.mem Ltr (Finset Ltr)
                                        (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                            (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                              (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                                        (Ltr.bit true))
                                      (Or (@Eq Ltr (Ltr.bit true) Ltr.node)
                                        (@Membership.mem Ltr (Finset Ltr)
                                          (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                            (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                              (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                          (Ltr.bit true)))
                                      (@Finset.mem_insert Ltr instDecidableEqLtr
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                            (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                        (Ltr.bit true) Ltr.node))
                                    (@Eq.trans Prop
                                      (Or (@Eq Ltr (Ltr.bit true) Ltr.node)
                                        (@Membership.mem Ltr (Finset Ltr)
                                          (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                            (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                              (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                          (Ltr.bit true)))
                                      (Or False True) True
                                      (@congr Prop Prop (Or (@Eq Ltr (Ltr.bit true) Ltr.node)) (Or False)
                                        (@Membership.mem Ltr (Finset Ltr)
                                          (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                            (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                              (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                          (Ltr.bit true))
                                        True
                                        (@congrArg Prop (Prop → Prop) (@Eq Ltr (Ltr.bit true) Ltr.node) False Or
                                          (@eq_false' (@Eq Ltr (Ltr.bit true) Ltr.node)
                                            fun (h : @Eq Ltr (Ltr.bit true) Ltr.node) =>
                                            @False.elim False (@noConfusion_of_Nat Ltr Ltr.ctorIdx (Ltr.bit true) Ltr.node h)))
                                        (@Eq.trans Prop
                                          (@Membership.mem Ltr (Finset Ltr)
                                            (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                            (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                              (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                (Ltr.bit true)
                                                (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                            (Ltr.bit true))
                                          (Or (@Eq Ltr (Ltr.bit true) Ltr.sep)
                                            (@Membership.mem Ltr (Finset Ltr)
                                              (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                              (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                (Ltr.bit true)
                                                (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                              (Ltr.bit true)))
                                          True
                                          (@propext
                                            (@Membership.mem Ltr (Finset Ltr)
                                              (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                              (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                                (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                  (Ltr.bit true)
                                                  (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                              (Ltr.bit true))
                                            (Or (@Eq Ltr (Ltr.bit true) Ltr.sep)
                                              (@Membership.mem Ltr (Finset Ltr)
                                                (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                  (Ltr.bit true)
                                                  (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                                (Ltr.bit true)))
                                            (@Finset.mem_insert Ltr instDecidableEqLtr
                                              (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                (Ltr.bit true)
                                                (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                              (Ltr.bit true) Ltr.sep))
                                          (@Eq.trans Prop
                                            (Or (@Eq Ltr (Ltr.bit true) Ltr.sep)
                                              (@Membership.mem Ltr (Finset Ltr)
                                                (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                  (Ltr.bit true)
                                                  (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                                (Ltr.bit true)))
                                            (Or False True) True
                                            (@congr Prop Prop (Or (@Eq Ltr (Ltr.bit true) Ltr.sep)) (Or False)
                                              (@Membership.mem Ltr (Finset Ltr)
                                                (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                  (Ltr.bit true)
                                                  (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                                (Ltr.bit true))
                                              True
                                              (@congrArg Prop (Prop → Prop) (@Eq Ltr (Ltr.bit true) Ltr.sep) False Or
                                                (@eq_false' (@Eq Ltr (Ltr.bit true) Ltr.sep)
                                                  fun (h : @Eq Ltr (Ltr.bit true) Ltr.sep) =>
                                                  @False.elim False
                                                    (@noConfusion_of_Nat Ltr Ltr.ctorIdx (Ltr.bit true) Ltr.sep h)))
                                              (@Eq.trans Prop
                                                (@Membership.mem Ltr (Finset Ltr)
                                                  (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                  (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                    (Ltr.bit true)
                                                    (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                                  (Ltr.bit true))
                                                (Or (@Eq Ltr (Ltr.bit true) (Ltr.bit true))
                                                  (@Membership.mem Ltr (Finset Ltr)
                                                    (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                    (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                    (Ltr.bit true)))
                                                True
                                                (@propext
                                                  (@Membership.mem Ltr (Finset Ltr)
                                                    (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                      (Ltr.bit true)
                                                      (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                                    (Ltr.bit true))
                                                  (Or (@Eq Ltr (Ltr.bit true) (Ltr.bit true))
                                                    (@Membership.mem Ltr (Finset Ltr)
                                                      (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                      (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                      (Ltr.bit true)))
                                                  (@Finset.mem_insert Ltr instDecidableEqLtr
                                                    (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                    (Ltr.bit true) (Ltr.bit true)))
                                                (@Eq.trans Prop
                                                  (Or (@Eq Ltr (Ltr.bit true) (Ltr.bit true))
                                                    (@Membership.mem Ltr (Finset Ltr)
                                                      (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                      (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                      (Ltr.bit true)))
                                                  (Or True False) True
                                                  (@congr Prop Prop (Or (@Eq Ltr (Ltr.bit true) (Ltr.bit true))) (Or True)
                                                    (@Membership.mem Ltr (Finset Ltr)
                                                      (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                      (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                      (Ltr.bit true))
                                                    False
                                                    (@congrArg Prop (Prop → Prop) (@Eq Ltr (Ltr.bit true) (Ltr.bit true)) True
                                                      Or (@eq_self Ltr (Ltr.bit true)))
                                                    (@Eq.trans Prop
                                                      (@Membership.mem Ltr (Finset Ltr)
                                                        (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                        (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr)
                                                          (Ltr.bit false))
                                                        (Ltr.bit true))
                                                      (@Eq Ltr (Ltr.bit true) (Ltr.bit false)) False
                                                      (@propext
                                                        (@Membership.mem Ltr (Finset Ltr)
                                                          (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                          (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr)
                                                            (Ltr.bit false))
                                                          (Ltr.bit true))
                                                        (@Eq Ltr (Ltr.bit true) (Ltr.bit false))
                                                        (@Finset.mem_singleton Ltr (Ltr.bit false) (Ltr.bit true)))
                                                      (@Eq.trans Prop (@Eq Ltr (Ltr.bit true) (Ltr.bit false))
                                                        (@Eq Bool true false) False (Ltr.bit.injEq true false)
                                                        Bool.true_eq_false)))
                                                  (or_false True))))
                                            (or_true False))))
                                      (or_true False))))
                                a_1 (@Eq.symm Bool a_1 true h))
                            (@Eq.refl Bool a_1))
                          a (@Eq.symm Ltr a (Ltr.bit a_1) h))
                      (fun (h : @Eq Ltr a Ltr.node) =>
                        @Eq.ndrec Ltr Ltr.node
                          (fun (a : Ltr) =>
                            @Membership.mem Ltr (Finset Ltr)
                              (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                              (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                  (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                    (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                              a)
                          (@of_eq_true
                            (@Membership.mem Ltr (Finset Ltr)
                              (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                              (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                  (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                    (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                              Ltr.node)
                            (@Eq.trans Prop
                              (@Membership.mem Ltr (Finset Ltr)
                                (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                  (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                      (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                                Ltr.node)
                              (Or (@Eq Ltr Ltr.node Ltr.node)
                                (@Membership.mem Ltr (Finset Ltr)
                                  (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                  (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                      (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                  Ltr.node))
                              True
                              (@propext
                                (@Membership.mem Ltr (Finset Ltr)
                                  (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                  (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                        (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                                  Ltr.node)
                                (Or (@Eq Ltr Ltr.node Ltr.node)
                                  (@Membership.mem Ltr (Finset Ltr)
                                    (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                        (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                    Ltr.node))
                                (@Finset.mem_insert Ltr instDecidableEqLtr
                                  (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                      (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                  Ltr.node Ltr.node))
                              (@Eq.trans Prop
                                (Or (@Eq Ltr Ltr.node Ltr.node)
                                  (@Membership.mem Ltr (Finset Ltr)
                                    (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                        (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                    Ltr.node))
                                (Or True False) True
                                (@congr Prop Prop (Or (@Eq Ltr Ltr.node Ltr.node)) (Or True)
                                  (@Membership.mem Ltr (Finset Ltr)
                                    (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                        (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                    Ltr.node)
                                  False
                                  (@congrArg Prop (Prop → Prop) (@Eq Ltr Ltr.node Ltr.node) True Or (@eq_self Ltr Ltr.node))
                                  (@Eq.trans Prop
                                    (@Membership.mem Ltr (Finset Ltr)
                                      (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                          (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                      Ltr.node)
                                    (Or (@Eq Ltr Ltr.node Ltr.sep)
                                      (@Membership.mem Ltr (Finset Ltr)
                                        (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                          (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                        Ltr.node))
                                    False
                                    (@propext
                                      (@Membership.mem Ltr (Finset Ltr)
                                        (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                            (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                        Ltr.node)
                                      (Or (@Eq Ltr Ltr.node Ltr.sep)
                                        (@Membership.mem Ltr (Finset Ltr)
                                          (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                            (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                          Ltr.node))
                                      (@Finset.mem_insert Ltr instDecidableEqLtr
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                          (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                        Ltr.node Ltr.sep))
                                    (@Eq.trans Prop
                                      (Or (@Eq Ltr Ltr.node Ltr.sep)
                                        (@Membership.mem Ltr (Finset Ltr)
                                          (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                            (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                          Ltr.node))
                                      (Or False False) False
                                      (@congr Prop Prop (Or (@Eq Ltr Ltr.node Ltr.sep)) (Or False)
                                        (@Membership.mem Ltr (Finset Ltr)
                                          (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                            (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                          Ltr.node)
                                        False
                                        (@congrArg Prop (Prop → Prop) (@Eq Ltr Ltr.node Ltr.sep) False Or
                                          (@eq_false' (@Eq Ltr Ltr.node Ltr.sep) fun (h : @Eq Ltr Ltr.node Ltr.sep) =>
                                            @False.elim False (@noConfusion_of_Nat Ltr Ltr.ctorIdx Ltr.node Ltr.sep h)))
                                        (@Eq.trans Prop
                                          (@Membership.mem Ltr (Finset Ltr)
                                            (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                            (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                              (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                            Ltr.node)
                                          (Or (@Eq Ltr Ltr.node (Ltr.bit true))
                                            (@Membership.mem Ltr (Finset Ltr)
                                              (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                              (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                              Ltr.node))
                                          False
                                          (@propext
                                            (@Membership.mem Ltr (Finset Ltr)
                                              (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                              (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                (Ltr.bit true)
                                                (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                              Ltr.node)
                                            (Or (@Eq Ltr Ltr.node (Ltr.bit true))
                                              (@Membership.mem Ltr (Finset Ltr)
                                                (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                Ltr.node))
                                            (@Finset.mem_insert Ltr instDecidableEqLtr
                                              (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)) Ltr.node
                                              (Ltr.bit true)))
                                          (@Eq.trans Prop
                                            (Or (@Eq Ltr Ltr.node (Ltr.bit true))
                                              (@Membership.mem Ltr (Finset Ltr)
                                                (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                Ltr.node))
                                            (Or False False) False
                                            (@congr Prop Prop (Or (@Eq Ltr Ltr.node (Ltr.bit true))) (Or False)
                                              (@Membership.mem Ltr (Finset Ltr)
                                                (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                Ltr.node)
                                              False
                                              (@congrArg Prop (Prop → Prop) (@Eq Ltr Ltr.node (Ltr.bit true)) False Or
                                                (@eq_false' (@Eq Ltr Ltr.node (Ltr.bit true))
                                                  fun (h : @Eq Ltr Ltr.node (Ltr.bit true)) =>
                                                  @False.elim False
                                                    (@noConfusion_of_Nat Ltr Ltr.ctorIdx Ltr.node (Ltr.bit true) h)))
                                              (@Eq.trans Prop
                                                (@Membership.mem Ltr (Finset Ltr)
                                                  (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                  (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                  Ltr.node)
                                                (@Eq Ltr Ltr.node (Ltr.bit false)) False
                                                (@propext
                                                  (@Membership.mem Ltr (Finset Ltr)
                                                    (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                    (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                    Ltr.node)
                                                  (@Eq Ltr Ltr.node (Ltr.bit false))
                                                  (@Finset.mem_singleton Ltr (Ltr.bit false) Ltr.node))
                                                (@eq_false' (@Eq Ltr Ltr.node (Ltr.bit false))
                                                  fun (h : @Eq Ltr Ltr.node (Ltr.bit false)) =>
                                                  @False.elim False
                                                    (@noConfusion_of_Nat Ltr Ltr.ctorIdx Ltr.node (Ltr.bit false) h))))
                                            (or_self False))))
                                      (or_self False))))
                                (or_false True))))
                          a (@Eq.symm Ltr a Ltr.node h))
                      (fun (h : @Eq Ltr a Ltr.sep) =>
                        @Eq.ndrec Ltr Ltr.sep
                          (fun (a : Ltr) =>
                            @Membership.mem Ltr (Finset Ltr)
                              (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                              (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                  (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                    (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                              a)
                          (@of_eq_true
                            (@Membership.mem Ltr (Finset Ltr)
                              (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                              (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                  (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                    (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                              Ltr.sep)
                            (@Eq.trans Prop
                              (@Membership.mem Ltr (Finset Ltr)
                                (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                  (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                      (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                                Ltr.sep)
                              (Or (@Eq Ltr Ltr.sep Ltr.node)
                                (@Membership.mem Ltr (Finset Ltr)
                                  (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                  (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                      (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                  Ltr.sep))
                              True
                              (@propext
                                (@Membership.mem Ltr (Finset Ltr)
                                  (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                  (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.node
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                        (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))))
                                  Ltr.sep)
                                (Or (@Eq Ltr Ltr.sep Ltr.node)
                                  (@Membership.mem Ltr (Finset Ltr)
                                    (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                        (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                    Ltr.sep))
                                (@Finset.mem_insert Ltr instDecidableEqLtr
                                  (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                      (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                  Ltr.sep Ltr.node))
                              (@Eq.trans Prop
                                (Or (@Eq Ltr Ltr.sep Ltr.node)
                                  (@Membership.mem Ltr (Finset Ltr)
                                    (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                        (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                    Ltr.sep))
                                (Or False True) True
                                (@congr Prop Prop (Or (@Eq Ltr Ltr.sep Ltr.node)) (Or False)
                                  (@Membership.mem Ltr (Finset Ltr)
                                    (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                    (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                        (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                    Ltr.sep)
                                  True
                                  (@congrArg Prop (Prop → Prop) (@Eq Ltr Ltr.sep Ltr.node) False Or
                                    (@eq_false' (@Eq Ltr Ltr.sep Ltr.node) fun (h : @Eq Ltr Ltr.sep Ltr.node) =>
                                      @False.elim False (@noConfusion_of_Nat Ltr Ltr.ctorIdx Ltr.sep Ltr.node h)))
                                  (@Eq.trans Prop
                                    (@Membership.mem Ltr (Finset Ltr)
                                      (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                      (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                          (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                      Ltr.sep)
                                    (Or (@Eq Ltr Ltr.sep Ltr.sep)
                                      (@Membership.mem Ltr (Finset Ltr)
                                        (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                          (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                        Ltr.sep))
                                    True
                                    (@propext
                                      (@Membership.mem Ltr (Finset Ltr)
                                        (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) Ltr.sep
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                            (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))))
                                        Ltr.sep)
                                      (Or (@Eq Ltr Ltr.sep Ltr.sep)
                                        (@Membership.mem Ltr (Finset Ltr)
                                          (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                            (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                          Ltr.sep))
                                      (@Finset.mem_insert Ltr instDecidableEqLtr
                                        (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                          (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                        Ltr.sep Ltr.sep))
                                    (@Eq.trans Prop
                                      (Or (@Eq Ltr Ltr.sep Ltr.sep)
                                        (@Membership.mem Ltr (Finset Ltr)
                                          (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                            (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                          Ltr.sep))
                                      (Or True False) True
                                      (@congr Prop Prop (Or (@Eq Ltr Ltr.sep Ltr.sep)) (Or True)
                                        (@Membership.mem Ltr (Finset Ltr)
                                          (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                          (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                            (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                          Ltr.sep)
                                        False
                                        (@congrArg Prop (Prop → Prop) (@Eq Ltr Ltr.sep Ltr.sep) True Or (@eq_self Ltr Ltr.sep))
                                        (@Eq.trans Prop
                                          (@Membership.mem Ltr (Finset Ltr)
                                            (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                            (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr) (Ltr.bit true)
                                              (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                            Ltr.sep)
                                          (Or (@Eq Ltr Ltr.sep (Ltr.bit true))
                                            (@Membership.mem Ltr (Finset Ltr)
                                              (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                              (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                              Ltr.sep))
                                          False
                                          (@propext
                                            (@Membership.mem Ltr (Finset Ltr)
                                              (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                              (@insert Ltr (Finset Ltr) (@Finset.instInsert Ltr instDecidableEqLtr)
                                                (Ltr.bit true)
                                                (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)))
                                              Ltr.sep)
                                            (Or (@Eq Ltr Ltr.sep (Ltr.bit true))
                                              (@Membership.mem Ltr (Finset Ltr)
                                                (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                Ltr.sep))
                                            (@Finset.mem_insert Ltr instDecidableEqLtr
                                              (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false)) Ltr.sep
                                              (Ltr.bit true)))
                                          (@Eq.trans Prop
                                            (Or (@Eq Ltr Ltr.sep (Ltr.bit true))
                                              (@Membership.mem Ltr (Finset Ltr)
                                                (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                Ltr.sep))
                                            (Or False False) False
                                            (@congr Prop Prop (Or (@Eq Ltr Ltr.sep (Ltr.bit true))) (Or False)
                                              (@Membership.mem Ltr (Finset Ltr)
                                                (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                Ltr.sep)
                                              False
                                              (@congrArg Prop (Prop → Prop) (@Eq Ltr Ltr.sep (Ltr.bit true)) False Or
                                                (@eq_false' (@Eq Ltr Ltr.sep (Ltr.bit true))
                                                  fun (h : @Eq Ltr Ltr.sep (Ltr.bit true)) =>
                                                  @False.elim False
                                                    (@noConfusion_of_Nat Ltr Ltr.ctorIdx Ltr.sep (Ltr.bit true) h)))
                                              (@Eq.trans Prop
                                                (@Membership.mem Ltr (Finset Ltr)
                                                  (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                  (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                  Ltr.sep)
                                                (@Eq Ltr Ltr.sep (Ltr.bit false)) False
                                                (@propext
                                                  (@Membership.mem Ltr (Finset Ltr)
                                                    (@SetLike.instMembership (Finset Ltr) Ltr (@Finset.instSetLike Ltr))
                                                    (@singleton Ltr (Finset Ltr) (@Finset.instSingleton Ltr) (Ltr.bit false))
                                                    Ltr.sep)
                                                  (@Eq Ltr Ltr.sep (Ltr.bit false))
                                                  (@Finset.mem_singleton Ltr (Ltr.bit false) Ltr.sep))
                                                (@eq_false' (@Eq Ltr Ltr.sep (Ltr.bit false))
                                                  fun (h : @Eq Ltr Ltr.sep (Ltr.bit false)) =>
                                                  @False.elim False
                                                    (@noConfusion_of_Nat Ltr Ltr.ctorIdx Ltr.sep (Ltr.bit false) h))))
                                            (or_self False))))
                                      (or_false True))))
                                (or_true False))))
                          a (@Eq.symm Ltr a Ltr.sep h))
                      (@Eq.refl Ltr a);
                let U := @Prog.sites Ltr this (@List.nil (Prog Ltr)) c;
                let active := @List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U);
                let localDeck := fun (j : Nat) =>
                  @ite (List Code.Tree)
                    (@Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                      active j)
                    (@Finset.decidableMem Nat instDecidableEqNat j active) (r j) (@List.nil Code.Tree);
                let base :=
                  @Finset.sup Nat Nat (@Lattice.toSemilatticeSup Nat Nat.instLattice) Nat.instOrderBot active fun (j : Nat) =>
                    @List.length Ltr (letters r j);
                have hr := fun (j : Nat) =>
                  @dite (@LE.le Nat instLENat (@List.length Ltr (letters localDeck j)) base)
                    (@Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                      active j)
                    (@Finset.decidableMem Nat instDecidableEqNat j active)
                    (fun
                        (hj :
                          @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                            active j) =>
                      @Eq.mpr (@LE.le Nat instLENat (@List.length Ltr (letters localDeck j)) base)
                        (@LE.le Nat instLENat
                          (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                            (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j)))
                          (@Finset.sup Nat Nat (@Lattice.toSemilatticeSup Nat Nat.instLattice) Nat.instOrderBot active
                            fun (j : Nat) =>
                            @List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                              (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j))))
                        (@id
                          (@Eq Prop (@LE.le Nat instLENat (@List.length Ltr (letters localDeck j)) base)
                            (@LE.le Nat instLENat
                              (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j)))
                              (@Finset.sup Nat Nat (@Lattice.toSemilatticeSup Nat Nat.instLattice) Nat.instOrderBot active
                                fun (j : Nat) =>
                                @List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                  (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j)))))
                          (@congr Nat Prop (@LE.le Nat instLENat (@List.length Ltr (letters localDeck j)))
                            (@LE.le Nat instLENat
                              (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j))))
                            base
                            (@Finset.sup Nat Nat (@Lattice.toSemilatticeSup Nat Nat.instLattice) Nat.instOrderBot active
                              fun (j : Nat) =>
                              @List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j)))
                            (@congrArg Nat (Nat → Prop) (@List.length Ltr (letters localDeck j))
                              (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j)))
                              (@LE.le Nat instLENat)
                              (@Eq.trans Nat (@List.length Ltr (letters localDeck j))
                                (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                  (@List.map Code.Tree Nat (fun (a : Code.Tree) => @List.length Ltr a.spell) (r j)))
                                (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                  (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j)))
                                (@Eq.trans Nat (@List.length Ltr (letters localDeck j))
                                  (@List.length Ltr (@List.flatMap Code.Tree Ltr Tree.spell (r j)))
                                  (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                    (@List.map Code.Tree Nat (fun (a : Code.Tree) => @List.length Ltr a.spell) (r j)))
                                  (@congrArg (List Ltr) Nat (letters localDeck j) (@List.flatMap Code.Tree Ltr Tree.spell (r j))
                                    (@List.length Ltr)
                                    (@congrArg (List Code.Tree) (List Ltr) (localDeck j) (r j)
                                      (@List.flatMap Code.Tree Ltr Tree.spell)
                                      (@ite_cond_eq_true (List Code.Tree)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                        (@Finset.decidableMem Nat instDecidableEqNat j active) (r j) (@List.nil Code.Tree)
                                        (@eq_true
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                          hj))))
                                  (@List.length_flatMap Code.Tree Ltr (r j) Tree.spell))
                                (@congrArg (List Nat) Nat
                                  (@List.map Code.Tree Nat (fun (a : Code.Tree) => @List.length Ltr a.spell) (r j))
                                  (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j))
                                  (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))))
                                  (@congrFun' (List Code.Tree) (List Nat)
                                    (@List.map Code.Tree Nat fun (a : Code.Tree) => @List.length Ltr a.spell)
                                    (@List.map Code.Tree Nat fun (a : Code.Tree) => a.count)
                                    (@congrArg (Code.Tree → Nat) (List Code.Tree → List Nat)
                                      (fun (a : Code.Tree) => @List.length Ltr a.spell) (fun (a : Code.Tree) => a.count)
                                      (@List.map Code.Tree Nat)
                                      (@funext Code.Tree (fun (x : Code.Tree) => Nat)
                                        (fun (x : Code.Tree) => @List.length Ltr x.spell) Tree.count fun (a : Code.Tree) =>
                                        Tree.spell_length a))
                                    (r j)))))
                            (@congrArg (Nat → Nat) Nat (fun (j : Nat) => @List.length Ltr (letters r j))
                              (fun (j : Nat) =>
                                @List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                  (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j)))
                              (@Finset.sup Nat Nat (@Lattice.toSemilatticeSup Nat Nat.instLattice) Nat.instOrderBot active)
                              (@funext Nat (fun (x : Nat) => Nat)
                                (fun (x : Nat) => @List.length Ltr (@List.flatMap Code.Tree Ltr Tree.spell (r x)))
                                (fun (x : Nat) =>
                                  @List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                    (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r x)))
                                fun (j : Nat) =>
                                @Eq.trans Nat (@List.length Ltr (@List.flatMap Code.Tree Ltr Tree.spell (r j)))
                                  (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                    (@List.map Code.Tree Nat (fun (a : Code.Tree) => @List.length Ltr a.spell) (r j)))
                                  (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                    (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j)))
                                  (@List.length_flatMap Code.Tree Ltr (r j) Tree.spell)
                                  (@congrArg (List Nat) Nat
                                    (@List.map Code.Tree Nat (fun (a : Code.Tree) => @List.length Ltr a.spell) (r j))
                                    (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j))
                                    (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))))
                                    (@congrFun' (List Code.Tree) (List Nat)
                                      (@List.map Code.Tree Nat fun (a : Code.Tree) => @List.length Ltr a.spell)
                                      (@List.map Code.Tree Nat fun (a : Code.Tree) => a.count)
                                      (@congrArg (Code.Tree → Nat) (List Code.Tree → List Nat)
                                        (fun (a : Code.Tree) => @List.length Ltr a.spell) (fun (a : Code.Tree) => a.count)
                                        (@List.map Code.Tree Nat)
                                        (@funext Code.Tree (fun (x : Code.Tree) => Nat)
                                          (fun (x : Code.Tree) => @List.length Ltr x.spell) Tree.count fun (a : Code.Tree) =>
                                          Tree.spell_length a))
                                      (r j)))))))
                        (@Eq.mp
                          (@LE.le Nat
                            (@Preorder.toLE Nat
                              (@PartialOrder.toPreorder Nat
                                (@SemilatticeSup.toPartialOrder Nat (@Lattice.toSemilatticeSup Nat Nat.instLattice))))
                            (@List.length Ltr (letters r j))
                            (@Finset.sup Nat Nat (@Lattice.toSemilatticeSup Nat Nat.instLattice) Nat.instOrderBot active
                              fun (j : Nat) => @List.length Ltr (letters r j)))
                          (@LE.le Nat
                            (@Preorder.toLE Nat
                              (@PartialOrder.toPreorder Nat
                                (@SemilatticeSup.toPartialOrder Nat (@Lattice.toSemilatticeSup Nat Nat.instLattice))))
                            (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                              (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j)))
                            (@Finset.sup Nat Nat (@Lattice.toSemilatticeSup Nat Nat.instLattice) Nat.instOrderBot active
                              fun (j : Nat) =>
                              @List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j))))
                          (@congr Nat Prop
                            (@LE.le Nat
                              (@Preorder.toLE Nat
                                (@PartialOrder.toPreorder Nat
                                  (@SemilatticeSup.toPartialOrder Nat (@Lattice.toSemilatticeSup Nat Nat.instLattice))))
                              (@List.length Ltr (letters r j)))
                            (@LE.le Nat
                              (@Preorder.toLE Nat
                                (@PartialOrder.toPreorder Nat
                                  (@SemilatticeSup.toPartialOrder Nat (@Lattice.toSemilatticeSup Nat Nat.instLattice))))
                              (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j))))
                            (@Finset.sup Nat Nat (@Lattice.toSemilatticeSup Nat Nat.instLattice) Nat.instOrderBot active
                              fun (j : Nat) => @List.length Ltr (letters r j))
                            (@Finset.sup Nat Nat (@Lattice.toSemilatticeSup Nat Nat.instLattice) Nat.instOrderBot active
                              fun (j : Nat) =>
                              @List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j)))
                            (@congrArg Nat (Nat → Prop) (@List.length Ltr (letters r j))
                              (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j)))
                              (@LE.le Nat
                                (@Preorder.toLE Nat
                                  (@PartialOrder.toPreorder Nat
                                    (@SemilatticeSup.toPartialOrder Nat (@Lattice.toSemilatticeSup Nat Nat.instLattice)))))
                              (@Eq.trans Nat (@List.length Ltr (@List.flatMap Code.Tree Ltr Tree.spell (r j)))
                                (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                  (@List.map Code.Tree Nat (fun (a : Code.Tree) => @List.length Ltr a.spell) (r j)))
                                (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                  (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j)))
                                (@List.length_flatMap Code.Tree Ltr (r j) Tree.spell)
                                (@congrArg (List Nat) Nat
                                  (@List.map Code.Tree Nat (fun (a : Code.Tree) => @List.length Ltr a.spell) (r j))
                                  (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j))
                                  (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))))
                                  (@congrFun' (List Code.Tree) (List Nat)
                                    (@List.map Code.Tree Nat fun (a : Code.Tree) => @List.length Ltr a.spell)
                                    (@List.map Code.Tree Nat fun (a : Code.Tree) => a.count)
                                    (@congrArg (Code.Tree → Nat) (List Code.Tree → List Nat)
                                      (fun (a : Code.Tree) => @List.length Ltr a.spell) (fun (a : Code.Tree) => a.count)
                                      (@List.map Code.Tree Nat)
                                      (@funext Code.Tree (fun (x : Code.Tree) => Nat)
                                        (fun (x : Code.Tree) => @List.length Ltr x.spell) Tree.count fun (a : Code.Tree) =>
                                        Tree.spell_length a))
                                    (r j)))))
                            (@congrArg (Nat → Nat) Nat (fun (j : Nat) => @List.length Ltr (letters r j))
                              (fun (j : Nat) =>
                                @List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                  (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j)))
                              (@Finset.sup Nat Nat (@Lattice.toSemilatticeSup Nat Nat.instLattice) Nat.instOrderBot active)
                              (@funext Nat (fun (x : Nat) => Nat)
                                (fun (x : Nat) => @List.length Ltr (@List.flatMap Code.Tree Ltr Tree.spell (r x)))
                                (fun (x : Nat) =>
                                  @List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                    (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r x)))
                                fun (j : Nat) =>
                                @Eq.trans Nat (@List.length Ltr (@List.flatMap Code.Tree Ltr Tree.spell (r j)))
                                  (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                    (@List.map Code.Tree Nat (fun (a : Code.Tree) => @List.length Ltr a.spell) (r j)))
                                  (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0)))
                                    (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j)))
                                  (@List.length_flatMap Code.Tree Ltr (r j) Tree.spell)
                                  (@congrArg (List Nat) Nat
                                    (@List.map Code.Tree Nat (fun (a : Code.Tree) => @List.length Ltr a.spell) (r j))
                                    (@List.map Code.Tree Nat (fun (a : Code.Tree) => a.count) (r j))
                                    (@List.sum Nat instAddNat (@Zero.ofOfNat0 Nat (instOfNatNat (nat_lit 0))))
                                    (@congrFun' (List Code.Tree) (List Nat)
                                      (@List.map Code.Tree Nat fun (a : Code.Tree) => @List.length Ltr a.spell)
                                      (@List.map Code.Tree Nat fun (a : Code.Tree) => a.count)
                                      (@congrArg (Code.Tree → Nat) (List Code.Tree → List Nat)
                                        (fun (a : Code.Tree) => @List.length Ltr a.spell) (fun (a : Code.Tree) => a.count)
                                        (@List.map Code.Tree Nat)
                                        (@funext Code.Tree (fun (x : Code.Tree) => Nat)
                                          (fun (x : Code.Tree) => @List.length Ltr x.spell) Tree.count fun (a : Code.Tree) =>
                                          Tree.spell_length a))
                                      (r j))))))
                          (@Finset.le_sup Nat Nat (@Lattice.toSemilatticeSup Nat Nat.instLattice) Nat.instOrderBot active
                            (fun (j : Nat) => @List.length Ltr (letters r j)) j hj)))
                    fun (hj : j ∉ active) =>
                    @of_eq_true (@LE.le Nat instLENat (@List.length Ltr (letters localDeck j)) base)
                      (@Eq.trans Prop (@LE.le Nat instLENat (@List.length Ltr (letters localDeck j)) base)
                        (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) base) True
                        (@congrFun' Nat Prop (@LE.le Nat instLENat (@List.length Ltr (letters localDeck j)))
                          (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                          (@congrArg Nat (Nat → Prop) (@List.length Ltr (letters localDeck j))
                            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@LE.le Nat instLENat)
                            (@congrArg (List Ltr) Nat (letters localDeck j) (@List.nil Ltr) (@List.length Ltr)
                              (@Eq.trans (List Ltr) (@List.flatMap Code.Tree Ltr Tree.spell (localDeck j))
                                (@List.flatMap Code.Tree Ltr Tree.spell (@List.nil Code.Tree)) (@List.nil Ltr)
                                (@congrArg (List Code.Tree) (List Ltr) (localDeck j) (@List.nil Code.Tree)
                                  (@List.flatMap Code.Tree Ltr Tree.spell)
                                  (@ite_cond_eq_false (List Code.Tree)
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                    (@Finset.decidableMem Nat instDecidableEqNat j active) (r j) (@List.nil Code.Tree)
                                    (@eq_false
                                      (@Membership.mem Nat (Finset Nat)
                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                      hj)))
                                (@List.flatMap_nil Code.Tree Ltr Tree.spell))))
                          base)
                        (@eq_true
                          (@LE.le Nat instLENat
                            (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass)))
                            base)
                          (@zero_le Nat instLENat (@MulZeroClass.toZero Nat Nat.instMulZeroClass)
                            (@LinearOrderedCommMonoidWithZero.toIsBotZeroClass Nat Nat.instLinearOrderedCommMonoidWithZero)
                            base)));
                have localRun :=
                  @BoundedFits.fits (@List.nil (Prog Ltr)) c
                    (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) localDeck)
                    (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) localDeck)
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@Classical.choose Nat
                        (fun (x : Nat) =>
                          ∀ (i : I) (env : Env) (r : Deck) (base : Nat),
                            (∀ (a : Nat), @LE.le Nat instLENat (@List.length Ltr (letters r a)) base) →
                              BoundedFits env c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                                (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) base
                                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                        h)
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) base
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@Classical.choose Nat
                          (fun (x : Nat) =>
                            ∀ (i : I) (env : Env) (r : Deck) (base : Nat),
                              (∀ (a : Nat), @LE.le Nat instLENat (@List.length Ltr (letters r a)) base) →
                                BoundedFits env c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                                  (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) base
                                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                          h)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                      (@Classical.choose Nat
                        (fun (x : Nat) =>
                          ∀ (i : I) (env : Env) (r : Deck) (base : Nat),
                            (∀ (a : Nat), @LE.le Nat instLENat (@List.length Ltr (letters r a)) base) →
                              BoundedFits env c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                                (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) base
                                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                        h)
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    (@Classical.choose_spec Nat
                      (fun (x : Nat) =>
                        ∀ (i : I) (env : Env) (r : Deck) (base : Nat),
                          (∀ (a : Nat), @LE.le Nat instLENat (@List.length Ltr (letters r a)) base) →
                            BoundedFits env c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                              (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                              (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) base
                                (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                              (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                      h i (@List.nil (Prog Ltr)) localDeck base hr);
                @Exists.casesOn Nat
                  (fun (t_1 : Nat) =>
                    And
                      (@LE.le Nat instLENat t_1
                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                          (@Classical.choose Nat
                            (fun (x : Nat) =>
                              ∀ (i : I) (env : Env) (r : Deck) (base : Nat),
                                (∀ (a : Nat), @LE.le Nat instLENat (@List.length Ltr (letters r a)) base) →
                                  BoundedFits env c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                                    (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) base
                                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                            h)
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                      (@Prog.Run Ltr (@List.nil (Prog Ltr)) c
                        (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) localDeck)) t_1
                        (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) localDeck))))
                  (fun
                      (x :
                        Fits (@List.nil (Prog Ltr)) c
                          (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) localDeck)
                          (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) localDeck)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@Classical.choose Nat
                              (fun (x : Nat) =>
                                ∀ (i : I) (env : Env) (r : Deck) (base : Nat),
                                  (∀ (a : Nat), @LE.le Nat instLENat (@List.length Ltr (letters r a)) base) →
                                    BoundedFits env c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                                      (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) base
                                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                              h)
                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) =>
                    Fits (@List.nil (Prog Ltr)) c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                      (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@Classical.choose Nat
                          (fun (x : Nat) =>
                            ∀ (i : I) (env : Env) (r : Deck) (base : Nat),
                              (∀ (a : Nat), @LE.le Nat instLENat (@List.length Ltr (letters r a)) base) →
                                BoundedFits env c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                                  (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) base
                                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                          h)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                  localRun
                  fun (n : Nat)
                    (h_1 :
                      And
                        (@LE.le Nat instLENat n
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@Classical.choose Nat
                              (fun (x : Nat) =>
                                ∀ (i : I) (env : Env) (r : Deck) (base : Nat),
                                  (∀ (a : Nat), @LE.le Nat instLENat (@List.length Ltr (letters r a)) base) →
                                    BoundedFits env c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                                      (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) base
                                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                              h)
                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                        (@Prog.Run Ltr (@List.nil (Prog Ltr)) c
                          (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) localDeck)) n
                          (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) localDeck)))) =>
                  @And.casesOn
                    (@LE.le Nat instLENat n
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@Classical.choose Nat
                          (fun (x : Nat) =>
                            ∀ (i : I) (env : Env) (r : Deck) (base : Nat),
                              (∀ (a : Nat), @LE.le Nat instLENat (@List.length Ltr (letters r a)) base) →
                                BoundedFits env c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                                  (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) base
                                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                                  (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                          h)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                    (@Prog.Run Ltr (@List.nil (Prog Ltr)) c
                      (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) localDeck)) n
                      (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) localDeck)))
                    (fun
                        (x :
                          And
                            (@LE.le Nat instLENat n
                              (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                                (@Classical.choose Nat
                                  (fun (x : Nat) =>
                                    ∀ (i : I) (env : Env) (r : Deck) (base : Nat),
                                      (∀ (a : Nat), @LE.le Nat instLENat (@List.length Ltr (letters r a)) base) →
                                        BoundedFits env c
                                          (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                                          (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) base
                                            (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                                  h)
                                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                            (@Prog.Run Ltr (@List.nil (Prog Ltr)) c
                              (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) localDeck)) n
                              (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) localDeck)))) =>
                      Fits (@List.nil (Prog Ltr)) c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                        (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                          (@Classical.choose Nat
                            (fun (x : Nat) =>
                              ∀ (i : I) (env : Env) (r : Deck) (base : Nat),
                                (∀ (a : Nat), @LE.le Nat instLENat (@List.length Ltr (letters r a)) base) →
                                  BoundedFits env c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                                    (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) base
                                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                                    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                            h)
                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                    h_1
                    fun
                      (hn :
                        @LE.le Nat instLENat n
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@Classical.choose Nat
                              (fun (x : Nat) =>
                                ∀ (i : I) (env : Env) (r : Deck) (base : Nat),
                                  (∀ (a : Nat), @LE.le Nat instLENat (@List.length Ltr (letters r a)) base) →
                                    BoundedFits env c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                                      (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) base
                                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                              h)
                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                      (run :
                        @Prog.Run Ltr (@List.nil (Prog Ltr)) c
                          (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) localDeck)) n
                          (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) localDeck))) =>
                    have f := fun (x : Code.Tree) =>
                      @funext Nat (fun (x : Nat) => List Ltr)
                        (fun (j : Nat) =>
                          @ite (List Ltr)
                            (@Membership.mem Nat (Finset Nat)
                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                            (@Finset.decidableMem Nat instDecidableEqNat j active)
                            (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck) j)
                            (letters r j))
                        (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r)) fun (j : Nat) =>
                        have h0 :=
                          @of_eq_true
                            (@Membership.mem Nat (Finset Nat)
                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active
                              (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                            (@Eq.trans Prop
                              (@Membership.mem Nat (Finset Nat)
                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active
                                (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                              (Or
                                (@Eq Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                  (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                (@Membership.mem Nat (Finset Nat)
                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                  (@List.toFinset Nat instDecidableEqNat
                                    (@List.map (Prog.Loc Ltr) Nat
                                      (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U))
                                  (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                              True
                              (@Eq.trans Prop
                                (@Membership.mem Nat (Finset Nat)
                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active
                                  (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                (@Membership.mem Nat (Finset Nat)
                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                  (@insert Nat (Finset Nat) (@Finset.instInsert Nat instDecidableEqNat)
                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                    (@List.toFinset Nat instDecidableEqNat
                                      (@List.map (Prog.Loc Ltr) Nat
                                        (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U)))
                                  (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                (Or
                                  (@Eq Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                  (@Membership.mem Nat (Finset Nat)
                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                    (@List.toFinset Nat instDecidableEqNat
                                      (@List.map (Prog.Loc Ltr) Nat
                                        (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U))
                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                (@congrFun' Nat Prop
                                  (@Membership.mem Nat (Finset Nat)
                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active)
                                  (@Membership.mem Nat (Finset Nat)
                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                    (@insert Nat (Finset Nat) (@Finset.instInsert Nat instDecidableEqNat)
                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                      (@List.toFinset Nat instDecidableEqNat
                                        (@List.map (Prog.Loc Ltr) Nat
                                          (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p))
                                          U))))
                                  (@congrArg (Finset Nat) (Nat → Prop) active
                                    (@insert Nat (Finset Nat) (@Finset.instInsert Nat instDecidableEqNat)
                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                      (@List.toFinset Nat instDecidableEqNat
                                        (@List.map (Prog.Loc Ltr) Nat
                                          (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p))
                                          U)))
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)))
                                    (@List.toFinset_cons Nat instDecidableEqNat
                                      (@List.map (Prog.Loc Ltr) Nat
                                        (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U)
                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                  (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                (@propext
                                  (@Membership.mem Nat (Finset Nat)
                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                    (@insert Nat (Finset Nat) (@Finset.instInsert Nat instDecidableEqNat)
                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                      (@List.toFinset Nat instDecidableEqNat
                                        (@List.map (Prog.Loc Ltr) Nat
                                          (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p))
                                          U)))
                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                  (Or
                                    (@Eq Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                      (@List.toFinset Nat instDecidableEqNat
                                        (@List.map (Prog.Loc Ltr) Nat
                                          (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U))
                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                  (@Finset.mem_insert Nat instDecidableEqNat
                                    (@List.toFinset Nat instDecidableEqNat
                                      (@List.map (Prog.Loc Ltr) Nat
                                        (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U))
                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))
                              (@Eq.trans Prop
                                (Or
                                  (@Eq Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                  (@Membership.mem Nat (Finset Nat)
                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                    (@List.toFinset Nat instDecidableEqNat
                                      (@List.map (Prog.Loc Ltr) Nat
                                        (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U))
                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                (Or True
                                  (∃ (a : Scope Ltr) (b : Prog Ltr),
                                    And
                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                        (@List.instMembership (Prog.Loc Ltr)) U (@Prod.mk (Scope Ltr) (Prog Ltr) a b))
                                      (@Eq Nat (@Prog.touched Ltr b)
                                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))
                                True
                                (@congr Prop Prop
                                  (Or
                                    (@Eq Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                  (Or True)
                                  (@Membership.mem Nat (Finset Nat)
                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                    (@List.toFinset Nat instDecidableEqNat
                                      (@List.map (Prog.Loc Ltr) Nat
                                        (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U))
                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                  (∃ (a : Scope Ltr) (b : Prog Ltr),
                                    And
                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                        (@List.instMembership (Prog.Loc Ltr)) U (@Prod.mk (Scope Ltr) (Prog Ltr) a b))
                                      (@Eq Nat (@Prog.touched Ltr b) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                  (@congrArg Prop (Prop → Prop)
                                    (@Eq Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                    True Or (@eq_self Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                  (@Eq.trans Prop
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                      (@List.toFinset Nat instDecidableEqNat
                                        (@List.map (Prog.Loc Ltr) Nat
                                          (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U))
                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                    (@Membership.mem Nat (List Nat) (@List.instMembership Nat)
                                      (@List.map (Prog.Loc Ltr) Nat
                                        (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U)
                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                    (∃ (a : Scope Ltr) (b : Prog Ltr),
                                      And
                                        (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                          (@List.instMembership (Prog.Loc Ltr)) U (@Prod.mk (Scope Ltr) (Prog Ltr) a b))
                                        (@Eq Nat
                                          (@Prog.touched Ltr
                                            (@Prod.snd (Scope Ltr) (Prog Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) a b)))
                                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                    (@propext
                                      (@Membership.mem Nat (Finset Nat)
                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                        (@List.toFinset Nat instDecidableEqNat
                                          (@List.map (Prog.Loc Ltr) Nat
                                            (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p))
                                            U))
                                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                      (@Membership.mem Nat (List Nat) (@List.instMembership Nat)
                                        (@List.map (Prog.Loc Ltr) Nat
                                          (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U)
                                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                      (@List.mem_toFinset Nat instDecidableEqNat
                                        (@List.map (Prog.Loc Ltr) Nat
                                          (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U)
                                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                    (@Eq.trans Prop
                                      (@Membership.mem Nat (List Nat) (@List.instMembership Nat)
                                        (@List.map (Prog.Loc Ltr) Nat
                                          (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U)
                                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                      (∃ (a : Prog.Loc Ltr),
                                        And
                                          (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                            (@List.instMembership (Prog.Loc Ltr)) U a)
                                          (@Eq Nat (@Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) a))
                                            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                      (∃ (a : Scope Ltr) (b : Prog Ltr),
                                        And
                                          (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                            (@List.instMembership (Prog.Loc Ltr)) U (@Prod.mk (Scope Ltr) (Prog Ltr) a b))
                                          (@Eq Nat
                                            (@Prog.touched Ltr
                                              (@Prod.snd (Scope Ltr) (Prog Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) a b)))
                                            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                      (@propext
                                        (@Membership.mem Nat (List Nat) (@List.instMembership Nat)
                                          (@List.map (Prog.Loc Ltr) Nat
                                            (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p))
                                            U)
                                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                        (∃ (a : Prog.Loc Ltr),
                                          And
                                            (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                              (@List.instMembership (Prog.Loc Ltr)) U a)
                                            (@Eq Nat
                                              ((fun (p : Prog.Loc Ltr) =>
                                                  @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p))
                                                a)
                                              (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                        (@List.mem_map (Prog.Loc Ltr) Nat
                                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                          (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U))
                                      (@propext
                                        (∃ (x : Prod (Scope Ltr) (Prog Ltr)),
                                          (fun (x : Prod (Scope Ltr) (Prog Ltr)) =>
                                              And
                                                (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                  (@List.instMembership (Prog.Loc Ltr)) U x)
                                                (@Eq Nat (@Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) x))
                                                  (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                            x)
                                        (∃ (a : Scope Ltr) (b : Prog Ltr),
                                          (fun (x : Prod (Scope Ltr) (Prog Ltr)) =>
                                              And
                                                (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                  (@List.instMembership (Prog.Loc Ltr)) U x)
                                                (@Eq Nat (@Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) x))
                                                  (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                            (@Prod.mk (Scope Ltr) (Prog Ltr) a b))
                                        (@Prod.exists (Scope Ltr) (Prog Ltr) fun (x : Prod (Scope Ltr) (Prog Ltr)) =>
                                          And
                                            (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                              (@List.instMembership (Prog.Loc Ltr)) U x)
                                            (@Eq Nat (@Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) x))
                                              (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))
                                (true_or
                                  (∃ (a : Scope Ltr) (b : Prog Ltr),
                                    And
                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                        (@List.instMembership (Prog.Loc Ltr)) U (@Prod.mk (Scope Ltr) (Prog Ltr) a b))
                                      (@Eq Nat (@Prog.touched Ltr b)
                                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))));
                        @dite
                          (@Eq (List Ltr)
                            (@ite (List Ltr)
                              (@Membership.mem Nat (Finset Nat)
                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                              (@Finset.decidableMem Nat instDecidableEqNat j active)
                              (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck) j)
                              (letters r j))
                            (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r) j))
                          (@Eq Nat j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                          (instDecidableEqNat j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                          (fun (hj : @Eq Nat j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) =>
                            @Eq.ndrec Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                              (fun (j : Nat) =>
                                @Eq (List Ltr)
                                  (@ite (List Ltr)
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                    (@Finset.decidableMem Nat instDecidableEqNat j active)
                                    (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck) j)
                                    (letters r j))
                                  (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r) j))
                              (@of_eq_true
                                (@Eq (List Ltr)
                                  (@ite (List Ltr)
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active
                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                    (@Finset.decidableMem Nat instDecidableEqNat
                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) active)
                                    (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck)
                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                    (letters r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                  (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r)
                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                (@Eq.trans Prop
                                  (@Eq (List Ltr)
                                    (@ite (List Ltr)
                                      (@Membership.mem Nat (Finset Nat)
                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active
                                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                      (@Finset.decidableMem Nat instDecidableEqNat
                                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) active)
                                      (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck)
                                        (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                      (letters r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                    (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r)
                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                  (@Eq (List Ltr)
                                    (@HAppend.hAppend (List Ltr) (List Ltr) (List Ltr)
                                      (@instHAppendOfAppend (List Ltr) (@List.instAppend Ltr)) x.spell
                                      (@List.flatMap Code.Tree Ltr Tree.spell
                                        (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))
                                    (@HAppend.hAppend (List Ltr) (List Ltr) (List Ltr)
                                      (@instHAppendOfAppend (List Ltr) (@List.instAppend Ltr)) x.spell
                                      (@List.flatMap Code.Tree Ltr Tree.spell
                                        (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
                                  True
                                  (@congr (List Ltr) Prop
                                    (@Eq (List Ltr)
                                      (@ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active
                                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                        (@Finset.decidableMem Nat instDecidableEqNat
                                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) active)
                                        (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck)
                                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                        (letters r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))
                                    (@Eq (List Ltr)
                                      (@HAppend.hAppend (List Ltr) (List Ltr) (List Ltr)
                                        (@instHAppendOfAppend (List Ltr) (@List.instAppend Ltr)) x.spell
                                        (@List.flatMap Code.Tree Ltr Tree.spell
                                          (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
                                    (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r)
                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                    (@HAppend.hAppend (List Ltr) (List Ltr) (List Ltr)
                                      (@instHAppendOfAppend (List Ltr) (@List.instAppend Ltr)) x.spell
                                      (@List.flatMap Code.Tree Ltr Tree.spell
                                        (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))
                                    (@congrArg (List Ltr) (List Ltr → Prop)
                                      (@ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active
                                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                        (@Finset.decidableMem Nat instDecidableEqNat
                                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) active)
                                        (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck)
                                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                        (letters r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                      (@HAppend.hAppend (List Ltr) (List Ltr) (List Ltr)
                                        (@instHAppendOfAppend (List Ltr) (@List.instAppend Ltr)) x.spell
                                        (@List.flatMap Code.Tree Ltr Tree.spell
                                          (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))
                                      (@Eq (List Ltr))
                                      (@Eq.trans (List Ltr)
                                        (@ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active
                                            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                          (@Finset.decidableMem Nat instDecidableEqNat
                                            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) active)
                                          (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck)
                                            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                          (letters r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                        (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck)
                                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                        (@HAppend.hAppend (List Ltr) (List Ltr) (List Ltr)
                                          (@instHAppendOfAppend (List Ltr) (@List.instAppend Ltr)) x.spell
                                          (@List.flatMap Code.Tree Ltr Tree.spell
                                            (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))
                                        (@ite_cond_eq_true (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active
                                            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                          (@Finset.decidableMem Nat instDecidableEqNat
                                            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) active)
                                          (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck)
                                            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                          (letters r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                          (@eq_true
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active
                                              (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                            h0))
                                        (@Eq.trans (List Ltr)
                                          (@List.flatMap Code.Tree Ltr Tree.spell
                                            (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck
                                              (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                          (@List.flatMap Code.Tree Ltr Tree.spell
                                            (@List.cons Code.Tree x
                                              (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))
                                          (@HAppend.hAppend (List Ltr) (List Ltr) (List Ltr)
                                            (@instHAppendOfAppend (List Ltr) (@List.instAppend Ltr)) x.spell
                                            (@List.flatMap Code.Tree Ltr Tree.spell
                                              (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))
                                          (@congrArg (List Code.Tree) (List Ltr)
                                            (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck
                                              (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                            (@List.cons Code.Tree x
                                              (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                            (@List.flatMap Code.Tree Ltr Tree.spell)
                                            (@Eq.trans (List Code.Tree)
                                              (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x
                                                (fun (j : Nat) =>
                                                  @ite (List Code.Tree)
                                                    (@Membership.mem Nat (Finset Nat)
                                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                      active j)
                                                    (@Finset.decidableMem Nat instDecidableEqNat j active) (r j)
                                                    (@List.nil Code.Tree))
                                                (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                              (@List.cons Code.Tree x
                                                (@ite (List Code.Tree)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active
                                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                                  (@Finset.decidableMem Nat instDecidableEqNat
                                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) active)
                                                  (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                                  (@List.nil Code.Tree)))
                                              (@List.cons Code.Tree x
                                                (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                              (pile_self (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x
                                                fun (j : Nat) =>
                                                @ite (List Code.Tree)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active
                                                    j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j active) (r j)
                                                  (@List.nil Code.Tree))
                                              (@congrArg (List Code.Tree) (List Code.Tree)
                                                (@ite (List Code.Tree)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active
                                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                                  (@Finset.decidableMem Nat instDecidableEqNat
                                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) active)
                                                  (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                                  (@List.nil Code.Tree))
                                                (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                                (@List.cons Code.Tree x)
                                                (@ite_cond_eq_true (List Code.Tree)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active
                                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                                  (@Finset.decidableMem Nat instDecidableEqNat
                                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) active)
                                                  (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                                  (@List.nil Code.Tree)
                                                  (@eq_true
                                                    (@Membership.mem Nat (Finset Nat)
                                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                      active (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                                    h0)))))
                                          (@List.flatMap_cons Code.Tree Ltr x
                                            (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) Tree.spell))))
                                    (@Eq.trans (List Ltr)
                                      (@List.flatMap Code.Tree Ltr Tree.spell
                                        (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r
                                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                      (@List.flatMap Code.Tree Ltr Tree.spell
                                        (@List.cons Code.Tree x (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))
                                      (@HAppend.hAppend (List Ltr) (List Ltr) (List Ltr)
                                        (@instHAppendOfAppend (List Ltr) (@List.instAppend Ltr)) x.spell
                                        (@List.flatMap Code.Tree Ltr Tree.spell
                                          (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))
                                      (@congrArg (List Code.Tree) (List Ltr)
                                        (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r
                                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                        (@List.cons Code.Tree x (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                        (@List.flatMap Code.Tree Ltr Tree.spell)
                                        (pile_self (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r))
                                      (@List.flatMap_cons Code.Tree Ltr x
                                        (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) Tree.spell)))
                                  (@eq_self (List Ltr)
                                    (@HAppend.hAppend (List Ltr) (List Ltr) (List Ltr)
                                      (@instHAppendOfAppend (List Ltr) (@List.instAppend Ltr)) x.spell
                                      (@List.flatMap Code.Tree Ltr Tree.spell
                                        (r (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))
                              j (@Eq.symm Nat j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) hj))
                          fun (hj : Not (@Eq Nat j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) =>
                          @dite
                            (@Eq (List Ltr)
                              (@ite (List Ltr)
                                (@Membership.mem Nat (Finset Nat)
                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                (@Finset.decidableMem Nat instDecidableEqNat j active)
                                (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck) j)
                                (letters r j))
                              (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r) j))
                            (@Membership.mem Nat (Finset Nat)
                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                            (@Finset.decidableMem Nat instDecidableEqNat j active)
                            (fun
                                (ha :
                                  @Membership.mem Nat (Finset Nat)
                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j) =>
                              @of_eq_true
                                (@Eq (List Ltr)
                                  (@ite (List Ltr)
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                    (@Finset.decidableMem Nat instDecidableEqNat j active)
                                    (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck) j)
                                    (letters r j))
                                  (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r) j))
                                (@Eq.trans Prop
                                  (@Eq (List Ltr)
                                    (@ite (List Ltr)
                                      (@Membership.mem Nat (Finset Nat)
                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                      (@Finset.decidableMem Nat instDecidableEqNat j active)
                                      (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck) j)
                                      (letters r j))
                                    (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r) j))
                                  (@Eq (List Ltr) (@List.flatMap Code.Tree Ltr Tree.spell (r j))
                                    (@List.flatMap Code.Tree Ltr Tree.spell (r j)))
                                  True
                                  (@congr (List Ltr) Prop
                                    (@Eq (List Ltr)
                                      (@ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                        (@Finset.decidableMem Nat instDecidableEqNat j active)
                                        (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck) j)
                                        (letters r j)))
                                    (@Eq (List Ltr) (@List.flatMap Code.Tree Ltr Tree.spell (r j)))
                                    (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r) j)
                                    (@List.flatMap Code.Tree Ltr Tree.spell (r j))
                                    (@congrArg (List Ltr) (List Ltr → Prop)
                                      (@ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                        (@Finset.decidableMem Nat instDecidableEqNat j active)
                                        (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck) j)
                                        (letters r j))
                                      (@List.flatMap Code.Tree Ltr Tree.spell (r j)) (@Eq (List Ltr))
                                      (@Eq.trans (List Ltr)
                                        (@ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j active)
                                          (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck)
                                            j)
                                          (letters r j))
                                        (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck) j)
                                        (@List.flatMap Code.Tree Ltr Tree.spell (r j))
                                        (@ite_cond_eq_true (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j active)
                                          (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck)
                                            j)
                                          (letters r j)
                                          (@eq_true
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                            ha))
                                        (@congrArg (List Code.Tree) (List Ltr)
                                          (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck j) (r j)
                                          (@List.flatMap Code.Tree Ltr Tree.spell)
                                          (@Eq.trans (List Code.Tree)
                                            (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x
                                              (fun (j : Nat) =>
                                                @ite (List Code.Tree)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active
                                                    j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j active) (r j)
                                                  (@List.nil Code.Tree))
                                              j)
                                            (@ite (List Code.Tree)
                                              (@Membership.mem Nat (Finset Nat)
                                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                              (@Finset.decidableMem Nat instDecidableEqNat j active) (r j)
                                              (@List.nil Code.Tree))
                                            (r j)
                                            (pile_else (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x
                                              (fun (j : Nat) =>
                                                @ite (List Code.Tree)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active
                                                    j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j active) (r j)
                                                  (@List.nil Code.Tree))
                                              j
                                              (@of_eq_true
                                                (Not (@Eq Nat j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                                (@Eq.trans Prop
                                                  (Not (@Eq Nat j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                                  (Not False) True
                                                  (@congrArg Prop Prop
                                                    (@Eq Nat j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) False
                                                    Not
                                                    (@eq_false
                                                      (@Eq Nat j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) hj))
                                                  not_false_eq_true)))
                                            (@ite_cond_eq_true (List Code.Tree)
                                              (@Membership.mem Nat (Finset Nat)
                                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                              (@Finset.decidableMem Nat instDecidableEqNat j active) (r j) (@List.nil Code.Tree)
                                              (@eq_true
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                                ha))))))
                                    (@congrArg (List Code.Tree) (List Ltr)
                                      (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r j) (r j)
                                      (@List.flatMap Code.Tree Ltr Tree.spell)
                                      (pile_else (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r j
                                        (@of_eq_true (Not (@Eq Nat j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                          (@Eq.trans Prop
                                            (Not (@Eq Nat j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                            (Not False) True
                                            (@congrArg Prop Prop
                                              (@Eq Nat j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) False Not
                                              (@eq_false (@Eq Nat j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                                hj))
                                            not_false_eq_true)))))
                                  (@eq_self (List Ltr) (@List.flatMap Code.Tree Ltr Tree.spell (r j)))))
                            fun (ha : j ∉ active) =>
                            @of_eq_true
                              (@Eq (List Ltr)
                                (@ite (List Ltr)
                                  (@Membership.mem Nat (Finset Nat)
                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                  (@Finset.decidableMem Nat instDecidableEqNat j active)
                                  (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck) j)
                                  (letters r j))
                                (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r) j))
                              (@Eq.trans Prop
                                (@Eq (List Ltr)
                                  (@ite (List Ltr)
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                    (@Finset.decidableMem Nat instDecidableEqNat j active)
                                    (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck) j)
                                    (letters r j))
                                  (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r) j))
                                (@Eq (List Ltr) (@List.flatMap Code.Tree Ltr Tree.spell (r j))
                                  (@List.flatMap Code.Tree Ltr Tree.spell (r j)))
                                True
                                (@congr (List Ltr) Prop
                                  (@Eq (List Ltr)
                                    (@ite (List Ltr)
                                      (@Membership.mem Nat (Finset Nat)
                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                      (@Finset.decidableMem Nat instDecidableEqNat j active)
                                      (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck) j)
                                      (letters r j)))
                                  (@Eq (List Ltr) (@List.flatMap Code.Tree Ltr Tree.spell (r j)))
                                  (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r) j)
                                  (@List.flatMap Code.Tree Ltr Tree.spell (r j))
                                  (@congrArg (List Ltr) (List Ltr → Prop)
                                    (@ite (List Ltr)
                                      (@Membership.mem Nat (Finset Nat)
                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                      (@Finset.decidableMem Nat instDecidableEqNat j active)
                                      (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck) j)
                                      (letters r j))
                                    (@List.flatMap Code.Tree Ltr Tree.spell (r j)) (@Eq (List Ltr))
                                    (@ite_cond_eq_false (List Ltr)
                                      (@Membership.mem Nat (Finset Nat)
                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                      (@Finset.decidableMem Nat instDecidableEqNat j active)
                                      (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x localDeck) j)
                                      (letters r j)
                                      (@eq_false
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                        ha)))
                                  (@congrArg (List Code.Tree) (List Ltr)
                                    (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r j) (r j)
                                    (@List.flatMap Code.Tree Ltr Tree.spell)
                                    (pile_else (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) x r j
                                      (@of_eq_true (Not (@Eq Nat j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                        (@Eq.trans Prop
                                          (Not (@Eq Nat j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                          (Not False) True
                                          (@congrArg Prop Prop
                                            (@Eq Nat j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) False Not
                                            (@eq_false (@Eq Nat j (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                              hj))
                                          not_false_eq_true)))))
                                (@eq_self (List Ltr) (@List.flatMap Code.Tree Ltr Tree.spell (r j))));
                    @Exists.intro Nat
                      (fun (t_1 : Nat) =>
                        And
                          (@LE.le Nat instLENat t_1
                            (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                              (@Classical.choose Nat
                                (fun (x : Nat) =>
                                  ∀ (i : I) (env : Env) (r : Deck) (base : Nat),
                                    (∀ (a : Nat), @LE.le Nat instLENat (@List.length Ltr (letters r a)) base) →
                                      BoundedFits env c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                                        (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                                            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) base
                                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                                h)
                              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                          (@Prog.Run Ltr (@List.nil (Prog Ltr)) c
                            (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)) t_1
                            (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r))))
                      n
                      (@And.intro
                        (@LE.le Nat instLENat n
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@Classical.choose Nat
                              (fun (x : Nat) =>
                                ∀ (i : I) (env : Env) (r : Deck) (base : Nat),
                                  (∀ (a : Nat), @LE.le Nat instLENat (@List.length Ltr (letters r a)) base) →
                                    BoundedFits env c (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)
                                      (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)
                                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) base
                                        (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) x
                                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (s i)
                                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                              h)
                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (t i)
                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                        (@Prog.Run Ltr (@List.nil (Prog Ltr)) c
                          (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)) n
                          (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)))
                        hn
                        (have whole :=
                          have touch := fun {G : Scope Ltr} {p : Prog Ltr} (gp : @Prog.Good Ltr this U G p) =>
                            @Eq.mpr
                              (@Membership.mem Nat (Finset Nat)
                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) (@Prog.touched Ltr p))
                              (Or (@Eq Nat (@Prog.touched Ltr p) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                (∃ (a : Prog.Loc Ltr),
                                  And
                                    (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr)) (@List.instMembership (Prog.Loc Ltr))
                                      U a)
                                    (@Eq Nat (@Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) a)) (@Prog.touched Ltr p))))
                              (@id
                                (@Eq Prop
                                  (@Membership.mem Nat (Finset Nat)
                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) (@Prog.touched Ltr p))
                                  (Or (@Eq Nat (@Prog.touched Ltr p) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                    (∃ (a : Prog.Loc Ltr),
                                      And
                                        (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                          (@List.instMembership (Prog.Loc Ltr)) U a)
                                        (@Eq Nat (@Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) a))
                                          (@Prog.touched Ltr p)))))
                                (@Eq.trans Prop
                                  (@Membership.mem Nat (Finset Nat)
                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                    (@List.toFinset Nat instDecidableEqNat
                                      (@List.cons Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                        (@List.map (Prog.Loc Ltr) Nat
                                          (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p))
                                          U)))
                                    (@Prog.touched Ltr p))
                                  (@Membership.mem Nat (List Nat) (@List.instMembership Nat)
                                    (@List.cons Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                      (@List.map (Prog.Loc Ltr) Nat
                                        (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U))
                                    (@Prog.touched Ltr p))
                                  (Or (@Eq Nat (@Prog.touched Ltr p) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                    (∃ (a : Prog.Loc Ltr),
                                      And
                                        (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                          (@List.instMembership (Prog.Loc Ltr)) U a)
                                        (@Eq Nat (@Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) a))
                                          (@Prog.touched Ltr p))))
                                  (@propext
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                      (@List.toFinset Nat instDecidableEqNat
                                        (@List.cons Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                          (@List.map (Prog.Loc Ltr) Nat
                                            (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p))
                                            U)))
                                      (@Prog.touched Ltr p))
                                    (@Membership.mem Nat (List Nat) (@List.instMembership Nat)
                                      (@List.cons Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                        (@List.map (Prog.Loc Ltr) Nat
                                          (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U))
                                      (@Prog.touched Ltr p))
                                    (@List.mem_toFinset Nat instDecidableEqNat
                                      (@List.cons Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                        (@List.map (Prog.Loc Ltr) Nat
                                          (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U))
                                      (@Prog.touched Ltr p)))
                                  (@Eq.trans Prop
                                    (@Membership.mem Nat (List Nat) (@List.instMembership Nat)
                                      (@List.cons Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                        (@List.map (Prog.Loc Ltr) Nat
                                          (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U))
                                      (@Prog.touched Ltr p))
                                    (Or
                                      (@Eq Nat (@Prog.touched Ltr p) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                      (@Membership.mem Nat (List Nat) (@List.instMembership Nat)
                                        (@List.map (Prog.Loc Ltr) Nat
                                          (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U)
                                        (@Prog.touched Ltr p)))
                                    (Or
                                      (@Eq Nat (@Prog.touched Ltr p) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                      (∃ (a : Prog.Loc Ltr),
                                        And
                                          (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                            (@List.instMembership (Prog.Loc Ltr)) U a)
                                          (@Eq Nat (@Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) a))
                                            (@Prog.touched Ltr p))))
                                    (@propext
                                      (@Membership.mem Nat (List Nat) (@List.instMembership Nat)
                                        (@List.cons Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                          (@List.map (Prog.Loc Ltr) Nat
                                            (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p))
                                            U))
                                        (@Prog.touched Ltr p))
                                      (Or
                                        (@Eq Nat (@Prog.touched Ltr p)
                                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                        (@Membership.mem Nat (List Nat) (@List.instMembership Nat)
                                          (@List.map (Prog.Loc Ltr) Nat
                                            (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p))
                                            U)
                                          (@Prog.touched Ltr p)))
                                      (@List.mem_cons Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                        (@List.map (Prog.Loc Ltr) Nat
                                          (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U)
                                        (@Prog.touched Ltr p)))
                                    (@congrArg Prop Prop
                                      (@Membership.mem Nat (List Nat) (@List.instMembership Nat)
                                        (@List.map (Prog.Loc Ltr) Nat
                                          (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p)) U)
                                        (@Prog.touched Ltr p))
                                      (∃ (a : Prog.Loc Ltr),
                                        And
                                          (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                            (@List.instMembership (Prog.Loc Ltr)) U a)
                                          (@Eq Nat (@Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) a))
                                            (@Prog.touched Ltr p)))
                                      (Or
                                        (@Eq Nat (@Prog.touched Ltr p)
                                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                      (@propext
                                        (@Membership.mem Nat (List Nat) (@List.instMembership Nat)
                                          (@List.map (Prog.Loc Ltr) Nat
                                            (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p))
                                            U)
                                          (@Prog.touched Ltr p))
                                        (∃ (a : Prog.Loc Ltr),
                                          And
                                            (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                              (@List.instMembership (Prog.Loc Ltr)) U a)
                                            (@Eq Nat
                                              ((fun (p : Prog.Loc Ltr) =>
                                                  @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p))
                                                a)
                                              (@Prog.touched Ltr p)))
                                        (@List.mem_map (Prog.Loc Ltr) Nat (@Prog.touched Ltr p)
                                          (fun (p : Prog.Loc Ltr) => @Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) p))
                                          U))))))
                              (@Or.inr (@Eq Nat (@Prog.touched Ltr p) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                (∃ (a : Prog.Loc Ltr),
                                  And
                                    (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr)) (@List.instMembership (Prog.Loc Ltr))
                                      U a)
                                    (@Eq Nat (@Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) a)) (@Prog.touched Ltr p)))
                                (@Exists.intro (Prog.Loc Ltr)
                                  (fun (a : Prog.Loc Ltr) =>
                                    And
                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                        (@List.instMembership (Prog.Loc Ltr)) U a)
                                      (@Eq Nat (@Prog.touched Ltr (@Prod.snd (Scope Ltr) (Prog Ltr) a)) (@Prog.touched Ltr p)))
                                  (@Prod.mk (Scope Ltr) (Prog Ltr) G p)
                                  (@And.intro
                                    (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr)) (@List.instMembership (Prog.Loc Ltr))
                                      U (@Prod.mk (Scope Ltr) (Prog Ltr) G p))
                                    (@Eq Nat
                                      (@Prog.touched Ltr
                                        (@Prod.snd (Scope Ltr) (Prog Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) G p)))
                                      (@Prog.touched Ltr p))
                                    (@gp (@Prod.mk (Scope Ltr) (Prog Ltr) G p) (@Prog.sites_self Ltr this p G))
                                    (@rfl Nat
                                      (@Prog.touched Ltr
                                        (@Prod.snd (Scope Ltr) (Prog Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) G p)))))));
                          @Prog.Run.rec Ltr
                            (fun {Γ : Scope Ltr} {c : Prog Ltr} {r_1 : Reg Ltr} {n : Nat} {s : Reg Ltr}
                                (run : @Prog.Run Ltr Γ c r_1 n s) =>
                              @Prog.Good Ltr this U Γ c →
                                @Prog.Above Ltr this U Γ →
                                  @Prog.Run Ltr Γ c
                                    (fun (j : Nat) =>
                                      @ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                        (@Finset.decidableMem Nat instDecidableEqNat j
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                        (r_1 j) (letters r j))
                                    n fun (j : Nat) =>
                                    @ite (List Ltr)
                                      (@Membership.mem Nat (Finset Nat)
                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                      (@Finset.decidableMem Nat instDecidableEqNat j
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                      (s j) (letters r j))
                            (fun {Γ : Scope Ltr} {r_1 : Reg Ltr} (good : @Prog.Good Ltr this U Γ (@Prog.pass Ltr))
                                (above : @Prog.Above Ltr this U Γ) =>
                              @Prog.Run.pass Ltr Γ fun (j : Nat) =>
                                @ite (List Ltr)
                                  (@Membership.mem Nat (Finset Nat)
                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                  (r_1 j) (letters r j))
                            (fun {Γ : Scope Ltr} {i : Nat} {x : Ltr} {r_1 : Reg Ltr}
                                (good : @Prog.Good Ltr this U Γ (@Prog.push Ltr i x)) (above : @Prog.Above Ltr this U Γ) =>
                              have hi := @touch Γ (@Prog.push Ltr i x) good;
                              @Eq.mpr
                                (@Prog.Run Ltr Γ (@Prog.push Ltr i x)
                                  (fun (j : Nat) =>
                                    @ite (List Ltr)
                                      (@Membership.mem Nat (Finset Nat)
                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                      (@Finset.decidableMem Nat instDecidableEqNat j
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                      (r_1 j) (letters r j))
                                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) fun (j : Nat) =>
                                  @ite (List Ltr)
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                    (@Finset.decidableMem Nat instDecidableEqNat j
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                    (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                      (@List.cons Ltr x (r_1 i)) j)
                                    (letters r j))
                                (@Prog.Run Ltr Γ (@Prog.push Ltr i x)
                                  (fun (j : Nat) =>
                                    @ite (List Ltr)
                                      (@Membership.mem Nat (Finset Nat)
                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                      (@Finset.decidableMem Nat instDecidableEqNat j
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                      (r_1 j) (letters r j))
                                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                  (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                    (fun (j : Nat) =>
                                      @ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                        (@Finset.decidableMem Nat instDecidableEqNat j
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                        (r_1 j) (letters r j))
                                    i (@List.cons Ltr x (r_1 i))))
                                (@id
                                  (@Eq Prop
                                    (@Prog.Run Ltr Γ (@Prog.push Ltr i x)
                                      (fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (r_1 j) (letters r j))
                                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) fun (j : Nat) =>
                                      @ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                        (@Finset.decidableMem Nat instDecidableEqNat j
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                        (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                          (@List.cons Ltr x (r_1 i)) j)
                                        (letters r j))
                                    (@Prog.Run Ltr Γ (@Prog.push Ltr i x)
                                      (fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (r_1 j) (letters r j))
                                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                      (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                        (fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (r_1 j) (letters r j))
                                        i (@List.cons Ltr x (r_1 i)))))
                                  (@congrArg (Reg Ltr) Prop
                                    (fun (j : Nat) =>
                                      @ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                        (@Finset.decidableMem Nat instDecidableEqNat j
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                        (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                          (@List.cons Ltr x (r_1 i)) j)
                                        (letters r j))
                                    (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                      (fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (r_1 j) (letters r j))
                                      i (@List.cons Ltr x (r_1 i)))
                                    (fun (_a : Reg Ltr) =>
                                      @Prog.Run Ltr Γ (@Prog.push Ltr i x)
                                        (fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (r_1 j) (letters r j))
                                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) _a)
                                    (@funext Nat (fun (x : Nat) => List Ltr)
                                      (fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                            (@List.cons Ltr x (r_1 i)) j)
                                          (letters r j))
                                      (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                        (fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (r_1 j) (letters r j))
                                        i (@List.cons Ltr x (r_1 i)))
                                      fun (j : Nat) =>
                                      @dite
                                        (@Eq (List Ltr)
                                          (@ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                              (@List.cons Ltr x (r_1 i)) j)
                                            (letters r j))
                                          (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                            (fun (j : Nat) =>
                                              @ite (List Ltr)
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                (@Finset.decidableMem Nat instDecidableEqNat j
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                (r_1 j) (letters r j))
                                            i (@List.cons Ltr x (r_1 i)) j))
                                        (@Eq Nat j i) (instDecidableEqNat j i)
                                        (fun (h : @Eq Nat j i) =>
                                          @Eq.ndrec Nat i
                                            (fun (j : Nat) =>
                                              @Eq (List Ltr)
                                                (@ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                    (@List.cons Ltr x (r_1 i)) j)
                                                  (letters r j))
                                                (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                                  (fun (j : Nat) =>
                                                    @ite (List Ltr)
                                                      (@Membership.mem Nat (Finset Nat)
                                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                      (@Finset.decidableMem Nat instDecidableEqNat j
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                      (r_1 j) (letters r j))
                                                  i (@List.cons Ltr x (r_1 i)) j))
                                            (@of_eq_true
                                              (@Eq (List Ltr)
                                                (@ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                  (@Finset.decidableMem Nat instDecidableEqNat i
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                    (@List.cons Ltr x (r_1 i)) i)
                                                  (letters r i))
                                                (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                                  (fun (j : Nat) =>
                                                    @ite (List Ltr)
                                                      (@Membership.mem Nat (Finset Nat)
                                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                      (@Finset.decidableMem Nat instDecidableEqNat j
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                      (r_1 j) (letters r j))
                                                  i (@List.cons Ltr x (r_1 i)) i))
                                              (@Eq.trans Prop
                                                (@Eq (List Ltr)
                                                  (@ite (List Ltr)
                                                    (@Membership.mem Nat (Finset Nat)
                                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                    (@Finset.decidableMem Nat instDecidableEqNat i
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                    (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                      (@List.cons Ltr x (r_1 i)) i)
                                                    (letters r i))
                                                  (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                                    (fun (j : Nat) =>
                                                      @ite (List Ltr)
                                                        (@Membership.mem Nat (Finset Nat)
                                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                        (@Finset.decidableMem Nat instDecidableEqNat j
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                        (r_1 j) (letters r j))
                                                    i (@List.cons Ltr x (r_1 i)) i))
                                                (@Eq (List Ltr) (@List.cons Ltr x (r_1 i)) (@List.cons Ltr x (r_1 i))) True
                                                (@congr (List Ltr) Prop
                                                  (@Eq (List Ltr)
                                                    (@ite (List Ltr)
                                                      (@Membership.mem Nat (Finset Nat)
                                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                      (@Finset.decidableMem Nat instDecidableEqNat i
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                      (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                        (@List.cons Ltr x (r_1 i)) i)
                                                      (letters r i)))
                                                  (@Eq (List Ltr) (@List.cons Ltr x (r_1 i)))
                                                  (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                                    (fun (j : Nat) =>
                                                      @ite (List Ltr)
                                                        (@Membership.mem Nat (Finset Nat)
                                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                        (@Finset.decidableMem Nat instDecidableEqNat j
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                        (r_1 j) (letters r j))
                                                    i (@List.cons Ltr x (r_1 i)) i)
                                                  (@List.cons Ltr x (r_1 i))
                                                  (@congrArg (List Ltr) (List Ltr → Prop)
                                                    (@ite (List Ltr)
                                                      (@Membership.mem Nat (Finset Nat)
                                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                      (@Finset.decidableMem Nat instDecidableEqNat i
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                      (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                        (@List.cons Ltr x (r_1 i)) i)
                                                      (letters r i))
                                                    (@List.cons Ltr x (r_1 i)) (@Eq (List Ltr))
                                                    (@Eq.trans (List Ltr)
                                                      (@ite (List Ltr)
                                                        (@Membership.mem Nat (Finset Nat)
                                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                        (@Finset.decidableMem Nat instDecidableEqNat i
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                        (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1
                                                          i (@List.cons Ltr x (r_1 i)) i)
                                                        (letters r i))
                                                      (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                        (@List.cons Ltr x (r_1 i)) i)
                                                      (@List.cons Ltr x (r_1 i))
                                                      (@ite_cond_eq_true (List Ltr)
                                                        (@Membership.mem Nat (Finset Nat)
                                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                        (@Finset.decidableMem Nat instDecidableEqNat i
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                        (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1
                                                          i (@List.cons Ltr x (r_1 i)) i)
                                                        (letters r i)
                                                        (@eq_true
                                                          (@Membership.mem Nat (Finset Nat)
                                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                          hi))
                                                      (@Function.update_self Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                                        i (@List.cons Ltr x (r_1 i)) r_1)))
                                                  (@Function.update_self Nat (fun (a : Nat) => List Ltr) instDecidableEqNat i
                                                    (@List.cons Ltr x (r_1 i)) fun (j : Nat) =>
                                                    @ite (List Ltr)
                                                      (@Membership.mem Nat (Finset Nat)
                                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                      (@Finset.decidableMem Nat instDecidableEqNat j
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                      (r_1 j) (letters r j)))
                                                (@eq_self (List Ltr) (@List.cons Ltr x (r_1 i)))))
                                            j (@Eq.symm Nat j i h))
                                        fun (h : Not (@Eq Nat j i)) =>
                                        @of_eq_true
                                          (@Eq (List Ltr)
                                            (@ite (List Ltr)
                                              (@Membership.mem Nat (Finset Nat)
                                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                              (@Finset.decidableMem Nat instDecidableEqNat j
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                              (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                (@List.cons Ltr x (r_1 i)) j)
                                              (letters r j))
                                            (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                              (fun (j : Nat) =>
                                                @ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (r_1 j) (letters r j))
                                              i (@List.cons Ltr x (r_1 i)) j))
                                          (@Eq.trans Prop
                                            (@Eq (List Ltr)
                                              (@ite (List Ltr)
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                (@Finset.decidableMem Nat instDecidableEqNat j
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                  (@List.cons Ltr x (r_1 i)) j)
                                                (letters r j))
                                              (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                                (fun (j : Nat) =>
                                                  @ite (List Ltr)
                                                    (@Membership.mem Nat (Finset Nat)
                                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                    (@Finset.decidableMem Nat instDecidableEqNat j
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                    (r_1 j) (letters r j))
                                                i (@List.cons Ltr x (r_1 i)) j))
                                            (@Eq (List Ltr)
                                              (@ite (List Ltr)
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                (@Finset.decidableMem Nat instDecidableEqNat j
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                (r_1 j) (letters r j))
                                              (@ite (List Ltr)
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                (@Finset.decidableMem Nat instDecidableEqNat j
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                (r_1 j) (letters r j)))
                                            True
                                            (@congr (List Ltr) Prop
                                              (@Eq (List Ltr)
                                                (@ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                    (@List.cons Ltr x (r_1 i)) j)
                                                  (letters r j)))
                                              (@Eq (List Ltr)
                                                (@ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (r_1 j) (letters r j)))
                                              (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                                (fun (j : Nat) =>
                                                  @ite (List Ltr)
                                                    (@Membership.mem Nat (Finset Nat)
                                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                    (@Finset.decidableMem Nat instDecidableEqNat j
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                    (r_1 j) (letters r j))
                                                i (@List.cons Ltr x (r_1 i)) j)
                                              (@ite (List Ltr)
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                (@Finset.decidableMem Nat instDecidableEqNat j
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                (r_1 j) (letters r j))
                                              (@congrArg (List Ltr) (List Ltr → Prop)
                                                (@ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                    (@List.cons Ltr x (r_1 i)) j)
                                                  (letters r j))
                                                (@ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (r_1 j) (letters r j))
                                                (@Eq (List Ltr))
                                                (@ite_congr (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                    (@List.cons Ltr x (r_1 i)) j)
                                                  (letters r j) (r_1 j) (letters r j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (@Eq.refl Prop
                                                    (@Membership.mem Nat (Finset Nat)
                                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j))
                                                  (fun
                                                      (a :
                                                        @Membership.mem Nat (Finset Nat)
                                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j) =>
                                                    (fun (x_0 : Nat → Type) (v : x_0 i) (f : (a : Nat) → x_0 a) =>
                                                        (fun (x_0 : Nat → Type) =>
                                                            @Function.update_of_ne Nat x_0 instDecidableEqNat j i h)
                                                          x_0 v f)
                                                      (fun (a : Nat) => List Ltr) (@List.cons Ltr x (r_1 i)) r_1)
                                                  fun (a : j ∉ @List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) =>
                                                  @Eq.refl (List Ltr) (letters r j)))
                                              ((fun (x_0 : Nat → Type) (v : x_0 i) (f : (a : Nat) → x_0 a) =>
                                                  (fun (x_0 : Nat → Type) =>
                                                      @Function.update_of_ne Nat x_0 instDecidableEqNat j i h)
                                                    x_0 v f)
                                                (fun (a : Nat) => List Ltr) (@List.cons Ltr x (r_1 i)) fun (j : Nat) =>
                                                @ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (r_1 j) (letters r j)))
                                            (@eq_self (List Ltr)
                                              (@ite (List Ltr)
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                (@Finset.decidableMem Nat instDecidableEqNat j
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                (r_1 j) (letters r j)))))))
                                (@Eq.mpr
                                  (@Prog.Run Ltr Γ (@Prog.push Ltr i x)
                                    (fun (j : Nat) =>
                                      @ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                        (@Finset.decidableMem Nat instDecidableEqNat j
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                        (r_1 j) (letters r j))
                                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                    (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                      (fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (r_1 j) (letters r j))
                                      i (@List.cons Ltr x (r_1 i))))
                                  (@Prog.Run Ltr Γ (@Prog.push Ltr i x)
                                    (fun (j : Nat) =>
                                      @ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                        (@Finset.decidableMem Nat instDecidableEqNat j
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                        (r_1 j) (letters r j))
                                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                    (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                      (fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (r_1 j) (letters r j))
                                      i
                                      (@List.cons Ltr x
                                        (@ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                          (@Finset.decidableMem Nat instDecidableEqNat i
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (r_1 i) (letters r i)))))
                                  (@id
                                    (@Eq Prop
                                      (@Prog.Run Ltr Γ (@Prog.push Ltr i x)
                                        (fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (r_1 j) (letters r j))
                                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                        (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                          (fun (j : Nat) =>
                                            @ite (List Ltr)
                                              (@Membership.mem Nat (Finset Nat)
                                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                              (@Finset.decidableMem Nat instDecidableEqNat j
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                              (r_1 j) (letters r j))
                                          i (@List.cons Ltr x (r_1 i))))
                                      (@Prog.Run Ltr Γ (@Prog.push Ltr i x)
                                        (fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (r_1 j) (letters r j))
                                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                        (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                          (fun (j : Nat) =>
                                            @ite (List Ltr)
                                              (@Membership.mem Nat (Finset Nat)
                                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                              (@Finset.decidableMem Nat instDecidableEqNat j
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                              (r_1 j) (letters r j))
                                          i
                                          (@List.cons Ltr x
                                            (@ite (List Ltr)
                                              (@Membership.mem Nat (Finset Nat)
                                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                              (@Finset.decidableMem Nat instDecidableEqNat i
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                              (r_1 i) (letters r i))))))
                                    (@congrArg (List Ltr) Prop (r_1 i)
                                      (@ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                        (@Finset.decidableMem Nat instDecidableEqNat i
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                        (r_1 i) (letters r i))
                                      (fun (_a : List Ltr) =>
                                        @Prog.Run Ltr Γ (@Prog.push Ltr i x)
                                          (fun (j : Nat) =>
                                            @ite (List Ltr)
                                              (@Membership.mem Nat (Finset Nat)
                                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                              (@Finset.decidableMem Nat instDecidableEqNat j
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                              (r_1 j) (letters r j))
                                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                          (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                            (fun (j : Nat) =>
                                              @ite (List Ltr)
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                (@Finset.decidableMem Nat instDecidableEqNat j
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                (r_1 j) (letters r j))
                                            i (@List.cons Ltr x _a)))
                                      (@Eq.symm (List Ltr)
                                        (@ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                          (@Finset.decidableMem Nat instDecidableEqNat i
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (r_1 i) (letters r i))
                                        (r_1 i)
                                        (have this :=
                                          @of_eq_true
                                            (@Eq (List Ltr)
                                              (@ite (List Ltr)
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                (@Finset.decidableMem Nat instDecidableEqNat i
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                (r_1 i) (letters r i))
                                              (r_1 i))
                                            (@Eq.trans Prop
                                              (@Eq (List Ltr)
                                                (@ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                  (@Finset.decidableMem Nat instDecidableEqNat i
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (r_1 i) (letters r i))
                                                (r_1 i))
                                              (@Eq (List Ltr) (r_1 i) (r_1 i)) True
                                              (@congrFun' (List Ltr) Prop
                                                (@Eq (List Ltr)
                                                  (@ite (List Ltr)
                                                    (@Membership.mem Nat (Finset Nat)
                                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                    (@Finset.decidableMem Nat instDecidableEqNat i
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                    (r_1 i) (letters r i)))
                                                (@Eq (List Ltr) (r_1 i))
                                                (@congrArg (List Ltr) (List Ltr → Prop)
                                                  (@ite (List Ltr)
                                                    (@Membership.mem Nat (Finset Nat)
                                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                    (@Finset.decidableMem Nat instDecidableEqNat i
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                    (r_1 i) (letters r i))
                                                  (r_1 i) (@Eq (List Ltr))
                                                  (@ite_cond_eq_true (List Ltr)
                                                    (@Membership.mem Nat (Finset Nat)
                                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                    (@Finset.decidableMem Nat instDecidableEqNat i
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                    (r_1 i) (letters r i)
                                                    (@eq_true
                                                      (@Membership.mem Nat (Finset Nat)
                                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                      hi)))
                                                (r_1 i))
                                              (@eq_self (List Ltr) (r_1 i)));
                                        this))))
                                  (@Prog.Run.push Ltr Γ i x fun (j : Nat) =>
                                    @ite (List Ltr)
                                      (@Membership.mem Nat (Finset Nat)
                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                      (@Finset.decidableMem Nat instDecidableEqNat j
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                      (r_1 j) (letters r j))))
                            (fun {Γ : Scope Ltr} {i : Nat} {r_1 : Reg Ltr} (good : @Prog.Good Ltr this U Γ (@Prog.pop Ltr i))
                                (above : @Prog.Above Ltr this U Γ) =>
                              have hi := @touch Γ (@Prog.pop Ltr i) good;
                              @Eq.mpr
                                (@Prog.Run Ltr Γ (@Prog.pop Ltr i)
                                  (fun (j : Nat) =>
                                    @ite (List Ltr)
                                      (@Membership.mem Nat (Finset Nat)
                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                      (@Finset.decidableMem Nat instDecidableEqNat j
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                      (r_1 j) (letters r j))
                                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) fun (j : Nat) =>
                                  @ite (List Ltr)
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                    (@Finset.decidableMem Nat instDecidableEqNat j
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                    (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                      (@List.tail Ltr (r_1 i)) j)
                                    (letters r j))
                                (@Prog.Run Ltr Γ (@Prog.pop Ltr i)
                                  (fun (j : Nat) =>
                                    @ite (List Ltr)
                                      (@Membership.mem Nat (Finset Nat)
                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                      (@Finset.decidableMem Nat instDecidableEqNat j
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                      (r_1 j) (letters r j))
                                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                  (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                    (fun (j : Nat) =>
                                      @ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                        (@Finset.decidableMem Nat instDecidableEqNat j
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                        (r_1 j) (letters r j))
                                    i (@List.tail Ltr (r_1 i))))
                                (@id
                                  (@Eq Prop
                                    (@Prog.Run Ltr Γ (@Prog.pop Ltr i)
                                      (fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (r_1 j) (letters r j))
                                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) fun (j : Nat) =>
                                      @ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                        (@Finset.decidableMem Nat instDecidableEqNat j
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                        (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                          (@List.tail Ltr (r_1 i)) j)
                                        (letters r j))
                                    (@Prog.Run Ltr Γ (@Prog.pop Ltr i)
                                      (fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (r_1 j) (letters r j))
                                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                      (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                        (fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (r_1 j) (letters r j))
                                        i (@List.tail Ltr (r_1 i)))))
                                  (@congrArg (Reg Ltr) Prop
                                    (fun (j : Nat) =>
                                      @ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                        (@Finset.decidableMem Nat instDecidableEqNat j
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                        (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                          (@List.tail Ltr (r_1 i)) j)
                                        (letters r j))
                                    (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                      (fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (r_1 j) (letters r j))
                                      i (@List.tail Ltr (r_1 i)))
                                    (fun (_a : Reg Ltr) =>
                                      @Prog.Run Ltr Γ (@Prog.pop Ltr i)
                                        (fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (r_1 j) (letters r j))
                                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) _a)
                                    (@funext Nat (fun (x : Nat) => List Ltr)
                                      (fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                            (@List.tail Ltr (r_1 i)) j)
                                          (letters r j))
                                      (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                        (fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (r_1 j) (letters r j))
                                        i (@List.tail Ltr (r_1 i)))
                                      fun (j : Nat) =>
                                      @dite
                                        (@Eq (List Ltr)
                                          (@ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                              (@List.tail Ltr (r_1 i)) j)
                                            (letters r j))
                                          (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                            (fun (j : Nat) =>
                                              @ite (List Ltr)
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                (@Finset.decidableMem Nat instDecidableEqNat j
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                (r_1 j) (letters r j))
                                            i (@List.tail Ltr (r_1 i)) j))
                                        (@Eq Nat j i) (instDecidableEqNat j i)
                                        (fun (h : @Eq Nat j i) =>
                                          @Eq.ndrec Nat i
                                            (fun (j : Nat) =>
                                              @Eq (List Ltr)
                                                (@ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                    (@List.tail Ltr (r_1 i)) j)
                                                  (letters r j))
                                                (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                                  (fun (j : Nat) =>
                                                    @ite (List Ltr)
                                                      (@Membership.mem Nat (Finset Nat)
                                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                      (@Finset.decidableMem Nat instDecidableEqNat j
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                      (r_1 j) (letters r j))
                                                  i (@List.tail Ltr (r_1 i)) j))
                                            (@of_eq_true
                                              (@Eq (List Ltr)
                                                (@ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                  (@Finset.decidableMem Nat instDecidableEqNat i
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                    (@List.tail Ltr (r_1 i)) i)
                                                  (letters r i))
                                                (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                                  (fun (j : Nat) =>
                                                    @ite (List Ltr)
                                                      (@Membership.mem Nat (Finset Nat)
                                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                      (@Finset.decidableMem Nat instDecidableEqNat j
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                      (r_1 j) (letters r j))
                                                  i (@List.tail Ltr (r_1 i)) i))
                                              (@Eq.trans Prop
                                                (@Eq (List Ltr)
                                                  (@ite (List Ltr)
                                                    (@Membership.mem Nat (Finset Nat)
                                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                    (@Finset.decidableMem Nat instDecidableEqNat i
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                    (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                      (@List.tail Ltr (r_1 i)) i)
                                                    (letters r i))
                                                  (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                                    (fun (j : Nat) =>
                                                      @ite (List Ltr)
                                                        (@Membership.mem Nat (Finset Nat)
                                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                        (@Finset.decidableMem Nat instDecidableEqNat j
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                        (r_1 j) (letters r j))
                                                    i (@List.tail Ltr (r_1 i)) i))
                                                (@Eq (List Ltr) (@List.tail Ltr (r_1 i)) (@List.tail Ltr (r_1 i))) True
                                                (@congr (List Ltr) Prop
                                                  (@Eq (List Ltr)
                                                    (@ite (List Ltr)
                                                      (@Membership.mem Nat (Finset Nat)
                                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                      (@Finset.decidableMem Nat instDecidableEqNat i
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                      (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                        (@List.tail Ltr (r_1 i)) i)
                                                      (letters r i)))
                                                  (@Eq (List Ltr) (@List.tail Ltr (r_1 i)))
                                                  (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                                    (fun (j : Nat) =>
                                                      @ite (List Ltr)
                                                        (@Membership.mem Nat (Finset Nat)
                                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                        (@Finset.decidableMem Nat instDecidableEqNat j
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                        (r_1 j) (letters r j))
                                                    i (@List.tail Ltr (r_1 i)) i)
                                                  (@List.tail Ltr (r_1 i))
                                                  (@congrArg (List Ltr) (List Ltr → Prop)
                                                    (@ite (List Ltr)
                                                      (@Membership.mem Nat (Finset Nat)
                                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                      (@Finset.decidableMem Nat instDecidableEqNat i
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                      (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                        (@List.tail Ltr (r_1 i)) i)
                                                      (letters r i))
                                                    (@List.tail Ltr (r_1 i)) (@Eq (List Ltr))
                                                    (@Eq.trans (List Ltr)
                                                      (@ite (List Ltr)
                                                        (@Membership.mem Nat (Finset Nat)
                                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                        (@Finset.decidableMem Nat instDecidableEqNat i
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                        (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1
                                                          i (@List.tail Ltr (r_1 i)) i)
                                                        (letters r i))
                                                      (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                        (@List.tail Ltr (r_1 i)) i)
                                                      (@List.tail Ltr (r_1 i))
                                                      (@ite_cond_eq_true (List Ltr)
                                                        (@Membership.mem Nat (Finset Nat)
                                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                        (@Finset.decidableMem Nat instDecidableEqNat i
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                        (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1
                                                          i (@List.tail Ltr (r_1 i)) i)
                                                        (letters r i)
                                                        (@eq_true
                                                          (@Membership.mem Nat (Finset Nat)
                                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                          hi))
                                                      (@Function.update_self Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                                        i (@List.tail Ltr (r_1 i)) r_1)))
                                                  (@Function.update_self Nat (fun (a : Nat) => List Ltr) instDecidableEqNat i
                                                    (@List.tail Ltr (r_1 i)) fun (j : Nat) =>
                                                    @ite (List Ltr)
                                                      (@Membership.mem Nat (Finset Nat)
                                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                      (@Finset.decidableMem Nat instDecidableEqNat j
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                      (r_1 j) (letters r j)))
                                                (@eq_self (List Ltr) (@List.tail Ltr (r_1 i)))))
                                            j (@Eq.symm Nat j i h))
                                        fun (h : Not (@Eq Nat j i)) =>
                                        @of_eq_true
                                          (@Eq (List Ltr)
                                            (@ite (List Ltr)
                                              (@Membership.mem Nat (Finset Nat)
                                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                              (@Finset.decidableMem Nat instDecidableEqNat j
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                              (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                (@List.tail Ltr (r_1 i)) j)
                                              (letters r j))
                                            (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                              (fun (j : Nat) =>
                                                @ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (r_1 j) (letters r j))
                                              i (@List.tail Ltr (r_1 i)) j))
                                          (@Eq.trans Prop
                                            (@Eq (List Ltr)
                                              (@ite (List Ltr)
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                (@Finset.decidableMem Nat instDecidableEqNat j
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                  (@List.tail Ltr (r_1 i)) j)
                                                (letters r j))
                                              (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                                (fun (j : Nat) =>
                                                  @ite (List Ltr)
                                                    (@Membership.mem Nat (Finset Nat)
                                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                    (@Finset.decidableMem Nat instDecidableEqNat j
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                    (r_1 j) (letters r j))
                                                i (@List.tail Ltr (r_1 i)) j))
                                            (@Eq (List Ltr)
                                              (@ite (List Ltr)
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                (@Finset.decidableMem Nat instDecidableEqNat j
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                (r_1 j) (letters r j))
                                              (@ite (List Ltr)
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                (@Finset.decidableMem Nat instDecidableEqNat j
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                (r_1 j) (letters r j)))
                                            True
                                            (@congr (List Ltr) Prop
                                              (@Eq (List Ltr)
                                                (@ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                    (@List.tail Ltr (r_1 i)) j)
                                                  (letters r j)))
                                              (@Eq (List Ltr)
                                                (@ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (r_1 j) (letters r j)))
                                              (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                                (fun (j : Nat) =>
                                                  @ite (List Ltr)
                                                    (@Membership.mem Nat (Finset Nat)
                                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                    (@Finset.decidableMem Nat instDecidableEqNat j
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                    (r_1 j) (letters r j))
                                                i (@List.tail Ltr (r_1 i)) j)
                                              (@ite (List Ltr)
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                (@Finset.decidableMem Nat instDecidableEqNat j
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                (r_1 j) (letters r j))
                                              (@congrArg (List Ltr) (List Ltr → Prop)
                                                (@ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                    (@List.tail Ltr (r_1 i)) j)
                                                  (letters r j))
                                                (@ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (r_1 j) (letters r j))
                                                (@Eq (List Ltr))
                                                (@ite_congr (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat r_1 i
                                                    (@List.tail Ltr (r_1 i)) j)
                                                  (letters r j) (r_1 j) (letters r j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (@Eq.refl Prop
                                                    (@Membership.mem Nat (Finset Nat)
                                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j))
                                                  (fun
                                                      (a :
                                                        @Membership.mem Nat (Finset Nat)
                                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j) =>
                                                    (fun (x_0 : Nat → Type) (v : x_0 i) (f : (a : Nat) → x_0 a) =>
                                                        (fun (x_0 : Nat → Type) =>
                                                            @Function.update_of_ne Nat x_0 instDecidableEqNat j i h)
                                                          x_0 v f)
                                                      (fun (a : Nat) => List Ltr) (@List.tail Ltr (r_1 i)) r_1)
                                                  fun (a : j ∉ @List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) =>
                                                  @Eq.refl (List Ltr) (letters r j)))
                                              ((fun (x_0 : Nat → Type) (v : x_0 i) (f : (a : Nat) → x_0 a) =>
                                                  (fun (x_0 : Nat → Type) =>
                                                      @Function.update_of_ne Nat x_0 instDecidableEqNat j i h)
                                                    x_0 v f)
                                                (fun (a : Nat) => List Ltr) (@List.tail Ltr (r_1 i)) fun (j : Nat) =>
                                                @ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                  (@Finset.decidableMem Nat instDecidableEqNat j
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (r_1 j) (letters r j)))
                                            (@eq_self (List Ltr)
                                              (@ite (List Ltr)
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                (@Finset.decidableMem Nat instDecidableEqNat j
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                (r_1 j) (letters r j)))))))
                                (@Eq.mpr
                                  (@Prog.Run Ltr Γ (@Prog.pop Ltr i)
                                    (fun (j : Nat) =>
                                      @ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                        (@Finset.decidableMem Nat instDecidableEqNat j
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                        (r_1 j) (letters r j))
                                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                    (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                      (fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (r_1 j) (letters r j))
                                      i (@List.tail Ltr (r_1 i))))
                                  (@Prog.Run Ltr Γ (@Prog.pop Ltr i)
                                    (fun (j : Nat) =>
                                      @ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                        (@Finset.decidableMem Nat instDecidableEqNat j
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                        (r_1 j) (letters r j))
                                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                    (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                      (fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (r_1 j) (letters r j))
                                      i
                                      (@List.tail Ltr
                                        (@ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                          (@Finset.decidableMem Nat instDecidableEqNat i
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (r_1 i) (letters r i)))))
                                  (@id
                                    (@Eq Prop
                                      (@Prog.Run Ltr Γ (@Prog.pop Ltr i)
                                        (fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (r_1 j) (letters r j))
                                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                        (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                          (fun (j : Nat) =>
                                            @ite (List Ltr)
                                              (@Membership.mem Nat (Finset Nat)
                                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                              (@Finset.decidableMem Nat instDecidableEqNat j
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                              (r_1 j) (letters r j))
                                          i (@List.tail Ltr (r_1 i))))
                                      (@Prog.Run Ltr Γ (@Prog.pop Ltr i)
                                        (fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (r_1 j) (letters r j))
                                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                        (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                          (fun (j : Nat) =>
                                            @ite (List Ltr)
                                              (@Membership.mem Nat (Finset Nat)
                                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                              (@Finset.decidableMem Nat instDecidableEqNat j
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                              (r_1 j) (letters r j))
                                          i
                                          (@List.tail Ltr
                                            (@ite (List Ltr)
                                              (@Membership.mem Nat (Finset Nat)
                                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                              (@Finset.decidableMem Nat instDecidableEqNat i
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                              (r_1 i) (letters r i))))))
                                    (@congrArg (List Ltr) Prop (r_1 i)
                                      (@ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                        (@Finset.decidableMem Nat instDecidableEqNat i
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                        (r_1 i) (letters r i))
                                      (fun (_a : List Ltr) =>
                                        @Prog.Run Ltr Γ (@Prog.pop Ltr i)
                                          (fun (j : Nat) =>
                                            @ite (List Ltr)
                                              (@Membership.mem Nat (Finset Nat)
                                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                              (@Finset.decidableMem Nat instDecidableEqNat j
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                              (r_1 j) (letters r j))
                                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                                          (@Function.update Nat (fun (a : Nat) => List Ltr) instDecidableEqNat
                                            (fun (j : Nat) =>
                                              @ite (List Ltr)
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                                (@Finset.decidableMem Nat instDecidableEqNat j
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                (r_1 j) (letters r j))
                                            i (@List.tail Ltr _a)))
                                      (@Eq.symm (List Ltr)
                                        (@ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                          (@Finset.decidableMem Nat instDecidableEqNat i
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (r_1 i) (letters r i))
                                        (r_1 i)
                                        (have this :=
                                          @of_eq_true
                                            (@Eq (List Ltr)
                                              (@ite (List Ltr)
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                (@Finset.decidableMem Nat instDecidableEqNat i
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                (r_1 i) (letters r i))
                                              (r_1 i))
                                            (@Eq.trans Prop
                                              (@Eq (List Ltr)
                                                (@ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                  (@Finset.decidableMem Nat instDecidableEqNat i
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (r_1 i) (letters r i))
                                                (r_1 i))
                                              (@Eq (List Ltr) (r_1 i) (r_1 i)) True
                                              (@congrFun' (List Ltr) Prop
                                                (@Eq (List Ltr)
                                                  (@ite (List Ltr)
                                                    (@Membership.mem Nat (Finset Nat)
                                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                    (@Finset.decidableMem Nat instDecidableEqNat i
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                    (r_1 i) (letters r i)))
                                                (@Eq (List Ltr) (r_1 i))
                                                (@congrArg (List Ltr) (List Ltr → Prop)
                                                  (@ite (List Ltr)
                                                    (@Membership.mem Nat (Finset Nat)
                                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                    (@Finset.decidableMem Nat instDecidableEqNat i
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                    (r_1 i) (letters r i))
                                                  (r_1 i) (@Eq (List Ltr))
                                                  (@ite_cond_eq_true (List Ltr)
                                                    (@Membership.mem Nat (Finset Nat)
                                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                    (@Finset.decidableMem Nat instDecidableEqNat i
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                    (r_1 i) (letters r i)
                                                    (@eq_true
                                                      (@Membership.mem Nat (Finset Nat)
                                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                      hi)))
                                                (r_1 i))
                                              (@eq_self (List Ltr) (r_1 i)));
                                        this))))
                                  (@Prog.Run.pop Ltr Γ i fun (j : Nat) =>
                                    @ite (List Ltr)
                                      (@Membership.mem Nat (Finset Nat)
                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                      (@Finset.decidableMem Nat instDecidableEqNat j
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                      (r_1 j) (letters r j))))
                            (fun {Γ : Scope Ltr} {i : Nat} {f : Option Ltr → Prog Ltr} {r_1 : Reg Ltr} {t : Nat} {s : Reg Ltr}
                                (child : @Prog.Run Ltr Γ (f (@List.head? Ltr (r_1 i))) r_1 t s)
                                (ih :
                                  @Prog.Good Ltr this U Γ (f (@List.head? Ltr (r_1 i))) →
                                    @Prog.Above Ltr this U Γ →
                                      @Prog.Run Ltr Γ (f (@List.head? Ltr (r_1 i)))
                                        (fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (r_1 j) (letters r j))
                                        t fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (s j) (letters r j))
                                (good : @Prog.Good Ltr this U Γ (@Prog.look Ltr i f)) (above : @Prog.Above Ltr this U Γ) =>
                              have hi := @touch Γ (@Prog.look Ltr i f) good;
                              @Prog.Run.look Ltr Γ i f
                                (fun (j : Nat) =>
                                  @ite (List Ltr)
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                    (@Finset.decidableMem Nat instDecidableEqNat j
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                    (r_1 j) (letters r j))
                                t
                                (fun (j : Nat) =>
                                  @ite (List Ltr)
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                    (@Finset.decidableMem Nat instDecidableEqNat j
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                    (s j) (letters r j))
                                (@Eq.mpr
                                  (@Prog.Run Ltr Γ
                                    (f
                                      (@List.head? Ltr
                                        (@ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                          (@Finset.decidableMem Nat instDecidableEqNat i
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (r_1 i) (letters r i))))
                                    (fun (j : Nat) =>
                                      @ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                        (@Finset.decidableMem Nat instDecidableEqNat j
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                        (r_1 j) (letters r j))
                                    t fun (j : Nat) =>
                                    @ite (List Ltr)
                                      (@Membership.mem Nat (Finset Nat)
                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                      (@Finset.decidableMem Nat instDecidableEqNat j
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                      (s j) (letters r j))
                                  (@Prog.Run Ltr Γ (f (@List.head? Ltr (r_1 i)))
                                    (fun (j : Nat) =>
                                      @ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                        (@Finset.decidableMem Nat instDecidableEqNat j
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                        (r_1 j) (letters r j))
                                    t fun (j : Nat) =>
                                    @ite (List Ltr)
                                      (@Membership.mem Nat (Finset Nat)
                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                      (@Finset.decidableMem Nat instDecidableEqNat j
                                        (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                      (s j) (letters r j))
                                  (@id
                                    (@Eq Prop
                                      (@Prog.Run Ltr Γ
                                        (f
                                          (@List.head? Ltr
                                            (@ite (List Ltr)
                                              (@Membership.mem Nat (Finset Nat)
                                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                              (@Finset.decidableMem Nat instDecidableEqNat i
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                              (r_1 i) (letters r i))))
                                        (fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (r_1 j) (letters r j))
                                        t fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (s j) (letters r j))
                                      (@Prog.Run Ltr Γ (f (@List.head? Ltr (r_1 i)))
                                        (fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (r_1 j) (letters r j))
                                        t fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (s j) (letters r j)))
                                    (@congrArg (List Ltr) Prop
                                      (@ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                        (@Finset.decidableMem Nat instDecidableEqNat i
                                          (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                        (r_1 i) (letters r i))
                                      (r_1 i)
                                      (fun (_a : List Ltr) =>
                                        @Prog.Run Ltr Γ (f (@List.head? Ltr _a))
                                          (fun (j : Nat) =>
                                            @ite (List Ltr)
                                              (@Membership.mem Nat (Finset Nat)
                                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                              (@Finset.decidableMem Nat instDecidableEqNat j
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                              (r_1 j) (letters r j))
                                          t fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (s j) (letters r j))
                                      (have this :=
                                        @of_eq_true
                                          (@Eq (List Ltr)
                                            (@ite (List Ltr)
                                              (@Membership.mem Nat (Finset Nat)
                                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                              (@Finset.decidableMem Nat instDecidableEqNat i
                                                (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                              (r_1 i) (letters r i))
                                            (r_1 i))
                                          (@Eq.trans Prop
                                            (@Eq (List Ltr)
                                              (@ite (List Ltr)
                                                (@Membership.mem Nat (Finset Nat)
                                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                (@Finset.decidableMem Nat instDecidableEqNat i
                                                  (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                (r_1 i) (letters r i))
                                              (r_1 i))
                                            (@Eq (List Ltr) (r_1 i) (r_1 i)) True
                                            (@congrFun' (List Ltr) Prop
                                              (@Eq (List Ltr)
                                                (@ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                  (@Finset.decidableMem Nat instDecidableEqNat i
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (r_1 i) (letters r i)))
                                              (@Eq (List Ltr) (r_1 i))
                                              (@congrArg (List Ltr) (List Ltr → Prop)
                                                (@ite (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                  (@Finset.decidableMem Nat instDecidableEqNat i
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (r_1 i) (letters r i))
                                                (r_1 i) (@Eq (List Ltr))
                                                (@ite_cond_eq_true (List Ltr)
                                                  (@Membership.mem Nat (Finset Nat)
                                                    (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                  (@Finset.decidableMem Nat instDecidableEqNat i
                                                    (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                                  (r_1 i) (letters r i)
                                                  (@eq_true
                                                    (@Membership.mem Nat (Finset Nat)
                                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) i)
                                                    hi)))
                                              (r_1 i))
                                            (@eq_self (List Ltr) (r_1 i)));
                                      this)))
                                  (ih
                                    (fun ⦃loc : Prog.Loc Ltr⦄
                                        (hl :
                                          @Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                            (@List.instMembership (Prog.Loc Ltr))
                                            (@Prog.sites Ltr this Γ (f (@List.head? Ltr (r_1 i)))) loc) =>
                                      @good loc
                                        (@Eq.mpr
                                          (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                            (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ (@Prog.look Ltr i f))
                                            loc)
                                          (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                            (@List.instMembership (Prog.Loc Ltr))
                                            (@List.cons (Prog.Loc Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.look Ltr i f))
                                              (@List.flatMap (Option Ltr) (Prog.Loc Ltr)
                                                (fun (x : Option Ltr) => @Prog.sites Ltr this Γ (f x))
                                                (@Prog.options Ltr this)))
                                            loc)
                                          (@id
                                            (@Eq Prop
                                              (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                (@List.instMembership (Prog.Loc Ltr))
                                                (@Prog.sites Ltr this Γ (@Prog.look Ltr i f)) loc)
                                              (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                (@List.instMembership (Prog.Loc Ltr))
                                                (@List.cons (Prog.Loc Ltr)
                                                  (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.look Ltr i f))
                                                  (@List.flatMap (Option Ltr) (Prog.Loc Ltr)
                                                    (fun (x : Option Ltr) => @Prog.sites Ltr this Γ (f x))
                                                    (@Prog.options Ltr this)))
                                                loc))
                                            (@congrArg (List (Prog.Loc Ltr)) Prop (@Prog.sites Ltr this Γ (@Prog.look Ltr i f))
                                              (@List.cons (Prog.Loc Ltr)
                                                (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.look Ltr i f))
                                                (@List.flatMap (Option Ltr) (Prog.Loc Ltr)
                                                  (fun (x : Option Ltr) => @Prog.sites Ltr this Γ (f x))
                                                  (@Prog.options Ltr this)))
                                              (fun (_a : List (Prog.Loc Ltr)) =>
                                                @Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                  (@List.instMembership (Prog.Loc Ltr)) _a loc)
                                              (@Prog.sites.eq_5 Ltr this Γ i f)))
                                          (@Eq.mpr
                                            (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                              (@List.instMembership (Prog.Loc Ltr))
                                              (@List.cons (Prog.Loc Ltr)
                                                (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.look Ltr i f))
                                                (@List.flatMap (Option Ltr) (Prog.Loc Ltr)
                                                  (fun (x : Option Ltr) => @Prog.sites Ltr this Γ (f x))
                                                  (@Prog.options Ltr this)))
                                              loc)
                                            (Or
                                              (@Eq (Prog.Loc Ltr) loc (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.look Ltr i f)))
                                              (∃ (a : Option Ltr),
                                                And
                                                  (@Membership.mem (Option Ltr) (List (Option Ltr))
                                                    (@List.instMembership (Option Ltr)) (@Prog.options Ltr this) a)
                                                  (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                    (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ (f a)) loc)))
                                            (@id
                                              (@Eq Prop
                                                (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                  (@List.instMembership (Prog.Loc Ltr))
                                                  (@List.cons (Prog.Loc Ltr)
                                                    (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.look Ltr i f))
                                                    (@List.flatMap (Option Ltr) (Prog.Loc Ltr)
                                                      (fun (x : Option Ltr) => @Prog.sites Ltr this Γ (f x))
                                                      (@Prog.options Ltr this)))
                                                  loc)
                                                (Or
                                                  (@Eq (Prog.Loc Ltr) loc
                                                    (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.look Ltr i f)))
                                                  (∃ (a : Option Ltr),
                                                    And
                                                      (@Membership.mem (Option Ltr) (List (Option Ltr))
                                                        (@List.instMembership (Option Ltr)) (@Prog.options Ltr this) a)
                                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                        (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ (f a))
                                                        loc))))
                                              (@Eq.trans Prop
                                                (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                  (@List.instMembership (Prog.Loc Ltr))
                                                  (@List.cons (Prog.Loc Ltr)
                                                    (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.look Ltr i f))
                                                    (@List.flatMap (Option Ltr) (Prog.Loc Ltr)
                                                      (fun (x : Option Ltr) => @Prog.sites Ltr this Γ (f x))
                                                      (@Prog.options Ltr this)))
                                                  loc)
                                                (Or
                                                  (@Eq (Prog.Loc Ltr) loc
                                                    (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.look Ltr i f)))
                                                  (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                    (@List.instMembership (Prog.Loc Ltr))
                                                    (@List.flatMap (Option Ltr) (Prog.Loc Ltr)
                                                      (fun (x : Option Ltr) => @Prog.sites Ltr this Γ (f x))
                                                      (@Prog.options Ltr this))
                                                    loc))
                                                (Or
                                                  (@Eq (Prog.Loc Ltr) loc
                                                    (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.look Ltr i f)))
                                                  (∃ (a : Option Ltr),
                                                    And
                                                      (@Membership.mem (Option Ltr) (List (Option Ltr))
                                                        (@List.instMembership (Option Ltr)) (@Prog.options Ltr this) a)
                                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                        (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ (f a))
                                                        loc)))
                                                (@propext
                                                  (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                    (@List.instMembership (Prog.Loc Ltr))
                                                    (@List.cons (Prog.Loc Ltr)
                                                      (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.look Ltr i f))
                                                      (@List.flatMap (Option Ltr) (Prog.Loc Ltr)
                                                        (fun (x : Option Ltr) => @Prog.sites Ltr this Γ (f x))
                                                        (@Prog.options Ltr this)))
                                                    loc)
                                                  (Or
                                                    (@Eq (Prog.Loc Ltr) loc
                                                      (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.look Ltr i f)))
                                                    (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                      (@List.instMembership (Prog.Loc Ltr))
                                                      (@List.flatMap (Option Ltr) (Prog.Loc Ltr)
                                                        (fun (x : Option Ltr) => @Prog.sites Ltr this Γ (f x))
                                                        (@Prog.options Ltr this))
                                                      loc))
                                                  (@List.mem_cons (Prog.Loc Ltr)
                                                    (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.look Ltr i f))
                                                    (@List.flatMap (Option Ltr) (Prog.Loc Ltr)
                                                      (fun (x : Option Ltr) => @Prog.sites Ltr this Γ (f x))
                                                      (@Prog.options Ltr this))
                                                    loc))
                                                (@congrArg Prop Prop
                                                  (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                    (@List.instMembership (Prog.Loc Ltr))
                                                    (@List.flatMap (Option Ltr) (Prog.Loc Ltr)
                                                      (fun (x : Option Ltr) => @Prog.sites Ltr this Γ (f x))
                                                      (@Prog.options Ltr this))
                                                    loc)
                                                  (∃ (a : Option Ltr),
                                                    And
                                                      (@Membership.mem (Option Ltr) (List (Option Ltr))
                                                        (@List.instMembership (Option Ltr)) (@Prog.options Ltr this) a)
                                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                        (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ (f a))
                                                        loc))
                                                  (Or
                                                    (@Eq (Prog.Loc Ltr) loc
                                                      (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.look Ltr i f))))
                                                  (@propext
                                                    (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                      (@List.instMembership (Prog.Loc Ltr))
                                                      (@List.flatMap (Option Ltr) (Prog.Loc Ltr)
                                                        (fun (x : Option Ltr) => @Prog.sites Ltr this Γ (f x))
                                                        (@Prog.options Ltr this))
                                                      loc)
                                                    (∃ (a : Option Ltr),
                                                      And
                                                        (@Membership.mem (Option Ltr) (List (Option Ltr))
                                                          (@List.instMembership (Option Ltr)) (@Prog.options Ltr this) a)
                                                        (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                          (@List.instMembership (Prog.Loc Ltr))
                                                          ((fun (x : Option Ltr) => @Prog.sites Ltr this Γ (f x)) a) loc))
                                                    (@List.mem_flatMap (Option Ltr) (Prog.Loc Ltr)
                                                      (fun (x : Option Ltr) => @Prog.sites Ltr this Γ (f x)) loc
                                                      (@Prog.options Ltr this))))))
                                            (@Or.inr
                                              (@Eq (Prog.Loc Ltr) loc (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.look Ltr i f)))
                                              (∃ (a : Option Ltr),
                                                And
                                                  (@Membership.mem (Option Ltr) (List (Option Ltr))
                                                    (@List.instMembership (Option Ltr)) (@Prog.options Ltr this) a)
                                                  (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                    (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ (f a)) loc))
                                              (@Exists.intro (Option Ltr)
                                                (fun (a : Option Ltr) =>
                                                  And
                                                    (@Membership.mem (Option Ltr) (List (Option Ltr))
                                                      (@List.instMembership (Option Ltr)) (@Prog.options Ltr this) a)
                                                    (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                      (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ (f a)) loc))
                                                (@List.head? Ltr (r_1 i))
                                                (@And.intro
                                                  (@Membership.mem (Option Ltr) (List (Option Ltr))
                                                    (@List.instMembership (Option Ltr)) (@Prog.options Ltr this)
                                                    (@List.head? Ltr (r_1 i)))
                                                  (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                    (@List.instMembership (Prog.Loc Ltr))
                                                    (@Prog.sites Ltr this Γ (f (@List.head? Ltr (r_1 i)))) loc)
                                                  (@Prog.mem_options Ltr this (@List.head? Ltr (r_1 i))) hl))))))
                                    above)))
                            (fun {Γ : Scope Ltr} {c d : Prog Ltr} {r_1 : Reg Ltr} {n : Nat} {s : Reg Ltr} {m : Nat}
                                {t : Reg Ltr} (left : @Prog.Run Ltr Γ c r_1 n s) (right : @Prog.Run Ltr Γ d s m t)
                                (ih :
                                  @Prog.Good Ltr this U Γ c →
                                    @Prog.Above Ltr this U Γ →
                                      @Prog.Run Ltr Γ c
                                        (fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (r_1 j) (letters r j))
                                        n fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (s j) (letters r j))
                                (jh :
                                  @Prog.Good Ltr this U Γ d →
                                    @Prog.Above Ltr this U Γ →
                                      @Prog.Run Ltr Γ d
                                        (fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (s j) (letters r j))
                                        m fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (t j) (letters r j))
                                (good : @Prog.Good Ltr this U Γ (@Prog.join Ltr c d)) (above : @Prog.Above Ltr this U Γ) =>
                              @Prog.Run.join Ltr Γ c d
                                (fun (j : Nat) =>
                                  @ite (List Ltr)
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                    (@Finset.decidableMem Nat instDecidableEqNat j
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                    (r_1 j) (letters r j))
                                n
                                (fun (j : Nat) =>
                                  @ite (List Ltr)
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                    (@Finset.decidableMem Nat instDecidableEqNat j
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                    (s j) (letters r j))
                                m
                                (fun (j : Nat) =>
                                  @ite (List Ltr)
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                    (@Finset.decidableMem Nat instDecidableEqNat j
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                    (t j) (letters r j))
                                (ih
                                  (fun ⦃loc : Prog.Loc Ltr⦄
                                      (hl :
                                        @Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                          (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ c) loc) =>
                                    @good loc
                                      (@Eq.mpr
                                        (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                          (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ (@Prog.join Ltr c d))
                                          loc)
                                        (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                          (@List.instMembership (Prog.Loc Ltr))
                                          (@List.cons (Prog.Loc Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d))
                                            (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                              (@instHAppendOfAppend (List (Prog.Loc Ltr)) (@List.instAppend (Prog.Loc Ltr)))
                                              (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d)))
                                          loc)
                                        (@id
                                          (@Eq Prop
                                            (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                              (@List.instMembership (Prog.Loc Ltr))
                                              (@Prog.sites Ltr this Γ (@Prog.join Ltr c d)) loc)
                                            (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                              (@List.instMembership (Prog.Loc Ltr))
                                              (@List.cons (Prog.Loc Ltr)
                                                (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d))
                                                (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                  (List (Prog.Loc Ltr))
                                                  (@instHAppendOfAppend (List (Prog.Loc Ltr)) (@List.instAppend (Prog.Loc Ltr)))
                                                  (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d)))
                                              loc))
                                          (@congrArg (List (Prog.Loc Ltr)) Prop (@Prog.sites Ltr this Γ (@Prog.join Ltr c d))
                                            (@List.cons (Prog.Loc Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d))
                                              (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                (List (Prog.Loc Ltr))
                                                (@instHAppendOfAppend (List (Prog.Loc Ltr)) (@List.instAppend (Prog.Loc Ltr)))
                                                (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d)))
                                            (fun (_a : List (Prog.Loc Ltr)) =>
                                              @Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                (@List.instMembership (Prog.Loc Ltr)) _a loc)
                                            (@Prog.sites.eq_6 Ltr this Γ c d)))
                                        (@of_eq_true
                                          (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                            (@List.instMembership (Prog.Loc Ltr))
                                            (@List.cons (Prog.Loc Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d))
                                              (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                (List (Prog.Loc Ltr))
                                                (@instHAppendOfAppend (List (Prog.Loc Ltr)) (@List.instAppend (Prog.Loc Ltr)))
                                                (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d)))
                                            loc)
                                          (@Eq.trans Prop
                                            (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                              (@List.instMembership (Prog.Loc Ltr))
                                              (@List.cons (Prog.Loc Ltr)
                                                (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d))
                                                (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                  (List (Prog.Loc Ltr))
                                                  (@instHAppendOfAppend (List (Prog.Loc Ltr)) (@List.instAppend (Prog.Loc Ltr)))
                                                  (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d)))
                                              loc)
                                            (Or
                                              (@Eq (Prog.Loc Ltr) loc (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d)))
                                              (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                (@List.instMembership (Prog.Loc Ltr))
                                                (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                  (List (Prog.Loc Ltr))
                                                  (@instHAppendOfAppend (List (Prog.Loc Ltr)) (@List.instAppend (Prog.Loc Ltr)))
                                                  (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d))
                                                loc))
                                            True
                                            (@propext
                                              (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                (@List.instMembership (Prog.Loc Ltr))
                                                (@List.cons (Prog.Loc Ltr)
                                                  (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d))
                                                  (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                    (List (Prog.Loc Ltr))
                                                    (@instHAppendOfAppend (List (Prog.Loc Ltr))
                                                      (@List.instAppend (Prog.Loc Ltr)))
                                                    (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d)))
                                                loc)
                                              (Or
                                                (@Eq (Prog.Loc Ltr) loc
                                                  (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d)))
                                                (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                  (@List.instMembership (Prog.Loc Ltr))
                                                  (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                    (List (Prog.Loc Ltr))
                                                    (@instHAppendOfAppend (List (Prog.Loc Ltr))
                                                      (@List.instAppend (Prog.Loc Ltr)))
                                                    (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d))
                                                  loc))
                                              (@List.mem_cons (Prog.Loc Ltr)
                                                (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d))
                                                (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                  (List (Prog.Loc Ltr))
                                                  (@instHAppendOfAppend (List (Prog.Loc Ltr)) (@List.instAppend (Prog.Loc Ltr)))
                                                  (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d))
                                                loc))
                                            (@Eq.trans Prop
                                              (Or
                                                (@Eq (Prog.Loc Ltr) loc
                                                  (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d)))
                                                (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                  (@List.instMembership (Prog.Loc Ltr))
                                                  (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                    (List (Prog.Loc Ltr))
                                                    (@instHAppendOfAppend (List (Prog.Loc Ltr))
                                                      (@List.instAppend (Prog.Loc Ltr)))
                                                    (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d))
                                                  loc))
                                              (Or
                                                (@Eq (Prog.Loc Ltr) loc
                                                  (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d)))
                                                True)
                                              True
                                              (@congrArg Prop Prop
                                                (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                  (@List.instMembership (Prog.Loc Ltr))
                                                  (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                    (List (Prog.Loc Ltr))
                                                    (@instHAppendOfAppend (List (Prog.Loc Ltr))
                                                      (@List.instAppend (Prog.Loc Ltr)))
                                                    (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d))
                                                  loc)
                                                True
                                                (Or
                                                  (@Eq (Prog.Loc Ltr) loc
                                                    (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d))))
                                                (@Eq.trans Prop
                                                  (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                    (@List.instMembership (Prog.Loc Ltr))
                                                    (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                      (List (Prog.Loc Ltr))
                                                      (@instHAppendOfAppend (List (Prog.Loc Ltr))
                                                        (@List.instAppend (Prog.Loc Ltr)))
                                                      (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d))
                                                    loc)
                                                  (Or
                                                    (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                      (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ c) loc)
                                                    (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                      (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ d) loc))
                                                  True
                                                  (@propext
                                                    (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                      (@List.instMembership (Prog.Loc Ltr))
                                                      (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                        (List (Prog.Loc Ltr))
                                                        (@instHAppendOfAppend (List (Prog.Loc Ltr))
                                                          (@List.instAppend (Prog.Loc Ltr)))
                                                        (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d))
                                                      loc)
                                                    (Or
                                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                        (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ c) loc)
                                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                        (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ d) loc))
                                                    (@List.mem_append (Prog.Loc Ltr) loc (@Prog.sites Ltr this Γ c)
                                                      (@Prog.sites Ltr this Γ d)))
                                                  (@Eq.trans Prop
                                                    (Or
                                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                        (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ c) loc)
                                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                        (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ d) loc))
                                                    (Or True
                                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                        (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ d) loc))
                                                    True
                                                    (@congrFun' Prop Prop
                                                      (Or
                                                        (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                          (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ c) loc))
                                                      (Or True)
                                                      (@congrArg Prop (Prop → Prop)
                                                        (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                          (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ c) loc)
                                                        True Or
                                                        (@eq_true
                                                          (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                            (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ c)
                                                            loc)
                                                          hl))
                                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                        (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ d) loc))
                                                    (true_or
                                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                        (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ d)
                                                        loc)))))
                                              (or_true
                                                (@Eq (Prog.Loc Ltr) loc
                                                  (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d)))))))))
                                  above)
                                (jh
                                  (fun ⦃loc : Prog.Loc Ltr⦄
                                      (hl :
                                        @Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                          (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ d) loc) =>
                                    @good loc
                                      (@Eq.mpr
                                        (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                          (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ (@Prog.join Ltr c d))
                                          loc)
                                        (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                          (@List.instMembership (Prog.Loc Ltr))
                                          (@List.cons (Prog.Loc Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d))
                                            (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                              (@instHAppendOfAppend (List (Prog.Loc Ltr)) (@List.instAppend (Prog.Loc Ltr)))
                                              (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d)))
                                          loc)
                                        (@id
                                          (@Eq Prop
                                            (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                              (@List.instMembership (Prog.Loc Ltr))
                                              (@Prog.sites Ltr this Γ (@Prog.join Ltr c d)) loc)
                                            (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                              (@List.instMembership (Prog.Loc Ltr))
                                              (@List.cons (Prog.Loc Ltr)
                                                (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d))
                                                (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                  (List (Prog.Loc Ltr))
                                                  (@instHAppendOfAppend (List (Prog.Loc Ltr)) (@List.instAppend (Prog.Loc Ltr)))
                                                  (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d)))
                                              loc))
                                          (@congrArg (List (Prog.Loc Ltr)) Prop (@Prog.sites Ltr this Γ (@Prog.join Ltr c d))
                                            (@List.cons (Prog.Loc Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d))
                                              (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                (List (Prog.Loc Ltr))
                                                (@instHAppendOfAppend (List (Prog.Loc Ltr)) (@List.instAppend (Prog.Loc Ltr)))
                                                (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d)))
                                            (fun (_a : List (Prog.Loc Ltr)) =>
                                              @Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                (@List.instMembership (Prog.Loc Ltr)) _a loc)
                                            (@Prog.sites.eq_6 Ltr this Γ c d)))
                                        (@of_eq_true
                                          (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                            (@List.instMembership (Prog.Loc Ltr))
                                            (@List.cons (Prog.Loc Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d))
                                              (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                (List (Prog.Loc Ltr))
                                                (@instHAppendOfAppend (List (Prog.Loc Ltr)) (@List.instAppend (Prog.Loc Ltr)))
                                                (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d)))
                                            loc)
                                          (@Eq.trans Prop
                                            (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                              (@List.instMembership (Prog.Loc Ltr))
                                              (@List.cons (Prog.Loc Ltr)
                                                (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d))
                                                (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                  (List (Prog.Loc Ltr))
                                                  (@instHAppendOfAppend (List (Prog.Loc Ltr)) (@List.instAppend (Prog.Loc Ltr)))
                                                  (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d)))
                                              loc)
                                            (Or
                                              (@Eq (Prog.Loc Ltr) loc (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d)))
                                              (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                (@List.instMembership (Prog.Loc Ltr))
                                                (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                  (List (Prog.Loc Ltr))
                                                  (@instHAppendOfAppend (List (Prog.Loc Ltr)) (@List.instAppend (Prog.Loc Ltr)))
                                                  (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d))
                                                loc))
                                            True
                                            (@propext
                                              (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                (@List.instMembership (Prog.Loc Ltr))
                                                (@List.cons (Prog.Loc Ltr)
                                                  (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d))
                                                  (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                    (List (Prog.Loc Ltr))
                                                    (@instHAppendOfAppend (List (Prog.Loc Ltr))
                                                      (@List.instAppend (Prog.Loc Ltr)))
                                                    (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d)))
                                                loc)
                                              (Or
                                                (@Eq (Prog.Loc Ltr) loc
                                                  (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d)))
                                                (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                  (@List.instMembership (Prog.Loc Ltr))
                                                  (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                    (List (Prog.Loc Ltr))
                                                    (@instHAppendOfAppend (List (Prog.Loc Ltr))
                                                      (@List.instAppend (Prog.Loc Ltr)))
                                                    (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d))
                                                  loc))
                                              (@List.mem_cons (Prog.Loc Ltr)
                                                (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d))
                                                (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                  (List (Prog.Loc Ltr))
                                                  (@instHAppendOfAppend (List (Prog.Loc Ltr)) (@List.instAppend (Prog.Loc Ltr)))
                                                  (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d))
                                                loc))
                                            (@Eq.trans Prop
                                              (Or
                                                (@Eq (Prog.Loc Ltr) loc
                                                  (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d)))
                                                (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                  (@List.instMembership (Prog.Loc Ltr))
                                                  (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                    (List (Prog.Loc Ltr))
                                                    (@instHAppendOfAppend (List (Prog.Loc Ltr))
                                                      (@List.instAppend (Prog.Loc Ltr)))
                                                    (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d))
                                                  loc))
                                              (Or
                                                (@Eq (Prog.Loc Ltr) loc
                                                  (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d)))
                                                True)
                                              True
                                              (@congrArg Prop Prop
                                                (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                  (@List.instMembership (Prog.Loc Ltr))
                                                  (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                    (List (Prog.Loc Ltr))
                                                    (@instHAppendOfAppend (List (Prog.Loc Ltr))
                                                      (@List.instAppend (Prog.Loc Ltr)))
                                                    (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d))
                                                  loc)
                                                True
                                                (Or
                                                  (@Eq (Prog.Loc Ltr) loc
                                                    (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d))))
                                                (@Eq.trans Prop
                                                  (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                    (@List.instMembership (Prog.Loc Ltr))
                                                    (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                      (List (Prog.Loc Ltr))
                                                      (@instHAppendOfAppend (List (Prog.Loc Ltr))
                                                        (@List.instAppend (Prog.Loc Ltr)))
                                                      (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d))
                                                    loc)
                                                  (Or
                                                    (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                      (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ c) loc)
                                                    (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                      (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ d) loc))
                                                  True
                                                  (@propext
                                                    (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                      (@List.instMembership (Prog.Loc Ltr))
                                                      (@HAppend.hAppend (List (Prog.Loc Ltr)) (List (Prog.Loc Ltr))
                                                        (List (Prog.Loc Ltr))
                                                        (@instHAppendOfAppend (List (Prog.Loc Ltr))
                                                          (@List.instAppend (Prog.Loc Ltr)))
                                                        (@Prog.sites Ltr this Γ c) (@Prog.sites Ltr this Γ d))
                                                      loc)
                                                    (Or
                                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                        (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ c) loc)
                                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                        (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ d) loc))
                                                    (@List.mem_append (Prog.Loc Ltr) loc (@Prog.sites Ltr this Γ c)
                                                      (@Prog.sites Ltr this Γ d)))
                                                  (@Eq.trans Prop
                                                    (Or
                                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                        (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ c) loc)
                                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                        (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ d) loc))
                                                    (Or
                                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                        (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ c) loc)
                                                      True)
                                                    True
                                                    (@congrArg Prop Prop
                                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                        (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ d) loc)
                                                      True
                                                      (Or
                                                        (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                          (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ c) loc))
                                                      (@eq_true
                                                        (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                          (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ d) loc)
                                                        hl))
                                                    (or_true
                                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                        (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ c)
                                                        loc)))))
                                              (or_true
                                                (@Eq (Prog.Loc Ltr) loc
                                                  (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.join Ltr c d)))))))))
                                  above))
                            (fun {Γ : List (Prog Ltr)} {c : Prog Ltr} {r_1 : Reg Ltr} {n : Nat} {s : Reg Ltr}
                                (child : @Prog.Run Ltr (@List.cons (Prog Ltr) c Γ) c r_1 n s)
                                (ih :
                                  @Prog.Good Ltr this U (@List.cons (Prog Ltr) c Γ) c →
                                    @Prog.Above Ltr this U (@List.cons (Prog Ltr) c Γ) →
                                      @Prog.Run Ltr (@List.cons (Prog Ltr) c Γ) c
                                        (fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (r_1 j) (letters r j))
                                        n fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (s j) (letters r j))
                                (good : @Prog.Good Ltr this U Γ (@Prog.tie Ltr c)) (above : @Prog.Above Ltr this U Γ) =>
                              have hc :=
                                fun ⦃loc : Prog.Loc Ltr⦄
                                  (hl :
                                    @Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr)) (@List.instMembership (Prog.Loc Ltr))
                                      (@Prog.sites Ltr this (@List.cons (Prog Ltr) c Γ) c) loc) =>
                                @good loc
                                  (@Eq.mpr
                                    (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr)) (@List.instMembership (Prog.Loc Ltr))
                                      (@Prog.sites Ltr this Γ (@Prog.tie Ltr c)) loc)
                                    (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr)) (@List.instMembership (Prog.Loc Ltr))
                                      (@List.cons (Prog.Loc Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.tie Ltr c))
                                        (@Prog.sites Ltr this (@List.cons (Prog Ltr) c Γ) c))
                                      loc)
                                    (@id
                                      (@Eq Prop
                                        (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                          (@List.instMembership (Prog.Loc Ltr)) (@Prog.sites Ltr this Γ (@Prog.tie Ltr c)) loc)
                                        (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                          (@List.instMembership (Prog.Loc Ltr))
                                          (@List.cons (Prog.Loc Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.tie Ltr c))
                                            (@Prog.sites Ltr this (@List.cons (Prog Ltr) c Γ) c))
                                          loc))
                                      (@congrArg (List (Prog.Loc Ltr)) Prop (@Prog.sites Ltr this Γ (@Prog.tie Ltr c))
                                        (@List.cons (Prog.Loc Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.tie Ltr c))
                                          (@Prog.sites Ltr this (@List.cons (Prog Ltr) c Γ) c))
                                        (fun (_a : List (Prog.Loc Ltr)) =>
                                          @Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                            (@List.instMembership (Prog.Loc Ltr)) _a loc)
                                        (@Prog.sites.eq_7 Ltr this Γ c)))
                                    (@of_eq_true
                                      (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                        (@List.instMembership (Prog.Loc Ltr))
                                        (@List.cons (Prog.Loc Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.tie Ltr c))
                                          (@Prog.sites Ltr this (@List.cons (Prog Ltr) c Γ) c))
                                        loc)
                                      (@Eq.trans Prop
                                        (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                          (@List.instMembership (Prog.Loc Ltr))
                                          (@List.cons (Prog.Loc Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.tie Ltr c))
                                            (@Prog.sites Ltr this (@List.cons (Prog Ltr) c Γ) c))
                                          loc)
                                        (Or (@Eq (Prog.Loc Ltr) loc (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.tie Ltr c)))
                                          (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                            (@List.instMembership (Prog.Loc Ltr))
                                            (@Prog.sites Ltr this (@List.cons (Prog Ltr) c Γ) c) loc))
                                        True
                                        (@propext
                                          (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                            (@List.instMembership (Prog.Loc Ltr))
                                            (@List.cons (Prog.Loc Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.tie Ltr c))
                                              (@Prog.sites Ltr this (@List.cons (Prog Ltr) c Γ) c))
                                            loc)
                                          (Or (@Eq (Prog.Loc Ltr) loc (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.tie Ltr c)))
                                            (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                              (@List.instMembership (Prog.Loc Ltr))
                                              (@Prog.sites Ltr this (@List.cons (Prog Ltr) c Γ) c) loc))
                                          (@List.mem_cons (Prog.Loc Ltr) (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.tie Ltr c))
                                            (@Prog.sites Ltr this (@List.cons (Prog Ltr) c Γ) c) loc))
                                        (@Eq.trans Prop
                                          (Or (@Eq (Prog.Loc Ltr) loc (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.tie Ltr c)))
                                            (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                              (@List.instMembership (Prog.Loc Ltr))
                                              (@Prog.sites Ltr this (@List.cons (Prog Ltr) c Γ) c) loc))
                                          (Or (@Eq (Prog.Loc Ltr) loc (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.tie Ltr c)))
                                            True)
                                          True
                                          (@congrArg Prop Prop
                                            (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                              (@List.instMembership (Prog.Loc Ltr))
                                              (@Prog.sites Ltr this (@List.cons (Prog Ltr) c Γ) c) loc)
                                            True
                                            (Or (@Eq (Prog.Loc Ltr) loc (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.tie Ltr c))))
                                            (@eq_true
                                              (@Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr))
                                                (@List.instMembership (Prog.Loc Ltr))
                                                (@Prog.sites Ltr this (@List.cons (Prog Ltr) c Γ) c) loc)
                                              hl))
                                          (or_true
                                            (@Eq (Prog.Loc Ltr) loc (@Prod.mk (Scope Ltr) (Prog Ltr) Γ (@Prog.tie Ltr c))))))));
                              @Prog.Run.tie Ltr Γ c
                                (fun (j : Nat) =>
                                  @ite (List Ltr)
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                    (@Finset.decidableMem Nat instDecidableEqNat j
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                    (r_1 j) (letters r j))
                                n
                                (fun (j : Nat) =>
                                  @ite (List Ltr)
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                    (@Finset.decidableMem Nat instDecidableEqNat j
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                    (s j) (letters r j))
                                (ih hc
                                  fun (i : Nat) (a : Prog Ltr)
                                    (hi :
                                      @Eq (Option (Prog Ltr))
                                        (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                          (fun (as : List (Prog Ltr)) (i : Nat) =>
                                            @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                          (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.cons (Prog Ltr) c Γ) i)
                                        (@some (Prog Ltr) a)) =>
                                  @Nat.casesAuxOn
                                    (fun (a_1 : Nat) =>
                                      @Eq Nat i a_1 →
                                        @Prog.Good Ltr this U (@List.drop (Prog Ltr) i (@List.cons (Prog Ltr) c Γ)) a)
                                    i
                                    (fun (h : @Eq Nat i (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) =>
                                      @Eq.ndrec Nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                        (fun (i : Nat) =>
                                          @Eq (Option (Prog Ltr))
                                              (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                                (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                  @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                                (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.cons (Prog Ltr) c Γ) i)
                                              (@some (Prog Ltr) a) →
                                            @Prog.Good Ltr this U (@List.drop (Prog Ltr) i (@List.cons (Prog Ltr) c Γ)) a)
                                        (fun
                                            (hi :
                                              @Eq (Option (Prog Ltr))
                                                (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                                  (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                    @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                                  (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.cons (Prog Ltr) c Γ)
                                                  (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                                (@some (Prog Ltr) a)) =>
                                          have this_1 :=
                                            @Eq.mp
                                              (@Eq (Option (Prog Ltr))
                                                (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                                  (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                    @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                                  (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.cons (Prog Ltr) c Γ)
                                                  (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                                (@some (Prog Ltr) a))
                                              (@Eq (Prog Ltr) c a)
                                              (@Eq.trans Prop
                                                (@Eq (Option (Prog Ltr))
                                                  (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                                    (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                      @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                                    (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.cons (Prog Ltr) c Γ)
                                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                                  (@some (Prog Ltr) a))
                                                (@Eq (Option (Prog Ltr)) (@some (Prog Ltr) c) (@some (Prog Ltr) a))
                                                (@Eq (Prog Ltr) c a)
                                                (@congrFun' (Option (Prog Ltr)) Prop
                                                  (@Eq (Option (Prog Ltr))
                                                    (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                                      (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                        @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                                      (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.cons (Prog Ltr) c Γ)
                                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                                  (@Eq (Option (Prog Ltr)) (@some (Prog Ltr) c))
                                                  (@congrArg (Option (Prog Ltr)) (Option (Prog Ltr) → Prop)
                                                    (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                                      (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                        @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                                      (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.cons (Prog Ltr) c Γ)
                                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                                    (@some (Prog Ltr) c) (@Eq (Option (Prog Ltr)))
                                                    (@getElem?_pos (Scope Ltr) Nat (Prog Ltr)
                                                      (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                        @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                                      (@List.instGetElem?NatLtLength (Prog Ltr))
                                                      (@List.instLawfulGetElemNatLtLength (Prog Ltr))
                                                      (@List.cons (Prog Ltr) c Γ)
                                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                                      (@of_eq_true
                                                        (@LT.lt Nat instLTNat
                                                          (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                                          (@HAdd.hAdd Nat Nat Nat
                                                            (@instHAdd Nat
                                                              (@AddZero.toAdd Nat
                                                                (@AddZeroClass.toAddZero Nat
                                                                  (@AddMonoid.toAddZeroClass Nat Nat.instAddMonoid))))
                                                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                                              (@List.length (Prog Ltr) Γ)
                                                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                                                            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                                        (@Eq.trans Prop
                                                          (@LT.lt Nat instLTNat
                                                            (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                                            (@HAdd.hAdd Nat Nat Nat
                                                              (@instHAdd Nat
                                                                (@AddZero.toAdd Nat
                                                                  (@AddZeroClass.toAddZero Nat
                                                                    (@AddMonoid.toAddZeroClass Nat Nat.instAddMonoid))))
                                                              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                                                (@List.length (Prog Ltr) Γ)
                                                                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                                                              (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                                          (@LT.lt Nat instLTNat
                                                            (@OfNat.ofNat Nat (nat_lit 0)
                                                              (@Zero.toOfNat0 Nat
                                                                (@AddZero.toZero Nat
                                                                  (@AddZeroClass.toAddZero Nat
                                                                    (@AddMonoid.toAddZeroClass Nat Nat.instAddMonoid)))))
                                                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                                              (@List.length (Prog Ltr) Γ)
                                                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                                                          True
                                                          (@propext
                                                            (@LT.lt Nat instLTNat
                                                              (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                                              (@HAdd.hAdd Nat Nat Nat
                                                                (@instHAdd Nat
                                                                  (@AddZero.toAdd Nat
                                                                    (@AddZeroClass.toAddZero Nat
                                                                      (@AddMonoid.toAddZeroClass Nat Nat.instAddMonoid))))
                                                                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                                                  (@List.length (Prog Ltr) Γ)
                                                                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                                                                (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))
                                                            (@LT.lt Nat instLTNat
                                                              (@OfNat.ofNat Nat (nat_lit 0)
                                                                (@Zero.toOfNat0 Nat
                                                                  (@AddZero.toZero Nat
                                                                    (@AddZeroClass.toAddZero Nat
                                                                      (@AddMonoid.toAddZeroClass Nat Nat.instAddMonoid)))))
                                                              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                                                (@List.length (Prog Ltr) Γ)
                                                                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                                                            (@lt_add_iff_pos_left Nat
                                                              (@AddMonoid.toAddZeroClass Nat Nat.instAddMonoid) instLTNat
                                                              (@IsRightCancelAdd.addRightStrictMono_of_addRightMono Nat
                                                                (@AddZero.toAdd Nat
                                                                  (@AddZeroClass.toAddZero Nat
                                                                    (@AddMonoid.toAddZeroClass Nat Nat.instAddMonoid)))
                                                                (@instIsRightCancelAddOfAddRightReflectLE Nat
                                                                  (@AddZero.toAdd Nat
                                                                    (@AddZeroClass.toAddZero Nat
                                                                      (@AddMonoid.toAddZeroClass Nat Nat.instAddMonoid)))
                                                                  Nat.instPartialOrder
                                                                  (@addRightReflectLE_of_addLeftReflectLE Nat
                                                                    Nat.instAddCommSemigroup
                                                                    (@Preorder.toLE Nat
                                                                      (@PartialOrder.toPreorder Nat Nat.instPartialOrder))
                                                                    (@IsLeftCancelAdd.addLeftReflectLE_of_addLeftReflectLT Nat
                                                                      (@AddCommMagma.toAdd Nat
                                                                        (@AddCommSemigroup.toAddCommMagma Nat
                                                                          Nat.instAddCommSemigroup))
                                                                      (@AddLeftCancelSemigroup.toIsLeftCancelAdd Nat
                                                                        (@AddLeftCancelMonoid.toAddLeftCancelSemigroup Nat
                                                                          (@AddCancelCommMonoid.toAddLeftCancelMonoid Nat
                                                                            Nat.instAddCancelCommMonoid)))
                                                                      Nat.instPartialOrder
                                                                      (@contravariant_lt_of_covariant_le Nat
                                                                        (fun (x1 x2 : Nat) =>
                                                                          @HAdd.hAdd Nat Nat Nat
                                                                            (@instHAdd Nat
                                                                              (@AddCommMagma.toAdd Nat
                                                                                (@AddCommSemigroup.toAddCommMagma Nat
                                                                                  Nat.instAddCommSemigroup)))
                                                                            x1 x2)
                                                                        Nat.instLinearOrder
                                                                        (@IsOrderedAddMonoid.toAddLeftMono Nat
                                                                          Nat.instAddCommMonoid Nat.instPreorder
                                                                          Nat.instIsOrderedAddMonoid)))))
                                                                Nat.instPartialOrder
                                                                (@covariant_swap_add_of_covariant_add Nat
                                                                  (fun (x1 x2 : Nat) =>
                                                                    @LE.le Nat
                                                                      (@Preorder.toLE Nat
                                                                        (@PartialOrder.toPreorder Nat Nat.instPartialOrder))
                                                                      x1 x2)
                                                                  Nat.instAddCommSemigroup
                                                                  (@IsOrderedAddMonoid.toAddLeftMono Nat Nat.instAddCommMonoid
                                                                    Nat.instPreorder Nat.instIsOrderedAddMonoid)))
                                                              (@contravariant_swap_add_of_contravariant_add Nat
                                                                (fun (x1 x2 : Nat) => @LT.lt Nat instLTNat x1 x2)
                                                                Nat.instAddCommSemigroup
                                                                (@contravariant_lt_of_covariant_le Nat
                                                                  (fun (x1 x2 : Nat) =>
                                                                    @HAdd.hAdd Nat Nat Nat
                                                                      (@instHAdd Nat
                                                                        (@AddCommMagma.toAdd Nat
                                                                          (@AddCommSemigroup.toAddCommMagma Nat
                                                                            Nat.instAddCommSemigroup)))
                                                                      x1 x2)
                                                                  Nat.instLinearOrder
                                                                  (@IsOrderedAddMonoid.toAddLeftMono Nat Nat.instAddCommMonoid
                                                                    Nat.instPreorder Nat.instIsOrderedAddMonoid)))
                                                              (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                                              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                                                (@List.length (Prog Ltr) Γ)
                                                                (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
                                                          (@Eq.trans Prop
                                                            (@LT.lt Nat
                                                              (@Preorder.toLT Nat
                                                                (@PartialOrder.toPreorder Nat
                                                                  (@SemilatticeInf.toPartialOrder Nat
                                                                    (@Lattice.toSemilatticeInf Nat
                                                                      (@DistribLattice.toLattice Nat
                                                                        (@instDistribLatticeOfLinearOrder Nat
                                                                          Nat.instLinearOrder))))))
                                                              (@OfNat.ofNat Nat (nat_lit 0)
                                                                (@Zero.toOfNat0 Nat
                                                                  (@AddZero.toZero Nat
                                                                    (@AddZeroClass.toAddZero Nat
                                                                      (@AddMonoid.toAddZeroClass Nat Nat.instAddMonoid)))))
                                                              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                                                (@List.length (Prog Ltr) Γ)
                                                                (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))
                                                            (@LE.le Nat
                                                              (@Preorder.toLE Nat
                                                                (@PartialOrder.toPreorder Nat
                                                                  (@SemilatticeInf.toPartialOrder Nat
                                                                    (@Lattice.toSemilatticeInf Nat
                                                                      (@DistribLattice.toLattice Nat
                                                                        (@instDistribLatticeOfLinearOrder Nat
                                                                          Nat.instLinearOrder))))))
                                                              (@OfNat.ofNat Nat (nat_lit 0)
                                                                (@Zero.toOfNat0 Nat
                                                                  (@AddZero.toZero Nat
                                                                    (@AddZeroClass.toAddZero Nat
                                                                      (@AddMonoid.toAddZeroClass Nat Nat.instAddMonoid)))))
                                                              (@List.length (Prog Ltr) Γ))
                                                            True
                                                            (@propext
                                                              (@LT.lt Nat
                                                                (@Preorder.toLT Nat
                                                                  (@PartialOrder.toPreorder Nat
                                                                    (@SemilatticeInf.toPartialOrder Nat
                                                                      (@Lattice.toSemilatticeInf Nat
                                                                        (@DistribLattice.toLattice Nat
                                                                          (@instDistribLatticeOfLinearOrder Nat
                                                                            Nat.instLinearOrder))))))
                                                                (@OfNat.ofNat Nat (nat_lit 0)
                                                                  (@Zero.toOfNat0 Nat
                                                                    (@AddZero.toZero Nat
                                                                      (@AddZeroClass.toAddZero Nat
                                                                        (@AddMonoid.toAddZeroClass Nat Nat.instAddMonoid)))))
                                                                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                                                                  (@List.length (Prog Ltr) Γ)
                                                                  (@OfNat.ofNat Nat (nat_lit 1)
                                                                    (@One.toOfNat1 Nat Nat.instOne))))
                                                              (@LE.le Nat
                                                                (@Preorder.toLE Nat
                                                                  (@PartialOrder.toPreorder Nat
                                                                    (@SemilatticeInf.toPartialOrder Nat
                                                                      (@Lattice.toSemilatticeInf Nat
                                                                        (@DistribLattice.toLattice Nat
                                                                          (@instDistribLatticeOfLinearOrder Nat
                                                                            Nat.instLinearOrder))))))
                                                                (@OfNat.ofNat Nat (nat_lit 0)
                                                                  (@Zero.toOfNat0 Nat
                                                                    (@AddZero.toZero Nat
                                                                      (@AddZeroClass.toAddZero Nat
                                                                        (@AddMonoid.toAddZeroClass Nat Nat.instAddMonoid)))))
                                                                (@List.length (Prog Ltr) Γ))
                                                              (@Order.lt_add_one_iff Nat
                                                                (@OfNat.ofNat Nat (nat_lit 0)
                                                                  (@Zero.toOfNat0 Nat
                                                                    (@AddZero.toZero Nat
                                                                      (@AddZeroClass.toAddZero Nat
                                                                        (@AddMonoid.toAddZeroClass Nat Nat.instAddMonoid)))))
                                                                (@List.length (Prog Ltr) Γ) Nat.instLinearOrder instAddNat
                                                                Nat.instOne Nat.instSuccAddOrder Nat.instNoMaxOrder))
                                                            (@eq_true
                                                              (@LE.le Nat
                                                                (@Preorder.toLE Nat
                                                                  (@PartialOrder.toPreorder Nat
                                                                    (@SemilatticeInf.toPartialOrder Nat
                                                                      (@Lattice.toSemilatticeInf Nat
                                                                        (@DistribLattice.toLattice Nat
                                                                          (@instDistribLatticeOfLinearOrder Nat
                                                                            Nat.instLinearOrder))))))
                                                                (@OfNat.ofNat Nat (nat_lit 0)
                                                                  (@Zero.toOfNat0 Nat
                                                                    (@AddZero.toZero Nat
                                                                      (@AddZeroClass.toAddZero Nat
                                                                        (@AddMonoid.toAddZeroClass Nat Nat.instAddMonoid)))))
                                                                (@List.length (Prog Ltr) Γ))
                                                              (@zero_le Nat
                                                                (@Preorder.toLE Nat
                                                                  (@PartialOrder.toPreorder Nat
                                                                    (@SemilatticeInf.toPartialOrder Nat
                                                                      (@Lattice.toSemilatticeInf Nat
                                                                        (@DistribLattice.toLattice Nat
                                                                          (@instDistribLatticeOfLinearOrder Nat
                                                                            Nat.instLinearOrder))))))
                                                                (@AddZero.toZero Nat
                                                                  (@AddZeroClass.toAddZero Nat
                                                                    (@AddMonoid.toAddZeroClass Nat Nat.instAddMonoid)))
                                                                (@LinearOrderedCommMonoidWithZero.toIsBotZeroClass Nat
                                                                  Nat.instLinearOrderedCommMonoidWithZero)
                                                                (@List.length (Prog Ltr) Γ))))))))
                                                  (@some (Prog Ltr) a))
                                                (@Option.some.injEq (Prog Ltr) c a))
                                              hi;
                                          @Eq.ndrec (Prog Ltr) c
                                            (fun (a : Prog Ltr) =>
                                              @Eq (Option (Prog Ltr))
                                                  (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                                    (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                      @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                                    (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.cons (Prog Ltr) c Γ)
                                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                                  (@some (Prog Ltr) a) →
                                                @Prog.Good Ltr this U
                                                  (@List.drop (Prog Ltr)
                                                    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
                                                    (@List.cons (Prog Ltr) c Γ))
                                                  a)
                                            (fun
                                                (hi :
                                                  @Eq (Option (Prog Ltr))
                                                    (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                                      (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                        @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                                      (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.cons (Prog Ltr) c Γ)
                                                      (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))
                                                    (@some (Prog Ltr) c)) =>
                                              hc)
                                            a this_1 hi)
                                        i (@Eq.symm Nat i (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) h) hi)
                                    (fun (i_1 : Nat)
                                        (h :
                                          @Eq Nat i
                                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i_1
                                              (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) =>
                                      @Eq.ndrec Nat
                                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i_1
                                          (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                                        (fun (i : Nat) =>
                                          @Eq (Option (Prog Ltr))
                                              (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                                (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                  @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                                (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.cons (Prog Ltr) c Γ) i)
                                              (@some (Prog Ltr) a) →
                                            @Prog.Good Ltr this U (@List.drop (Prog Ltr) i (@List.cons (Prog Ltr) c Γ)) a)
                                        (fun
                                            (hi :
                                              @Eq (Option (Prog Ltr))
                                                (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                                  (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                    @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                                  (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.cons (Prog Ltr) c Γ)
                                                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i_1
                                                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                                                (@some (Prog Ltr) a)) =>
                                          @Eq.mpr
                                            (@Prog.Good Ltr this U
                                              (@List.drop (Prog Ltr)
                                                (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i_1
                                                  (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                                                (@List.cons (Prog Ltr) c Γ))
                                              a)
                                            (@Prog.Good Ltr this U (@List.drop (Prog Ltr) i_1 Γ) a)
                                            (@id
                                              (@Eq Prop
                                                (@Prog.Good Ltr this U
                                                  (@List.drop (Prog Ltr)
                                                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i_1
                                                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                                                    (@List.cons (Prog Ltr) c Γ))
                                                  a)
                                                (@Prog.Good Ltr this U (@List.drop (Prog Ltr) i_1 Γ) a))
                                              (@congrFun' (Prog Ltr) Prop
                                                (@Prog.Good Ltr this U
                                                  (@List.drop (Prog Ltr)
                                                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i_1
                                                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                                                    (@List.cons (Prog Ltr) c Γ)))
                                                (@Prog.Good Ltr this U (@List.drop (Prog Ltr) i_1 Γ))
                                                (@congrArg (List (Prog Ltr)) (Prog Ltr → Prop)
                                                  (@List.drop (Prog Ltr)
                                                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i_1
                                                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                                                    (@List.cons (Prog Ltr) c Γ))
                                                  (@List.drop (Prog Ltr) i_1 Γ) (@Prog.Good Ltr this U)
                                                  (@List.drop_succ_cons (Prog Ltr) c Γ i_1))
                                                a))
                                            (above i_1 a hi))
                                        i
                                        (@Eq.symm Nat i
                                          (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i_1
                                            (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                                          h)
                                        hi)
                                    (@Eq.refl Nat i)))
                            (fun {Γ : Scope Ltr} {i : Nat} {c : Prog Ltr} {r_1 : Reg Ltr} {n : Nat} {s : Reg Ltr}
                                (hi :
                                  @Eq (Option (Prog Ltr))
                                    (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                      (fun (as : List (Prog Ltr)) (i : Nat) =>
                                        @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                      (@List.instGetElem?NatLtLength (Prog Ltr)) Γ i)
                                    (@some (Prog Ltr) c))
                                (child : @Prog.Run Ltr (@List.drop (Prog Ltr) i Γ) c r_1 n s)
                                (ih :
                                  @Prog.Good Ltr this U (@List.drop (Prog Ltr) i Γ) c →
                                    @Prog.Above Ltr this U (@List.drop (Prog Ltr) i Γ) →
                                      @Prog.Run Ltr (@List.drop (Prog Ltr) i Γ) c
                                        (fun (j : Nat) =>
                                          @ite (List Ltr)
                                            (@Membership.mem Nat (Finset Nat)
                                              (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                            (@Finset.decidableMem Nat instDecidableEqNat j
                                              (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                            (r_1 j) (letters r j))
                                        n fun (j : Nat) =>
                                        @ite (List Ltr)
                                          (@Membership.mem Nat (Finset Nat)
                                            (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                          (@Finset.decidableMem Nat instDecidableEqNat j
                                            (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                          (s j) (letters r j))
                                (good : @Prog.Good Ltr this U Γ (@Prog.again Ltr i)) (above : @Prog.Above Ltr this U Γ) =>
                              @Prog.Run.again Ltr Γ i c
                                (fun (j : Nat) =>
                                  @ite (List Ltr)
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                    (@Finset.decidableMem Nat instDecidableEqNat j
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                    (r_1 j) (letters r j))
                                n
                                (fun (j : Nat) =>
                                  @ite (List Ltr)
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat))
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)) j)
                                    (@Finset.decidableMem Nat instDecidableEqNat j
                                      (@List.toFinset Nat instDecidableEqNat (@Prog.used Ltr U)))
                                    (s j) (letters r j))
                                hi
                                (ih (above i c hi)
                                  fun (j : Nat) (d : Prog Ltr)
                                    (hj :
                                      @Eq (Option (Prog Ltr))
                                        (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                          (fun (as : List (Prog Ltr)) (i : Nat) =>
                                            @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                          (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.drop (Prog Ltr) i Γ) j)
                                        (@some (Prog Ltr) d)) =>
                                  @Eq.mpr (@Prog.Good Ltr this U (@List.drop (Prog Ltr) j (@List.drop (Prog Ltr) i Γ)) d)
                                    (@Prog.Good Ltr this U
                                      (@List.drop (Prog Ltr) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j) Γ) d)
                                    (@id
                                      (@Eq Prop (@Prog.Good Ltr this U (@List.drop (Prog Ltr) j (@List.drop (Prog Ltr) i Γ)) d)
                                        (@Prog.Good Ltr this U
                                          (@List.drop (Prog Ltr) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j) Γ) d))
                                      (@congrFun' (Prog Ltr) Prop
                                        (@Prog.Good Ltr this U (@List.drop (Prog Ltr) j (@List.drop (Prog Ltr) i Γ)))
                                        (@Prog.Good Ltr this U
                                          (@List.drop (Prog Ltr) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j) Γ))
                                        (@congrArg (List (Prog Ltr)) (Prog Ltr → Prop)
                                          (@List.drop (Prog Ltr) j (@List.drop (Prog Ltr) i Γ))
                                          (@List.drop (Prog Ltr) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j) Γ)
                                          (@Prog.Good Ltr this U) (@List.drop_drop (Prog Ltr) j i Γ))
                                        d))
                                    (above (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j) d
                                      (@Eq.mp
                                        (@Eq (Option (Prog Ltr))
                                          (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                            (fun (as : List (Prog Ltr)) (i : Nat) =>
                                              @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                            (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.drop (Prog Ltr) i Γ) j)
                                          (@some (Prog Ltr) d))
                                        (@Eq (Option (Prog Ltr))
                                          (@getElem? (List (Prog Ltr)) Nat (Prog Ltr)
                                            (fun (as : List (Prog Ltr)) (i : Nat) =>
                                              @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                            (@List.instGetElem?NatLtLength (Prog Ltr)) Γ
                                            (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j))
                                          (@some (Prog Ltr) d))
                                        (@congrFun' (Option (Prog Ltr)) Prop
                                          (@Eq (Option (Prog Ltr))
                                            (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                              (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                              (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.drop (Prog Ltr) i Γ) j))
                                          (@Eq (Option (Prog Ltr))
                                            (@getElem? (List (Prog Ltr)) Nat (Prog Ltr)
                                              (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                              (@List.instGetElem?NatLtLength (Prog Ltr)) Γ
                                              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j)))
                                          (@congrArg (Option (Prog Ltr)) (Option (Prog Ltr) → Prop)
                                            (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                              (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                              (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.drop (Prog Ltr) i Γ) j)
                                            (@getElem? (List (Prog Ltr)) Nat (Prog Ltr)
                                              (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                              (@List.instGetElem?NatLtLength (Prog Ltr)) Γ
                                              (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) i j))
                                            (@Eq (Option (Prog Ltr))) (@List.getElem?_drop (Prog Ltr) Γ i j))
                                          (@some (Prog Ltr) d))
                                        hj))))
                            (@List.nil (Prog Ltr)) c
                            (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) localDeck)) n
                            (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) localDeck)) run
                            (fun (x : Prog.Loc Ltr)
                                (ha :
                                  @Membership.mem (Prog.Loc Ltr) (List (Prog.Loc Ltr)) (@List.instMembership (Prog.Loc Ltr))
                                    (@Prog.sites Ltr this (@List.nil (Prog Ltr)) c) x) =>
                              ha)
                            fun (i : Nat) =>
                            @of_eq_true
                              (∀ (a : Prog Ltr),
                                @Eq (Option (Prog Ltr))
                                    (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                      (fun (as : List (Prog Ltr)) (i : Nat) =>
                                        @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                      (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.nil (Prog Ltr)) i)
                                    (@some (Prog Ltr) a) →
                                  @Prog.Good Ltr this U (@List.drop (Prog Ltr) i (@List.nil (Prog Ltr))) a)
                              (@Eq.trans Prop
                                (∀ (a : Prog Ltr),
                                  @Eq (Option (Prog Ltr))
                                      (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                        (fun (as : List (Prog Ltr)) (i : Nat) =>
                                          @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                        (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.nil (Prog Ltr)) i)
                                      (@some (Prog Ltr) a) →
                                    @Prog.Good Ltr this U (@List.drop (Prog Ltr) i (@List.nil (Prog Ltr))) a)
                                (∀ (a : Prog Ltr), True) True
                                (@forall_congr (Prog Ltr)
                                  (fun (a : Prog Ltr) =>
                                    @Eq (Option (Prog Ltr))
                                        (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                          (fun (as : List (Prog Ltr)) (i : Nat) =>
                                            @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                          (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.nil (Prog Ltr)) i)
                                        (@some (Prog Ltr) a) →
                                      @Prog.Good Ltr this U (@List.drop (Prog Ltr) i (@List.nil (Prog Ltr))) a)
                                  (fun (a : Prog Ltr) => True) fun (a : Prog Ltr) =>
                                  @Eq.trans Prop
                                    (@Eq (Option (Prog Ltr))
                                        (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                          (fun (as : List (Prog Ltr)) (i : Nat) =>
                                            @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                          (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.nil (Prog Ltr)) i)
                                        (@some (Prog Ltr) a) →
                                      @Prog.Good Ltr this U (@List.drop (Prog Ltr) i (@List.nil (Prog Ltr))) a)
                                    (False → @Prog.Good Ltr this U (@List.nil (Prog Ltr)) a) True
                                    (@implies_congr
                                      (@Eq (Option (Prog Ltr))
                                        (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                          (fun (as : List (Prog Ltr)) (i : Nat) =>
                                            @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                          (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.nil (Prog Ltr)) i)
                                        (@some (Prog Ltr) a))
                                      False (@Prog.Good Ltr this U (@List.drop (Prog Ltr) i (@List.nil (Prog Ltr))) a)
                                      (@Prog.Good Ltr this U (@List.nil (Prog Ltr)) a)
                                      (@Eq.trans Prop
                                        (@Eq (Option (Prog Ltr))
                                          (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                            (fun (as : List (Prog Ltr)) (i : Nat) =>
                                              @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                            (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.nil (Prog Ltr)) i)
                                          (@some (Prog Ltr) a))
                                        (@Eq (Option (Prog Ltr)) (@none (Prog Ltr)) (@some (Prog Ltr) a)) False
                                        (@congrFun' (Option (Prog Ltr)) Prop
                                          (@Eq (Option (Prog Ltr))
                                            (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                              (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                              (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.nil (Prog Ltr)) i))
                                          (@Eq (Option (Prog Ltr)) (@none (Prog Ltr)))
                                          (@congrArg (Option (Prog Ltr)) (Option (Prog Ltr) → Prop)
                                            (@getElem? (Scope Ltr) Nat (Prog Ltr)
                                              (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                              (@List.instGetElem?NatLtLength (Prog Ltr)) (@List.nil (Prog Ltr)) i)
                                            (@none (Prog Ltr)) (@Eq (Option (Prog Ltr)))
                                            (@getElem?_neg (Scope Ltr) Nat (Prog Ltr)
                                              (fun (as : List (Prog Ltr)) (i : Nat) =>
                                                @LT.lt Nat instLTNat i (@List.length (Prog Ltr) as))
                                              (@List.instGetElem?NatLtLength (Prog Ltr))
                                              (@List.instLawfulGetElemNatLtLength (Prog Ltr)) (@List.nil (Prog Ltr)) i
                                              (@of_eq_true
                                                (Not (@LT.lt Nat instLTNat i (@List.length (Prog Ltr) (@List.nil (Prog Ltr)))))
                                                (@Eq.trans Prop
                                                  (Not
                                                    (@LT.lt Nat instLTNat i (@List.length (Prog Ltr) (@List.nil (Prog Ltr)))))
                                                  (Not False) True
                                                  (@congrArg Prop Prop
                                                    (@LT.lt Nat instLTNat i (@List.length (Prog Ltr) (@List.nil (Prog Ltr))))
                                                    False Not
                                                    (@eq_false
                                                      (@LT.lt Nat (@Preorder.toLT Nat Nat.instPreorder) i
                                                        (@OfNat.ofNat Nat (nat_lit 0)
                                                          (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))))
                                                      (@not_lt_zero Nat i Nat.instPreorder
                                                        (@MulZeroClass.toZero Nat Nat.instMulZeroClass)
                                                        (@LinearOrderedCommMonoidWithZero.toIsBotZeroClass Nat
                                                          Nat.instLinearOrderedCommMonoidWithZero))))
                                                  not_false_eq_true))))
                                          (@some (Prog Ltr) a))
                                        (@eq_false' (@Eq (Option (Prog Ltr)) (@none (Prog Ltr)) (@some (Prog Ltr) a))
                                          fun (h : @Eq (Option (Prog Ltr)) (@none (Prog Ltr)) (@some (Prog Ltr) a)) =>
                                          @False.elim False
                                            (@noConfusion_of_Nat (Option (Prog Ltr)) (@Option.ctorIdx (Prog Ltr))
                                              (@none (Prog Ltr)) (@some (Prog Ltr) a) h)))
                                      (@congrFun' (Prog Ltr) Prop
                                        (@Prog.Good Ltr this U (@List.drop (Prog Ltr) i (@List.nil (Prog Ltr))))
                                        (@Prog.Good Ltr this U (@List.nil (Prog Ltr)))
                                        (@congrArg (List (Prog Ltr)) (Prog Ltr → Prop)
                                          (@List.drop (Prog Ltr) i (@List.nil (Prog Ltr))) (@List.nil (Prog Ltr))
                                          (@Prog.Good Ltr this U) (@List.drop_nil (Prog Ltr) i))
                                        a))
                                    (@propext
                                      (∀ (a_1 : False),
                                        (fun (a_2 : False) => @Prog.Good Ltr this U (@List.nil (Prog Ltr)) a) a_1)
                                      True
                                      (@IsEmpty.forall_iff False instIsEmptyFalse fun (a_1 : False) =>
                                        @Prog.Good Ltr this U (@List.nil (Prog Ltr)) a)))
                                (implies_true (Prog Ltr)));
                        @Eq.rec (Reg Ltr)
                          (fun (j : Nat) =>
                            @ite (List Ltr)
                              (@Membership.mem Nat (Finset Nat)
                                (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                              (@Finset.decidableMem Nat instDecidableEqNat j active)
                              (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) localDeck) j)
                              (letters r j))
                          (fun (x : Reg Ltr)
                              (h :
                                @Eq (Reg Ltr)
                                  (fun (j : Nat) =>
                                    @ite (List Ltr)
                                      (@Membership.mem Nat (Finset Nat)
                                        (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                      (@Finset.decidableMem Nat instDecidableEqNat j active)
                                      (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) localDeck)
                                        j)
                                      (letters r j))
                                  x) =>
                            @Prog.Run Ltr (@List.nil (Prog Ltr)) c x n
                              (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)))
                          (@Eq.rec (Reg Ltr)
                            (fun (j : Nat) =>
                              @ite (List Ltr)
                                (@Membership.mem Nat (Finset Nat)
                                  (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                (@Finset.decidableMem Nat instDecidableEqNat j active)
                                (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) localDeck) j)
                                (letters r j))
                            (fun (x : Reg Ltr)
                                (h :
                                  @Eq (Reg Ltr)
                                    (fun (j : Nat) =>
                                      @ite (List Ltr)
                                        (@Membership.mem Nat (Finset Nat)
                                          (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                        (@Finset.decidableMem Nat instDecidableEqNat j active)
                                        (letters
                                          (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) localDeck) j)
                                        (letters r j))
                                    x) =>
                              @Prog.Run Ltr (@List.nil (Prog Ltr)) c
                                (fun (j : Nat) =>
                                  @ite (List Ltr)
                                    (@Membership.mem Nat (Finset Nat)
                                      (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) active j)
                                    (@Finset.decidableMem Nat instDecidableEqNat j active)
                                    (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) localDeck) j)
                                    (letters r j))
                                n x)
                            whole (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (v i) r)) (f (v i)))
                          (letters (pile (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (u i) r)) (f (u i)))))
              x r)
            env)
  obtain ⟨C,H⟩ := H
  exact ⟨_,H i⟩

theorem effectiveWalshProfile_q684_oai {P : Type} [Primcodable P] {I : P → Type}
    (r : P → Raw) (hs : Computable r) {num den : P → ℕ} (sel : ∀ j,Selected (num j) (den j) (r j))
    (router piece : P → Cmd) (er : Effective ltr router) (ep : Effective ltr piece)
    (R : ℕ) (wr : ∀ j,Within R (router j)) (wp : ∀ j,Within R (piece j))
    (n : ∀ j,I j → ℕ) (hv : ∀ j i,Directory (n j i)) (dir : ∀ j,I j → Bool)
    (hd : ∀ j i,4 ≤ (box (n j i)).length) (hn : ∀ j i,2 ≤ n j i)
    (K : P → ℕ) (large : ∀ j i,walshTemplateCut (K j) (r j) ≤ addressBits (n j i))
    (route : ∀ j,PositionTotalAt (router j) (K j))
    (raw : ∀ j,let hw : 0 < (dimensions (r j)).2 := (show 0 < 2 by decide).trans_le (sel j).wide
      ∃ t s, Runs (piece j) t s (rawInput hw (sel j).plan) (rawOutput hw (sel j).plan))
    (good : P → Prop) (cut : P → ℕ) (ρ : P → ℝ)
    (fast : ∀ j,good j → Nonempty (WalshSharpRelease (sel j) (router j) (piece j) (ρ j) (cut j))) :
    ∃ arena clock : P → ℕ → ℕ,
      EffectiveImplementsAt n hv dir hd arena clock .walsh ∧
      (∀ j w,w ≤ arena j w ∧ arena j w ≤ clock j w) ∧
      ∀ j,good j → ∀ w ≥ cut j, arena j w = w ∧
        clock j w = max w (Pieces.sparseTime (ρ j) (addressBits w)) := by
  let width j (e : WalshRowInput n hv dir j) := n j e.val.instanceIndex
  have hA : Computable (fun j => (dimensions (r j)).1+1) :=
    Primrec.nat_add.to_comp.comp ((Primrec.fst.comp primrec_dimensions_q684).to_comp.comp hs) (Computable.const 1)
  have hW := (Primrec.snd.comp primrec_dimensions_q684).to_comp.comp hs
  have gen : Effective ltr (walshSource r router piece) := planCmd_effective_q684 hA hW er ep
  obtain ⟨R',pos,register⟩ := planCmd_within_q684 R
  have within j : Within R' (walshSource r router piece j) := register _ _ _ _ (wr j) (wp j)
  have total j (e : WalshRowInput n hv dir j) :
      ∃ t, ∀ env reg, Fits env (walshSource r router piece j) (pile 0 (walshRawArgument n hv dir j e) reg)
        (pile 0 (walshRawReply r sel n hv dir j e) reg) t := by
    obtain ⟨t,s,h⟩ := walshSource_total_q684 r sel router piece n hv dir j (raw j) (route j) (large j)
    exact fits_of_named_run h e
  have sharp j (ok : good j) := (fast j ok).some
  obtain ⟨arena,clock,family,bounds,rate⟩ := total_width_budgets good cut width
    (walshRawArgument n hv dir) (walshRawReply r sel n hv dir)
    (fun _ w => 75000*(w+1)+2*addressBits w+2) (fun _ w => 75000*(w+1))
    (fun j w => Pieces.sparseTime (ρ j) (addressBits w))
    (fun j e => walshRawArgument_size_q684 n hv dir j e (hn j e.val.instanceIndex))
    (fun j e => walshRawReply_size_q684 r sel n hv dir j e (hn j e.val.instanceIndex))
    (walshSource r router piece) R' gen pos within total (by
      intro j ok
      let rel := sharp j ok
      let row := fun v : {e : WalshRowInput n hv dir j // cut j ≤ width j e} => v.val
      have F := walshSource_sparse_q684 r sel router piece n hv dir j row rel.positive rel.cost rel.cells
        rel.setupNonneg rel.logFactor rel.setupFactor rel.raw rel.route
        (fun v => rel.large _ v.property) (fun v => rel.overhead _ v.property) (fun v => rel.setup _ v.property)
      apply F.bound 1 49 (fun _ => by simp [row,width]) (fun v => ?_)
      have h := (packed_volume (hn j v.val.val.instanceIndex)).2
      change capacity (n j v.val.val.instanceIndex)*addressBits (n j v.val.val.instanceIndex)+1 ≤ 49*(n j v.val.val.instanceIndex+1)
      omega)
  refine ⟨arena,clock,?_,bounds,rate⟩
  let hw j := (show 0<2 by decide).trans_le (sel j).wide
  apply effectiveWalsh_of_selectedFamilyAt_q684 n hv dir hd hn arena clock (fun j i => (bounds j _).1)
    (fun j i => (bounds j _).2) hw (fun j => (sel j).plan)
    (fun j => (show 1<5 by decide).trans_le (sel j).large) (fun j => (sel j).correct)
    (fun j => selectedFactor_q684 (sel j)) (fun j i => (le_max_right ..).trans ((le_max_right ..).trans (large j i))) family

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.FixedLayer.effectiveWalshProfile_q684_oai := @OAI.Computability.NearSquareRoot.FixedLayer.effectiveWalshProfile_q684_oai
