-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Transport.Box.card_bound_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:23:29.747675+00:00
-- url     : https://prove2.me/submissions/36e73dad-2374-4f80-8b7e-3fbb37553464

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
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
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000

section
-- module Solutions.OAIQ842AE.ABC_Decoder_Root
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.Slot.central_root _root_.OAI.NumberTheory.ABC.Decoder.entry_map _root_.OAI.NumberTheory.ABC.Decoder.entry_ofEntry _root_.OAI.NumberTheory.ABC.Decoder.entry_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Steps and root decompositions
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

namespace Root

variable {s : ℕ}

theorem card_le (s : ℕ) : Fintype.card (Root s) ≤ s^2 := by
  let f (r : Root s) : Fin s × Fin s :=
    (⟨r.i, by have := r.lt; omega⟩, ⟨r.j.val - 1, by have := r.lt; omega⟩)
  have hf : Function.Injective f := by
    intro r t h
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Root.ext (Fin.ext h.1) (Fin.ext (by have := r.lt; have := t.lt; omega))
  simpa [pow_two] using Fintype.card_le_of_injective _ hf

end Root

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_BoxArithmetic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Box expansion: estimates for one step size

We only need the case of very long Witt vectors and very large
starting box scale. Then the step increment `d = L/(8s)` is small
compared to the scale `L`, but large compared to `s` and the log of
the number of moves. Here we record elementary scale inequalities
useful for the group geometry.
-/

section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux

open Real

theorem one_plus_exp_le {x : ℝ} (hx : 0 ≤ x) : 1 + exp x ≤ exp (1 + x) :=
  calc
    _ ≤ (1 + 1) * exp x := by linarith only [one_le_exp hx]
    _ ≤ _ := by rw [exp_add]; gcongr; exact add_one_le_exp 1

theorem ceil_exp_le {x : ℝ} (hx : 0 ≤ x) : (⌈exp x⌉₊ : ℝ) ≤ exp (1 + x) :=
  calc
    _ ≤ 1 + exp x := by rw [add_comm]; exact (Nat.ceil_lt_add_one (exp_pos x).le).le
    _ ≤ _ := one_plus_exp_le hx

theorem budget_card {s L : ℝ} (hs : 1000 ≤ s) (hL : 1 ≤ L) :
    (s + 1) ^ 2 * (1 + s * L) ≤ 4 * s ^ 3 * L := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hs
  obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hL
  rw [← sub_nonneg]
  ring_nf
  positivity

namespace Scales
variable {s : ℕ} {L d : ℝ}

variable (h : Scales s L d)
include h

theorem d_ge' : 100 * (s : ℝ) ≤ d :=
  le_trans (by nlinarith only [h.s_ge]) h.d_ge

theorem d_nonneg : 0 ≤ d :=
  le_trans (by positivity) h.d_ge'

theorem large_gap : 8000 * d ≤ L := by
  rw [h.L_eq]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.s_ge]) h.d_nonneg

theorem L_one : 1 ≤ L := by
  linarith only [h.large_gap, h.d_ge', h.s_ge]

theorem L_nonneg : 0 ≤ L := zero_le_one.trans h.L_one

end Scales
end OAI.NumberTheory.ABC.Transport.BoxAux
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_BoxBoundary
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mask boxes: cardinality and boundary estimates

For the uniform measure on an integral box, an injection that rarely
leaves the box can be realized except on the rare set by a permutation.
If the displacement in each coordinate is small compared to the side
length, the boundary estimate is immediate by taking a union bound over
coordinates.

`match_left`, `match_right`: left and right multiplication by a fixed
element whose dilation is close to the identity. The only estimate on
the displacement we need is the matrix bound in `Dilation`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Box

open Real Decoder BoxAux

variable {s : ℕ} {L d B : ℝ}

theorem root_card_aux (s : ℕ) :
    Fintype.card (Root s) ≤ (s + 1) ^ 2 :=
  (Root.card_le s).trans (by gcongr; omega)

/-- Width of the discrete cube along root `r`, on the corresponding
log scale. -/
private theorem width_le (hB : 0 ≤ B) (r : Root s) :
    (boxWidth B r : ℝ) ≤ exp (1 + s * B) :=
  (ceil_exp_le (mul_nonneg (Nat.cast_nonneg _) hB)).trans (by
    gcongr
    exact r.step_le)

theorem card_bound_q842_oai (sc : Scales s L d) :
    Real.log (Fintype.card (Box s L)) ≤ 4 * (s : ℝ) ^ 3 * L := by
  have hc : 0 < (Fintype.card (Box s L) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (Real.log_le_iff_le_exp hc).mpr
  rw [Fintype.card_congr equivCoord, Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_fin]
  have hL := sc.L_nonneg
  calc
    _ ≤ ∏ _r : Root s, exp (1 + s * L) :=
      Finset.prod_le_prod (by intros; positivity) (fun r _ => width_le hL r)
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ, ← exp_nat_mul, exp_le_exp]
      exact le_trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast root_card_aux s) (by positivity))
        (budget_card sc.s_ge sc.L_one)

end OAI.NumberTheory.ABC.Transport.Box
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Transport.Box.card_bound_q842_oai := @OAI.NumberTheory.ABC.Transport.Box.card_bound_q842_oai
