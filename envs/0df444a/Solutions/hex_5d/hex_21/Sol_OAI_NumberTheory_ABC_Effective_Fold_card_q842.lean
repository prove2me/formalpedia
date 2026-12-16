-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.card_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:35:58.218609+00:00
-- url     : https://prove2.me/submissions/867bb37a-e357-432c-9d2d-93acd29e89cd

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.Order.Filter.Basic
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
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c5.hex_6e.Def_OAIQ842AE008
import Theorems.hex_47.hex_29.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_4450_1_1432_q842
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_ce.hex_bc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
import Theorems.hex_71.hex_8a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_fd.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_b9.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
import Theorems.hex_38.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM_q842
import Theorems.hex_e5.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_q842
import Theorems.hex_fc.hex_ff.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_q842
import Theorems.hex_7a.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_q842
import Theorems.hex_b3.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_q842
import Theorems.hex_65.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_q842
import Theorems.hex_5c.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_q842
import Theorems.hex_a4.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_q842
import Theorems.hex_52.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_q842
import Theorems.hex_d2.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_q842
import Theorems.hex_af.hex_69.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_q842
import Theorems.hex_a4.hex_02.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_q842
import Theorems.hex_c4.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_q842
import Theorems.hex_b1.hex_5b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_q842
import Theorems.hex_5c.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_85.hex_e0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_72.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_31.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Scl_Generate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem rfl' (x : ℝ) : x = x := rfl

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_CongruenceBridge
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence bridge for padded masks

For small masks `x` and `y` congruent modulo `ℓ^s`, write `x⁻¹ * y`
as a word with small shifts divisible by `ℓ` as in `IntegralWord`.
Each letter gives a Hermite move on a repeated box whose matrix
reduces to the identity. Conjugation by `IdTrip.rematch` removes the
node offsets and lets us compose the repairs using bounds on
individual shifts alone. This gives the padded version of the
congruence bridge in §9.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (log)
open BoxAux Hermite

/-! ## Batching and composition -/

/-! ## The padded list -/

section

variable {p : Params} {L : ℝ} {m ν : ℕ}

local notation "Idx" => Box p.s L × Slot m ν

private theorem ec83087_3436_1_217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_80 (ec83087_3436_1_215 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_78 (ec83087_3436_1_213 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_78 (ec83087_3436_1_11 p) (ec83087_3436_1_213 p L) (ec83087_3436_1_220 p L)

private theorem ec83087_3436_1_233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_76 (ec83087_3436_1_211 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_76 (ec83087_3436_1_58 p) (ec83087_3436_1_211 p L) (ec83087_3436_1_232 p L)

private theorem ec83087_3436_1_234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_75 (ec83087_3436_1_209 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_75 ec83087_3436_1_79 (ec83087_3436_1_209 p L) (ec83087_3436_1_233 p L)

private theorem ec83087_3436_1_235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_74 (ec83087_3436_1_207 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_74 (ec83087_3436_1_70 p) (ec83087_3436_1_207 p L) (ec83087_3436_1_234 p L)

private theorem ec83087_3436_1_236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_72 (ec83087_3436_1_206 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_72 (ec83087_3436_1_56 p) (ec83087_3436_1_206 p L) (ec83087_3436_1_235 p L)

private theorem ec83087_3436_1_237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_71 (ec83087_3436_1_202 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_71 (ec83087_3436_1_69 p) (ec83087_3436_1_202 p L) (ec83087_3436_1_236 p L)

private theorem ec83087_3436_1_238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_68 (ec83087_3436_1_201 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_68 (ec83087_3436_1_27 p) (ec83087_3436_1_201 p L) (ec83087_3436_1_237 p L)

private theorem ec83087_3436_1_242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_63 (ec83087_3436_1_197 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_63 (ec83087_3436_1_66 p) (ec83087_3436_1_197 p L) (ec83087_3436_1_238 p L)

private theorem ec83087_3436_1_249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_55 (ec83087_3436_1_192 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_55 (ec83087_3436_1_67 p) (ec83087_3436_1_192 p L) (ec83087_3436_1_242 p L)

private theorem ec83087_3436_1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_51 (ec83087_3436_1_191 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_51 (ec83087_3436_1_31 p) (ec83087_3436_1_191 p L) (ec83087_3436_1_249 p L)

private theorem ec83087_3436_1_260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_46 (ec83087_3436_1_180 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_46 (ec83087_3436_1_65 p) (ec83087_3436_1_180 p L) (ec83087_3436_1_255 p L)

private theorem ec83087_3436_1_264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_45 (ec83087_3436_1_159 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_45 (ec83087_3436_1_54 p) (ec83087_3436_1_159 L) (ec83087_3436_1_260 p L)

private theorem ec83087_3436_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

private theorem ec83087_3436_1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_44 (ec83087_3436_1_146 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

private theorem ec83087_3436_1_270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

private theorem ec83087_3436_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) (Nat.mul (nat_lit 256) ec83087_3436_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_227 p L ec83087_3436_1_10 ec83087_3436_1_105 (nat_lit 256) (ec83087_3436_1_270 p L)

private theorem ec83087_3436_1_273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10)) (Nat.mul (nat_lit 10) ec83087_3436_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_10 ec83087_3436_1_104 (nat_lit 10) (ec83087_3436_1_268 p L)

private theorem ec83087_3436_1_274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_38 (ec83087_3436_1_141 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_38 ec83087_3436_1_9 (ec83087_3436_1_141 L) (ec83087_3436_1_269 p L)

private theorem ec83087_3436_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_38 ec83087_3436_1_9 (ec83087_3436_1_141 L) (ec83087_3436_1_269 p L)

private theorem ec83087_3436_1_276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_38 ec83087_3436_1_9 (ec83087_3436_1_141 L) (ec83087_3436_1_269 p L)

private theorem ec83087_3436_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_36 (ec83087_3436_1_118 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_36 ec83087_3436_1_13 (ec83087_3436_1_118 L) (ec83087_3436_1_274 p L)

private theorem ec83087_3436_1_281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_36 ec83087_3436_1_13 (ec83087_3436_1_118 L) (ec83087_3436_1_274 p L)

private theorem ec83087_3436_1_282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) ec83087_3436_1_9 ec83087_3436_1_102 → @Eq Real ec83087_3436_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) ec83087_3436_1_9 ec83087_3436_1_108 ec83087_3436_1_102 (ec83087_3436_1_273 p L)

private theorem ec83087_3436_1_284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_13)) (Nat.mul (nat_lit 10) ec83087_3436_1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_13 ec83087_3436_1_98 (nat_lit 10) (ec83087_3436_1_281 p L)

private theorem ec83087_3436_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_29 ec83087_3436_1_12 (ec83087_3436_1_96 L) (ec83087_3436_1_280 p L)

private theorem ec83087_3436_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_29 (ec83087_3436_1_96 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_29 ec83087_3436_1_12 (ec83087_3436_1_96 L) (ec83087_3436_1_280 p L)

private theorem ec83087_3436_1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_14 ec83087_3436_1_53 (ec83087_3436_1_48 L) (ec83087_3436_1_287 p L)

private theorem ec83087_3436_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_9) ec83087_3436_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9)) (Nat.add ec83087_3436_1_100 ec83087_3436_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_3436_1_216 p L) ec83087_3436_1_25 ec83087_3436_1_9 ec83087_3436_1_100 ec83087_3436_1_101 (ec83087_3436_1_284 p L)

private theorem ec83087_3436_1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53)) (Nat.mul (nat_lit 594) ec83087_3436_1_91) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_53 ec83087_3436_1_91 (nat_lit 594) (ec83087_3436_1_293 p L)

private theorem ec83087_3436_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) ec83087_3436_1_107 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_222 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) ec83087_3436_1_97 ec83087_3436_1_107 (ec83087_3436_1_304 p L)

private theorem ec83087_3436_1_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3436_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_282 p L (ec83087_3436_1_276 p L)

private theorem ec83087_3436_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_340 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec83087_3436_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9)) (Nat.add ec83087_3436_1_100 ec83087_3436_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_294 p L (ec83087_3436_1_275 p L)

private theorem ec83087_3436_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) ec83087_3436_1_12 ec83087_3436_1_93 → @Eq Real ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) ec83087_3436_1_12 ec83087_3436_1_153 ec83087_3436_1_93 (ec83087_3436_1_346 p L)

private theorem ec83087_3436_1_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_311 p L (ec83087_3436_1_272 p L)

private theorem ec83087_3436_1_351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_350 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec83087_3436_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_349 p L (ec83087_3436_1_286 p L)

private theorem ec83087_3436_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_372 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL hm fit

omit fit hm hL in
private theorem ec83087_4450_1_1 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (@LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hm hL in
private theorem ec83087_4450_1_21 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

omit fit hm hL in
private theorem ec83087_4450_1_40 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_21 p).2

omit fit hm hL in
private theorem ec83087_4450_1_41 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_21 p).1

omit fit hm hL in
private theorem ec83087_4450_1_52 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hm hL in
private theorem ec83087_4450_1_84 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

omit fit hm hL in
private theorem ec83087_4450_1_105 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec83087_4450_1_59 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec83087_4450_1_59) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec83087_4450_1_59) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_q842 ec83087_4450_1_59

omit fit hm hL in
private theorem ec83087_4450_1_155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_73 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LE.le Real Real.instLE (ec83087_4450_1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_4450_1_73 p)

omit fit hm hL in
private theorem ec83087_4450_1_158 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel))

omit fit hm hL in
private theorem ec83087_4450_1_161 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

omit fit hm hL in
private theorem ec83087_4450_1_189 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_4450_1_154) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_4450_1_154 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_154 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec83087_4450_1_154

omit fit hm hL in
private theorem ec83087_4450_1_202 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_4450_1_154) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec83087_4450_1_154

omit fit hm hL in
private theorem ec83087_4450_1_213 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_4450_1_154) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_4450_1_154 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_4450_1_154 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec83087_4450_1_154 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_4450_1_154 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec83087_4450_1_154

omit fit hm hL in
private theorem ec83087_4450_1_219 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_4450_1_154), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 s ec83087_4450_1_154 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec83087_4450_1_154

omit fit hm hL in
private theorem ec83087_4450_1_228 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_4450_1_154) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_4450_1_154 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_154 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec83087_4450_1_154

omit fit hm hL in
private theorem ec83087_4450_1_253 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_180 → @LT.lt Real Real.instLT ec83087_4450_1_180 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_180

omit fit hm hL in
private theorem ec83087_4450_1_256 :
    ∀ (m ν : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_54 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_46 ν) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_54 m) (ec83087_4450_1_46 ν))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_54 m) → @LT.lt Real Real.instLT (ec83087_4450_1_46 ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_54 m) (ec83087_4450_1_46 ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_4450_1_54 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_46 ν) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_54 m) (ec83087_4450_1_46 ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_4450_1_54 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec83087_4450_1_46 ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_54 m) (ec83087_4450_1_46 ν))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_54 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_46 ν) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_54 m) (ec83087_4450_1_46 ν))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_54 m) → @LE.le Real Real.instLE (ec83087_4450_1_46 ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_54 m) (ec83087_4450_1_46 ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_4450_1_54 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_46 ν) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_54 m) (ec83087_4450_1_46 ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_4450_1_54 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_4450_1_46 ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_54 m) (ec83087_4450_1_46 ν))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_54 m) → @LE.le Real Real.instLE (ec83087_4450_1_54 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_54 m) (ec83087_4450_1_46 ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_46 ν) → @LE.le Real Real.instLE (ec83087_4450_1_46 ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_54 m) (ec83087_4450_1_46 ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_54 m) (ec83087_4450_1_46 ν)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_54 m) (ec83087_4450_1_46 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_54 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_46 ν)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_54 m) (ec83087_4450_1_46 ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_54 m) (ec83087_4450_1_46 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_54 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_46 ν)))))))))))))) :=
  fun (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_4450_1_54 m) (ec83087_4450_1_46 ν)

omit fit hm hL in
private theorem ec83087_4450_1_307 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

omit fit hm hL in
private theorem ec83087_4450_1_312 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

omit fit hm hL in
private theorem ec83087_4450_1_313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_4450_1_77)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_4450_1_77)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_4450_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_4450_1_77) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_52 p ec83087_4450_1_77 ((by decide +kernel))).2

omit fit hm hL in
private theorem ec83087_4450_1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_4450_1_57)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_4450_1_57)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_4450_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_4450_1_57) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_52 p ec83087_4450_1_57 ((by decide +kernel))).2

omit fit hm hL in
private theorem ec83087_4450_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_65 p) ec83087_4450_1_58) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_4450_1_65 p) ec83087_4450_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

omit fit hm hL in
private theorem ec83087_4450_1_348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_4450_1_77)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_4450_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_313 p).2.1

omit fit hm hL in
private theorem ec83087_4450_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_66)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_66)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_4450_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_73 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LE.le Real Real.instLE (ec83087_4450_1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_66) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_155 p ec83087_4450_1_66 ((by decide +kernel))).2

omit fit hm hL in
private theorem ec83087_4450_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_62)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_4450_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_73 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LE.le Real Real.instLE (ec83087_4450_1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_62) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_155 p ec83087_4450_1_62 ((by decide +kernel))).2

omit fit hm hL in
private theorem ec83087_4450_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_80)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_80)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_4450_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_73 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_73 p) → @LE.le Real Real.instLE (ec83087_4450_1_73 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_80) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_155 p ec83087_4450_1_80 ((by decide +kernel))).2

omit fit hm hL in
private theorem ec83087_4450_1_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_80)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_4450_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_73 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_374 p).2.1

omit fit hm hL in
private theorem ec83087_4450_1_378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_65 p) ec83087_4450_1_58)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_4450_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_65 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_4450_1_65 p) ec83087_4450_1_58 ((by decide +kernel))).2.2.1

omit fit hm hL in
private theorem ec83087_4450_1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_66)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_4450_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_73 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_372 p).2.1

omit fit hm hL in
private theorem ec83087_4450_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_4450_1_399 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_399 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_399 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_4450_1_399 p))) (And (@LT.lt Real Real.instLT (ec83087_4450_1_399 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_4450_1_399 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_399 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_4450_1_399 p))) (@LE.le Real Real.instLE (ec83087_4450_1_399 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_4450_1_399 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_4450_1_399 p)

omit fit hm hL in
private theorem ec83087_4450_1_435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_4450_1_434 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_4450_1_434 p))) (ec83087_4450_1_434 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_4450_1_434 p)

omit fit hm hL in
private theorem ec83087_4450_1_440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_4450_1_430 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_4450_1_430 p))) (ec83087_4450_1_430 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_4450_1_430 p)

omit fit hm hL in
private theorem ec83087_4450_1_447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_4450_1_434 p))) (ec83087_4450_1_434 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_435 p).2

omit fit hm hL in
private theorem ec83087_4450_1_448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_4450_1_430 p))) (ec83087_4450_1_430 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_440 p).2

omit fit hm hL in
private theorem ec83087_4450_1_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_4450_1_430 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_440 p).1

omit fit hm hL in
private theorem ec83087_4450_1_498 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_4450_1_402 ec83087_4450_1_70) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_4450_1_70) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_4450_1_70) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_4450_1_402 ec83087_4450_1_70 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit fit hm hL in
private theorem ec83087_4450_1_502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_311 p L) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_362 m ν) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_311 p L) (ec83087_4450_1_362 m ν))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_311 p L) → @LT.lt Real Real.instLT (ec83087_4450_1_362 m ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_311 p L) (ec83087_4450_1_362 m ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_4450_1_311 p L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_362 m ν) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_311 p L) (ec83087_4450_1_362 m ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_4450_1_311 p L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec83087_4450_1_362 m ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_311 p L) (ec83087_4450_1_362 m ν))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_311 p L) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_362 m ν) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_311 p L) (ec83087_4450_1_362 m ν))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_311 p L) → @LE.le Real Real.instLE (ec83087_4450_1_362 m ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_311 p L) (ec83087_4450_1_362 m ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_4450_1_311 p L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_362 m ν) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_311 p L) (ec83087_4450_1_362 m ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_4450_1_311 p L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_4450_1_362 m ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_311 p L) (ec83087_4450_1_362 m ν))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_311 p L) → @LE.le Real Real.instLE (ec83087_4450_1_311 p L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_311 p L) (ec83087_4450_1_362 m ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_362 m ν) → @LE.le Real Real.instLE (ec83087_4450_1_362 m ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_311 p L) (ec83087_4450_1_362 m ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_311 p L) (ec83087_4450_1_362 m ν)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_311 p L) (ec83087_4450_1_362 m ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_311 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_362 m ν)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_311 p L) (ec83087_4450_1_362 m ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_311 p L) (ec83087_4450_1_362 m ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_311 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_362 m ν)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_4450_1_311 p L) (ec83087_4450_1_362 m ν)

omit fit hm hL in
private theorem ec83087_4450_1_520 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_180 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec83087_4450_1_180 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_q842 ec83087_4450_1_180 ec83087_4450_1_106 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 ec83087_4450_1_59))

omit fit hm hL in
private theorem ec83087_4450_1_557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_430 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_430 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_4450_1_430 p)).2.1 (ec83087_4450_1_347 p)

omit fit hm hL in
private theorem ec83087_4450_1_558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_434 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_434 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_4450_1_434 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_4450_1_73 p) ec83087_4450_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1

omit fit hm hL in
private theorem ec83087_4450_1_563 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_4450_1_124 ec83087_4450_1_515 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_4450_1_124 ec83087_4450_1_515 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec83087_4450_1_124 ec83087_4450_1_515

omit fit hm hL in
private theorem ec83087_4450_1_564 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_4450_1_124 ec83087_4450_1_515 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_4450_1_124 ec83087_4450_1_515) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_124 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec83087_4450_1_124 ec83087_4450_1_515

omit fit hm hL in
private theorem ec83087_4450_1_567 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_4450_1_124 ec83087_4450_1_515 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_4450_1_124 ec83087_4450_1_515) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_124 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec83087_4450_1_124 ec83087_4450_1_515

omit fit hm hL in
private theorem ec83087_4450_1_569 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_4450_1_124 ec83087_4450_1_515 ec83087_4450_1_124 ec83087_4450_1_515 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec83087_4450_1_124 ec83087_4450_1_515

omit fit hm hL in
private theorem ec83087_4450_1_571 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_568 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_568 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_4450_1_568

omit fit hm hL in
private theorem ec83087_4450_1_572 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_568 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_568 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_4450_1_568

omit fit hm hL in
private theorem ec83087_4450_1_573 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_568 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_568 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_4450_1_568

omit fit hm hL in
private theorem ec83087_4450_1_590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_528 p) → @LE.le Real Real.instLE (ec83087_4450_1_71 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_528 p) (ec83087_4450_1_71 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_4450_1_528 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_71 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_528 p) (ec83087_4450_1_71 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_4450_1_528 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_4450_1_71 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_528 p) (ec83087_4450_1_71 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_528 p) → @LE.le Real Real.instLE (ec83087_4450_1_528 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_528 p) (ec83087_4450_1_71 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_71 p) → @LE.le Real Real.instLE (ec83087_4450_1_71 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_528 p) (ec83087_4450_1_71 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_528 p) (ec83087_4450_1_71 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_528 p) (ec83087_4450_1_71 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_528 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_71 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_528 p) (ec83087_4450_1_71 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_528 p) (ec83087_4450_1_71 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_528 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_71 p))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_4450_1_528 p) (ec83087_4450_1_71 p)).2.2.2.2.2

omit fit hm hL in
private theorem ec83087_4450_1_593 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_4450_1_85 ec83087_4450_1_546 ec83087_4450_1_85 ec83087_4450_1_546 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec83087_4450_1_85 ec83087_4450_1_546

omit fit hm hL in
private theorem ec83087_4450_1_596 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_4450_1_85 ec83087_4450_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_4450_1_85 ec83087_4450_1_546) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_85 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec83087_4450_1_85 ec83087_4450_1_546

omit fit hm hL in
private theorem ec83087_4450_1_599 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_4450_1_85 ec83087_4450_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_4450_1_85 ec83087_4450_1_546) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_85 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec83087_4450_1_85 ec83087_4450_1_546

omit fit hm hL in
private theorem ec83087_4450_1_600 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_591 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_591 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_4450_1_591

omit fit hm hL in
private theorem ec83087_4450_1_601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ν) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_528 p) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) ↦ @OAI.NumberTheory.ABC.Transport.Hermite.Fits.many (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (ec83087_4450_1_528 p) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν fit

omit fit hm hL in
private theorem ec83087_4450_1_603 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_591 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_591 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_4450_1_591

omit fit hm hL in
private theorem ec83087_4450_1_609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec83087_4450_1_403 (ec83087_4450_1_433 p)) (ec83087_4450_1_433 p) Bool.false (nat_lit 4) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_4450_1_403 (ec83087_4450_1_433 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 4))

omit fit hm hL in
private theorem ec83087_4450_1_638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_615 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_615 p) → @LT.lt Real Real.instLT L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_4450_1_615 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_4450_1_615 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_615 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_615 p) → @LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_4450_1_615 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_4450_1_615 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_4450_1_615 p) → @LE.le Real Real.instLE (ec83087_4450_1_615 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) L → @LE.le Real Real.instLE L (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_615 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_615 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_4450_1_615 p) L

omit fit hm hL in
private theorem ec83087_4450_1_651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_443 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_4450_1_449 p) (ec83087_4450_1_41 p)

omit fit hm hL in
private theorem ec83087_4450_1_655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_443 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_4450_1_443 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_4450_1_41 p) (ec83087_4450_1_449 p)

omit fit hm hL in
private theorem ec83087_4450_1_656 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_4450_1_221 ec83087_4450_1_595 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_4450_1_221 ec83087_4450_1_595) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_221 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec83087_4450_1_221 ec83087_4450_1_595

omit fit hm hL in
private theorem ec83087_4450_1_662 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_4450_1_221 ec83087_4450_1_595 ec83087_4450_1_221 ec83087_4450_1_595 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec83087_4450_1_221 ec83087_4450_1_595

omit fit hm hL in
private theorem ec83087_4450_1_663 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_4450_1_221 ec83087_4450_1_595 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_4450_1_221 ec83087_4450_1_595 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec83087_4450_1_221 ec83087_4450_1_595

omit fit hm hL in
private theorem ec83087_4450_1_664 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_4450_1_221 ec83087_4450_1_595 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_4450_1_221 ec83087_4450_1_595) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_221 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec83087_4450_1_221 ec83087_4450_1_595

omit fit hm hL in
private theorem ec83087_4450_1_666 :
    ∀ (m : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_54 m) :=
  fun (m : Nat) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) ↦ ec83087_4450_1_253 (ec83087_4450_1_54 m) ec83087_4450_1_520 (ec83087_4450_1_105 m hm₀).1

omit fit hm hL in
private theorem ec83087_4450_1_667 :
    ∀ (ν : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_46 ν) :=
  fun (ν : Nat) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_253 (ec83087_4450_1_46 ν) ec83087_4450_1_520 (ec83087_4450_1_105 ν hν₀).1

omit fit hm hL in
private theorem ec83087_4450_1_668 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_4450_1_657

omit fit hm hL in
private theorem ec83087_4450_1_670 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_657 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_657 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_4450_1_657

omit fit hm hL in
private theorem ec83087_4450_1_671 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_657 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_657 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_657 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_4450_1_657

omit fit hm hL in
private theorem ec83087_4450_1_673 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_657 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_4450_1_657

omit fit hm hL in
private theorem ec83087_4450_1_674 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_657 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_657 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_4450_1_657

omit fit hm hL in
private theorem ec83087_4450_1_675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_439 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_65 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_4450_1_439 p) (ec83087_4450_1_65 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec83087_4450_1_435 p).1

omit fit hm hL in
private theorem ec83087_4450_1_677 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_4450_1_123 ec83087_4450_1_619 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_4450_1_123 ec83087_4450_1_619 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec83087_4450_1_123 ec83087_4450_1_619

omit fit hm hL in
private theorem ec83087_4450_1_678 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_4450_1_135 ec83087_4450_1_623 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_4450_1_135 ec83087_4450_1_623) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_135 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec83087_4450_1_135 ec83087_4450_1_623

omit fit hm hL in
private theorem ec83087_4450_1_679 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_4450_1_123 ec83087_4450_1_619 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_4450_1_123 ec83087_4450_1_619) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec83087_4450_1_123 ec83087_4450_1_619

omit fit hm hL in
private theorem ec83087_4450_1_680 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_4450_1_123 ec83087_4450_1_619 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_4450_1_123 ec83087_4450_1_619) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec83087_4450_1_123 ec83087_4450_1_619

omit fit hm hL in
private theorem ec83087_4450_1_682 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_4450_1_123 ec83087_4450_1_619 ec83087_4450_1_123 ec83087_4450_1_619 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec83087_4450_1_123 ec83087_4450_1_619

omit fit hm hL in
private theorem ec83087_4450_1_683 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_4450_1_135 ec83087_4450_1_623 ec83087_4450_1_135 ec83087_4450_1_623 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec83087_4450_1_135 ec83087_4450_1_623

omit fit hm hL in
private theorem ec83087_4450_1_686 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_4450_1_135 ec83087_4450_1_623 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_4450_1_135 ec83087_4450_1_623) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_135 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec83087_4450_1_135 ec83087_4450_1_623

omit fit hm hL in
private theorem ec83087_4450_1_690 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_4450_1_135 ec83087_4450_1_623 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_4450_1_135 ec83087_4450_1_623 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec83087_4450_1_135 ec83087_4450_1_623

omit fit hm hL in
private theorem ec83087_4450_1_692 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_4450_1_689

omit fit hm hL in
private theorem ec83087_4450_1_693 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_684 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_684 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_4450_1_684

omit fit hm hL in
private theorem ec83087_4450_1_694 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_684 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_684 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_4450_1_684

omit fit hm hL in
private theorem ec83087_4450_1_695 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_689 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_4450_1_689

omit fit hm hL in
private theorem ec83087_4450_1_696 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_689 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_689 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_4450_1_689

omit fit hm hL in
private theorem ec83087_4450_1_697 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 ec83087_4450_1_86 ec83087_4450_1_641 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641

omit fit hm hL in
private theorem ec83087_4450_1_701 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641

omit fit hm hL in
private theorem ec83087_4450_1_704 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_86 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641

omit fit hm hL in
private theorem ec83087_4450_1_708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_4450_1_126 (ec83087_4450_1_650 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_4450_1_126 (ec83087_4450_1_650 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec83087_4450_1_126 (ec83087_4450_1_650 p)

omit fit hm hL in
private theorem ec83087_4450_1_711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_4450_1_126 (ec83087_4450_1_650 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_4450_1_126 (ec83087_4450_1_650 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_126 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec83087_4450_1_126 (ec83087_4450_1_650 p)

omit fit hm hL in
private theorem ec83087_4450_1_712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_4450_1_126 (ec83087_4450_1_650 p) ec83087_4450_1_126 (ec83087_4450_1_650 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec83087_4450_1_126 (ec83087_4450_1_650 p)

omit fit hm hL in
private theorem ec83087_4450_1_713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_4450_1_126 (ec83087_4450_1_650 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_4450_1_126 (ec83087_4450_1_650 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_126 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec83087_4450_1_126 (ec83087_4450_1_650 p)

omit fit hm hL in
private theorem ec83087_4450_1_717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_716 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_716 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_4450_1_716 p)

omit fit hm hL in
private theorem ec83087_4450_1_718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_716 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_716 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_4450_1_716 p)

omit fit hm hL in
private theorem ec83087_4450_1_719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_716 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_716 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_4450_1_716 p)

omit fit hm hL in
private theorem ec83087_4450_1_729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_4450_1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_313 p).1 (ec83087_4450_1_651 p)

omit fit hm hL in
private theorem ec83087_4450_1_732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_4450_1_57) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_314 p).1 (ec83087_4450_1_651 p)

omit fit hm hL in
private theorem ec83087_4450_1_740 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_4450_1_537) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_4450_1_537 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_4450_1_498

omit fit hm hL in
private theorem ec83087_4450_1_744 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_4450_1_106) ec83087_4450_1_273 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_4450_1_106)) (Nat.mul n ec83087_4450_1_273) :=
  ec83087_4450_1_668 ec83087_4450_1_106 ec83087_4450_1_273

omit fit hm hL in
private theorem ec83087_4450_1_748 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 ec83087_4450_1_725 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_4450_1_154 ec83087_4450_1_725) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_154 d) :=
  ec83087_4450_1_189 ec83087_4450_1_725

omit fit hm hL in
private theorem ec83087_4450_1_749 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 ec83087_4450_1_725 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 ec83087_4450_1_725 d t :=
  ec83087_4450_1_202 ec83087_4450_1_725

omit fit hm hL in
private theorem ec83087_4450_1_750 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 ec83087_4450_1_725 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_4450_1_154 ec83087_4450_1_725) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_154 d) :=
  ec83087_4450_1_228 ec83087_4450_1_725

omit fit hm hL in
private theorem ec83087_4450_1_751 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 ec83087_4450_1_725 ec83087_4450_1_154 ec83087_4450_1_725 :=
  ec83087_4450_1_219 ec83087_4450_1_725

omit fit hm hL in
private theorem ec83087_4450_1_753 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_752 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_752 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_4450_1_752

omit fit hm hL in
private theorem ec83087_4450_1_756 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_752 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_4450_1_752 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_4450_1_752

omit fit hm hL in
private theorem ec83087_4450_1_761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 (ec83087_4450_1_734 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_4450_1_154 (ec83087_4450_1_734 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_154 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_189 (ec83087_4450_1_734 p)

omit fit hm hL in
private theorem ec83087_4450_1_764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 (ec83087_4450_1_734 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_4450_1_154 (ec83087_4450_1_734 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_154 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_228 (ec83087_4450_1_734 p)

omit fit hm hL in
private theorem ec83087_4450_1_767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 (ec83087_4450_1_734 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 (ec83087_4450_1_734 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_202 (ec83087_4450_1_734 p)

omit fit hm hL in
private theorem ec83087_4450_1_769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 (ec83087_4450_1_734 p) ec83087_4450_1_154 (ec83087_4450_1_734 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_219 (ec83087_4450_1_734 p)

omit fit hm hL in
private theorem ec83087_4450_1_770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_763 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_763 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_4450_1_763 p)

omit fit hm hL in
private theorem ec83087_4450_1_771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_763 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_763 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_4450_1_763 p)

omit fit hm hL in
private theorem ec83087_4450_1_790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_311 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_253 (ec83087_4450_1_311 p L) ec83087_4450_1_520 (ec83087_4450_1_105 (ec83087_4450_1_229 p L) (@Fintype.card_pos (OAI.NumberTheory.ABC.Transport.Box (OAI.NumberTheory.ABC.Effective.Params.s p) L) (ec83087_4450_1_53 p L) (@OAI.NumberTheory.ABC.Transport.Box.instNonempty (OAI.NumberTheory.ABC.Effective.Params.s p) L))).1

omit fit hm hL in
private theorem ec83087_4450_1_796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p) ec83087_4450_1_88 (ec83087_4450_1_780 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p)

omit fit hm hL in
private theorem ec83087_4450_1_798 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_88 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p)

omit fit hm hL in
private theorem ec83087_4450_1_799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_88 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p)

omit fit hm hL in
private theorem ec83087_4450_1_807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero L :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_410 p) L (ec83087_4450_1_732 p) hL

omit fit hm hL in
private theorem ec83087_4450_1_813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec83087_4450_1_534 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec83087_4450_1_431 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_4450_1_534 p) (ec83087_4450_1_431 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_4450_1_106 (ec83087_4450_1_431 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

omit fit hm hL in
private theorem ec83087_4450_1_818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_4450_1_233 (ec83087_4450_1_794 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_4450_1_233 (ec83087_4450_1_794 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_233 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec83087_4450_1_233 (ec83087_4450_1_794 p)

omit fit hm hL in
private theorem ec83087_4450_1_819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_4450_1_233 (ec83087_4450_1_794 p) ec83087_4450_1_233 (ec83087_4450_1_794 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec83087_4450_1_233 (ec83087_4450_1_794 p)

omit fit hm hL in
private theorem ec83087_4450_1_821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_4450_1_233 (ec83087_4450_1_794 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_4450_1_233 (ec83087_4450_1_794 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec83087_4450_1_233 (ec83087_4450_1_794 p)

omit fit hm hL in
private theorem ec83087_4450_1_822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_4450_1_233 (ec83087_4450_1_794 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_4450_1_233 (ec83087_4450_1_794 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_233 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec83087_4450_1_233 (ec83087_4450_1_794 p)

omit fit hm hL in
private theorem ec83087_4450_1_823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_820 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_820 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_820 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_4450_1_820 p)

omit fit hm hL in
private theorem ec83087_4450_1_824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_820 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_820 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_4450_1_820 p)

omit fit hm hL in
private theorem ec83087_4450_1_825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_820 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_820 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_820 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_4450_1_820 p)

omit fit hm hL in
private theorem ec83087_4450_1_826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_820 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_820 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_4450_1_820 p)

omit fit hm hL in
private theorem ec83087_4450_1_827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_820 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_820 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_4450_1_820 p)

omit fit hm hL in
private theorem ec83087_4450_1_857 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_4450_1_124 ec83087_4450_1_515 ec83087_4450_1_76 ec83087_4450_1_416 :=
  ec83087_4450_1_563 ec83087_4450_1_76 ec83087_4450_1_45 ec83087_4450_1_416 ec83087_4450_1_569

omit fit hm hL in
private theorem ec83087_4450_1_887 :
    ∀ (m ν : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_54 m) (ec83087_4450_1_46 ν)) :=
  fun (m ν : Nat) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ (ec83087_4450_1_256 m ν).1 (ec83087_4450_1_666 m hm₀) (ec83087_4450_1_667 ν hν₀)

omit fit hm hL in
private theorem ec83087_4450_1_888 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_4450_1_85 ec83087_4450_1_546 ec83087_4450_1_38 ec83087_4450_1_286 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec83087_4450_1_85 ec83087_4450_1_546 ec83087_4450_1_38 ec83087_4450_1_423 ec83087_4450_1_286 ec83087_4450_1_593

omit fit hm hL in
private theorem ec83087_4450_1_950 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_4450_1_221 ec83087_4450_1_595 ec83087_4450_1_150 ec83087_4450_1_509 :=
  ec83087_4450_1_663 ec83087_4450_1_150 ec83087_4450_1_45 ec83087_4450_1_509 ec83087_4450_1_662

omit fit hm hL in
private theorem ec83087_4450_1_952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_606 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_46 ν) (ec83087_4450_1_606 p) (ec83087_4450_1_667 ν hν₀) (ec83087_4450_1_601 p m ν fit)

omit fit hm hL in
private theorem ec83087_4450_1_956 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_4450_1_123 ec83087_4450_1_619 ec83087_4450_1_79 ec83087_4450_1_544 :=
  ec83087_4450_1_677 ec83087_4450_1_79 ec83087_4450_1_47 ec83087_4450_1_544 ec83087_4450_1_682

omit fit hm hL in
private theorem ec83087_4450_1_957 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_4450_1_135 ec83087_4450_1_623 ec83087_4450_1_82 ec83087_4450_1_414 :=
  ec83087_4450_1_690 ec83087_4450_1_82 ec83087_4450_1_423 ec83087_4450_1_414 ec83087_4450_1_683

omit fit hm hL in
private theorem ec83087_4450_1_962 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_4450_1_124 ec83087_4450_1_515 ec83087_4450_1_33 ec83087_4450_1_301 :=
  ec83087_4450_1_563 ec83087_4450_1_33 ec83087_4450_1_48 ec83087_4450_1_301 ec83087_4450_1_857

omit fit hm hL in
private theorem ec83087_4450_1_964 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 ec83087_4450_1_18 ec83087_4450_1_259 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 ec83087_4450_1_18 ec83087_4450_1_537 ec83087_4450_1_259 ec83087_4450_1_697

omit fit hm hL in
private theorem ec83087_4450_1_972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_4450_1_126 (ec83087_4450_1_650 p) ec83087_4450_1_83 (ec83087_4450_1_565 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_708 p ec83087_4450_1_83 (ec83087_4450_1_153 p) (ec83087_4450_1_565 p) (ec83087_4450_1_712 p)

omit fit hm hL in
private theorem ec83087_4450_1_993 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 ec83087_4450_1_725 ec83087_4450_1_74 ec83087_4450_1_649 :=
  ec83087_4450_1_749 ec83087_4450_1_74 ec83087_4450_1_42 ec83087_4450_1_649 ec83087_4450_1_751

omit fit hm hL in
private theorem ec83087_4450_1_999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 (ec83087_4450_1_734 p) ec83087_4450_1_74 ec83087_4450_1_652 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_767 p ec83087_4450_1_74 (ec83087_4450_1_153 p) ec83087_4450_1_652 (ec83087_4450_1_769 p)

omit fit hm hL in
private theorem ec83087_4450_1_1008 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_4450_1_135 ec83087_4450_1_623 ec83087_4450_1_12 ec83087_4450_1_208 :=
  ec83087_4450_1_690 ec83087_4450_1_12 ec83087_4450_1_106 ec83087_4450_1_208 ec83087_4450_1_957

omit fit hm hL in
private theorem ec83087_4450_1_1011 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_4450_1_221 ec83087_4450_1_595 ec83087_4450_1_87 ec83087_4450_1_415 :=
  ec83087_4450_1_663 ec83087_4450_1_87 ec83087_4450_1_42 ec83087_4450_1_415 ec83087_4450_1_950

omit fit hm hL in
private theorem ec83087_4450_1_1030 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p) ec83087_4450_1_34 (ec83087_4450_1_483 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p) ec83087_4450_1_34 (ec83087_4450_1_615 p) (ec83087_4450_1_483 p) (ec83087_4450_1_796 p)

omit fit hm hL in
private theorem ec83087_4450_1_1032 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_4450_1_123 ec83087_4450_1_619 ec83087_4450_1_13 ec83087_4450_1_291 :=
  ec83087_4450_1_677 ec83087_4450_1_13 ec83087_4450_1_423 ec83087_4450_1_291 ec83087_4450_1_956

omit fit hm hL in
private theorem ec83087_4450_1_1048 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_4450_1_233 (ec83087_4450_1_794 p) ec83087_4450_1_125 (ec83087_4450_1_665 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_821 p ec83087_4450_1_125 ec83087_4450_1_423 (ec83087_4450_1_665 p) (ec83087_4450_1_819 p)

omit fit hm hL in
private theorem ec83087_4450_1_1049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_4450_1_126 (ec83087_4450_1_650 p) ec83087_4450_1_25 ec83087_4450_1_281 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_708 p ec83087_4450_1_25 (ec83087_4450_1_450 p) ec83087_4450_1_281 (ec83087_4450_1_972 p)

omit fit hm hL in
private theorem ec83087_4450_1_1061 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_4450_1_221 ec83087_4450_1_595 ec83087_4450_1_24 ec83087_4450_1_284 :=
  ec83087_4450_1_663 ec83087_4450_1_24 ec83087_4450_1_47 ec83087_4450_1_284 ec83087_4450_1_1011

omit fit hm hL in
private theorem ec83087_4450_1_1068 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 ec83087_4450_1_725 ec83087_4450_1_5 ec83087_4450_1_589 :=
  ec83087_4450_1_749 ec83087_4450_1_5 ec83087_4450_1_106 ec83087_4450_1_589 ec83087_4450_1_993

omit fit hm hL in
private theorem ec83087_4450_1_1073 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_4450_1_154 (ec83087_4450_1_734 p) ec83087_4450_1_5 ec83087_4450_1_260 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_767 p ec83087_4450_1_5 ec83087_4450_1_556 ec83087_4450_1_260 (ec83087_4450_1_999 p)

omit fit hm hL in
private theorem ec83087_4450_1_1081 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_4450_1_221 ec83087_4450_1_595) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_4450_1_106) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_221 (nat_lit 1)) :=
  ec83087_4450_1_664 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_4450_1_1061

omit fit hm hL in
private theorem ec83087_4450_1_1087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_4450_1_233 (ec83087_4450_1_794 p) ec83087_4450_1_78 ec83087_4450_1_453 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_821 p ec83087_4450_1_78 (ec83087_4450_1_450 p) ec83087_4450_1_453 (ec83087_4450_1_1048 p)

omit fit hm hL in
private theorem ec83087_4450_1_1110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_4450_1_233 (ec83087_4450_1_794 p) ec83087_4450_1_35 ec83087_4450_1_258 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_821 p ec83087_4450_1_35 ec83087_4450_1_169 ec83087_4450_1_258 (ec83087_4450_1_1087 p)

omit fit hm hL in
private theorem ec83087_4450_1_1120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_4450_1_233 (ec83087_4450_1_794 p)) ec83087_4450_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_233 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_822 p (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec83087_4450_1_1110 p)

omit fit hm hL in
private theorem ec83087_4450_1_1138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31374352355648677618359019277449953280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31374352355648677618359019277449953280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31374352355648677618359019277449953280) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_4450_1_1141 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_4450_1_1141 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_4450_1_1141 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_4450_1_1141 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_4450_1_1141 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_4450_1_1141 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_4450_1_1141 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_4450_1_1141 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_4450_1_1141 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) ec83087_4450_1_106 ec83087_4450_1_605 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_4450_1_106) (Nat.mul n ec83087_4450_1_605) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1151 p L ec83087_4450_1_106 ec83087_4450_1_605

omit fit hm hL in
private theorem ec83087_4450_1_1172 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_537 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_4450_1_86 ec83087_4450_1_641 (Nat.add ec83087_4450_1_310 ec83087_4450_1_411) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_537 (nat_lit 0) (ec83087_4450_1_95 ec83087_4450_1_18) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_4450_1_703) (ec83087_4450_1_701 ec83087_4450_1_18 ec83087_4450_1_537 ec83087_4450_1_259 ec83087_4450_1_697) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_4450_1_703 ec83087_4450_1_310 ec83087_4450_1_411 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_4450_1_703 ec83087_4450_1_227 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_4450_1_703 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_106 (nat_lit 0) ec83087_4450_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_4450_1_703) (ec83087_4450_1_704 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_4450_1_964) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_4450_1_703 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_4450_1_106) ec83087_4450_1_537 ec83087_4450_1_234 ec83087_4450_1_247 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_4450_1_703 ec83087_4450_1_106 ec83087_4450_1_129 (nat_lit 10000000000) (ec83087_4450_1_701 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_4450_1_964)) (ec83087_4450_1_704 ec83087_4450_1_18 ec83087_4450_1_537 ec83087_4450_1_259 ec83087_4450_1_697) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_4450_1_537 ec83087_4450_1_106 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_4450_1_498)))

omit fit hm hL in
private theorem ec83087_4450_1_1174 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_4450_1_537) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_73 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_4450_1_537 (ec83087_4450_1_73 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec83087_4450_1_1172

omit fit hm hL in
private theorem ec83087_4450_1_1175 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_73 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_537 (ec83087_4450_1_73 p) ec83087_4450_1_1172 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

omit fit hm hL in
private theorem ec83087_4450_1_1176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_4450_1_73 p) ec83087_4450_1_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_4450_1_372 p).1 (ec83087_4450_1_1175 p)

omit fit hm hL in
private theorem ec83087_4450_1_1179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_615 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_433 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec83087_4450_1_615 p) (ec83087_4450_1_433 p) Bool.false (nat_lit 4) (nat_lit 1) (ec83087_4450_1_609 p) ((by decide +kernel))).1 (ec83087_4450_1_1176 p)

omit fit hm hL in
private theorem ec83087_4450_1_1190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4671127667262995675452775291535130485166080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4671127667262995675452775291535130485166080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4671127667262995675452775291535130485166080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_4450_1_1189 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_106 ec83087_4450_1_768 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_4450_1_106) (Nat.mul n ec83087_4450_1_768) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1195 p L m ν ec83087_4450_1_106 ec83087_4450_1_768

omit fit hm hL in
private theorem ec83087_4450_1_1204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_43 p) ec83087_4450_1_908 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec83087_4450_1_43 p)) (Nat.mul n ec83087_4450_1_908) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1195 p L m ν (ec83087_4450_1_43 p) ec83087_4450_1_908

omit fit hm hL in
private theorem ec83087_4450_1_1205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_559 (ec83087_4450_1_1131 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_559 (ec83087_4450_1_0 L) (ec83087_4450_1_1131 p L) (ec83087_4450_1_1140 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_4450_1_615 p) L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_4450_1_615 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false L)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ (ec83087_4450_1_638 p L).2.2.2.2.2.2.2.2.2.2.1 ((ec83087_4450_1_638 p L).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 20) ec83087_4450_1_88 (ec83087_4450_1_780 p) (Nat.add ec83087_4450_1_304 ec83087_4450_1_400) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_615 p) (nat_lit 0) (ec83087_4450_1_102 ec83087_4450_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_4450_1_800 p)) (ec83087_4450_1_799 p ec83087_4450_1_34 (ec83087_4450_1_615 p) (ec83087_4450_1_483 p) (ec83087_4450_1_796 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_4450_1_800 p) ec83087_4450_1_304 ec83087_4450_1_400 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_4450_1_800 p) ec83087_4450_1_232 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_4450_1_800 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_433 p) (nat_lit 0) ec83087_4450_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_4450_1_800 p)) (ec83087_4450_1_798 p (nat_lit 1) (ec83087_4450_1_433 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec83087_4450_1_1030 p)) (ec83087_4450_1_1176 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_4450_1_800 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_433 p)) (ec83087_4450_1_615 p) ec83087_4450_1_248 ec83087_4450_1_195 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_4450_1_800 p) (ec83087_4450_1_433 p) ec83087_4450_1_136 (nat_lit 4) (ec83087_4450_1_799 p (nat_lit 1) (ec83087_4450_1_433 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec83087_4450_1_1030 p))) (ec83087_4450_1_798 p ec83087_4450_1_34 (ec83087_4450_1_615 p) (ec83087_4450_1_483 p) (ec83087_4450_1_796 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_4450_1_615 p) (ec83087_4450_1_433 p) Bool.false (nat_lit 4) (nat_lit 0) (ec83087_4450_1_609 p))))) (ec83087_4450_1_807 p L hL))

omit fit hm hL in
private theorem ec83087_4450_1_1209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_542 (ec83087_4450_1_1124 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_542 (ec83087_4450_1_631 p) (ec83087_4450_1_1124 p L) (ec83087_4450_1_1205 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_530 (ec83087_4450_1_1116 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_530 (ec83087_4450_1_691 p L) (ec83087_4450_1_1116 p L) (ec83087_4450_1_1209 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_549 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_747) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_747 (ec83087_4450_1_549 p) (ec83087_4450_1_1187 p L m ν) (ec83087_4450_1_1193 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_747 (ec83087_4450_1_1187 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_747 (ec83087_4450_1_549 p) (ec83087_4450_1_1187 p L m ν) (ec83087_4450_1_1193 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_524 (ec83087_4450_1_1113 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_524 ec83087_4450_1_47 (ec83087_4450_1_1113 p L) (ec83087_4450_1_1211 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_513 (ec83087_4450_1_1105 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_513 (ec83087_4450_1_376 p L) (ec83087_4450_1_1105 p) (ec83087_4450_1_1214 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1216 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_657 (Nat.add ec83087_4450_1_517 ec83087_4450_1_806) (Bool.or Bool.true Bool.true) :=
  ec83087_4450_1_671 ec83087_4450_1_517 ec83087_4450_1_806 Bool.true Bool.true (ec83087_4450_1_670 ec83087_4450_1_497 Bool.true (nat_lit 12799) (ec83087_4450_1_674 ec83087_4450_1_164 ec83087_4450_1_94 ec83087_4450_1_327 ec83087_4450_1_360 (ec83087_4450_1_744 (nat_lit 69) ec83087_4450_1_1081) (ec83087_4450_1_673 ec83087_4450_1_47 ec83087_4450_1_316 (nat_lit 100) (ec83087_4450_1_656 ec83087_4450_1_24 ec83087_4450_1_47 ec83087_4450_1_284 ec83087_4450_1_1011)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec83087_4450_1_123 ec83087_4450_1_619 (Nat.add ec83087_4450_1_460 ec83087_4450_1_489) ec83087_4450_1_164 ec83087_4450_1_94 (Nat.mul (nat_lit 69) ec83087_4450_1_203) (Nat.mul (nat_lit 100) ec83087_4450_1_344) (ec83087_4450_1_693 ec83087_4450_1_106 ec83087_4450_1_203 (nat_lit 69) (ec83087_4450_1_680 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_4450_1_1032)) (ec83087_4450_1_694 ec83087_4450_1_47 ec83087_4450_1_344 (nat_lit 100) (ec83087_4450_1_679 ec83087_4450_1_79 ec83087_4450_1_47 ec83087_4450_1_544 ec83087_4450_1_682)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_4450_1_684 ec83087_4450_1_460 ec83087_4450_1_489 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_4450_1_684 ec83087_4450_1_164 ec83087_4450_1_438 ec83087_4450_1_263 ec83087_4450_1_331 (ec83087_4450_1_694 ec83087_4450_1_106 ec83087_4450_1_237 (nat_lit 69) (ec83087_4450_1_679 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_4450_1_1032)) (ec83087_4450_1_693 ec83087_4450_1_423 ec83087_4450_1_288 (nat_lit 100) (ec83087_4450_1_680 ec83087_4450_1_13 ec83087_4450_1_423 ec83087_4450_1_291 ec83087_4450_1_956)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_4450_1_684 ec83087_4450_1_456 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_4450_1_684 ec83087_4450_1_423 ec83087_4450_1_47 ec83087_4450_1_289 ec83087_4450_1_315 (ec83087_4450_1_679 ec83087_4450_1_13 ec83087_4450_1_423 ec83087_4450_1_291 ec83087_4450_1_956) (ec83087_4450_1_680 ec83087_4450_1_79 ec83087_4450_1_47 ec83087_4450_1_544 ec83087_4450_1_682) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec83087_4450_1_671 ec83087_4450_1_538 ec83087_4450_1_642 Bool.true Bool.false (ec83087_4450_1_670 ec83087_4450_1_526 Bool.true (nat_lit 99) (ec83087_4450_1_674 ec83087_4450_1_182 ec83087_4450_1_98 ec83087_4450_1_335 ec83087_4450_1_394 (ec83087_4450_1_744 (nat_lit 20493) ec83087_4450_1_1081) (ec83087_4450_1_673 ec83087_4450_1_45 ec83087_4450_1_384 (nat_lit 1280) (ec83087_4450_1_656 ec83087_4450_1_150 ec83087_4450_1_45 ec83087_4450_1_509 ec83087_4450_1_662)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec83087_4450_1_124 ec83087_4450_1_515 (Nat.add ec83087_4450_1_490 ec83087_4450_1_503) ec83087_4450_1_182 ec83087_4450_1_98 (Nat.mul (nat_lit 20493) ec83087_4450_1_205) (Nat.mul (nat_lit 1280) ec83087_4450_1_332) (ec83087_4450_1_572 ec83087_4450_1_106 ec83087_4450_1_205 (nat_lit 20493) (ec83087_4450_1_564 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_4450_1_962)) (ec83087_4450_1_573 ec83087_4450_1_45 ec83087_4450_1_332 (nat_lit 1280) (ec83087_4450_1_567 ec83087_4450_1_76 ec83087_4450_1_45 ec83087_4450_1_416 ec83087_4450_1_569)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_4450_1_568 ec83087_4450_1_490 ec83087_4450_1_503 Bool.true Bool.false (ec83087_4450_1_571 ec83087_4450_1_465 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_4450_1_568 ec83087_4450_1_182 ec83087_4450_1_116 ec83087_4450_1_257 ec83087_4450_1_326 (ec83087_4450_1_573 ec83087_4450_1_106 ec83087_4450_1_194 (nat_lit 20493) (ec83087_4450_1_567 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_4450_1_962)) (ec83087_4450_1_572 ec83087_4450_1_48 ec83087_4450_1_297 (nat_lit 12800) (ec83087_4450_1_564 ec83087_4450_1_33 ec83087_4450_1_48 ec83087_4450_1_301 ec83087_4450_1_857)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec83087_4450_1_135 ec83087_4450_1_623 (Nat.add ec83087_4450_1_519 ec83087_4450_1_505) ec83087_4450_1_182 ec83087_4450_1_116 (Nat.mul (nat_lit 20493) ec83087_4450_1_292) (Nat.mul (nat_lit 12800) ec83087_4450_1_192) (ec83087_4450_1_695 ec83087_4450_1_106 ec83087_4450_1_292 (nat_lit 20493) (ec83087_4450_1_686 ec83087_4450_1_12 ec83087_4450_1_106 ec83087_4450_1_208 ec83087_4450_1_957)) (ec83087_4450_1_692 ec83087_4450_1_48 ec83087_4450_1_192 (nat_lit 12800) (ec83087_4450_1_678 (nat_lit 1) ec83087_4450_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_4450_1_1008)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_4450_1_689 ec83087_4450_1_519 ec83087_4450_1_505 Bool.true Bool.false (ec83087_4450_1_696 ec83087_4450_1_499 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_4450_1_689 ec83087_4450_1_164 ec83087_4450_1_438 ec83087_4450_1_324 ec83087_4450_1_367 (ec83087_4450_1_692 ec83087_4450_1_106 ec83087_4450_1_300 (nat_lit 69) (ec83087_4450_1_678 ec83087_4450_1_12 ec83087_4450_1_106 ec83087_4450_1_208 ec83087_4450_1_957)) (ec83087_4450_1_695 ec83087_4450_1_423 ec83087_4450_1_320 (nat_lit 100) (ec83087_4450_1_686 ec83087_4450_1_82 ec83087_4450_1_423 ec83087_4450_1_414 ec83087_4450_1_683)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec83087_4450_1_696 ec83087_4450_1_482 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec83087_4450_1_689 ec83087_4450_1_437 ec83087_4450_1_96 ec83087_4450_1_368 ec83087_4450_1_267 (ec83087_4450_1_692 ec83087_4450_1_423 ec83087_4450_1_341 (nat_lit 594) (ec83087_4450_1_678 ec83087_4450_1_82 ec83087_4450_1_423 ec83087_4450_1_414 ec83087_4450_1_683)) (ec83087_4450_1_695 ec83087_4450_1_48 ec83087_4450_1_241 (nat_lit 256) (ec83087_4450_1_686 (nat_lit 1) ec83087_4450_1_48 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_4450_1_1008)) ec83087_4450_1_312)))))) (ec83087_4450_1_571 ec83087_4450_1_481 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_4450_1_568 ec83087_4450_1_122 ec83087_4450_1_45 ec83087_4450_1_338 ec83087_4450_1_328 (ec83087_4450_1_573 ec83087_4450_1_48 ec83087_4450_1_302 (nat_lit 10) (ec83087_4450_1_567 ec83087_4450_1_33 ec83087_4450_1_48 ec83087_4450_1_301 ec83087_4450_1_857)) (ec83087_4450_1_564 ec83087_4450_1_76 ec83087_4450_1_45 ec83087_4450_1_416 ec83087_4450_1_569) ec83087_4450_1_161)))))) (ec83087_4450_1_670 ec83087_4450_1_628 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_4450_1_657 ec83087_4450_1_276 ec83087_4450_1_42 ec83087_4450_1_525 ec83087_4450_1_363 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec83087_4450_1_657 ec83087_4450_1_100 ec83087_4450_1_45 ec83087_4450_1_370 ec83087_4450_1_388 (ec83087_4450_1_668 ec83087_4450_1_47 ec83087_4450_1_339 (nat_lit 10) (ec83087_4450_1_664 ec83087_4450_1_24 ec83087_4450_1_47 ec83087_4450_1_284 ec83087_4450_1_1011)) (ec83087_4450_1_664 ec83087_4450_1_150 ec83087_4450_1_45 ec83087_4450_1_509 ec83087_4450_1_662)) (ec83087_4450_1_656 ec83087_4450_1_87 ec83087_4450_1_42 ec83087_4450_1_415 ec83087_4450_1_950) ec83087_4450_1_307)))

omit fit hm hL in
private theorem ec83087_4450_1_1217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_4450_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570 ec83087_4450_1_500) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1139 p L ec83087_4450_1_500 ec83087_4450_1_49 (ec83087_4450_1_1101 p) (ec83087_4450_1_1215 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) ec83087_4450_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570 ec83087_4450_1_500) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1138 p L ec83087_4450_1_500 ec83087_4450_1_49 (ec83087_4450_1_1101 p) (ec83087_4450_1_1215 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_500 (ec83087_4450_1_1101 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_500 ec83087_4450_1_49 (ec83087_4450_1_1101 p) (ec83087_4450_1_1215 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1222 :
    @LT.lt Real Real.instLT ec83087_4450_1_170 ec83087_4450_1_107 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec83087_4450_1_221 ec83087_4450_1_595 (Nat.add ec83087_4450_1_517 ec83087_4450_1_806) ec83087_4450_1_170 ec83087_4450_1_107 (Nat.mul (nat_lit 5865) ec83087_4450_1_285) (Nat.mul (nat_lit 256) ec83087_4450_1_371) (ec83087_4450_1_673 ec83087_4450_1_106 ec83087_4450_1_285 (nat_lit 5865) (ec83087_4450_1_656 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_4450_1_1061)) (ec83087_4450_1_668 ec83087_4450_1_42 ec83087_4450_1_371 (nat_lit 256) (ec83087_4450_1_664 ec83087_4450_1_87 ec83087_4450_1_42 ec83087_4450_1_415 ec83087_4450_1_950)) (nat_lit 499) ((by decide +kernel)) ec83087_4450_1_1216

omit fit hm hL in
private theorem ec83087_4450_1_1223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) ec83087_4450_1_121 ec83087_4450_1_762 → @Eq Real ec83087_4450_1_49 ec83087_4450_1_121 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_742 ec83087_4450_1_762) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1148 p L ec83087_4450_1_49 ec83087_4450_1_121 ec83087_4450_1_742 ec83087_4450_1_762 (ec83087_4450_1_1217 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_485 (ec83087_4450_1_1089 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_485 (ec83087_4450_1_451 p) (ec83087_4450_1_1089 p) (ec83087_4450_1_1219 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (ec83087_4450_1_451 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570 ec83087_4450_1_485) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1138 p L ec83087_4450_1_485 (ec83087_4450_1_451 p) (ec83087_4450_1_1089 p) (ec83087_4450_1_1219 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_451 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570 ec83087_4450_1_485) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1139 p L ec83087_4450_1_485 (ec83087_4450_1_451 p) (ec83087_4450_1_1089 p) (ec83087_4450_1_1219 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_741 (ec83087_4450_1_1185 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_741 (ec83087_4450_1_616 p) (ec83087_4450_1_1185 p L m ν) (ec83087_4450_1_1213 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_616 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_741) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_741 (ec83087_4450_1_616 p) (ec83087_4450_1_1185 p L m ν) (ec83087_4450_1_1213 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_616 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_741) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_741 (ec83087_4450_1_616 p) (ec83087_4450_1_1185 p L m ν) (ec83087_4450_1_1213 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (Nat.add (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) s → @LE.le Real Real.instLE x y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210)

omit fit hm hL in
private theorem ec83087_4450_1_1231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1207 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1210 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1207 ec83087_4450_1_1210

omit fit hm hL in
private theorem ec83087_4450_1_1232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1207 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1210 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1231 p L m ν Bool.true

omit fit hm hL in
private theorem ec83087_4450_1_1233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1207 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1210 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1232 p L m ν Bool.true

omit fit hm hL in
private theorem ec83087_4450_1_1234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_393 p) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (Nat.add (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) s → @LE.le Real Real.instLE (ec83087_4450_1_393 p) y :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1230 p L m ν (ec83087_4450_1_393 p)

omit fit hm hL in
private theorem ec83087_4450_1_1235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_393 p) kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_351 p L))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (Nat.add (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) s → @LE.le Real Real.instLE (ec83087_4450_1_393 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_351 p L)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1234 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_351 p L))

omit fit hm hL in
private theorem ec83087_4450_1_1236 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_752 (Nat.add ec83087_4450_1_322 ec83087_4450_1_361) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_4450_1_752 ec83087_4450_1_170 ec83087_4450_1_107 ec83087_4450_1_322 ec83087_4450_1_361 (ec83087_4450_1_756 ec83087_4450_1_106 ec83087_4450_1_278 (nat_lit 5865) (ec83087_4450_1_750 ec83087_4450_1_5 ec83087_4450_1_106 ec83087_4450_1_589 ec83087_4450_1_993)) (ec83087_4450_1_753 ec83087_4450_1_42 ec83087_4450_1_333 (nat_lit 256) (ec83087_4450_1_748 ec83087_4450_1_74 ec83087_4450_1_42 ec83087_4450_1_649 ec83087_4450_1_751)) ec83087_4450_1_1222

omit fit hm hL in
private theorem ec83087_4450_1_1237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_393 p) (ec83087_4450_1_759 ec83087_4450_1_561) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_351 p L))) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (Nat.add (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) (Nat.mul (Nat.succ n) (Nat.add ky (ec83087_4450_1_759 ec83087_4450_1_561))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) s → @LE.le Real Real.instLE (ec83087_4450_1_393 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_351 p L)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1235 p L m ν (ec83087_4450_1_759 ec83087_4450_1_561)

omit fit hm hL in
private theorem ec83087_4450_1_1238 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_752 ec83087_4450_1_475 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_752 (Nat.add ec83087_4450_1_494 ec83087_4450_1_475) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_4450_1_752 ec83087_4450_1_494 ec83087_4450_1_475 Bool.true Bool.false ec83087_4450_1_1236

omit fit hm hL in
private theorem ec83087_4450_1_1239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_393 p) (ec83087_4450_1_759 ec83087_4450_1_561) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_351 p L))) (Nat.mul (nat_lit 4) ec83087_4450_1_850) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (Nat.add (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec83087_4450_1_850) (ec83087_4450_1_759 ec83087_4450_1_561))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) s → @LE.le Real Real.instLE (ec83087_4450_1_393 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_351 p L)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1237 p L m ν (Nat.mul (nat_lit 4) ec83087_4450_1_850)

omit fit hm hL in
private theorem ec83087_4450_1_1240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (ec83087_4450_1_230 p) ec83087_4450_1_685 → @Eq Real (ec83087_4450_1_451 p) (ec83087_4450_1_230 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_737 ec83087_4450_1_685) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1148 p L (ec83087_4450_1_451 p) (ec83087_4450_1_230 p) ec83087_4450_1_737 ec83087_4450_1_685 (ec83087_4450_1_1226 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) ec83087_4450_1_49 ec83087_4450_1_743 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_451 p) ec83087_4450_1_49) (Nat.add ec83087_4450_1_738 ec83087_4450_1_743) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1146 p L (ec83087_4450_1_451 p) ec83087_4450_1_49 ec83087_4450_1_738 ec83087_4450_1_743 (ec83087_4450_1_1225 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_645 p) ec83087_4450_1_810 → @Eq Real (ec83087_4450_1_645 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_4450_1_549 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_948 ec83087_4450_1_810) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1202 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_4450_1_549 p)) (ec83087_4450_1_645 p) ec83087_4450_1_948 ec83087_4450_1_810 (ec83087_4450_1_1196 p L m ν (ec83087_4450_1_549 p) ec83087_4450_1_945 (nat_lit 2) (ec83087_4450_1_1192 p L m ν ec83087_4450_1_747 (ec83087_4450_1_549 p) (ec83087_4450_1_1187 p L m ν) (ec83087_4450_1_1193 p L m ν)))

omit fit hm hL in
private theorem ec83087_4450_1_1243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_466 (ec83087_4450_1_1082 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_466 (ec83087_4450_1_43 p) (ec83087_4450_1_1082 p) (ec83087_4450_1_1224 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_43 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570 ec83087_4450_1_466) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1139 p L ec83087_4450_1_466 (ec83087_4450_1_43 p) (ec83087_4450_1_1082 p) (ec83087_4450_1_1224 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (ec83087_4450_1_43 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570 ec83087_4450_1_466) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1138 p L ec83087_4450_1_466 (ec83087_4450_1_43 p) (ec83087_4450_1_1082 p) (ec83087_4450_1_1224 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1246 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_4450_1_752 (Nat.add ec83087_4450_1_494 ec83087_4450_1_475) (Bool.or Bool.true Bool.false) :=
  ec83087_4450_1_1238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_4450_1_752 ec83087_4450_1_436 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_4450_1_752 ec83087_4450_1_42 ec83087_4450_1_556 ec83087_4450_1_319 ec83087_4450_1_225 (ec83087_4450_1_750 ec83087_4450_1_74 ec83087_4450_1_42 ec83087_4450_1_649 ec83087_4450_1_751) (ec83087_4450_1_748 (nat_lit 1) ec83087_4450_1_556 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_4450_1_1068) ec83087_4450_1_740))

omit fit hm hL in
private theorem ec83087_4450_1_1247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec83087_4450_1_43 p))) (Nat.mul (nat_lit 200) ec83087_4450_1_730) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1143 p L (ec83087_4450_1_43 p) ec83087_4450_1_730 (nat_lit 200) (ec83087_4450_1_1244 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 101) (ec83087_4450_1_43 p)) (Nat.mul (nat_lit 101) ec83087_4450_1_731) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1151 p L (ec83087_4450_1_43 p) ec83087_4450_1_731 (nat_lit 101) (ec83087_4450_1_1245 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (ec83087_4450_1_430 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570 ec83087_4450_1_441) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1138 p L ec83087_4450_1_441 (ec83087_4450_1_430 p) (ec83087_4450_1_1071 p) (ec83087_4450_1_1243 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_430 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570 ec83087_4450_1_441) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1139 p L ec83087_4450_1_441 (ec83087_4450_1_430 p) (ec83087_4450_1_1071 p) (ec83087_4450_1_1243 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_441 (ec83087_4450_1_1071 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_441 (ec83087_4450_1_430 p) (ec83087_4450_1_1071 p) (ec83087_4450_1_1243 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1252 :
    @LT.lt Real Real.instLT ec83087_4450_1_170 ec83087_4450_1_566 :=
  ec83087_4450_1_213 ec83087_4450_1_725 (Nat.add ec83087_4450_1_494 ec83087_4450_1_475) ec83087_4450_1_170 ec83087_4450_1_566 (Nat.mul (nat_lit 5865) ec83087_4450_1_272) (Nat.mul (nat_lit 256) ec83087_4450_1_201) (ec83087_4450_1_753 ec83087_4450_1_106 ec83087_4450_1_272 (nat_lit 5865) (ec83087_4450_1_748 ec83087_4450_1_5 ec83087_4450_1_106 ec83087_4450_1_589 ec83087_4450_1_993)) (ec83087_4450_1_756 ec83087_4450_1_556 ec83087_4450_1_201 (nat_lit 256) (ec83087_4450_1_750 (nat_lit 1) ec83087_4450_1_556 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_4450_1_1068)) (nat_lit 0) ((by decide +kernel)) ec83087_4450_1_1246

omit fit hm hL in
private theorem ec83087_4450_1_1253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (ec83087_4450_1_419 p) ec83087_4450_1_612 → @Eq Real (ec83087_4450_1_419 p) (ec83087_4450_1_109 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_736 ec83087_4450_1_612) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1145 p L (ec83087_4450_1_109 p) (ec83087_4450_1_419 p) ec83087_4450_1_736 ec83087_4450_1_612 (ec83087_4450_1_1247 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_549 p) (ec83087_4450_1_149 p)) ec83087_4450_1_1052 → @Eq Real (ec83087_4450_1_616 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_549 p) (ec83087_4450_1_149 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_943 ec83087_4450_1_1052) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν (ec83087_4450_1_616 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_549 p) (ec83087_4450_1_149 p)) ec83087_4450_1_943 ec83087_4450_1_1052 (ec83087_4450_1_1228 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_4450_1_691 p L) (ec83087_4450_1_653 p L) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_760 ec83087_4450_1_959) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1148 p L (ec83087_4450_1_691 p L) (ec83087_4450_1_653 p L) ec83087_4450_1_760 ec83087_4450_1_959 (ec83087_4450_1_1139 p L ec83087_4450_1_530 (ec83087_4450_1_691 p L) (ec83087_4450_1_1116 p L) (ec83087_4450_1_1209 p L)) (ec83087_4450_1_1146 p L (ec83087_4450_1_631 p) (ec83087_4450_1_0 L) ec83087_4450_1_778 ec83087_4450_1_781 (ec83087_4450_1_1138 p L ec83087_4450_1_542 (ec83087_4450_1_631 p) (ec83087_4450_1_1124 p L) (ec83087_4450_1_1205 p L)) (ec83087_4450_1_1138 p L ec83087_4450_1_559 (ec83087_4450_1_0 L) (ec83087_4450_1_1131 p L) (ec83087_4450_1_1140 p L)))

omit fit hm hL in
private theorem ec83087_4450_1_1256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) ec83087_4450_1_166 ec83087_4450_1_610 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_430 p) ec83087_4450_1_166) (Nat.add ec83087_4450_1_722 ec83087_4450_1_610) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1146 p L (ec83087_4450_1_430 p) ec83087_4450_1_166 ec83087_4450_1_722 ec83087_4450_1_610 (ec83087_4450_1_1249 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (ec83087_4450_1_459 p) ec83087_4450_1_705 → @Eq Real (ec83087_4450_1_459 p) (ec83087_4450_1_430 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_724 ec83087_4450_1_705) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1145 p L (ec83087_4450_1_430 p) (ec83087_4450_1_459 p) ec83087_4450_1_724 ec83087_4450_1_705 (ec83087_4450_1_1250 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (ec83087_4450_1_145 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570 ec83087_4450_1_427) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1138 p L ec83087_4450_1_427 (ec83087_4450_1_145 p) (ec83087_4450_1_1063 p) (ec83087_4450_1_1251 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_427 (ec83087_4450_1_1063 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_427 (ec83087_4450_1_145 p) (ec83087_4450_1_1063 p) (ec83087_4450_1_1251 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_145 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570 ec83087_4450_1_427) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1139 p L ec83087_4450_1_427 (ec83087_4450_1_145 p) (ec83087_4450_1_1063 p) (ec83087_4450_1_1251 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_763 p) (Nat.add ec83087_4450_1_295 ec83087_4450_1_342) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_4450_1_763 p) ec83087_4450_1_170 ec83087_4450_1_566 ec83087_4450_1_295 ec83087_4450_1_342 (ec83087_4450_1_770 p ec83087_4450_1_106 ec83087_4450_1_201 (nat_lit 5865) (ec83087_4450_1_764 p (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_4450_1_1073 p))) (ec83087_4450_1_771 p ec83087_4450_1_556 ec83087_4450_1_272 (nat_lit 256) (ec83087_4450_1_761 p ec83087_4450_1_5 ec83087_4450_1_556 ec83087_4450_1_260 (ec83087_4450_1_999 p))) ec83087_4450_1_1252

omit fit hm hL in
private theorem ec83087_4450_1_1262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_763 p) ec83087_4450_1_488 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_763 p) (Nat.add ec83087_4450_1_471 ec83087_4450_1_488) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_4450_1_763 p) ec83087_4450_1_471 ec83087_4450_1_488 Bool.true Bool.false (ec83087_4450_1_1261 p)

omit fit hm hL in
private theorem ec83087_4450_1_1264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_4450_1_145 p))) (Nat.mul (nat_lit 10000) ec83087_4450_1_709) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1143 p L (ec83087_4450_1_145 p) ec83087_4450_1_709 (nat_lit 10000) (ec83087_4450_1_1260 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_516 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_735) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_735 (ec83087_4450_1_516 p L m ν) (ec83087_4450_1_1182 p L m ν) (ec83087_4450_1_1227 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_516 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_735) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_735 (ec83087_4450_1_516 p L m ν) (ec83087_4450_1_1182 p L m ν) (ec83087_4450_1_1227 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_735 (ec83087_4450_1_1182 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_735 (ec83087_4450_1_516 p L m ν) (ec83087_4450_1_1182 p L m ν) (ec83087_4450_1_1227 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_409 (ec83087_4450_1_1046 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_409 (ec83087_4450_1_459 p) (ec83087_4450_1_1046 p) (ec83087_4450_1_1259 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_459 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570 ec83087_4450_1_409) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1139 p L ec83087_4450_1_409 (ec83087_4450_1_459 p) (ec83087_4450_1_1046 p) (ec83087_4450_1_1259 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (ec83087_4450_1_459 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570 ec83087_4450_1_409) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1138 p L ec83087_4450_1_409 (ec83087_4450_1_459 p) (ec83087_4450_1_1046 p) (ec83087_4450_1_1259 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (ec83087_4450_1_454 p) ec83087_4450_1_688 → @Eq Real (ec83087_4450_1_454 p) (ec83087_4450_1_236 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_726 ec83087_4450_1_688) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1145 p L (ec83087_4450_1_236 p) (ec83087_4450_1_454 p) ec83087_4450_1_726 ec83087_4450_1_688 (ec83087_4450_1_1264 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (ec83087_4450_1_43 p) ec83087_4450_1_731 → @LE.le Real Real.instLE (ec83087_4450_1_459 p) (ec83087_4450_1_43 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_707 ec83087_4450_1_731) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1149 p L (ec83087_4450_1_459 p) (ec83087_4450_1_43 p) ec83087_4450_1_707 ec83087_4450_1_731 (ec83087_4450_1_1269 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_386 (ec83087_4450_1_1006 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_386 (ec83087_4450_1_434 p) (ec83087_4450_1_1006 p) (ec83087_4450_1_1268 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (ec83087_4450_1_434 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570 ec83087_4450_1_386) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1138 p L ec83087_4450_1_386 (ec83087_4450_1_434 p) (ec83087_4450_1_1006 p) (ec83087_4450_1_1268 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_434 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570 ec83087_4450_1_386) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1139 p L ec83087_4450_1_386 (ec83087_4450_1_434 p) (ec83087_4450_1_1006 p) (ec83087_4450_1_1268 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_763 p) (Nat.add ec83087_4450_1_471 ec83087_4450_1_488) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_1262 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_4450_1_763 p) ec83087_4450_1_461 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_4450_1_763 p) ec83087_4450_1_556 (ec83087_4450_1_153 p) ec83087_4450_1_278 ec83087_4450_1_333 (ec83087_4450_1_764 p ec83087_4450_1_5 ec83087_4450_1_556 ec83087_4450_1_260 (ec83087_4450_1_999 p)) (ec83087_4450_1_761 p ec83087_4450_1_74 (ec83087_4450_1_153 p) ec83087_4450_1_652 (ec83087_4450_1_769 p)) (ec83087_4450_1_1174 p)))

omit fit hm hL in
private theorem ec83087_4450_1_1281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) ec83087_4450_1_166 ec83087_4450_1_610 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_434 p) ec83087_4450_1_166) (Nat.add ec83087_4450_1_700 ec83087_4450_1_610) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1146 p L (ec83087_4450_1_434 p) ec83087_4450_1_166 ec83087_4450_1_700 ec83087_4450_1_610 (ec83087_4450_1_1276 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (ec83087_4450_1_467 p) ec83087_4450_1_643 → @Eq Real (ec83087_4450_1_467 p) (ec83087_4450_1_434 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_702 ec83087_4450_1_643) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1145 p L (ec83087_4450_1_434 p) (ec83087_4450_1_467 p) ec83087_4450_1_702 ec83087_4450_1_643 (ec83087_4450_1_1277 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_357 (ec83087_4450_1_982 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_357 (ec83087_4450_1_454 p) (ec83087_4450_1_982 p) (ec83087_4450_1_1275 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (ec83087_4450_1_454 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570 ec83087_4450_1_357) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1138 p L ec83087_4450_1_357 (ec83087_4450_1_454 p) (ec83087_4450_1_982 p) (ec83087_4450_1_1275 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_454 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570 ec83087_4450_1_357) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1139 p L ec83087_4450_1_357 (ec83087_4450_1_454 p) (ec83087_4450_1_982 p) (ec83087_4450_1_1275 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_4450_1_516 p L m ν))) (Nat.mul (nat_lit 65536) ec83087_4450_1_940) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1196 p L m ν (ec83087_4450_1_516 p L m ν) ec83087_4450_1_940 (nat_lit 65536) (ec83087_4450_1_1266 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_4450_1_170 (ec83087_4450_1_206 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_213 (ec83087_4450_1_734 p) (Nat.add ec83087_4450_1_471 ec83087_4450_1_488) ec83087_4450_1_170 (ec83087_4450_1_206 p) (Nat.mul (nat_lit 5865) ec83087_4450_1_225) (Nat.mul (nat_lit 256) ec83087_4450_1_319) (ec83087_4450_1_771 p ec83087_4450_1_106 ec83087_4450_1_225 (nat_lit 5865) (ec83087_4450_1_761 p (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_4450_1_1073 p))) (ec83087_4450_1_770 p (ec83087_4450_1_153 p) ec83087_4450_1_319 (nat_lit 256) (ec83087_4450_1_764 p ec83087_4450_1_74 (ec83087_4450_1_153 p) ec83087_4450_1_652 (ec83087_4450_1_769 p))) (nat_lit 0) ((by decide +kernel)) (ec83087_4450_1_1278 p)

omit fit hm hL in
private theorem ec83087_4450_1_1288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_760 ec83087_4450_1_959) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_4450_1_1255 p L (ec83087_4450_1_1208 p L hL)

omit fit hm hL in
private theorem ec83087_4450_1_1289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_4450_1_49 ec83087_4450_1_121 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_742 ec83087_4450_1_762) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1223 p L (ec83087_4450_1_1151 p L ec83087_4450_1_47 ec83087_4450_1_755 (nat_lit 2) (ec83087_4450_1_1138 p L ec83087_4450_1_524 ec83087_4450_1_47 (ec83087_4450_1_1113 p L) (ec83087_4450_1_1211 p L)))

omit fit hm hL in
private theorem ec83087_4450_1_1290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_742 ec83087_4450_1_762) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1289 p L ec83087_4450_1_158

omit fit hm hL in
private theorem ec83087_4450_1_1291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_4450_1_454 p))) (Nat.mul (nat_lit 65536) ec83087_4450_1_681) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1143 p L (ec83087_4450_1_454 p) ec83087_4450_1_681 (nat_lit 65536) (ec83087_4450_1_1285 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (ec83087_4450_1_153 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570 ec83087_4450_1_340) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1138 p L ec83087_4450_1_340 (ec83087_4450_1_153 p) (ec83087_4450_1_963 p) (ec83087_4450_1_1283 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_153 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570 ec83087_4450_1_340) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1139 p L ec83087_4450_1_340 (ec83087_4450_1_153 p) (ec83087_4450_1_963 p) (ec83087_4450_1_1283 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_340 (ec83087_4450_1_963 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_340 (ec83087_4450_1_153 p) (ec83087_4450_1_963 p) (ec83087_4450_1_1283 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_716 p) (Nat.add ec83087_4450_1_296 ec83087_4450_1_365) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_4450_1_716 p) ec83087_4450_1_170 (ec83087_4450_1_206 p) ec83087_4450_1_296 ec83087_4450_1_365 (ec83087_4450_1_717 p ec83087_4450_1_106 ec83087_4450_1_224 (nat_lit 5865) (ec83087_4450_1_713 p (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec83087_4450_1_1049 p))) (ec83087_4450_1_719 p (ec83087_4450_1_153 p) ec83087_4450_1_336 (nat_lit 256) (ec83087_4450_1_711 p ec83087_4450_1_83 (ec83087_4450_1_153 p) (ec83087_4450_1_565 p) (ec83087_4450_1_712 p))) (ec83087_4450_1_1287 p)

omit fit hm hL in
private theorem ec83087_4450_1_1296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_716 p) (Nat.mul (Nat.succ (nat_lit 299)) ec83087_4450_1_486) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_718 p ec83087_4450_1_486 Bool.true (nat_lit 299) (ec83087_4450_1_1295 p)

omit fit hm hL in
private theorem ec83087_4450_1_1297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_716 p) ec83087_4450_1_504 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_716 p) (Nat.add ec83087_4450_1_506 ec83087_4450_1_504) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_4450_1_716 p) ec83087_4450_1_506 ec83087_4450_1_504 Bool.true Bool.false (ec83087_4450_1_1296 p)

omit fit hm hL in
private theorem ec83087_4450_1_1298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 6553599)) ec83087_4450_1_1017) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_1017 Bool.false (nat_lit 6553599) (ec83087_4450_1_1288 p L hL)

omit fit hm hL in
private theorem ec83087_4450_1_1299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 6553599)) ec83087_4450_1_947) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_947 Bool.false (nat_lit 6553599) (ec83087_4450_1_1290 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_4450_1_153 p))) (Nat.mul (nat_lit 300) ec83087_4450_1_659) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1143 p L (ec83087_4450_1_153 p) ec83087_4450_1_659 (nat_lit 300) (ec83087_4450_1_1293 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_4450_1_153 p)) (Nat.mul (nat_lit 3) ec83087_4450_1_660) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1151 p L (ec83087_4450_1_153 p) ec83087_4450_1_660 (nat_lit 3) (ec83087_4450_1_1292 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_733) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_733 (ec83087_4450_1_669 p) (ec83087_4450_1_1181 p L m ν) (ec83087_4450_1_1267 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_733 (ec83087_4450_1_1181 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_733 (ec83087_4450_1_669 p) (ec83087_4450_1_1181 p L m ν) (ec83087_4450_1_1267 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_669 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_733) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_733 (ec83087_4450_1_669 p) (ec83087_4450_1_1181 p L m ν) (ec83087_4450_1_1267 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (ec83087_4450_1_514 p) ec83087_4450_1_866 → @LT.lt Real Real.instLT (ec83087_4450_1_477 p) (ec83087_4450_1_514 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_698 ec83087_4450_1_866) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1147 p L (ec83087_4450_1_477 p) (ec83087_4450_1_514 p) ec83087_4450_1_698 ec83087_4450_1_866 (ec83087_4450_1_1291 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570 ec83087_4450_1_268) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1139 p L ec83087_4450_1_268 (ec83087_4450_1_467 p) (ec83087_4450_1_909 p) (ec83087_4450_1_1294 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (ec83087_4450_1_467 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570 ec83087_4450_1_268) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1138 p L ec83087_4450_1_268 (ec83087_4450_1_467 p) (ec83087_4450_1_909 p) (ec83087_4450_1_1294 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_268 (ec83087_4450_1_909 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_268 (ec83087_4450_1_467 p) (ec83087_4450_1_909 p) (ec83087_4450_1_1294 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_716 p) (Nat.add ec83087_4450_1_506 ec83087_4450_1_504) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_1297 p (ec83087_4450_1_718 p ec83087_4450_1_484 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_4450_1_716 p) (ec83087_4450_1_198 p) (ec83087_4450_1_450 p) ec83087_4450_1_358 ec83087_4450_1_279 (ec83087_4450_1_717 p (ec83087_4450_1_153 p) ec83087_4450_1_343 (nat_lit 300) (ec83087_4450_1_713 p ec83087_4450_1_83 (ec83087_4450_1_153 p) (ec83087_4450_1_565 p) (ec83087_4450_1_712 p))) (ec83087_4450_1_711 p ec83087_4450_1_25 (ec83087_4450_1_450 p) ec83087_4450_1_281 (ec83087_4450_1_972 p)) (ec83087_4450_1_377 p)))

omit fit hm hL in
private theorem ec83087_4450_1_1310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_904 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_951 ec83087_4450_1_904) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_951 ec83087_4450_1_904 Bool.false Bool.false (ec83087_4450_1_1299 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (ec83087_4450_1_450 p) ec83087_4450_1_636 → @Eq Real (ec83087_4450_1_450 p) (ec83087_4450_1_198 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_676 ec83087_4450_1_636) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1145 p L (ec83087_4450_1_198 p) (ec83087_4450_1_450 p) ec83087_4450_1_676 ec83087_4450_1_636 (ec83087_4450_1_1300 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_507 p L m ν) ec83087_4450_1_166) ec83087_4450_1_984 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_4450_1_516 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_507 p L m ν) ec83087_4450_1_166) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_944 ec83087_4450_1_984) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1198 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_4450_1_516 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_507 p L m ν) ec83087_4450_1_166) ec83087_4450_1_944 ec83087_4450_1_984 (ec83087_4450_1_1286 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (ec83087_4450_1_450 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570 ec83087_4450_1_184) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1138 p L ec83087_4450_1_184 (ec83087_4450_1_450 p) (ec83087_4450_1_817 p) (ec83087_4450_1_1308 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_184 (ec83087_4450_1_817 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_184 (ec83087_4450_1_450 p) (ec83087_4450_1_817 p) (ec83087_4450_1_1308 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_450 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570 ec83087_4450_1_184) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1139 p L ec83087_4450_1_184 (ec83087_4450_1_450 p) (ec83087_4450_1_817 p) (ec83087_4450_1_1308 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_4450_1_163 (ec83087_4450_1_476 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec83087_4450_1_126 (ec83087_4450_1_650 p) (Nat.add ec83087_4450_1_506 ec83087_4450_1_504) ec83087_4450_1_163 (ec83087_4450_1_476 p) (Nat.mul (nat_lit 439875) ec83087_4450_1_244) (Nat.mul (nat_lit 64) ec83087_4450_1_277) (ec83087_4450_1_719 p ec83087_4450_1_106 ec83087_4450_1_244 (nat_lit 439875) (ec83087_4450_1_711 p (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec83087_4450_1_1049 p))) (ec83087_4450_1_717 p (ec83087_4450_1_450 p) ec83087_4450_1_277 (nat_lit 64) (ec83087_4450_1_713 p ec83087_4450_1_25 (ec83087_4450_1_450 p) ec83087_4450_1_281 (ec83087_4450_1_972 p))) (nat_lit 3) ((by decide +kernel)) (ec83087_4450_1_1309 p)

omit fit hm hL in
private theorem ec83087_4450_1_1317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (ec83087_4450_1_145 p) ec83087_4450_1_710 → @LE.le Real Real.instLE (ec83087_4450_1_467 p) (ec83087_4450_1_145 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_644 ec83087_4450_1_710) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1149 p L (ec83087_4450_1_467 p) (ec83087_4450_1_145 p) ec83087_4450_1_644 ec83087_4450_1_710 (ec83087_4450_1_1306 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_451 p) ec83087_4450_1_49) (Nat.add ec83087_4450_1_738 ec83087_4450_1_743) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1241 p L (ec83087_4450_1_1218 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_4450_1_450 p))) (Nat.mul (nat_lit 65536) ec83087_4450_1_633) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1143 p L (ec83087_4450_1_450 p) ec83087_4450_1_633 (nat_lit 65536) (ec83087_4450_1_1315 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_144 (ec83087_4450_1_721 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_144 ec83087_4450_1_423 (ec83087_4450_1_721 p) (ec83087_4450_1_1314 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_4450_1_423) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570 ec83087_4450_1_144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1139 p L ec83087_4450_1_144 ec83087_4450_1_423 (ec83087_4450_1_721 p) (ec83087_4450_1_1314 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) ec83087_4450_1_423 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570 ec83087_4450_1_144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1138 p L ec83087_4450_1_144 ec83087_4450_1_423 (ec83087_4450_1_721 p) (ec83087_4450_1_1314 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_820 p) (Nat.add ec83087_4450_1_330 ec83087_4450_1_381) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_825 p ec83087_4450_1_163 (ec83087_4450_1_476 p) ec83087_4450_1_330 ec83087_4450_1_381 (ec83087_4450_1_826 p ec83087_4450_1_106 ec83087_4450_1_271 (nat_lit 439875) (ec83087_4450_1_818 p (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec83087_4450_1_1110 p))) (ec83087_4450_1_827 p (ec83087_4450_1_450 p) ec83087_4450_1_356 (nat_lit 64) (ec83087_4450_1_822 p ec83087_4450_1_78 (ec83087_4450_1_450 p) ec83087_4450_1_453 (ec83087_4450_1_1048 p))) (ec83087_4450_1_1316 p)

omit fit hm hL in
private theorem ec83087_4450_1_1324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_820 p) (Nat.mul (Nat.succ (nat_lit 9)) ec83087_4450_1_512) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_824 p ec83087_4450_1_512 Bool.true (nat_lit 9) (ec83087_4450_1_1323 p)

omit fit hm hL in
private theorem ec83087_4450_1_1325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_645 p)) ec83087_4450_1_808 → @Eq Real (ec83087_4450_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_645 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_938 ec83087_4450_1_808) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν (ec83087_4450_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_645 p)) ec83087_4450_1_938 ec83087_4450_1_808 (ec83087_4450_1_1304 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_820 p) ec83087_4450_1_375 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_820 p) (Nat.add ec83087_4450_1_529 ec83087_4450_1_375) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_823 p ec83087_4450_1_529 ec83087_4450_1_375 Bool.true Bool.true (ec83087_4450_1_1324 p)

omit fit hm hL in
private theorem ec83087_4450_1_1327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_419 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570 ec83087_4450_1_61) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1139 p L ec83087_4450_1_61 (ec83087_4450_1_419 p) (ec83087_4450_1_547 p) (ec83087_4450_1_1320 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_61 (ec83087_4450_1_547 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_61 (ec83087_4450_1_419 p) (ec83087_4450_1_547 p) (ec83087_4450_1_1320 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (ec83087_4450_1_419 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570 ec83087_4450_1_61) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1138 p L ec83087_4450_1_61 (ec83087_4450_1_419 p) (ec83087_4450_1_547 p) (ec83087_4450_1_1320 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_4450_1_423)) (Nat.mul (nat_lit 100) ec83087_4450_1_626) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1143 p L ec83087_4450_1_423 ec83087_4450_1_626 (nat_lit 100) (ec83087_4450_1_1321 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_4450_1_423) (Nat.mul (nat_lit 2) ec83087_4450_1_627) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1151 p L ec83087_4450_1_423 ec83087_4450_1_627 (nat_lit 2) (ec83087_4450_1_1322 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (ec83087_4450_1_510 p) ec83087_4450_1_852 → @LT.lt Real Real.instLT (ec83087_4450_1_479 p) (ec83087_4450_1_510 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_647 ec83087_4450_1_852) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1147 p L (ec83087_4450_1_479 p) (ec83087_4450_1_510 p) ec83087_4450_1_647 ec83087_4450_1_852 (ec83087_4450_1_1319 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_820 p) (Nat.add ec83087_4450_1_529 ec83087_4450_1_375) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_1326 p (ec83087_4450_1_824 p ec83087_4450_1_317 Bool.true (nat_lit 4370077) (ec83087_4450_1_825 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_106 (nat_lit 0) ec83087_4450_1_270 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_4450_1_820 p)) (ec83087_4450_1_1120 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

omit fit hm hL in
private theorem ec83087_4450_1_1334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) ec83087_4450_1_17 (ec83087_4450_1_478 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1142 p L ec83087_4450_1_17 ec83087_4450_1_106 (ec83087_4450_1_478 p) (ec83087_4450_1_1328 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_4450_1_106) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570 ec83087_4450_1_17) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1139 p L ec83087_4450_1_17 ec83087_4450_1_106 (ec83087_4450_1_478 p) (ec83087_4450_1_1328 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) ec83087_4450_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570 ec83087_4450_1_17) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1138 p L ec83087_4450_1_17 ec83087_4450_1_106 (ec83087_4450_1_478 p) (ec83087_4450_1_1328 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) ec83087_4450_1_177 ec83087_4450_1_608 → @LT.lt Real Real.instLT ec83087_4450_1_438 ec83087_4450_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_639 ec83087_4450_1_608) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1147 p L ec83087_4450_1_438 ec83087_4450_1_177 ec83087_4450_1_639 ec83087_4450_1_608 (ec83087_4450_1_1330 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_376 p L) ec83087_4450_1_446) ec83087_4450_1_897 → @LE.le Real Real.instLE (ec83087_4450_1_419 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_376 p L) ec83087_4450_1_446) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_614 ec83087_4450_1_897) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1149 p L (ec83087_4450_1_419 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_376 p L) ec83087_4450_1_446) ec83087_4450_1_614 ec83087_4450_1_897 (ec83087_4450_1_1327 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_629 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_723) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_723 (ec83087_4450_1_629 p) (ec83087_4450_1_1178 p L m ν) (ec83087_4450_1_1303 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_629 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_723) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_723 (ec83087_4450_1_629 p) (ec83087_4450_1_1178 p L m ν) (ec83087_4450_1_1303 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_723 (ec83087_4450_1_1178 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_723 (ec83087_4450_1_629 p) (ec83087_4450_1_1178 p L m ν) (ec83087_4450_1_1303 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_417 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_570 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1139 p L (nat_lit 1) (ec83087_4450_1_417 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31374352355648677618359019277449953280)) (ec83087_4450_1_1334 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L)) (ec83087_4450_1_417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_570 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1138 p L (nat_lit 1) (ec83087_4450_1_417 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31374352355648677618359019277449953280)) (ec83087_4450_1_1334 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec83087_4450_1_106) (Nat.mul (nat_lit 70) ec83087_4450_1_605) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1154 p L (nat_lit 70) (ec83087_4450_1_1336 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_4450_1_106) (Nat.mul (nat_lit 1048576) ec83087_4450_1_605) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1154 p L (nat_lit 1048576) (ec83087_4450_1_1336 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec83087_4450_1_106)) (Nat.mul (nat_lit 18446744073709551616) ec83087_4450_1_602) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1143 p L ec83087_4450_1_106 ec83087_4450_1_602 (nat_lit 18446744073709551616) (ec83087_4450_1_1335 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add (nat_lit 0) ec83087_4450_1_605) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1147 p L OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_106 (nat_lit 0) ec83087_4450_1_605 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_4450_1_1141 p L)) (ec83087_4450_1_1336 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add (nat_lit 0) ec83087_4450_1_605) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1347 p L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

omit fit hm hL in
private theorem ec83087_4450_1_1349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 101) (ec83087_4450_1_43 p)) ec83087_4450_1_739 → @Eq Real (ec83087_4450_1_417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 101) (ec83087_4450_1_43 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_588 ec83087_4450_1_739) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1148 p L (ec83087_4450_1_417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 101) (ec83087_4450_1_43 p)) ec83087_4450_1_588 ec83087_4450_1_739 (ec83087_4450_1_1342 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (ec83087_4450_1_434 p) ec83087_4450_1_700 → @LT.lt Real Real.instLT ec83087_4450_1_176 (ec83087_4450_1_434 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_607 ec83087_4450_1_700) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1147 p L ec83087_4450_1_176 (ec83087_4450_1_434 p) ec83087_4450_1_607 ec83087_4450_1_700 (ec83087_4450_1_1346 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 7843588088912169403313426686715363327)) ec83087_4450_1_613) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_613 Bool.true (nat_lit 7843588088912169403313426686715363327) (ec83087_4450_1_1348 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_669 p) ec83087_4450_1_939 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_629 p) (ec83087_4450_1_669 p)) (Nat.add ec83087_4450_1_935 ec83087_4450_1_939) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1200 p L m ν (ec83087_4450_1_629 p) (ec83087_4450_1_669 p) ec83087_4450_1_935 ec83087_4450_1_939 (ec83087_4450_1_1339 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) ec83087_4450_1_980 → @Eq Real (ec83087_4450_1_629 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_937 ec83087_4450_1_980) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν (ec83087_4450_1_629 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) ec83087_4450_1_937 ec83087_4450_1_980 (ec83087_4450_1_1340 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_4450_1_631 p) (ec83087_4450_1_495 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_775 ec83087_4450_1_936) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1148 p L (ec83087_4450_1_631 p) (ec83087_4450_1_495 p) ec83087_4450_1_775 ec83087_4450_1_936 (ec83087_4450_1_1139 p L ec83087_4450_1_542 (ec83087_4450_1_631 p) (ec83087_4450_1_1124 p L) (ec83087_4450_1_1205 p L)) (ec83087_4450_1_1318 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_820 p) (Nat.add ec83087_4450_1_658 ec83087_4450_1_635) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_4450_1_823 p ec83087_4450_1_658 ec83087_4450_1_635 Bool.true Bool.true (ec83087_4450_1_823 p ec83087_4450_1_389 ec83087_4450_1_540 Bool.false Bool.true (ec83087_4450_1_824 p ec83087_4450_1_359 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_4450_1_820 p) ec83087_4450_1_169 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_337 (nat_lit 0) (ec83087_4450_1_818 p ec83087_4450_1_35 ec83087_4450_1_169 ec83087_4450_1_258 (ec83087_4450_1_1087 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_4450_1_820 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec83087_4450_1_169 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (ec83087_4450_1_824 p ec83087_4450_1_522 Bool.true (nat_lit 4095) (ec83087_4450_1_825 p ec83087_4450_1_445 ec83087_4450_1_168 ec83087_4450_1_404 ec83087_4450_1_329 (ec83087_4450_1_826 p ec83087_4450_1_423 ec83087_4450_1_385 (nat_lit 10) (ec83087_4450_1_818 p ec83087_4450_1_125 ec83087_4450_1_423 (ec83087_4450_1_665 p) (ec83087_4450_1_819 p))) (ec83087_4450_1_827 p ec83087_4450_1_106 ec83087_4450_1_270 (nat_lit 7) (ec83087_4450_1_1120 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec83087_4450_1_85 ec83087_4450_1_546 (Nat.add ec83087_4450_1_264 ec83087_4450_1_210) ec83087_4450_1_445 ec83087_4450_1_168 (Nat.mul (nat_lit 10) ec83087_4450_1_214) (Nat.mul (nat_lit 7) ec83087_4450_1_146) (ec83087_4450_1_600 ec83087_4450_1_423 ec83087_4450_1_214 (nat_lit 10) (ec83087_4450_1_599 ec83087_4450_1_38 ec83087_4450_1_423 ec83087_4450_1_286 ec83087_4450_1_593)) (ec83087_4450_1_603 ec83087_4450_1_106 ec83087_4450_1_146 (nat_lit 7) (ec83087_4450_1_596 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_4450_1_888)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_4450_1_591 ec83087_4450_1_438 ec83087_4450_1_177 ec83087_4450_1_264 ec83087_4450_1_210 (ec83087_4450_1_603 ec83087_4450_1_423 ec83087_4450_1_196 (nat_lit 100) (ec83087_4450_1_596 ec83087_4450_1_38 ec83087_4450_1_423 ec83087_4450_1_286 ec83087_4450_1_593)) (ec83087_4450_1_600 ec83087_4450_1_106 ec83087_4450_1_141 (nat_lit 70) (ec83087_4450_1_599 (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_4450_1_888)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec83087_4450_1_1333 p)

omit fit hm hL in
private theorem ec83087_4450_1_1360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (ec83087_4450_1_0 L) (ec83087_4450_1_417 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_782 ec83087_4450_1_586) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1149 p L (ec83087_4450_1_0 L) (ec83087_4450_1_417 p) ec83087_4450_1_782 ec83087_4450_1_586 (ec83087_4450_1_1139 p L ec83087_4450_1_559 (ec83087_4450_1_0 L) (ec83087_4450_1_1131 p L) (ec83087_4450_1_1140 p L)) (ec83087_4450_1_1343 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_861 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_715) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_715 (ec83087_4450_1_861 p) (ec83087_4450_1_1173 p L m ν) (ec83087_4450_1_1341 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_715 (ec83087_4450_1_1173 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_715 (ec83087_4450_1_861 p) (ec83087_4450_1_1173 p L m ν) (ec83087_4450_1_1341 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_861 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_715) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_715 (ec83087_4450_1_861 p) (ec83087_4450_1_1173 p L m ν) (ec83087_4450_1_1341 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_782 ec83087_4450_1_586) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (hL' : @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101))))) ↦ ec83087_4450_1_1360 p L (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false L (ec83087_4450_1_412 p) hL' (ec83087_4450_1_807 p L hL))

omit fit hm hL in
private theorem ec83087_4450_1_1365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_775 ec83087_4450_1_936) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1355 p L (ec83087_4450_1_1179 p)

omit fit hm hL in
private theorem ec83087_4450_1_1366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_4450_1_518 (ec83087_4450_1_450 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec83087_4450_1_233 (ec83087_4450_1_794 p) (Nat.add ec83087_4450_1_658 ec83087_4450_1_635) ec83087_4450_1_518 (ec83087_4450_1_450 p) (Nat.add ec83087_4450_1_318 ec83087_4450_1_407) (ec83087_4450_1_251 ec83087_4450_1_78) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_4450_1_820 p) ec83087_4450_1_169 ec83087_4450_1_442 ec83087_4450_1_318 ec83087_4450_1_407 (ec83087_4450_1_822 p ec83087_4450_1_35 ec83087_4450_1_169 ec83087_4450_1_258 (ec83087_4450_1_1087 p)) (ec83087_4450_1_827 p ec83087_4450_1_423 ec83087_4450_1_380 (nat_lit 64) (ec83087_4450_1_822 p ec83087_4450_1_125 ec83087_4450_1_423 (ec83087_4450_1_665 p) (ec83087_4450_1_819 p)))) (ec83087_4450_1_818 p ec83087_4450_1_78 (ec83087_4450_1_450 p) ec83087_4450_1_453 (ec83087_4450_1_1048 p)) (nat_lit 639) ((by decide +kernel)) (ec83087_4450_1_1356 p)

omit fit hm hL in
private theorem ec83087_4450_1_1367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 6553599)) ec83087_4450_1_896) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (hL' : @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101))))) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_896 Bool.false (nat_lit 6553599) (ec83087_4450_1_1364 p L hL hL')

omit fit hm hL in
private theorem ec83087_4450_1_1368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (ec83087_4450_1_459 p) (ec83087_4450_1_43 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_707 ec83087_4450_1_731) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1274 p L (ec83087_4450_1_1245 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_707 ec83087_4450_1_731) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1368 p L (ec83087_4450_1_655 p)

omit fit hm hL in
private theorem ec83087_4450_1_1370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 6553599)) ec83087_4450_1_1001) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_1001 Bool.false (nat_lit 6553599) (ec83087_4450_1_1365 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_4450_1_47 ec83087_4450_1_423 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_754 ec83087_4450_1_627) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1148 p L ec83087_4450_1_47 ec83087_4450_1_423 ec83087_4450_1_754 ec83087_4450_1_627 (ec83087_4450_1_1139 p L ec83087_4450_1_524 ec83087_4450_1_47 (ec83087_4450_1_1113 p L) (ec83087_4450_1_1211 p L)) (ec83087_4450_1_1322 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_754 ec83087_4450_1_627) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1371 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

omit fit hm hL in
private theorem ec83087_4450_1_1373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_630 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_903 ec83087_4450_1_630) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (hL' : @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101))))) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_903 ec83087_4450_1_630 Bool.false Bool.true (ec83087_4450_1_1367 p L hL hL')

omit fit hm hL in
private theorem ec83087_4450_1_1374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 648806399)) ec83087_4450_1_907) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_907 Bool.false (nat_lit 648806399) (ec83087_4450_1_1369 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_4450_1_459 p) (ec83087_4450_1_430 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_724 ec83087_4450_1_705) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1257 p L (ec83087_4450_1_1270 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_724 ec83087_4450_1_705) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1375 p L (ec83087_4450_1_448 p)

omit fit hm hL in
private theorem ec83087_4450_1_1377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_4450_1_434 p) ec83087_4450_1_176 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_4450_1_434 p) ec83087_4450_1_176) (ec83087_4450_1_450 p) ec83087_4450_1_518 (ec83087_4450_1_84 (nat_lit 64) (ec83087_4450_1_434 p) ec83087_4450_1_106 ((ec83087_4450_1_374 p).1 (ec83087_4450_1_1175 p))) (ec83087_4450_1_1366 p)

omit fit hm hL in
private theorem ec83087_4450_1_1378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_4450_1_176 (ec83087_4450_1_434 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec83087_4450_1_434 p) ec83087_4450_1_176 (ec83087_4450_1_1377 p)

omit fit hm hL in
private theorem ec83087_4450_1_1379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 13107199)) ec83087_4450_1_893) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_893 Bool.false (nat_lit 13107199) (ec83087_4450_1_1372 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_1019 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_1002 ec83087_4450_1_1019) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_1002 ec83087_4450_1_1019 Bool.false Bool.false (ec83087_4450_1_1370 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_629 p) (ec83087_4450_1_669 p)) ec83087_4450_1_1051 → @Eq Real (ec83087_4450_1_861 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_629 p) (ec83087_4450_1_669 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_933 ec83087_4450_1_1051) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν (ec83087_4450_1_861 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_629 p) (ec83087_4450_1_669 p)) ec83087_4450_1_933 ec83087_4450_1_1051 (ec83087_4450_1_1361 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_958 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_917 ec83087_4450_1_958) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_917 ec83087_4450_1_958 Bool.false Bool.true (ec83087_4450_1_1374 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 648806399)) ec83087_4450_1_899) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_899 Bool.false (nat_lit 648806399) (ec83087_4450_1_1376 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_4450_1_451 p) (ec83087_4450_1_230 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_737 ec83087_4450_1_685) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1240 p L (ec83087_4450_1_1301 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_737 ec83087_4450_1_685) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1384 p L (ec83087_4450_1_379 p)

omit fit hm hL in
private theorem ec83087_4450_1_1386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_706 (ec83087_4450_1_1170 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_706 (ec83087_4450_1_149 p) (ec83087_4450_1_1170 p L m ν) (ec83087_4450_1_1362 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_149 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_706) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_706 (ec83087_4450_1_149 p) (ec83087_4450_1_1170 p L m ν) (ec83087_4450_1_1362 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_149 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_706) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_706 (ec83087_4450_1_149 p) (ec83087_4450_1_1170 p L m ν) (ec83087_4450_1_1362 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_376 p L) ec83087_4450_1_446) (Nat.add ec83087_4450_1_745 ec83087_4450_1_637) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1146 p L (ec83087_4450_1_376 p L) ec83087_4450_1_446 ec83087_4450_1_745 ec83087_4450_1_637 (ec83087_4450_1_1138 p L ec83087_4450_1_513 (ec83087_4450_1_376 p L) (ec83087_4450_1_1105 p) (ec83087_4450_1_1214 p L)) (ec83087_4450_1_1331 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 6553599)) ec83087_4450_1_900) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_900 Bool.false (nat_lit 6553599) (ec83087_4450_1_1385 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_4450_1_454 p) (ec83087_4450_1_236 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_726 ec83087_4450_1_688) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1272 p L (ec83087_4450_1_1284 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_425 p) ec83087_4450_1_918 → @LE.le Real Real.instLE (ec83087_4450_1_149 p) (ec83087_4450_1_425 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_925 ec83087_4450_1_918) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1201 p L m ν (ec83087_4450_1_149 p) (ec83087_4450_1_425 p) ec83087_4450_1_925 ec83087_4450_1_918 (ec83087_4450_1_1388 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_726 ec83087_4450_1_688) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1391 p L (ec83087_4450_1_378 p)

omit fit hm hL in
private theorem ec83087_4450_1_1394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 42520176230399)) ec83087_4450_1_891) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_891 Bool.false (nat_lit 42520176230399) (ec83087_4450_1_1393 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (ec83087_4450_1_467 p) (ec83087_4450_1_145 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_644 ec83087_4450_1_710) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1317 p L (ec83087_4450_1_1258 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_644 ec83087_4450_1_710) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1395 p L (ec83087_4450_1_675 p)

omit fit hm hL in
private theorem ec83087_4450_1_1397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_539 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_699) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_699 (ec83087_4450_1_539 p L m ν) (ec83087_4450_1_1169 p L m ν) (ec83087_4450_1_1386 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_539 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_699) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_699 (ec83087_4450_1_539 p L m ν) (ec83087_4450_1_1169 p L m ν) (ec83087_4450_1_1386 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_699 (ec83087_4450_1_1169 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_699 (ec83087_4450_1_539 p L m ν) (ec83087_4450_1_1169 p L m ν) (ec83087_4450_1_1386 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_910 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_898 ec83087_4450_1_910) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_898 ec83087_4450_1_910 Bool.false Bool.false (ec83087_4450_1_1394 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 425201762303999999)) ec83087_4450_1_878) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_878 Bool.false (nat_lit 425201762303999999) (ec83087_4450_1_1396 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_4450_1_419 p) (ec83087_4450_1_109 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_736 ec83087_4450_1_612) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1253 p L (ec83087_4450_1_1329 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_736 ec83087_4450_1_612) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1402 p L (ec83087_4450_1_348 p)

omit fit hm hL in
private theorem ec83087_4450_1_1404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_1055 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_883 ec83087_4450_1_1055) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_883 ec83087_4450_1_1055 Bool.false Bool.true (ec83087_4450_1_1401 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_4450_1_467 p) (ec83087_4450_1_434 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_702 ec83087_4450_1_643) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1282 p L (ec83087_4450_1_1307 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 6553599)) ec83087_4450_1_876) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_876 Bool.false (nat_lit 6553599) (ec83087_4450_1_1403 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_702 ec83087_4450_1_643) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1405 p L (ec83087_4450_1_447 p)

omit fit hm hL in
private theorem ec83087_4450_1_1408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_351 p L) (ec83087_4450_1_383 m ν)) ec83087_4450_1_997 → @Eq Real (ec83087_4450_1_539 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_351 p L) (ec83087_4450_1_383 m ν)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_923 ec83087_4450_1_997) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν (ec83087_4450_1_539 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_351 p L) (ec83087_4450_1_383 m ν)) ec83087_4450_1_923 ec83087_4450_1_997 (ec83087_4450_1_1398 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_4450_1_417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 101) (ec83087_4450_1_43 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_588 ec83087_4450_1_739) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1349 p L (ec83087_4450_1_1248 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_588 ec83087_4450_1_739) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1409 p L (ec83087_4450_1_52 p ec83087_4450_1_68 ((by decide +kernel))).2.2.1

omit fit hm hL in
private theorem ec83087_4450_1_1411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 425201762303999999)) ec83087_4450_1_867) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_867 Bool.false (nat_lit 425201762303999999) (ec83087_4450_1_1407 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_430 p) ec83087_4450_1_166) (Nat.add ec83087_4450_1_722 ec83087_4450_1_610) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1256 p L (ec83087_4450_1_1345 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_425 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_687) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_687 (ec83087_4450_1_425 p) (ec83087_4450_1_1168 p L m ν) (ec83087_4450_1_1399 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_687 (ec83087_4450_1_1168 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_687 (ec83087_4450_1_425 p) (ec83087_4450_1_1168 p L m ν) (ec83087_4450_1_1399 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_425 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_687) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_687 (ec83087_4450_1_425 p) (ec83087_4450_1_1168 p L m ν) (ec83087_4450_1_1399 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 6553599)) ec83087_4450_1_868) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_868 Bool.false (nat_lit 6553599) (ec83087_4450_1_1410 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_911 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_873 ec83087_4450_1_911) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_873 ec83087_4450_1_911 Bool.false Bool.false (ec83087_4450_1_1411 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_884 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_871 ec83087_4450_1_884) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_871 ec83087_4450_1_884 Bool.false Bool.false (ec83087_4450_1_1416 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_549 p) (ec83087_4450_1_149 p)) (Nat.add ec83087_4450_1_946 ec83087_4450_1_927) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1200 p L m ν (ec83087_4450_1_549 p) (ec83087_4450_1_149 p) ec83087_4450_1_946 ec83087_4450_1_927 (ec83087_4450_1_1212 p L m ν) (ec83087_4450_1_1387 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real (ec83087_4450_1_450 p) (ec83087_4450_1_198 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_676 ec83087_4450_1_636) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1311 p L (ec83087_4450_1_1313 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_676 ec83087_4450_1_636) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1420 p L (ec83087_4450_1_377 p)

omit fit hm hL in
private theorem ec83087_4450_1_1422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_44 p)) ec83087_4450_1_919 → @Eq Real (ec83087_4450_1_425 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_44 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_920 ec83087_4450_1_919) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν (ec83087_4450_1_425 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_44 p)) ec83087_4450_1_920 ec83087_4450_1_919 (ec83087_4450_1_1415 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT ec83087_4450_1_176 (ec83087_4450_1_434 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_607 ec83087_4450_1_700) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1350 p L (ec83087_4450_1_1276 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1141 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_434 p) ec83087_4450_1_166) (Nat.add ec83087_4450_1_700 ec83087_4450_1_610) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1281 p L (ec83087_4450_1_1345 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 65535)) ec83087_4450_1_855) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_855 Bool.false (nat_lit 65535) (ec83087_4450_1_1421 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_661 (ec83087_4450_1_1165 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_661 (ec83087_4450_1_44 p) (ec83087_4450_1_1165 p L m ν) (ec83087_4450_1_1414 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_44 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_661) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_661 (ec83087_4450_1_44 p) (ec83087_4450_1_1165 p L m ν) (ec83087_4450_1_1414 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_44 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_661) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_661 (ec83087_4450_1_44 p) (ec83087_4450_1_1165 p L m ν) (ec83087_4450_1_1414 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_1036 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_864 ec83087_4450_1_1036) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_864 ec83087_4450_1_1036 Bool.false Bool.false (ec83087_4450_1_1425 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_44 p)) (Nat.mul (nat_lit 4) ec83087_4450_1_915) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1195 p L m ν (ec83087_4450_1_44 p) ec83087_4450_1_915 (nat_lit 4) (ec83087_4450_1_1428 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_422 p) ec83087_4450_1_901 → @Eq Real (ec83087_4450_1_44 p) (ec83087_4450_1_422 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_913 ec83087_4450_1_901) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν (ec83087_4450_1_44 p) (ec83087_4450_1_422 p) ec83087_4450_1_913 ec83087_4450_1_901 (ec83087_4450_1_1429 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_648 (ec83087_4450_1_1161 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_648 (ec83087_4450_1_43 p) (ec83087_4450_1_1161 p L m ν) (ec83087_4450_1_1427 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_43 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_648) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_648 (ec83087_4450_1_43 p) (ec83087_4450_1_1161 p L m ν) (ec83087_4450_1_1427 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_43 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_648) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_648 (ec83087_4450_1_43 p) (ec83087_4450_1_1161 p L m ν) (ec83087_4450_1_1427 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_629 p) (ec83087_4450_1_669 p)) (Nat.add ec83087_4450_1_935 ec83087_4450_1_939) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1353 p L m ν (ec83087_4450_1_1302 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT ec83087_4450_1_438 ec83087_4450_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_639 ec83087_4450_1_608) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1337 p L (ec83087_4450_1_1344 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_639 ec83087_4450_1_608) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1439 p L OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

omit fit hm hL in
private theorem ec83087_4450_1_1441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec83087_4450_1_43 p)) (Nat.mul (nat_lit 1000) ec83087_4450_1_908) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1204 p L m ν (nat_lit 1000) (ec83087_4450_1_1437 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_4450_1_43 p)) (Nat.mul (nat_lit 80) ec83087_4450_1_908) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1204 p L m ν (nat_lit 80) (ec83087_4450_1_1437 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec83087_4450_1_43 p))) (Nat.mul (nat_lit 200) ec83087_4450_1_906) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1196 p L m ν (ec83087_4450_1_43 p) ec83087_4450_1_906 (nat_lit 200) (ec83087_4450_1_1436 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 262143)) ec83087_4450_1_832) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_832 Bool.true (nat_lit 262143) (ec83087_4450_1_1440 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_634 (ec83087_4450_1_1160 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_634 (ec83087_4450_1_422 p) (ec83087_4450_1_1160 p L m ν) (ec83087_4450_1_1435 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_422 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_634) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_634 (ec83087_4450_1_422 p) (ec83087_4450_1_1160 p L m ν) (ec83087_4450_1_1435 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_422 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_634) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_634 (ec83087_4450_1_422 p) (ec83087_4450_1_1160 p L m ν) (ec83087_4450_1_1435 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_1026 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_836 ec83087_4450_1_1026) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_836 ec83087_4450_1_1026 Bool.true Bool.false (ec83087_4450_1_1444 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_1002 ec83087_4450_1_1019) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_4450_1_1380 p L (ec83087_4450_1_1298 p L hL)

omit fit hm hL in
private theorem ec83087_4450_1_1450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_419 p) ec83087_4450_1_774 → @Eq Real (ec83087_4450_1_419 p) (ec83087_4450_1_109 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_912 ec83087_4450_1_774) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1202 p L m ν (ec83087_4450_1_109 p) (ec83087_4450_1_419 p) ec83087_4450_1_912 ec83087_4450_1_774 (ec83087_4450_1_1443 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_951 ec83087_4450_1_904) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1310 p L (ec83087_4450_1_1379 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec83087_4450_1_43 p)) ec83087_4450_1_916 → @Eq Real (ec83087_4450_1_422 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec83087_4450_1_43 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_902 ec83087_4450_1_916) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν (ec83087_4450_1_422 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec83087_4450_1_43 p)) ec83087_4450_1_902 ec83087_4450_1_916 (ec83087_4450_1_1447 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_1085 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_1050 ec83087_4450_1_1085) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_1050 ec83087_4450_1_1085 Bool.false Bool.true (ec83087_4450_1_1451 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_430 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_624) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_624 (ec83087_4450_1_430 p) (ec83087_4450_1_1157 p L m ν) (ec83087_4450_1_1445 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_430 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_624) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_624 (ec83087_4450_1_430 p) (ec83087_4450_1_1157 p L m ν) (ec83087_4450_1_1445 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_624 (ec83087_4450_1_1157 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_624 (ec83087_4450_1_430 p) (ec83087_4450_1_1157 p L m ν) (ec83087_4450_1_1445 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_616 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_549 p) (ec83087_4450_1_149 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_943 ec83087_4450_1_1052) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1254 p L m ν (ec83087_4450_1_1419 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_943 ec83087_4450_1_1052) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1457 p L m ν ((ec83087_4450_1_590 p).2.2.2.2.2.1 (ec83087_4450_1_952 p m ν fit hν₀))

omit fit hm hL in
private theorem ec83087_4450_1_1459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_166 ec83087_4450_1_773 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_430 p) ec83087_4450_1_166) (Nat.add ec83087_4450_1_894 ec83087_4450_1_773) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1200 p L m ν (ec83087_4450_1_430 p) ec83087_4450_1_166 ec83087_4450_1_894 ec83087_4450_1_773 (ec83087_4450_1_1455 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (ec83087_4450_1_419 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_376 p L) ec83087_4450_1_446) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_614 ec83087_4450_1_897) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1338 p L (ec83087_4450_1_1389 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_459 p) ec83087_4450_1_890 → @Eq Real (ec83087_4450_1_459 p) (ec83087_4450_1_430 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_895 ec83087_4450_1_890) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1202 p L m ν (ec83087_4450_1_430 p) (ec83087_4450_1_459 p) ec83087_4450_1_895 ec83087_4450_1_890 (ec83087_4450_1_1454 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_903 ec83087_4450_1_630) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (hL' : @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101))))) ↦ ec83087_4450_1_1373 p L hL hL' (ec83087_4450_1_1351 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_459 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_611) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_611 (ec83087_4450_1_459 p) (ec83087_4450_1_1155 p L m ν) (ec83087_4450_1_1456 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_459 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_611) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_611 (ec83087_4450_1_459 p) (ec83087_4450_1_1155 p L m ν) (ec83087_4450_1_1456 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_611 (ec83087_4450_1_1155 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_611 (ec83087_4450_1_459 p) (ec83087_4450_1_1155 p L m ν) (ec83087_4450_1_1456 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_1074 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_973 ec83087_4450_1_1074) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (hL' : @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101))))) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_973 ec83087_4450_1_1074 Bool.true Bool.true (ec83087_4450_1_1462 p L hL hL')

omit fit hm hL in
private theorem ec83087_4450_1_1467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_1092) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1092 Bool.false (nat_lit 9830399) (ec83087_4450_1_1458 p L m ν fit hν₀)

omit fit hm hL in
private theorem ec83087_4450_1_1468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT (ec83087_4450_1_477 p) (ec83087_4450_1_514 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_698 ec83087_4450_1_866) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1305 p L (ec83087_4450_1_1412 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_698 ec83087_4450_1_866) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1468 p L (ec83087_4450_1_557 p)

omit fit hm hL in
private theorem ec83087_4450_1_1470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_43 p) ec83087_4450_1_908 → @LE.le Real Real.instLE (ec83087_4450_1_459 p) (ec83087_4450_1_43 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_889 ec83087_4450_1_908) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1201 p L m ν (ec83087_4450_1_459 p) (ec83087_4450_1_43 p) ec83087_4450_1_889 ec83087_4450_1_908 (ec83087_4450_1_1464 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 648806399)) ec83087_4450_1_967) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_967 Bool.true (nat_lit 648806399) (ec83087_4450_1_1469 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_434 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_604) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_604 (ec83087_4450_1_434 p) (ec83087_4450_1_1153 p L m ν) (ec83087_4450_1_1465 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_434 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_604) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_604 (ec83087_4450_1_434 p) (ec83087_4450_1_1153 p L m ν) (ec83087_4450_1_1465 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_604 (ec83087_4450_1_1153 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_604 (ec83087_4450_1_434 p) (ec83087_4450_1_1153 p L m ν) (ec83087_4450_1_1465 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_1100 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_970 ec83087_4450_1_1100) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_970 ec83087_4450_1_1100 Bool.true Bool.false (ec83087_4450_1_1471 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1066 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1095 ec83087_4450_1_1066) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1095 ec83087_4450_1_1066 Bool.false Bool.false (ec83087_4450_1_1467 p L m ν fit hν₀)

omit fit hm hL in
private theorem ec83087_4450_1_1477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_166 ec83087_4450_1_773 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_434 p) ec83087_4450_1_166) (Nat.add ec83087_4450_1_886 ec83087_4450_1_773) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1200 p L m ν (ec83087_4450_1_434 p) ec83087_4450_1_166 ec83087_4450_1_886 ec83087_4450_1_773 (ec83087_4450_1_1472 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_467 p) ec83087_4450_1_882 → @Eq Real (ec83087_4450_1_467 p) (ec83087_4450_1_434 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_885 ec83087_4450_1_882) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1202 p L m ν (ec83087_4450_1_434 p) (ec83087_4450_1_467 p) ec83087_4450_1_885 ec83087_4450_1_882 (ec83087_4450_1_1473 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_587 (ec83087_4450_1_1137 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_587 (ec83087_4450_1_467 p) (ec83087_4450_1_1137 p L m ν) (ec83087_4450_1_1474 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_587) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_587 (ec83087_4450_1_467 p) (ec83087_4450_1_1137 p L m ν) (ec83087_4450_1_1474 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_467 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_587) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_587 (ec83087_4450_1_467 p) (ec83087_4450_1_1137 p L m ν) (ec83087_4450_1_1474 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LT.lt Real Real.instLT (ec83087_4450_1_479 p) (ec83087_4450_1_510 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_647 ec83087_4450_1_852) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1332 p L (ec83087_4450_1_1424 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_647 ec83087_4450_1_852) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1482 p L (ec83087_4450_1_558 p)

omit fit hm hL in
private theorem ec83087_4450_1_1484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_145 p) ec83087_4450_1_804 → @LE.le Real Real.instLE (ec83087_4450_1_467 p) (ec83087_4450_1_145 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_881 ec83087_4450_1_804) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1201 p L m ν (ec83087_4450_1_467 p) (ec83087_4450_1_145 p) ec83087_4450_1_881 ec83087_4450_1_804 (ec83087_4450_1_1480 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_574 (ec83087_4450_1_1129 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_574 (ec83087_4450_1_507 p L m ν) (ec83087_4450_1_1129 p L m ν) (ec83087_4450_1_1479 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_507 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_574) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_574 (ec83087_4450_1_507 p L m ν) (ec83087_4450_1_1129 p L m ν) (ec83087_4450_1_1479 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_507 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_574) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_574 (ec83087_4450_1_507 p L m ν) (ec83087_4450_1_1129 p L m ν) (ec83087_4450_1_1479 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_166 ec83087_4450_1_773 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_507 p L m ν) ec83087_4450_1_166) (Nat.add ec83087_4450_1_877 ec83087_4450_1_773) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1200 p L m ν (ec83087_4450_1_507 p L m ν) ec83087_4450_1_166 ec83087_4450_1_877 ec83087_4450_1_773 (ec83087_4450_1_1486 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_521 p L m ν) ec83087_4450_1_831 → @Eq Real (ec83087_4450_1_507 p L m ν) (ec83087_4450_1_521 p L m ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_875 ec83087_4450_1_831) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν (ec83087_4450_1_507 p L m ν) (ec83087_4450_1_521 p L m ν) ec83087_4450_1_875 ec83087_4450_1_831 (ec83087_4450_1_1487 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_898 ec83087_4450_1_910) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1400 p L (ec83087_4450_1_1390 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_393 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_561) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_561 (ec83087_4450_1_393 p) (ec83087_4450_1_1126 p L m ν) (ec83087_4450_1_1485 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_393 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_561) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_561 (ec83087_4450_1_393 p) (ec83087_4450_1_1126 p L m ν) (ec83087_4450_1_1485 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_561 (ec83087_4450_1_1126 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_561 (ec83087_4450_1_393 p) (ec83087_4450_1_1126 p L m ν) (ec83087_4450_1_1485 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_873 ec83087_4450_1_911) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1417 p L (ec83087_4450_1_1383 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_507 p L m ν) ec83087_4450_1_877 → @LT.lt Real Real.instLT (ec83087_4450_1_393 p) (ec83087_4450_1_507 p L m ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_870 ec83087_4450_1_877) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1198 p L m ν (ec83087_4450_1_393 p) (ec83087_4450_1_507 p L m ν) ec83087_4450_1_870 ec83087_4450_1_877 (ec83087_4450_1_1492 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_92 ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_541) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_541 (ec83087_4450_1_92 ν) (ec83087_4450_1_1123 p L m ν) (ec83087_4450_1_1493 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_541 (ec83087_4450_1_1123 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_541 (ec83087_4450_1_92 ν) (ec83087_4450_1_1123 p L m ν) (ec83087_4450_1_1493 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_92 ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_541) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_541 (ec83087_4450_1_92 ν) (ec83087_4450_1_1123 p L m ν) (ec83087_4450_1_1493 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_607 ec83087_4450_1_700) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1423 p L (ec83087_4450_1_1378 p)

omit fit hm hL in
private theorem ec83087_4450_1_1500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (ec83087_4450_1_149 p) (ec83087_4450_1_425 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_925 ec83087_4450_1_918) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1392 p L m ν (ec83087_4450_1_1413 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.mul (Nat.succ (nat_lit 425201762303999998)) ec83087_4450_1_853) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1144 p L ec83087_4450_1_853 Bool.true (nat_lit 425201762303999998) (ec83087_4450_1_1499 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_925 ec83087_4450_1_918) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1500 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_4450_1_71 p) (ec83087_4450_1_408 p) (ec83087_4450_1_40 p).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec83087_4450_1_71 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_4450_1_71 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec83087_4450_1_606 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec83087_4450_1_590 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_431 p) (ec83087_4450_1_534 p) ((ec83087_4450_1_429 p).2.2.2.1 (ec83087_4450_1_1 p ec83087_4450_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 40))).1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_4450_1_534 p) (ec83087_4450_1_431 p) (ec83087_4450_1_813 p)))) (ec83087_4450_1_952 p m ν fit hν₀))))

omit fit hm hL in
private theorem ec83087_4450_1_1503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_616 p) ec83087_4450_1_942 → @LE.le Real Real.instLE (ec83087_4450_1_92 ν) (ec83087_4450_1_616 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_869 ec83087_4450_1_942) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1201 p L m ν (ec83087_4450_1_92 ν) (ec83087_4450_1_616 p) ec83087_4450_1_869 ec83087_4450_1_942 (ec83087_4450_1_1496 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_1064 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_860 ec83087_4450_1_1064) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_860 ec83087_4450_1_1064 Bool.true Bool.false (ec83087_4450_1_1501 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_108 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_532) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_532 (ec83087_4450_1_108 m) (ec83087_4450_1_1118 p L m ν) (ec83087_4450_1_1497 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_108 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_532) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_532 (ec83087_4450_1_108 m) (ec83087_4450_1_1118 p L m ν) (ec83087_4450_1_1497 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_532 (ec83087_4450_1_1118 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_532 (ec83087_4450_1_108 m) (ec83087_4450_1_1118 p L m ν) (ec83087_4450_1_1497 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_1045) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1045 Bool.false (nat_lit 9830399) (ec83087_4450_1_1502 p L m ν fit hν₀)

omit fit hm hL in
private theorem ec83087_4450_1_1509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_861 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_629 p) (ec83087_4450_1_669 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_933 ec83087_4450_1_1051) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1381 p L m ν (ec83087_4450_1_1438 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_933 ec83087_4450_1_1051) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) ↦ ec83087_4450_1_1509 p L m ν ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_4450_1_620 p) (ec83087_4450_1_654 p)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_54 m) (ec83087_4450_1_858 p) (ec83087_4450_1_666 m hm₀) hm))

omit fit hm hL in
private theorem ec83087_4450_1_1511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_92 ν) ec83087_4450_1_865 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_108 m) (ec83087_4450_1_92 ν)) (Nat.add ec83087_4450_1_863 ec83087_4450_1_865) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1200 p L m ν (ec83087_4450_1_108 m) (ec83087_4450_1_92 ν) ec83087_4450_1_863 ec83087_4450_1_865 (ec83087_4450_1_1505 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_861 p) ec83087_4450_1_934 → @LE.le Real Real.instLE (ec83087_4450_1_108 m) (ec83087_4450_1_861 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_862 ec83087_4450_1_934) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1201 p L m ν (ec83087_4450_1_108 m) (ec83087_4450_1_861 p) ec83087_4450_1_862 ec83087_4450_1_934 (ec83087_4450_1_1506 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_383 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_523) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_523 (ec83087_4450_1_383 m ν) (ec83087_4450_1_1114 p L m ν) (ec83087_4450_1_1507 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_383 m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_523) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_523 (ec83087_4450_1_383 m ν) (ec83087_4450_1_1114 p L m ν) (ec83087_4450_1_1507 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_523 (ec83087_4450_1_1114 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_523 (ec83087_4450_1_383 m ν) (ec83087_4450_1_1114 p L m ν) (ec83087_4450_1_1507 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_871 ec83087_4450_1_884) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1418 p L (ec83087_4450_1_1406 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_785 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1047 ec83087_4450_1_785) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1047 ec83087_4450_1_785 Bool.false Bool.true (ec83087_4450_1_1508 p L m ν fit hν₀)

omit fit hm hL in
private theorem ec83087_4450_1_1518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_1080 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_1013 ec83087_4450_1_1080) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_1013 ec83087_4450_1_1080 Bool.false Bool.false (ec83087_4450_1_1516 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_1088) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1088 Bool.false (nat_lit 9830399) (ec83087_4450_1_1510 p L m ν hm hm₀)

omit fit hm hL in
private theorem ec83087_4450_1_1520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_108 m) (ec83087_4450_1_92 ν)) ec83087_4450_1_1003 → @Eq Real (ec83087_4450_1_383 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_108 m) (ec83087_4450_1_92 ν)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_859 ec83087_4450_1_1003) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν (ec83087_4450_1_383 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_108 m) (ec83087_4450_1_92 ν)) ec83087_4450_1_859 ec83087_4450_1_1003 (ec83087_4450_1_1514 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_351 p L))) (Nat.mul (nat_lit 4) ec83087_4450_1_850) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (Nat.add (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec83087_4450_1_850) (ec83087_4450_1_759 ec83087_4450_1_561))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) s → @LE.le Real Real.instLE (ec83087_4450_1_393 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_351 p L)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1239 p L m ν (ec83087_4450_1_1491 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_508 (ec83087_4450_1_1107 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_508 (ec83087_4450_1_418 p) (ec83087_4450_1_1107 p L m ν) (ec83087_4450_1_1515 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_418 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_508) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_508 (ec83087_4450_1_418 p) (ec83087_4450_1_1107 p L m ν) (ec83087_4450_1_1515 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_418 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_508) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_508 (ec83087_4450_1_418 p) (ec83087_4450_1_1107 p L m ν) (ec83087_4450_1_1515 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_418 p))) ec83087_4450_1_854 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_418 p) ec83087_4450_1_854 (ec83087_4450_1_1523 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_4450_1_43 p)) ec83087_4450_1_914 → @Eq Real (ec83087_4450_1_418 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_4450_1_43 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_851 ec83087_4450_1_914) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν (ec83087_4450_1_418 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_4450_1_43 p)) ec83087_4450_1_851 ec83087_4450_1_914 (ec83087_4450_1_1524 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_496 (ec83087_4450_1_1103 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_496 (ec83087_4450_1_351 p L) (ec83087_4450_1_1103 p L m ν) (ec83087_4450_1_1522 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_351 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_496) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_496 (ec83087_4450_1_351 p L) (ec83087_4450_1_1103 p L m ν) (ec83087_4450_1_1522 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_351 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_496) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_496 (ec83087_4450_1_351 p L) (ec83087_4450_1_1103 p L m ν) (ec83087_4450_1_1522 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_452 p) ec83087_4450_1_828 → @Eq Real (ec83087_4450_1_452 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_418 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_854 ec83087_4450_1_828) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1202 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_418 p)) (ec83087_4450_1_452 p) ec83087_4450_1_854 ec83087_4450_1_828 (ec83087_4450_1_1525 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (ec83087_4450_1_92 ν) (ec83087_4450_1_616 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_869 ec83087_4450_1_942) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1503 p L m ν (ec83087_4450_1_1229 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_351 p L))) (Nat.mul (nat_lit 4) ec83087_4450_1_850) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1196 p L m ν (ec83087_4450_1_351 p L) ec83087_4450_1_850 (nat_lit 4) (ec83087_4450_1_1529 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_869 ec83087_4450_1_942) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1531 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_4450_1_46 ν) (ec83087_4450_1_606 p) (ec83087_4450_1_601 p m ν fit) (ec83087_4450_1_667 ν hν₀))

omit fit hm hL in
private theorem ec83087_4450_1_1534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_383 m ν) ec83087_4450_1_856 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_351 p L) (ec83087_4450_1_383 m ν)) (Nat.add ec83087_4450_1_849 ec83087_4450_1_856) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1200 p L m ν (ec83087_4450_1_351 p L) (ec83087_4450_1_383 m ν) ec83087_4450_1_849 ec83087_4450_1_856 (ec83087_4450_1_1528 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_480 (ec83087_4450_1_1098 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_480 ec83087_4450_1_50 (ec83087_4450_1_1098 p L m ν) (ec83087_4450_1_1527 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_4450_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_480) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_480 ec83087_4450_1_50 (ec83087_4450_1_1098 p L m ν) (ec83087_4450_1_1527 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) ec83087_4450_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_480) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_480 ec83087_4450_1_50 (ec83087_4450_1_1098 p L m ν) (ec83087_4450_1_1527 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_425 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_44 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_920 ec83087_4450_1_919) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1422 p L m ν (ec83087_4450_1_1433 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_920 ec83087_4450_1_919) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1538 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_4450_1_55 ((by decide +kernel))).2.2.1

omit fit hm hL in
private theorem ec83087_4450_1_1540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_1039) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1039 Bool.false (nat_lit 9830399) (ec83087_4450_1_1533 p L m ν fit hν₀)

omit fit hm hL in
private theorem ec83087_4450_1_1541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_50)) (Nat.mul (nat_lit 256) ec83087_4450_1_837) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1196 p L m ν ec83087_4450_1_50 ec83087_4450_1_837 (nat_lit 256) (ec83087_4450_1_1536 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_458 (ec83087_4450_1_1086 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_458 ec83087_4450_1_47 (ec83087_4450_1_1086 p L m ν) (ec83087_4450_1_1535 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) ec83087_4450_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_458) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_458 ec83087_4450_1_47 (ec83087_4450_1_1086 p L m ν) (ec83087_4450_1_1535 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_4450_1_47) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_458) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_458 ec83087_4450_1_47 (ec83087_4450_1_1086 p L m ν) (ec83087_4450_1_1535 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_1043) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1043 Bool.false (nat_lit 9830399) (ec83087_4450_1_1539 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) ec83087_4450_1_788 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_848 ec83087_4450_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1201 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) ec83087_4450_1_848 ec83087_4450_1_788 (ec83087_4450_1_1541 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_4450_1_47) (Nat.mul (nat_lit 2) ec83087_4450_1_834) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1195 p L m ν ec83087_4450_1_47 ec83087_4450_1_834 (nat_lit 2) (ec83087_4450_1_1543 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_423 ec83087_4450_1_784 → @Eq Real ec83087_4450_1_47 ec83087_4450_1_423 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_835 ec83087_4450_1_784) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν ec83087_4450_1_47 ec83087_4450_1_423 ec83087_4450_1_835 ec83087_4450_1_784 (ec83087_4450_1_1544 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_521 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_444) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_444 (ec83087_4450_1_521 p L m ν) (ec83087_4450_1_1079 p) (ec83087_4450_1_1542 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_521 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_444) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_444 (ec83087_4450_1_521 p L m ν) (ec83087_4450_1_1079 p) (ec83087_4450_1_1542 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_444 (ec83087_4450_1_1079 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_444 (ec83087_4450_1_521 p L m ν) (ec83087_4450_1_1079 p) (ec83087_4450_1_1542 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_50 ec83087_4450_1_840 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) (Nat.add ec83087_4450_1_839 ec83087_4450_1_840) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1200 p L m ν ec83087_4450_1_121 ec83087_4450_1_50 ec83087_4450_1_839 ec83087_4450_1_840 (ec83087_4450_1_1547 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_539 p L m ν) ec83087_4450_1_921 → @Eq Real (ec83087_4450_1_521 p L m ν) (ec83087_4450_1_539 p L m ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_833 ec83087_4450_1_921) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν (ec83087_4450_1_521 p L m ν) (ec83087_4450_1_539 p L m ν) ec83087_4450_1_833 ec83087_4450_1_921 (ec83087_4450_1_1550 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_452 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_421) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_421 (ec83087_4450_1_452 p) (ec83087_4450_1_1062 p) (ec83087_4450_1_1551 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_421 (ec83087_4450_1_1062 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_421 (ec83087_4450_1_452 p) (ec83087_4450_1_1062 p) (ec83087_4450_1_1551 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_452 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_421) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_421 (ec83087_4450_1_452 p) (ec83087_4450_1_1062 p) (ec83087_4450_1_1551 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_44 p) (ec83087_4450_1_422 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_913 ec83087_4450_1_901) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1434 p L m ν (ec83087_4450_1_1446 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_913 ec83087_4450_1_901) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1557 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec83087_4450_1_396 p) (ec83087_4450_1_40 p).1)

omit fit hm hL in
private theorem ec83087_4450_1_1559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_917 ec83087_4450_1_958) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1382 p L (ec83087_4450_1_1483 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_549 p) ec83087_4450_1_946 → @Eq Real (ec83087_4450_1_549 p) (ec83087_4450_1_452 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_829 ec83087_4450_1_946) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1202 p L m ν (ec83087_4450_1_452 p) (ec83087_4450_1_549 p) ec83087_4450_1_829 ec83087_4450_1_946 (ec83087_4450_1_1556 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_4450_1_51) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_397 ec83087_4450_1_51 (ec83087_4450_1_1054 p) (ec83087_4450_1_1555 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_397 ec83087_4450_1_51 (ec83087_4450_1_1054 p) (ec83087_4450_1_1555 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_397 (ec83087_4450_1_1054 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_397 ec83087_4450_1_51 (ec83087_4450_1_1054 p) (ec83087_4450_1_1555 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 39321599)) ec83087_4450_1_1038) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1038 Bool.false (nat_lit 39321599) (ec83087_4450_1_1558 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_387 (ec83087_4450_1_1023 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_387 (ec83087_4450_1_455 p) (ec83087_4450_1_1023 p) (ec83087_4450_1_1563 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_455 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_387) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_387 (ec83087_4450_1_455 p) (ec83087_4450_1_1023 p) (ec83087_4450_1_1563 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_455 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_387) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_387 (ec83087_4450_1_455 p) (ec83087_4450_1_1023 p) (ec83087_4450_1_1563 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) ec83087_4450_1_990 → @Eq Real ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_815 ec83087_4450_1_990) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) ec83087_4450_1_815 ec83087_4450_1_990 (ec83087_4450_1_1561 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_422 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec83087_4450_1_43 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_902 ec83087_4450_1_916) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1452 p L m ν (ec83087_4450_1_1441 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_902 ec83087_4450_1_916) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1569 p L m ν (ec83087_4450_1_52 p ec83087_4450_1_91 ((by decide +kernel))).2.2.1

omit fit hm hL in
private theorem ec83087_4450_1_1571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_4450_1_153 p)) ec83087_4450_1_802 → @Eq Real (ec83087_4450_1_455 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_4450_1_153 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_811 ec83087_4450_1_802) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1194 p L m ν (ec83087_4450_1_455 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_4450_1_153 p)) ec83087_4450_1_811 ec83087_4450_1_802 (ec83087_4450_1_1566 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_51 ec83087_4450_1_814 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) (Nat.add ec83087_4450_1_812 ec83087_4450_1_814) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1200 p L m ν (ec83087_4450_1_455 p) ec83087_4450_1_51 ec83087_4450_1_812 ec83087_4450_1_814 (ec83087_4450_1_1567 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_364 (ec83087_4450_1_969 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_364 (ec83087_4450_1_645 p) (ec83087_4450_1_969 p) (ec83087_4450_1_1565 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_645 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_364) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_364 (ec83087_4450_1_645 p) (ec83087_4450_1_969 p) (ec83087_4450_1_1565 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_645 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_364) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_364 (ec83087_4450_1_645 p) (ec83087_4450_1_969 p) (ec83087_4450_1_1565 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 39321599)) ec83087_4450_1_1037) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1037 Bool.false (nat_lit 39321599) (ec83087_4450_1_1570 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_549 p) (ec83087_4450_1_452 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_829 ec83087_4450_1_946) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1560 p L m ν (ec83087_4450_1_1212 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_829 ec83087_4450_1_946) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1577 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_4450_1_534 p) (ec83087_4450_1_431 p) (ec83087_4450_1_813 p))

omit fit hm hL in
private theorem ec83087_4450_1_1579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_321 (ec83087_4450_1_953 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_321 (ec83087_4450_1_145 p) (ec83087_4450_1_953 p) (ec83087_4450_1_1573 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_145 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_321) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_321 (ec83087_4450_1_145 p) (ec83087_4450_1_953 p) (ec83087_4450_1_1573 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_145 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_321) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_321 (ec83087_4450_1_145 p) (ec83087_4450_1_953 p) (ec83087_4450_1_1573 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (ec83087_4450_1_459 p) (ec83087_4450_1_43 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_889 ec83087_4450_1_908) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1470 p L m ν (ec83087_4450_1_1437 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_889 ec83087_4450_1_908) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1582 p L m ν (ec83087_4450_1_655 p)

omit fit hm hL in
private theorem ec83087_4450_1_1584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (ec83087_4450_1_108 m) (ec83087_4450_1_861 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_862 ec83087_4450_1_934) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1512 p L m ν (ec83087_4450_1_1363 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_862 ec83087_4450_1_934) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) ↦ ec83087_4450_1_1584 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_4450_1_54 m) (ec83087_4450_1_858 p) hm (ec83087_4450_1_666 m hm₀))

omit fit hm hL in
private theorem ec83087_4450_1_1586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1044 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1041 ec83087_4450_1_1044) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1041 ec83087_4450_1_1044 Bool.false Bool.false (ec83087_4450_1_1576 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_1025) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1025 Bool.false (nat_lit 9830399) (ec83087_4450_1_1578 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_4450_1_145 p))) (Nat.mul (nat_lit 10000) ec83087_4450_1_805) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1196 p L m ν (ec83087_4450_1_145 p) ec83087_4450_1_805 (nat_lit 10000) (ec83087_4450_1_1581 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_454 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_283) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_283 (ec83087_4450_1_454 p) (ec83087_4450_1_872 p) (ec83087_4450_1_1579 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_454 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_283) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_283 (ec83087_4450_1_454 p) (ec83087_4450_1_872 p) (ec83087_4450_1_1579 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_283 (ec83087_4450_1_872 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_283 (ec83087_4450_1_454 p) (ec83087_4450_1_872 p) (ec83087_4450_1_1579 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 96596656127999)) ec83087_4450_1_1033) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1033 Bool.false (nat_lit 96596656127999) (ec83087_4450_1_1583 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_1029) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1029 Bool.false (nat_lit 9830399) (ec83087_4450_1_1585 p L m ν hm hm₀)

omit fit hm hL in
private theorem ec83087_4450_1_1594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_4450_1_454 p))) (Nat.mul (nat_lit 65536) ec83087_4450_1_801) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1196 p L m ν (ec83087_4450_1_454 p) ec83087_4450_1_801 (nat_lit 65536) (ec83087_4450_1_1589 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_153 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_245) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_245 (ec83087_4450_1_153 p) (ec83087_4450_1_830 p) (ec83087_4450_1_1591 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_245 (ec83087_4450_1_830 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_245 (ec83087_4450_1_153 p) (ec83087_4450_1_830 p) (ec83087_4450_1_1591 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_153 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_245) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_245 (ec83087_4450_1_153 p) (ec83087_4450_1_830 p) (ec83087_4450_1_1591 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_454 p) ec83087_4450_1_797 → @Eq Real (ec83087_4450_1_454 p) (ec83087_4450_1_236 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_809 ec83087_4450_1_797) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1202 p L m ν (ec83087_4450_1_236 p) (ec83087_4450_1_454 p) ec83087_4450_1_809 ec83087_4450_1_797 (ec83087_4450_1_1588 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1115 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1035 ec83087_4450_1_1115) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1035 ec83087_4450_1_1115 Bool.false Bool.true (ec83087_4450_1_1592 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1042 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1034 ec83087_4450_1_1042) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1034 ec83087_4450_1_1042 Bool.false Bool.false (ec83087_4450_1_1593 p L m ν hm hm₀)

omit fit hm hL in
private theorem ec83087_4450_1_1601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_970 ec83087_4450_1_1100) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_4450_1_1475 p L (ec83087_4450_1_1449 p L hL)

omit fit hm hL in
private theorem ec83087_4450_1_1602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_4450_1_153 p)) (Nat.mul (nat_lit 2) ec83087_4450_1_792) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1195 p L m ν (ec83087_4450_1_153 p) ec83087_4450_1_792 (nat_lit 2) (ec83087_4450_1_1595 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_4450_1_153 p))) (Nat.mul (nat_lit 300) ec83087_4450_1_793) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1196 p L m ν (ec83087_4450_1_153 p) ec83087_4450_1_793 (nat_lit 300) (ec83087_4450_1_1597 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_450 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_132) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_132 (ec83087_4450_1_450 p) (ec83087_4450_1_720 p) (ec83087_4450_1_1596 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_450 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_132) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_132 (ec83087_4450_1_450 p) (ec83087_4450_1_720 p) (ec83087_4450_1_1596 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_132 (ec83087_4450_1_720 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_132 (ec83087_4450_1_450 p) (ec83087_4450_1_720 p) (ec83087_4450_1_1596 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_459 p) (ec83087_4450_1_430 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_895 ec83087_4450_1_890) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1461 p L m ν (ec83087_4450_1_1463 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_895 ec83087_4450_1_890) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1607 p L m ν (ec83087_4450_1_448 p)

omit fit hm hL in
private theorem ec83087_4450_1_1609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_514 p) ec83087_4450_1_989 → @LT.lt Real Real.instLT (ec83087_4450_1_477 p) (ec83087_4450_1_514 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_803 ec83087_4450_1_989) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1198 p L m ν (ec83087_4450_1_477 p) (ec83087_4450_1_514 p) ec83087_4450_1_803 ec83087_4450_1_989 (ec83087_4450_1_1594 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_864 ec83087_4450_1_1036) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1431 p L (ec83087_4450_1_1490 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_1097 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_1119 ec83087_4450_1_1097) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_1119 ec83087_4450_1_1097 Bool.true Bool.true (ec83087_4450_1_1601 p L hL)

omit fit hm hL in
private theorem ec83087_4450_1_1612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_645 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_4450_1_549 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_948 ec83087_4450_1_810) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1242 p L m ν (ec83087_4450_1_1575 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_948 ec83087_4450_1_810) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1612 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_4450_1_528 p) ec83087_4450_1_62 ((by decide +kernel))).2.2.1

omit fit hm hL in
private theorem ec83087_4450_1_1614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_4450_1_423) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_63 ec83087_4450_1_423 (ec83087_4450_1_543 p) (ec83087_4450_1_1606 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) ec83087_4450_1_423 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_63 ec83087_4450_1_423 (ec83087_4450_1_543 p) (ec83087_4450_1_1606 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_63 (ec83087_4450_1_543 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_63 ec83087_4450_1_423 (ec83087_4450_1_543 p) (ec83087_4450_1_1606 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_4450_1_450 p))) (Nat.mul (nat_lit 65536) ec83087_4450_1_787) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1196 p L m ν (ec83087_4450_1_450 p) ec83087_4450_1_787 (nat_lit 65536) (ec83087_4450_1_1605 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_450 p) ec83087_4450_1_786 → @Eq Real (ec83087_4450_1_450 p) (ec83087_4450_1_198 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_795 ec83087_4450_1_786) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1202 p L m ν (ec83087_4450_1_198 p) (ec83087_4450_1_450 p) ec83087_4450_1_795 ec83087_4450_1_786 (ec83087_4450_1_1603 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 96596656127999)) ec83087_4450_1_1027) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1027 Bool.false (nat_lit 96596656127999) (ec83087_4450_1_1608 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (ec83087_4450_1_419 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 ec83087_4450_1_16) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν ec83087_4450_1_16 (ec83087_4450_1_419 p) ec83087_4450_1_287 (ec83087_4450_1_1616 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν) ec83087_4450_1_16 ec83087_4450_1_287 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1190 p L m ν ec83087_4450_1_16 (ec83087_4450_1_419 p) ec83087_4450_1_287 (ec83087_4450_1_1616 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_419 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 ec83087_4450_1_16) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν ec83087_4450_1_16 (ec83087_4450_1_419 p) ec83087_4450_1_287 (ec83087_4450_1_1616 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) (Nat.mul (nat_lit 406) ec83087_4450_1_784) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1195 p L m ν ec83087_4450_1_423 ec83087_4450_1_784 (nat_lit 406) (ec83087_4450_1_1615 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_4450_1_423)) (Nat.mul (nat_lit 100) ec83087_4450_1_783) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1196 p L m ν ec83087_4450_1_423 ec83087_4450_1_783 (nat_lit 100) (ec83087_4450_1_1614 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_1021) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1021 Bool.false (nat_lit 9830399) (ec83087_4450_1_1613 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_510 p) ec83087_4450_1_985 → @LT.lt Real Real.instLT (ec83087_4450_1_479 p) (ec83087_4450_1_510 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_791 ec83087_4450_1_985) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1198 p L m ν (ec83087_4450_1_479 p) (ec83087_4450_1_510 p) ec83087_4450_1_791 ec83087_4450_1_985 (ec83087_4450_1_1617 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1109 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1031 ec83087_4450_1_1109) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1031 ec83087_4450_1_1109 Bool.false Bool.false (ec83087_4450_1_1619 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_4450_1_106) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_4450_1_757 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1192 p L m ν (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4671127667262995675452775291535130485166080)) (ec83087_4450_1_1621 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) ec83087_4450_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_4450_1_757 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1191 p L m ν (nat_lit 1) ec83087_4450_1_106 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4671127667262995675452775291535130485166080)) (ec83087_4450_1_1621 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_177 ec83087_4450_1_777 → @LT.lt Real Real.instLT ec83087_4450_1_438 ec83087_4450_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_789 ec83087_4450_1_777) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1198 p L m ν ec83087_4450_1_438 ec83087_4450_1_177 ec83087_4450_1_789 ec83087_4450_1_777 (ec83087_4450_1_1624 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_516 p L m ν) ec83087_4450_1_941 → @LT.lt Real Real.instLT (ec83087_4450_1_419 p) (ec83087_4450_1_516 p L m ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_772 ec83087_4450_1_941) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1198 p L m ν (ec83087_4450_1_419 p) (ec83087_4450_1_516 p L m ν) ec83087_4450_1_772 ec83087_4450_1_941 (ec83087_4450_1_1622 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1060 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1024 ec83087_4450_1_1060) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1024 ec83087_4450_1_1060 Bool.false Bool.false (ec83087_4450_1_1625 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_836 ec83087_4450_1_1026) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1448 p L (ec83087_4450_1_1494 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec83087_4450_1_106)) (Nat.mul (nat_lit 18446744073709551616) ec83087_4450_1_765) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1196 p L m ν ec83087_4450_1_106 ec83087_4450_1_765 (nat_lit 18446744073709551616) (ec83087_4450_1_1628 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_4450_1_106) (Nat.mul (nat_lit 1048576) ec83087_4450_1_768) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1203 p L m ν (nat_lit 1048576) (ec83087_4450_1_1629 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec83087_4450_1_106) (Nat.mul (nat_lit 70) ec83087_4450_1_768) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1203 p L m ν (nat_lit 70) (ec83087_4450_1_1629 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_106 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add (nat_lit 0) ec83087_4450_1_768) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1198 p L m ν OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_4450_1_106 (nat_lit 0) ec83087_4450_1_768 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_4450_1_1189 p L m ν)) (ec83087_4450_1_1629 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add (nat_lit 0) ec83087_4450_1_768) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1637 p L m ν OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

omit fit hm hL in
private theorem ec83087_4450_1_1639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (ec83087_4450_1_434 p) ec83087_4450_1_886 → @LT.lt Real Real.instLT ec83087_4450_1_176 (ec83087_4450_1_434 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_776 ec83087_4450_1_886) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1198 p L m ν ec83087_4450_1_176 (ec83087_4450_1_434 p) ec83087_4450_1_776 ec83087_4450_1_886 (ec83087_4450_1_1634 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_645 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_938 ec83087_4450_1_808) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1325 p L m ν (ec83087_4450_1_1574 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_938 ec83087_4450_1_808) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1640 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_4450_1_640 p)).1

omit fit hm hL in
private theorem ec83087_4450_1_1642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_467 p) (ec83087_4450_1_434 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_885 ec83087_4450_1_882) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1478 p L m ν (ec83087_4450_1_1481 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_885 ec83087_4450_1_882) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1642 p L m ν (ec83087_4450_1_447 p)

omit fit hm hL in
private theorem ec83087_4450_1_1644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 1167781916815748918673169449411364529863167)) ec83087_4450_1_779) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_779 Bool.true (nat_lit 1167781916815748918673169449411364529863167) (ec83087_4450_1_1638 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_1010) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1010 Bool.false (nat_lit 9830399) (ec83087_4450_1_1641 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 63305584560046079999999)) ec83087_4450_1_1018) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1018 Bool.false (nat_lit 63305584560046079999999) (ec83087_4450_1_1643 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_521 p L m ν) (ec83087_4450_1_539 p L m ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_833 ec83087_4450_1_921) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1553 p L m ν (ec83087_4450_1_1397 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1028 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1015 ec83087_4450_1_1028) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1015 ec83087_4450_1_1028 Bool.false Bool.false (ec83087_4450_1_1645 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_833 ec83087_4450_1_921) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1647 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_4450_1_511 p L m ν) (ec83087_4450_1_527 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec83087_4450_1_311 p L) (ec83087_4450_1_306 m ν) (ec83087_4450_1_362 m ν) (ec83087_4450_1_511 p L m ν) (ec83087_4450_1_527 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec83087_4450_1_511 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec83087_4450_1_527 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul_q842 m ν)))

omit fit hm hL in
private theorem ec83087_4450_1_1650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_418 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_4450_1_43 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_851 ec83087_4450_1_914) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1526 p L m ν (ec83087_4450_1_1442 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_851 ec83087_4450_1_914) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1650 p L m ν (ec83087_4450_1_52 p ec83087_4450_1_89 ((by decide +kernel))).2.2.1

omit fit hm hL in
private theorem ec83087_4450_1_1652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_1009) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1009 Bool.false (nat_lit 9830399) (ec83087_4450_1_1649 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_883 ec83087_4450_1_1055) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1404 p L (ec83087_4450_1_1559 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_1016) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1016 Bool.false (nat_lit 9830399) (ec83087_4450_1_1651 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LT.lt Real Real.instLT (ec83087_4450_1_419 p) (ec83087_4450_1_516 p L m ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_772 ec83087_4450_1_941) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1631 p L m ν (ec83087_4450_1_1265 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_995 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1014 ec83087_4450_1_995) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1014 ec83087_4450_1_995 Bool.false Bool.false (ec83087_4450_1_1652 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LT.lt Real Real.instLT (ec83087_4450_1_393 p) (ec83087_4450_1_507 p L m ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_870 ec83087_4450_1_877) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1495 p L m ν (ec83087_4450_1_1486 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_108 m) (ec83087_4450_1_92 ν)) (Nat.add ec83087_4450_1_863 ec83087_4450_1_865) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1511 p L m ν (ec83087_4450_1_1498 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_507 p L m ν) (ec83087_4450_1_521 p L m ν) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_875 ec83087_4450_1_831) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1489 p L m ν (ec83087_4450_1_1549 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_875 ec83087_4450_1_831) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1659 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_4450_1_487 p L m ν) (ec83087_4450_1_511 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul_q842 (ec83087_4450_1_229 p L) (ec83087_4450_1_207 m ν)))

omit fit hm hL in
private theorem ec83087_4450_1_1661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_998) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_998 Bool.false (nat_lit 9830399) (ec83087_4450_1_1660 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_351 p L) (ec83087_4450_1_383 m ν)) (Nat.add ec83087_4450_1_849 ec83087_4450_1_856) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1534 p L m ν (ec83087_4450_1_1513 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (Nat.add (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec83087_4450_1_850) (ec83087_4450_1_759 ec83087_4450_1_561))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) s → @LE.le Real Real.instLE (ec83087_4450_1_393 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_351 p L)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1521 p L m ν (ec83087_4450_1_1532 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (Nat.add (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) (Nat.mul (Nat.succ (nat_lit 2457599)) (Nat.add (Nat.mul (nat_lit 4) ec83087_4450_1_850) (ec83087_4450_1_759 ec83087_4450_1_561))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) s → @LE.le Real Real.instLE (ec83087_4450_1_393 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_351 p L)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1663 p L m ν (nat_lit 2457599)

omit fit hm hL in
private theorem ec83087_4450_1_1665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) s → @LE.le Real Real.instLE (ec83087_4450_1_393 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_351 p L)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1664 p L m ν ((by decide +kernel))

omit fit hm hL in
private theorem ec83087_4450_1_1666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4671127667262995675452775291535130485166080) ec83087_4450_1_757 (ec83087_4450_1_1188 p L m ν)) (Nat.add ec83087_4450_1_1207 ec83087_4450_1_1210) Bool.true → @LE.le Real Real.instLE (ec83087_4450_1_393 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_4450_1_351 p L)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1665 p L m ν Bool.true

omit fit hm hL in
private theorem ec83087_4450_1_1667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_419 p) (ec83087_4450_1_109 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_912 ec83087_4450_1_774) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1450 p L m ν (ec83087_4450_1_1620 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_912 ec83087_4450_1_774) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1667 p L m ν (ec83087_4450_1_348 p)

omit fit hm hL in
private theorem ec83087_4450_1_1669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (ec83087_4450_1_467 p) (ec83087_4450_1_145 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_881 ec83087_4450_1_804) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1484 p L m ν (ec83087_4450_1_1580 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_881 ec83087_4450_1_804) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1669 p L m ν (ec83087_4450_1_675 p)

omit fit hm hL in
private theorem ec83087_4450_1_1671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 483183820799)) ec83087_4450_1_994) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_994 Bool.false (nat_lit 483183820799) (ec83087_4450_1_1668 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 63305584560046079999999)) ec83087_4450_1_992) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_992 Bool.false (nat_lit 63305584560046079999999) (ec83087_4450_1_1670 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1000 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_996 ec83087_4450_1_1000) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_996 ec83087_4450_1_1000 Bool.false Bool.false (ec83087_4450_1_1671 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_430 p) ec83087_4450_1_166) (Nat.add ec83087_4450_1_894 ec83087_4450_1_773) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1459 p L m ν (ec83087_4450_1_1635 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_973 ec83087_4450_1_1074) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (hL' : @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101))))) ↦ ec83087_4450_1_1466 p L hL hL' (ec83087_4450_1_1633 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_1117 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_1108 ec83087_4450_1_1117) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (hL' : @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101))))) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_1108 ec83087_4450_1_1117 Bool.true Bool.false (ec83087_4450_1_1675 p L hL hL')

omit fit hm hL in
private theorem ec83087_4450_1_1677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_452 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_4450_1_418 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_854 ec83087_4450_1_828) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1530 p L m ν (ec83087_4450_1_1554 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_854 ec83087_4450_1_828) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1677 p L m ν (ec83087_4450_1_429 p).1

omit fit hm hL in
private theorem ec83087_4450_1_1679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) (Nat.add ec83087_4450_1_839 ec83087_4450_1_840) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1552 p L m ν (ec83087_4450_1_1537 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_988) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_988 Bool.false (nat_lit 9830399) (ec83087_4450_1_1678 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LT.lt Real Real.instLT ec83087_4450_1_176 (ec83087_4450_1_434 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_776 ec83087_4450_1_886) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1639 p L m ν (ec83087_4450_1_1472 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_434 p) ec83087_4450_1_166) (Nat.add ec83087_4450_1_886 ec83087_4450_1_773) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1477 p L m ν (ec83087_4450_1_1635 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_979 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_991 ec83087_4450_1_979) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_991 ec83087_4450_1_979 Bool.false Bool.false (ec83087_4450_1_1680 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_1050 ec83087_4450_1_1085) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1453 p L (ec83087_4450_1_1653 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_1158 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_1125 ec83087_4450_1_1158) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_1125 ec83087_4450_1_1158 Bool.true Bool.true (ec83087_4450_1_1684 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_507 p L m ν) ec83087_4450_1_166) (Nat.add ec83087_4450_1_877 ec83087_4450_1_773) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1488 p L m ν (ec83087_4450_1_1635 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_1013 ec83087_4450_1_1080) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_4450_1_1518 p L (ec83087_4450_1_1610 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1041 ec83087_4450_1_1044) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1586 p L m ν (ec83087_4450_1_1545 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_4450_1_1189 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) (Nat.add ec83087_4450_1_812 ec83087_4450_1_814) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1572 p L m ν (ec83087_4450_1_1562 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1034 ec83087_4450_1_1042) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1600 p L m ν hm hm₀ (ec83087_4450_1_1540 p L m ν fit hν₀)

omit fit hm hL in
private theorem ec83087_4450_1_1691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_539 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_351 p L) (ec83087_4450_1_383 m ν)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_923 ec83087_4450_1_997) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1408 p L m ν (ec83087_4450_1_1662 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_923 ec83087_4450_1_997) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1691 p L m ν ((ec83087_4450_1_502 p L m ν).2.2.2.2.2.2.2.2.2.2.1 ((ec83087_4450_1_502 p L m ν).1 (ec83087_4450_1_790 p L) (ec83087_4450_1_887 m ν hm₀ hν₀)))

omit fit hm hL in
private theorem ec83087_4450_1_1693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1156 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1106 ec83087_4450_1_1156) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1106 ec83087_4450_1_1156 Bool.false Bool.true (ec83087_4450_1_1690 p L m ν hm fit hm₀ hν₀)

omit fit hm hL in
private theorem ec83087_4450_1_1694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_1075) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1075 Bool.false (nat_lit 9830399) (ec83087_4450_1_1692 p L m ν hm₀ hν₀)

omit fit hm hL in
private theorem ec83087_4450_1_1695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1047 ec83087_4450_1_785) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1517 p L m ν fit hν₀ (ec83087_4450_1_1644 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real ec83087_4450_1_47 ec83087_4450_1_423 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_835 ec83087_4450_1_784) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1548 p L m ν (ec83087_4450_1_1615 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_835 ec83087_4450_1_784) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1696 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

omit fit hm hL in
private theorem ec83087_4450_1_1698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_4450_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec83087_4450_1_423) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_848 ec83087_4450_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1546 p L m ν (ec83087_4450_1_1623 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_987 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1076 ec83087_4450_1_987) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1076 ec83087_4450_1_987 Bool.false Bool.true (ec83087_4450_1_1694 p L m ν hm₀ hν₀)

omit fit hm hL in
private theorem ec83087_4450_1_1700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_848 ec83087_4450_1_788) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1698 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

omit fit hm hL in
private theorem ec83087_4450_1_1701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1091 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1077 ec83087_4450_1_1091) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1077 ec83087_4450_1_1091 Bool.true Bool.true (ec83087_4450_1_1695 p L m ν fit hν₀)

omit fit hm hL in
private theorem ec83087_4450_1_1702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 19660799)) ec83087_4450_1_977) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_977 Bool.false (nat_lit 19660799) (ec83087_4450_1_1697 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 38399)) ec83087_4450_1_981) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_981 Bool.false (nat_lit 38399) (ec83087_4450_1_1700 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_4450_1_516 p L m ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_507 p L m ν) ec83087_4450_1_166) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_944 ec83087_4450_1_984) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1312 p L m ν (ec83087_4450_1_1686 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1020 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_983 ec83087_4450_1_1020) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_983 ec83087_4450_1_1020 Bool.false Bool.false (ec83087_4450_1_1703 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_455 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec83087_4450_1_153 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_811 ec83087_4450_1_802) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1571 p L m ν (ec83087_4450_1_1602 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_811 ec83087_4450_1_802) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1706 p L m ν (ec83087_4450_1_373 p).2.1

omit fit hm hL in
private theorem ec83087_4450_1_1708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_776 ec83087_4450_1_886) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1681 p L m ν (ec83087_4450_1_1378 p)

omit fit hm hL in
private theorem ec83087_4450_1_1709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_975) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_975 Bool.false (nat_lit 9830399) (ec83087_4450_1_1707 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 63305584560046079999998)) ec83087_4450_1_986) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_986 Bool.true (nat_lit 63305584560046079999998) (ec83087_4450_1_1708 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_454 p) (ec83087_4450_1_236 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_809 ec83087_4450_1_797) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1598 p L m ν (ec83087_4450_1_1590 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_809 ec83087_4450_1_797) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1711 p L m ν (ec83087_4450_1_378 p)

omit fit hm hL in
private theorem ec83087_4450_1_1713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 6330558456004607999)) ec83087_4450_1_974) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_974 Bool.false (nat_lit 6330558456004607999) (ec83087_4450_1_1712 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1111 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_978 ec83087_4450_1_1111) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_978 ec83087_4450_1_1111 Bool.false Bool.false (ec83087_4450_1_1709 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_629 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_455 p) ec83087_4450_1_51) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_937 ec83087_4450_1_980) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1354 p L m ν (ec83087_4450_1_1689 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_450 p) (ec83087_4450_1_198 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_795 ec83087_4450_1_786) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1618 p L m ν (ec83087_4450_1_1604 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_795 ec83087_4450_1_786) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1716 p L m ν (ec83087_4450_1_377 p)

omit fit hm hL in
private theorem ec83087_4450_1_1718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_937 ec83087_4450_1_980) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1715 p L m ν ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec83087_4450_1_620 p) (ec83087_4450_1_432 p) Bool.false (nat_lit 12) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_4450_1_405 (ec83087_4450_1_432 p) Bool.false (nat_lit 12) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 12))) ((by decide +kernel))).1 ((ec83087_4450_1_373 p).1 (ec83087_4450_1_1175 p)))

omit fit hm hL in
private theorem ec83087_4450_1_1719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 65535)) ec83087_4450_1_965) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_965 Bool.false (nat_lit 65535) (ec83087_4450_1_1717 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_1065) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1065 Bool.false (nat_lit 9830399) (ec83087_4450_1_1718 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real (ec83087_4450_1_383 m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_4450_1_108 m) (ec83087_4450_1_92 ν)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_859 ec83087_4450_1_1003) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1520 p L m ν (ec83087_4450_1_1658 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_859 ec83087_4450_1_1003) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1721 p L m ν ((ec83087_4450_1_256 m ν).2.2.2.2.2.2.2.2.2.2.1 (ec83087_4450_1_887 m ν hm₀ hν₀))

omit fit hm hL in
private theorem ec83087_4450_1_1723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_976 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_968 ec83087_4450_1_976) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_968 ec83087_4450_1_976 Bool.false Bool.false (ec83087_4450_1_1719 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_1067) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1067 Bool.false (nat_lit 9830399) (ec83087_4450_1_1722 p L m ν hm₀ hν₀)

omit fit hm hL in
private theorem ec83087_4450_1_1725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1112 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1069 ec83087_4450_1_1112) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1069 ec83087_4450_1_1112 Bool.false Bool.true (ec83087_4450_1_1724 p L m ν hm₀ hν₀)

omit fit hm hL in
private theorem ec83087_4450_1_1726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1015 ec83087_4450_1_1028) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1648 p L m ν (ec83087_4450_1_1587 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1127 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1104 ec83087_4450_1_1127) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1104 ec83087_4450_1_1127 Bool.false Bool.false (ec83087_4450_1_1726 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LT.lt Real Real.instLT ec83087_4450_1_438 ec83087_4450_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_789 ec83087_4450_1_777) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1630 p L m ν (ec83087_4450_1_1636 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_789 ec83087_4450_1_777) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1728 p L m ν OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

omit fit hm hL in
private theorem ec83087_4450_1_1730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 352511)) ec83087_4450_1_960) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_960 Bool.true (nat_lit 352511) (ec83087_4450_1_1729 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1040 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_961 ec83087_4450_1_1040) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_961 ec83087_4450_1_1040 Bool.true Bool.false (ec83087_4450_1_1730 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @Eq Real ec83087_4450_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_4450_1_121 ec83087_4450_1_50) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_815 ec83087_4450_1_990) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1568 p L m ν (ec83087_4450_1_1679 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_815 ec83087_4450_1_990) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1732 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 12) (nat_lit 2) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel)))

omit fit hm hL in
private theorem ec83087_4450_1_1734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_4450_1_1059) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1059 Bool.false (nat_lit 9830399) (ec83087_4450_1_1733 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LT.lt Real Real.instLT (ec83087_4450_1_477 p) (ec83087_4450_1_514 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_803 ec83087_4450_1_989) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1609 p L m ν (ec83087_4450_1_1674 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_803 ec83087_4450_1_989) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1735 p L m ν (ec83087_4450_1_557 p)

omit fit hm hL in
private theorem ec83087_4450_1_1737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1095 ec83087_4450_1_1066) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1476 p L m ν fit hν₀ (ec83087_4450_1_1720 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ (nat_lit 96596656127999)) ec83087_4450_1_1056) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν ec83087_4450_1_1056 Bool.true (nat_lit 96596656127999) (ec83087_4450_1_1736 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1152 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1128 ec83087_4450_1_1152) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1128 ec83087_4450_1_1152 Bool.false Bool.true (ec83087_4450_1_1737 p L m ν fit hν₀)

omit fit hm hL in
private theorem ec83087_4450_1_1740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LT.lt Real Real.instLT (ec83087_4450_1_479 p) (ec83087_4450_1_510 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_791 ec83087_4450_1_985) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1626 p L m ν (ec83087_4450_1_1682 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_791 ec83087_4450_1_985) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1740 p L m ν (ec83087_4450_1_558 p)

omit fit hm hL in
private theorem ec83087_4450_1_1742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1057 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1053 ec83087_4450_1_1057) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1053 ec83087_4450_1_1057 Bool.true Bool.true (ec83087_4450_1_1741 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1014 ec83087_4450_1_995) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1656 p L m ν (ec83087_4450_1_1672 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1136 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1099 ec83087_4450_1_1136) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1099 ec83087_4450_1_1136 Bool.false Bool.true (ec83087_4450_1_1743 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1031 ec83087_4450_1_1109) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1627 p L m ν (ec83087_4450_1_1688 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_996 ec83087_4450_1_1000) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1673 p L m ν (ec83087_4450_1_1661 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1078 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1093 ec83087_4450_1_1078) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1093 ec83087_4450_1_1078 Bool.false Bool.false (ec83087_4450_1_1746 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_961 ec83087_4450_1_1040) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1731 p L m ν (ec83087_4450_1_1564 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1749 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_983 ec83087_4450_1_1020) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1705 p L m ν (ec83087_4450_1_1654 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_1108 ec83087_4450_1_1117) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (hL' : @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101))))) ↦ ec83087_4450_1_1676 p L hL hL' (ec83087_4450_1_1687 p L)

omit fit hm hL in
private theorem ec83087_4450_1_1751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) ec83087_4450_1_1180 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1141 p L) (Nat.add ec83087_4450_1_1159 ec83087_4450_1_1180) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (hL' : @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101))))) ↦ ec83087_4450_1_1150 p L ec83087_4450_1_1159 ec83087_4450_1_1180 Bool.true Bool.true (ec83087_4450_1_1750 p L hL hL')

omit fit hm hL in
private theorem ec83087_4450_1_1752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_991 ec83087_4450_1_979) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1683 p L m ν (ec83087_4450_1_1702 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1094 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1083 ec83087_4450_1_1094) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1083 ec83087_4450_1_1094 Bool.false Bool.false (ec83087_4450_1_1752 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1024 ec83087_4450_1_1060) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1632 p L m ν (ec83087_4450_1_1734 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1076 ec83087_4450_1_987) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1699 p L m ν hm₀ hν₀ (ec83087_4450_1_1710 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_968 ec83087_4450_1_976) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1723 p L m ν (ec83087_4450_1_1713 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1077 ec83087_4450_1_1091) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1701 p L m ν fit hν₀ (ec83087_4450_1_1748 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1164 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1132 ec83087_4450_1_1164) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1132 ec83087_4450_1_1164 Bool.true Bool.true (ec83087_4450_1_1757 p L m ν fit hν₀)

omit fit hm hL in
private theorem ec83087_4450_1_1759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1053 ec83087_4450_1_1057) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1742 p L m ν (ec83087_4450_1_1738 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_978 ec83087_4450_1_1111) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1714 p L m ν (ec83087_4450_1_1754 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1069 ec83087_4450_1_1112) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1725 p L m ν hm₀ hν₀ (ec83087_4450_1_1755 p L m ν hm₀ hν₀)

omit fit hm hL in
private theorem ec83087_4450_1_1762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1035 ec83087_4450_1_1115) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1599 p L m ν (ec83087_4450_1_1759 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1083 ec83087_4450_1_1094) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1753 p L m ν (ec83087_4450_1_1749 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1167 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1135 ec83087_4450_1_1167) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1135 ec83087_4450_1_1167 Bool.false Bool.true (ec83087_4450_1_1763 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1093 ec83087_4450_1_1078) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1747 p L m ν (ec83087_4450_1_1756 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1162 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1133 ec83087_4450_1_1162) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1133 ec83087_4450_1_1162 Bool.false Bool.false (ec83087_4450_1_1765 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1104 ec83087_4450_1_1127) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1727 p L m ν (ec83087_4450_1_1760 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1128 ec83087_4450_1_1152) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) ↦ ec83087_4450_1_1739 p L m ν fit hν₀ (ec83087_4450_1_1761 p L m ν hm₀ hν₀)

omit fit hm hL in
private theorem ec83087_4450_1_1769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1099 ec83087_4450_1_1136) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1744 p L m ν (ec83087_4450_1_1762 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1133 ec83087_4450_1_1162) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1766 p L m ν (ec83087_4450_1_1767 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1135 ec83087_4450_1_1167) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1764 p L m ν (ec83087_4450_1_1769 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) ec83087_4450_1_1206 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add ec83087_4450_1_1186 ec83087_4450_1_1206) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν ec83087_4450_1_1186 ec83087_4450_1_1206 Bool.true Bool.true (ec83087_4450_1_1771 p L m ν)

omit fit hm hL in
private theorem ec83087_4450_1_1774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1197 p L m ν

omit fit hm hL in
private theorem ec83087_4450_1_1775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_4450_1_1189 p L m ν) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) ↦ ec83087_4450_1_1199 p L m ν

omit fit hm hL in
private theorem ec83087_4450_1_1776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), Not (@LE.le Real Real.instLE (ec83087_4450_1_493 p L m ν) (ec83087_4450_1_393 p)) → @LT.lt Real Real.instLT (ec83087_4450_1_393 p) (ec83087_4450_1_493 p L m ν) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (h : Not (@LE.le Real Real.instLE (ec83087_4450_1_493 p L m ν) (ec83087_4450_1_393 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec83087_4450_1_493 p L m ν) (ec83087_4450_1_393 p) h

omit fit hm hL in
private theorem ec83087_4450_1_1777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν → @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101)))) → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν → Not (@LE.le Real Real.instLE (ec83087_4450_1_493 p L m ν) (ec83087_4450_1_393 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (m ν : Nat) (hL : @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) L) (hm : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast m) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 12) (@instOfNatAtLeastTwo Real (nat_lit 12) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 11) (instOfNatNat (nat_lit 11))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (fit : OAI.NumberTheory.ABC.Transport.Hermite.Fits (OAI.NumberTheory.ABC.Effective.Params.s p) (OAI.NumberTheory.ABC.Scale.a (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.ABC.Effective.Params.q p) m ν) (hL' : @LE.le Real Real.instLE L (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 101) (instOfNatNat (nat_lit 101))))) (hm₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) m) (hν₀ : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) ν) (h : Not (@LE.le Real Real.instLE (ec83087_4450_1_493 p L m ν) (ec83087_4450_1_393 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 31374352355648677618359019277449953280) ec83087_4450_1_570 (ec83087_4450_1_1134 p L) (Nat.add ec83087_4450_1_1159 ec83087_4450_1_1180) (ec83087_4450_1_1751 p L hL hL' (ec83087_4450_1_1685 p L (ec83087_4450_1_1611 p L hL (ec83087_4450_1_1504 p L (ec83087_4450_1_1432_q842 p L hL (ec83087_4450_1_1144 p L ec83087_4450_1_966 Bool.false (nat_lit 6553599) (ec83087_4450_1_1460 p L (ec83087_4450_1_84 (nat_lit 2) (ec83087_4450_1_393 p) (ec83087_4450_1_351 p L) (ec83087_4450_1_729 p) (ec83087_4450_1_1666 p L m ν (ec83087_4450_1_1233 p L m ν (ec83087_4450_1_1775 p L m ν ec83087_4450_1_1184 ec83087_4450_1_1183 Bool.true Bool.false (ec83087_4450_1_1758 p L m ν fit hν₀ (ec83087_4450_1_1775 p L m ν ec83087_4450_1_1102 ec83087_4450_1_1130 Bool.true Bool.false (ec83087_4450_1_1775 p L m ν ec83087_4450_1_1012 ec83087_4450_1_1022 Bool.true Bool.false (ec83087_4450_1_1774 p L m ν ec83087_4450_1_1007 Bool.true (nat_lit 2457599) (ec83087_4450_1_1657 p L m ν (ec83087_4450_1_1776 p L m ν h))) (ec83087_4450_1_1646 p L m ν)) (ec83087_4450_1_1745 p L m ν))) (ec83087_4450_1_1770 p L m ν)) (ec83087_4450_1_1772 p L m ν (ec83087_4450_1_1775 p L m ν ec83087_4450_1_1171 ec83087_4450_1_1177 Bool.true Bool.true (ec83087_4450_1_1693 p L m ν hm fit hm₀ hν₀ (ec83087_4450_1_1775 p L m ν ec83087_4450_1_1072 ec83087_4450_1_1122 Bool.true Bool.true (ec83087_4450_1_1774 p L m ν ec83087_4450_1_1070 Bool.true (nat_lit 7372799) (ec83087_4450_1_1704 p L m ν ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_4450_1_1773 p L m ν)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_1773 p L m ν) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_4450_1_393 p) (ec83087_4450_1_1773 p L m ν) (ec83087_4450_1_1 p ec83087_4450_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 100))).1 (ec83087_4450_1_1776 p L m ν h)))))) (ec83087_4450_1_1775 p L m ν ec83087_4450_1_1005 ec83087_4450_1_1090 Bool.true Bool.false (ec83087_4450_1_1774 p L m ν ec83087_4450_1_1004 Bool.true (nat_lit 483183820799) (ec83087_4450_1_1655 p L m ν (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec83087_4450_1_393 p) (ec83087_4450_1_1773 p L m ν) (ec83087_4450_1_1776 p L m ν h) (ec83087_4450_1_729 p)))) (ec83087_4450_1_1519 p L m ν hm hm₀)))) (ec83087_4450_1_1768 p L m ν fit hm₀ hν₀))))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma card_q842_oai (hL' : L ≤ p.X ^ 101) (hm₀ : 0 < m) (hν₀ : 0 < ν) :
    log (Fintype.card Idx) ≤ p.X ^ 200 := by
  simp only [_root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot, Fintype.card_prod, Fintype.card_fin]
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec83087_4450_1_493 p L m ν) (ec83087_4450_1_393 p)) (ec83087_4450_1_1777 p L m ν hL hm fit hL' hm₀ hν₀))

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.card_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.card_q842_oai
