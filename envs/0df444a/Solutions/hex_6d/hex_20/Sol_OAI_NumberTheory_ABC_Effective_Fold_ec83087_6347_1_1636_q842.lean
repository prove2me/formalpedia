-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.ec83087_6347_1_1636_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:55:25.161706+00:00
-- url     : https://prove2.me/submissions/6a00e9be-ecd8-4ef1-8404-4f7028b27998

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
import Definitions.hex_54.hex_29.Def_OAIQ842AE017
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
import Theorems.hex_4a.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_add_q842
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
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_4e.hex_eb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_97.hex_6c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842
import Theorems.hex_7c.hex_ae.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_splitGuard_q842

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

variable (hP : P.Strong p.σ.a p.q)
include hP

omit fit hP hm hL in
private theorem ec83087_6347_1_3 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

omit fit hP hm hL in
private theorem ec83087_6347_1_41 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.1

omit fit hP hm hL in
private theorem ec83087_6347_1_46 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false

omit fit hP hm hL in
private theorem ec83087_6347_1_48 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
private theorem ec83087_6347_1_60 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec83087_6347_1_46 (nat_lit 0)

omit fit hP hm hL in
private theorem ec83087_6347_1_83 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec83087_6347_1_56 p) y) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_56 p) y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec83087_6347_1_56 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_85 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6347_1_56 p) n)) (@LT.lt Real Real.instLT (ec83087_6347_1_56 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6347_1_56 p) n)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_6347_1_56 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_96 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_6347_1_66) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_6347_1_66 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_6347_1_66 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 20) ec83087_6347_1_66

omit fit hP hm hL in
private theorem ec83087_6347_1_99 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_6347_1_66) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_6347_1_66 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_6347_1_66 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20) ec83087_6347_1_66 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_6347_1_66 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 20) ec83087_6347_1_66

omit fit hP hm hL in
private theorem ec83087_6347_1_101 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_6347_1_66) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_6347_1_66 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_6347_1_66 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 20) ec83087_6347_1_66

omit fit hP hm hL in
private theorem ec83087_6347_1_104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6347_1_56 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6347_1_56 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6347_1_56 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6347_1_56 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6347_1_56 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_56 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6347_1_56 p) → @LE.le Real Real.instLE (ec83087_6347_1_56 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6347_1_56 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_6347_1_56 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_120 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_6347_1_66), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_6347_1_66 s ec83087_6347_1_66 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 20) ec83087_6347_1_66

omit fit hP hm hL in
private theorem ec83087_6347_1_123 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_6347_1_66) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_6347_1_66 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_6347_1_66 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 20) ec83087_6347_1_66

omit fit hP hm hL in
private theorem ec83087_6347_1_128 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_6347_1_143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6347_1_75 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_6347_1_75 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6347_1_75 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_6347_1_75 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_6347_1_75 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_6347_1_75 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_6347_1_75 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_6347_1_75 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6347_1_75 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_6347_1_75 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6347_1_75 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_6347_1_75 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_6347_1_75 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_6347_1_75 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_6347_1_75 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_6347_1_75 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6347_1_75 p) → @LE.le Real Real.instLE (ec83087_6347_1_75 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_6347_1_75 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_6347_1_75 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_6347_1_75 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_6347_1_75 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_75 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_6347_1_75 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_6347_1_75 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_75 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_6347_1_75 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_161 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_6347_1_116) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6347_1_116 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec83087_6347_1_116

omit fit hP hm hL in
private theorem ec83087_6347_1_167 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_6347_1_116) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6347_1_116 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6347_1_116 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec83087_6347_1_116 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6347_1_116 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec83087_6347_1_116

omit fit hP hm hL in
private theorem ec83087_6347_1_176 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_6347_1_116), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 s ec83087_6347_1_116 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec83087_6347_1_116

omit fit hP hm hL in
private theorem ec83087_6347_1_180 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_6347_1_116) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6347_1_116 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_116 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec83087_6347_1_116

omit fit hP hm hL in
private theorem ec83087_6347_1_181 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_6347_1_116) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec83087_6347_1_116

omit fit hP hm hL in
private theorem ec83087_6347_1_233 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_6347_1_237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_6347_1_68)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_6347_1_68)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_6347_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_6347_1_68) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6347_1_48 p ec83087_6347_1_68 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_6347_1_238 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

omit fit hP hm hL in
private theorem ec83087_6347_1_270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_6347_1_68)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_6347_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6347_1_237 p).2.1

omit fit hP hm hL in
private theorem ec83087_6347_1_271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_6347_1_61)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_6347_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6347_1_48 p ec83087_6347_1_61 ((by decide +kernel))).2.2.1

omit fit hP hm hL in
private theorem ec83087_6347_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6347_1_56 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6347_1_56 p) ec83087_6347_1_70)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6347_1_56 p) ec83087_6347_1_70)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_6347_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_56 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6347_1_56 p) → @LE.le Real Real.instLE (ec83087_6347_1_56 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6347_1_56 p) ec83087_6347_1_70) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6347_1_104 p ec83087_6347_1_70 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_6347_1_292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6347_1_49 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6347_1_49 p) ec83087_6347_1_51)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6347_1_49 p) ec83087_6347_1_51)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_6347_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_49 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_6347_1_49 p) → @LE.le Real Real.instLE (ec83087_6347_1_49 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6347_1_49 p) ec83087_6347_1_51) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_6347_1_49 p) ec83087_6347_1_51 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_6347_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6347_1_49 p) ec83087_6347_1_51)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_6347_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_49 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6347_1_292 p).2.1

omit fit hP hm hL in
private theorem ec83087_6347_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6347_1_56 p) ec83087_6347_1_70)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_6347_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_56 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6347_1_291 p).2.1

omit fit hP hm hL in
private theorem ec83087_6347_1_296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6347_1_56 p) ec83087_6347_1_58)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_6347_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_56 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6347_1_104 p ec83087_6347_1_58 ((by decide +kernel))).2.2.1

omit fit hP hm hL in
private theorem ec83087_6347_1_332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (b : Real), (@LE.le Real Real.instLE (ec83087_6347_1_329 p) b → False) → (@LT.lt Real Real.instLT b (ec83087_6347_1_329 p) → False) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard_q842 (ec83087_6347_1_329 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_6347_1_355 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_6347_1_355 p))) (ec83087_6347_1_355 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_6347_1_355 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_6347_1_358 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_6347_1_358 p))) (ec83087_6347_1_358 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_6347_1_358 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_6347_1_355 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6347_1_367 p).1

omit fit hP hm hL in
private theorem ec83087_6347_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_6347_1_355 p))) (ec83087_6347_1_355 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6347_1_367 p).2

omit fit hP hm hL in
private theorem ec83087_6347_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_6347_1_358 p))) (ec83087_6347_1_358 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6347_1_373 p).2

omit fit hP hm hL in
private theorem ec83087_6347_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_6347_1_358 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6347_1_373 p).1

omit fit hP hm hL in
private theorem ec83087_6347_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_6347_1_357 p))) (ec83087_6347_1_357 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_6347_1_357 p)).2

omit fit hP hm hL in
private theorem ec83087_6347_1_413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_6347_1_329 p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec83087_6347_1_329 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec83087_6347_1_329 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_60 (nat_lit 2) (ec83087_6347_1_329 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_6347_1_323 ec83087_6347_1_61) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_6347_1_61) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_6347_1_61) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_6347_1_323 ec83087_6347_1_61 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit fit hP hm hL in
private theorem ec83087_6347_1_589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_358 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_358 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_6347_1_358 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_6347_1_49 p) ec83087_6347_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

omit fit hP hm hL in
private theorem ec83087_6347_1_590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_355 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_355 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_6347_1_355 p)).2.1 (ec83087_6347_1_85 p ec83087_6347_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1

omit fit hP hm hL in
private theorem ec83087_6347_1_609 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_6347_1_105 ec83087_6347_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_6347_1_105 ec83087_6347_1_492) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec83087_6347_1_105 ec83087_6347_1_492

omit fit hP hm hL in
private theorem ec83087_6347_1_610 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_6347_1_105 ec83087_6347_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_6347_1_105 ec83087_6347_1_492) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_105 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec83087_6347_1_105 ec83087_6347_1_492

omit fit hP hm hL in
private theorem ec83087_6347_1_613 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_6347_1_105 ec83087_6347_1_492 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_6347_1_105 ec83087_6347_1_492 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec83087_6347_1_105 ec83087_6347_1_492

omit fit hP hm hL in
private theorem ec83087_6347_1_614 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_6347_1_105 ec83087_6347_1_492 ec83087_6347_1_105 ec83087_6347_1_492 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec83087_6347_1_105 ec83087_6347_1_492

omit fit hP hm hL in
private theorem ec83087_6347_1_620 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_6347_1_615

omit fit hP hm hL in
private theorem ec83087_6347_1_622 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_615 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_615 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_6347_1_615

omit fit hP hm hL in
private theorem ec83087_6347_1_625 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6347_1_615 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6347_1_615 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_6347_1_615

omit fit hP hm hL in
private theorem ec83087_6347_1_639 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_6347_1_69 ec83087_6347_1_564 ec83087_6347_1_69 ec83087_6347_1_564 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec83087_6347_1_69 ec83087_6347_1_564

omit fit hP hm hL in
private theorem ec83087_6347_1_640 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_6347_1_69 ec83087_6347_1_564 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_6347_1_69 ec83087_6347_1_564) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec83087_6347_1_69 ec83087_6347_1_564

omit fit hP hm hL in
private theorem ec83087_6347_1_642 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_6347_1_69 ec83087_6347_1_564 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_6347_1_69 ec83087_6347_1_564) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec83087_6347_1_69 ec83087_6347_1_564

omit fit hP hm hL in
private theorem ec83087_6347_1_651 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_6347_1_641

omit fit hP hm hL in
private theorem ec83087_6347_1_653 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_641 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_6347_1_641

omit fit hP hm hL in
private theorem ec83087_6347_1_708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_363 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_6347_1_363 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_6347_1_41 p) (ec83087_6347_1_386 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_6347_1_66 (ec83087_6347_1_666 p) ec83087_6347_1_66 (ec83087_6347_1_666 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_120 (ec83087_6347_1_666 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_6347_1_66 (ec83087_6347_1_666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_6347_1_66 (ec83087_6347_1_666 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_66 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_123 (ec83087_6347_1_666 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_6347_1_66 (ec83087_6347_1_666 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_6347_1_66 (ec83087_6347_1_666 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_66 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_96 (ec83087_6347_1_666 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_718 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_6347_1_179 ec83087_6347_1_643 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_6347_1_179 ec83087_6347_1_643) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_179 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec83087_6347_1_179 ec83087_6347_1_643

omit fit hP hm hL in
private theorem ec83087_6347_1_719 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_6347_1_179 ec83087_6347_1_643 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_6347_1_179 ec83087_6347_1_643) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_179 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec83087_6347_1_179 ec83087_6347_1_643

omit fit hP hm hL in
private theorem ec83087_6347_1_720 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_6347_1_179 ec83087_6347_1_643 ec83087_6347_1_179 ec83087_6347_1_643 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec83087_6347_1_179 ec83087_6347_1_643

omit fit hP hm hL in
private theorem ec83087_6347_1_721 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_6347_1_179 ec83087_6347_1_643 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_6347_1_179 ec83087_6347_1_643 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec83087_6347_1_179 ec83087_6347_1_643

omit fit hP hm hL in
private theorem ec83087_6347_1_728 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_726 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_726 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_6347_1_726

omit fit hP hm hL in
private theorem ec83087_6347_1_729 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_726 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_726 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_6347_1_726

omit fit hP hm hL in
private theorem ec83087_6347_1_731 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6347_1_726 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6347_1_726 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_6347_1_726

omit fit hP hm hL in
private theorem ec83087_6347_1_732 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_726 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_726 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6347_1_726 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_6347_1_726

omit fit hP hm hL in
private theorem ec83087_6347_1_733 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6347_1_726 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6347_1_726 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6347_1_726 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_6347_1_726

omit fit hP hm hL in
private theorem ec83087_6347_1_734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_360 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_49 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_6347_1_360 p) (ec83087_6347_1_49 p) (ec83087_6347_1_3 p) (ec83087_6347_1_383 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_736 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_6347_1_109 ec83087_6347_1_669 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_6347_1_109 ec83087_6347_1_669) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec83087_6347_1_109 ec83087_6347_1_669

omit fit hP hm hL in
private theorem ec83087_6347_1_738 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_6347_1_118 ec83087_6347_1_667 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_6347_1_118 ec83087_6347_1_667 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec83087_6347_1_118 ec83087_6347_1_667

omit fit hP hm hL in
private theorem ec83087_6347_1_740 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_6347_1_118 ec83087_6347_1_667 ec83087_6347_1_118 ec83087_6347_1_667 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec83087_6347_1_118 ec83087_6347_1_667

omit fit hP hm hL in
private theorem ec83087_6347_1_741 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_6347_1_118 ec83087_6347_1_667 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_6347_1_118 ec83087_6347_1_667) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_118 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec83087_6347_1_118 ec83087_6347_1_667

omit fit hP hm hL in
private theorem ec83087_6347_1_743 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_6347_1_109 ec83087_6347_1_669 ec83087_6347_1_109 ec83087_6347_1_669 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec83087_6347_1_109 ec83087_6347_1_669

omit fit hP hm hL in
private theorem ec83087_6347_1_745 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_6347_1_118 ec83087_6347_1_667 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_6347_1_118 ec83087_6347_1_667) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_118 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec83087_6347_1_118 ec83087_6347_1_667

omit fit hP hm hL in
private theorem ec83087_6347_1_748 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_6347_1_109 ec83087_6347_1_669 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_6347_1_109 ec83087_6347_1_669) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec83087_6347_1_109 ec83087_6347_1_669

omit fit hP hm hL in
private theorem ec83087_6347_1_751 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_6347_1_109 ec83087_6347_1_669 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_6347_1_109 ec83087_6347_1_669 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec83087_6347_1_109 ec83087_6347_1_669

omit fit hP hm hL in
private theorem ec83087_6347_1_752 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_746 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_746 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_6347_1_746

omit fit hP hm hL in
private theorem ec83087_6347_1_754 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_750 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_750 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_6347_1_750

omit fit hP hm hL in
private theorem ec83087_6347_1_756 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_746 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_746 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_6347_1_746

omit fit hP hm hL in
private theorem ec83087_6347_1_757 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6347_1_750 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6347_1_750 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_6347_1_750

omit fit hP hm hL in
private theorem ec83087_6347_1_758 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_750 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_750 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_6347_1_750

omit fit hP hm hL in
private theorem ec83087_6347_1_761 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_6347_1_72 ec83087_6347_1_692 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_6347_1_72 ec83087_6347_1_692) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_72 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_6347_1_72 ec83087_6347_1_692

omit fit hP hm hL in
private theorem ec83087_6347_1_763 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_6347_1_72 ec83087_6347_1_692 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_6347_1_72 ec83087_6347_1_692) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_72 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_6347_1_72 ec83087_6347_1_692

omit fit hP hm hL in
private theorem ec83087_6347_1_768 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_6347_1_72 ec83087_6347_1_692 ec83087_6347_1_72 ec83087_6347_1_692 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_6347_1_72 ec83087_6347_1_692

omit fit hP hm hL in
private theorem ec83087_6347_1_783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_6347_1_117 (ec83087_6347_1_707 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_6347_1_117 (ec83087_6347_1_707 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec83087_6347_1_117 (ec83087_6347_1_707 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_6347_1_117 (ec83087_6347_1_707 p) ec83087_6347_1_117 (ec83087_6347_1_707 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec83087_6347_1_117 (ec83087_6347_1_707 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_6347_1_117 (ec83087_6347_1_707 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_6347_1_117 (ec83087_6347_1_707 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_117 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec83087_6347_1_117 (ec83087_6347_1_707 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_6347_1_117 (ec83087_6347_1_707 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_6347_1_117 (ec83087_6347_1_707 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_117 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec83087_6347_1_117 (ec83087_6347_1_707 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_786 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_786 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6347_1_786 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_786 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_786 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6347_1_786 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_798 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_786 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_786 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6347_1_786 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_6347_1_68) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6347_1_237 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6347_1_363 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_6347_1_386 p) (ec83087_6347_1_41 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_6347_1_66 (ec83087_6347_1_777 p) ec83087_6347_1_66 (ec83087_6347_1_777 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_120 (ec83087_6347_1_777 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_6347_1_66 (ec83087_6347_1_777 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_6347_1_66 (ec83087_6347_1_777 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_66 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_123 (ec83087_6347_1_777 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_6347_1_66 (ec83087_6347_1_777 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_6347_1_66 (ec83087_6347_1_777 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_66 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_96 (ec83087_6347_1_777 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_828 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_6347_1_557) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_6347_1_557 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_6347_1_466

omit fit hP hm hL in
private theorem ec83087_6347_1_836 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_726 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6347_1_79) ec83087_6347_1_195 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_726 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_6347_1_79)) (Nat.mul n ec83087_6347_1_195) :=
  ec83087_6347_1_728 ec83087_6347_1_79 ec83087_6347_1_195

omit fit hP hm hL in
private theorem ec83087_6347_1_840 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 ec83087_6347_1_802 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 ec83087_6347_1_802 d t :=
  ec83087_6347_1_181 ec83087_6347_1_802

omit fit hP hm hL in
private theorem ec83087_6347_1_842 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 ec83087_6347_1_802 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6347_1_116 ec83087_6347_1_802) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_116 d) :=
  ec83087_6347_1_180 ec83087_6347_1_802

omit fit hP hm hL in
private theorem ec83087_6347_1_843 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 ec83087_6347_1_802 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6347_1_116 ec83087_6347_1_802) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_116 d) :=
  ec83087_6347_1_161 ec83087_6347_1_802

omit fit hP hm hL in
private theorem ec83087_6347_1_844 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 ec83087_6347_1_802 ec83087_6347_1_116 ec83087_6347_1_802 :=
  ec83087_6347_1_176 ec83087_6347_1_802

omit fit hP hm hL in
private theorem ec83087_6347_1_846 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_841 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_6347_1_841

omit fit hP hm hL in
private theorem ec83087_6347_1_848 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_6347_1_841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_6347_1_841

omit fit hP hm hL in
private theorem ec83087_6347_1_852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 (ec83087_6347_1_812 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 (ec83087_6347_1_812 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_181 (ec83087_6347_1_812 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 (ec83087_6347_1_812 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6347_1_116 (ec83087_6347_1_812 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_116 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_161 (ec83087_6347_1_812 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 (ec83087_6347_1_812 p) ec83087_6347_1_116 (ec83087_6347_1_812 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_176 (ec83087_6347_1_812 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 (ec83087_6347_1_812 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_6347_1_116 (ec83087_6347_1_812 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_116 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_180 (ec83087_6347_1_812 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_859 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_859 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6347_1_859 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_859 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_859 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6347_1_859 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_911 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_6347_1_165 (ec83087_6347_1_882 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_6347_1_165 (ec83087_6347_1_882 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec83087_6347_1_165 (ec83087_6347_1_882 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_912 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_6347_1_165 (ec83087_6347_1_882 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_6347_1_165 (ec83087_6347_1_882 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_165 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec83087_6347_1_165 (ec83087_6347_1_882 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_915 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_6347_1_165 (ec83087_6347_1_882 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_6347_1_165 (ec83087_6347_1_882 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_165 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec83087_6347_1_165 (ec83087_6347_1_882 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_916 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_6347_1_165 (ec83087_6347_1_882 p) ec83087_6347_1_165 (ec83087_6347_1_882 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec83087_6347_1_165 (ec83087_6347_1_882 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_917 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_913 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_913 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6347_1_913 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_918 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_913 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_913 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_913 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6347_1_913 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_922 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_913 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_913 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6347_1_913 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_923 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_913 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_913 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6347_1_913 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_924 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_913 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_913 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_913 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6347_1_913 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_951 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_6347_1_105 ec83087_6347_1_492 ec83087_6347_1_64 ec83087_6347_1_338 :=
  ec83087_6347_1_613 ec83087_6347_1_64 ec83087_6347_1_44 ec83087_6347_1_338 ec83087_6347_1_614

omit fit hP hm hL in
private theorem ec83087_6347_1_975 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_6347_1_69 ec83087_6347_1_564 ec83087_6347_1_40 ec83087_6347_1_211 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec83087_6347_1_69 ec83087_6347_1_564 ec83087_6347_1_40 ec83087_6347_1_340 ec83087_6347_1_211 ec83087_6347_1_639

omit fit hP hm hL in
private theorem ec83087_6347_1_1000 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_6347_1_179 ec83087_6347_1_643 ec83087_6347_1_124 ec83087_6347_1_496 :=
  ec83087_6347_1_721 ec83087_6347_1_124 ec83087_6347_1_42 ec83087_6347_1_496 ec83087_6347_1_720

omit fit hP hm hL in
private theorem ec83087_6347_1_1002 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_6347_1_66 (ec83087_6347_1_666 p) ec83087_6347_1_32 (ec83087_6347_1_370 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_101 (ec83087_6347_1_666 p) ec83087_6347_1_32 (ec83087_6347_1_329 p) (ec83087_6347_1_370 p) (ec83087_6347_1_710 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1011 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_6347_1_118 ec83087_6347_1_667 ec83087_6347_1_62 ec83087_6347_1_583 :=
  ec83087_6347_1_738 ec83087_6347_1_62 ec83087_6347_1_44 ec83087_6347_1_583 ec83087_6347_1_740

omit fit hP hm hL in
private theorem ec83087_6347_1_1012 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_6347_1_109 ec83087_6347_1_669 ec83087_6347_1_57 ec83087_6347_1_572 :=
  ec83087_6347_1_751 ec83087_6347_1_57 ec83087_6347_1_45 ec83087_6347_1_572 ec83087_6347_1_743

omit fit hP hm hL in
private theorem ec83087_6347_1_1015 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_6347_1_105 ec83087_6347_1_492 ec83087_6347_1_36 ec83087_6347_1_201 :=
  ec83087_6347_1_613 ec83087_6347_1_36 ec83087_6347_1_42 ec83087_6347_1_201 ec83087_6347_1_951

omit fit hP hm hL in
private theorem ec83087_6347_1_1016 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_6347_1_72 ec83087_6347_1_692 ec83087_6347_1_21 ec83087_6347_1_202 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_6347_1_72 ec83087_6347_1_692 ec83087_6347_1_21 ec83087_6347_1_557 ec83087_6347_1_202 ec83087_6347_1_768

omit fit hP hm hL in
private theorem ec83087_6347_1_1017 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_75 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_359 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le_q842 Bool.false (ec83087_6347_1_75 p) (ec83087_6347_1_359 p) hlen (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec83087_6347_1_6 p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6347_1_357 p) (ec83087_6347_1_411 p) (ec83087_6347_1_85 p ec83087_6347_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 1))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_6347_1_411 p) (ec83087_6347_1_357 p) (ec83087_6347_1_387 p)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1020 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_6347_1_117 (ec83087_6347_1_707 p) ec83087_6347_1_65 (ec83087_6347_1_608 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_783 p ec83087_6347_1_65 (ec83087_6347_1_108 p) (ec83087_6347_1_608 p) (ec83087_6347_1_784 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1032 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_6347_1_66 (ec83087_6347_1_777 p) ec83087_6347_1_32 (ec83087_6347_1_577 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_101 (ec83087_6347_1_777 p) ec83087_6347_1_32 (ec83087_6347_1_329 p) (ec83087_6347_1_577 p) (ec83087_6347_1_813 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1040 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 ec83087_6347_1_802 ec83087_6347_1_63 ec83087_6347_1_336 :=
  ec83087_6347_1_840 ec83087_6347_1_63 ec83087_6347_1_587 ec83087_6347_1_336 ec83087_6347_1_844

omit fit hP hm hL in
private theorem ec83087_6347_1_1045 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 (ec83087_6347_1_812 p) ec83087_6347_1_63 ec83087_6347_1_709 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_852 p ec83087_6347_1_63 (ec83087_6347_1_108 p) ec83087_6347_1_709 (ec83087_6347_1_855 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1056 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_6347_1_179 ec83087_6347_1_643 ec83087_6347_1_71 ec83087_6347_1_335 :=
  ec83087_6347_1_721 ec83087_6347_1_71 ec83087_6347_1_45 ec83087_6347_1_335 ec83087_6347_1_1000

omit fit hP hm hL in
private theorem ec83087_6347_1_1064 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_6347_1_118 ec83087_6347_1_667 ec83087_6347_1_15 ec83087_6347_1_196 :=
  ec83087_6347_1_738 ec83087_6347_1_15 ec83087_6347_1_340 ec83087_6347_1_196 ec83087_6347_1_1011

omit fit hP hm hL in
private theorem ec83087_6347_1_1065 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_6347_1_109 ec83087_6347_1_669 ec83087_6347_1_30 ec83087_6347_1_225 :=
  ec83087_6347_1_751 ec83087_6347_1_30 ec83087_6347_1_340 ec83087_6347_1_225 ec83087_6347_1_1012

omit fit hP hm hL in
private theorem ec83087_6347_1_1077 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_6347_1_165 (ec83087_6347_1_882 p) ec83087_6347_1_97 ec83087_6347_1_694 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_911 p ec83087_6347_1_97 (ec83087_6347_1_394 p) ec83087_6347_1_694 (ec83087_6347_1_916 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1078 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_6347_1_117 (ec83087_6347_1_707 p) ec83087_6347_1_28 ec83087_6347_1_218 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_783 p ec83087_6347_1_28 (ec83087_6347_1_394 p) ec83087_6347_1_218 (ec83087_6347_1_1020 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1079 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p) ec83087_6347_1_344 (ec83087_6347_1_1068 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1081 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 305564644) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 305564644) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_344 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1082 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 305564644) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 305564644) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_344 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1083 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 305564644) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 305564644) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 305564644) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1080 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1080 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_6347_1_1080 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1080 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1080 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6347_1_1080 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917613988073122156249088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917613988073122156249088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_327 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1087 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917613988073122156249088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917613988073122156249088) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1080 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1080 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6347_1_1080 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1080 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1080 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6347_1_1080 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p) ec83087_6347_1_327 (ec83087_6347_1_1070 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1093 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6347_1_1080 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6347_1_1080 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1080 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1080 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6347_1_1080 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917613988073122156249088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917613988073122156249088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917613988073122156249088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_327 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1098 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1088 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1088 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_6347_1_1088 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1088 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1088 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6347_1_1088 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1088 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1088 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6347_1_1088 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1088 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1088 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6347_1_1088 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6347_1_1088 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6347_1_1088 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1088 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1088 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6347_1_1088 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1107 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 ec83087_6347_1_802 ec83087_6347_1_10 ec83087_6347_1_215 :=
  ec83087_6347_1_840 ec83087_6347_1_10 ec83087_6347_1_47 ec83087_6347_1_215 ec83087_6347_1_1040

omit fit hP hm hL in
private theorem ec83087_6347_1_1109 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_6347_1_179 ec83087_6347_1_643 ec83087_6347_1_27 ec83087_6347_1_207 :=
  ec83087_6347_1_721 ec83087_6347_1_27 ec83087_6347_1_47 ec83087_6347_1_207 ec83087_6347_1_1056

omit fit hP hm hL in
private theorem ec83087_6347_1_1110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1088 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6347_1_79) ec83087_6347_1_380 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1088 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_6347_1_79)) (Nat.mul n ec83087_6347_1_380) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1100 p ec83087_6347_1_79 ec83087_6347_1_380

omit fit hP hm hL in
private theorem ec83087_6347_1_1116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1080 p) ec83087_6347_1_340 ec83087_6347_1_396 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1080 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_6347_1_340) (Nat.mul n ec83087_6347_1_396) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1090 p ec83087_6347_1_340 ec83087_6347_1_396

omit fit hP hm hL in
private theorem ec83087_6347_1_1120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_6347_1_116 (ec83087_6347_1_812 p) ec83087_6347_1_10 ec83087_6347_1_215 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_852 p ec83087_6347_1_10 ec83087_6347_1_587 ec83087_6347_1_215 (ec83087_6347_1_1045 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583498055811080800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583498055811080800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_369 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583498055811080800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583498055811080800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p) ec83087_6347_1_369 (ec83087_6347_1_1117 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1128 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583498055811080800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583498055811080800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583498055811080800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_369 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6347_1_1127 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1127 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1127 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6347_1_1127 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6347_1_1127 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1127 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1127 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_6347_1_1127 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1127 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1127 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6347_1_1127 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1127 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1127 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1127 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_6347_1_1127 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1127 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1127 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6347_1_1127 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1136 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1127 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1127 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6347_1_1127 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1137 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_6347_1_179 ec83087_6347_1_643) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6347_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_179 (nat_lit 1)) :=
  ec83087_6347_1_719 (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_6347_1_1109

omit fit hP hm hL in
private theorem ec83087_6347_1_1139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_311 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p) ec83087_6347_1_311 (ec83087_6347_1_1122 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_311 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6347_1_1141 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1141 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6347_1_1141 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1141 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_6347_1_1141 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6347_1_1141 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1141 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1141 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1141 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_6347_1_1141 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6347_1_1141 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1127 p) ec83087_6347_1_79 ec83087_6347_1_426 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1127 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_6347_1_79) (Nat.mul n ec83087_6347_1_426) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1135 p ec83087_6347_1_79 ec83087_6347_1_426

omit fit hP hm hL in
private theorem ec83087_6347_1_1155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003423440951756051323170324480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003423440951756051323170324480) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003423440951756051323170324480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003423440951756051323170324480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_397 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p) ec83087_6347_1_397 (ec83087_6347_1_1150 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1159 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003423440951756051323170324480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003423440951756051323170324480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003423440951756051323170324480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_397 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6347_1_1156 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6347_1_1156 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6347_1_1156 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6347_1_1156 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6347_1_1156 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_6347_1_1156 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_6347_1_1156 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6347_1_1156 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_6347_1_165 (ec83087_6347_1_882 p) ec83087_6347_1_54 ec83087_6347_1_388 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_911 p ec83087_6347_1_54 ec83087_6347_1_340 ec83087_6347_1_388 (ec83087_6347_1_1077 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) ec83087_6347_1_79 ec83087_6347_1_456 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_6347_1_79) (Nat.mul n ec83087_6347_1_456) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1164 p ec83087_6347_1_79 ec83087_6347_1_456

omit fit hP hm hL in
private theorem ec83087_6347_1_1184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_6347_1_165 (ec83087_6347_1_882 p) ec83087_6347_1_37 ec83087_6347_1_203 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_911 p ec83087_6347_1_37 ec83087_6347_1_133 ec83087_6347_1_203 (ec83087_6347_1_1170 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098833486652800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098833486652800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_489 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) ec83087_6347_1_489 (ec83087_6347_1_1185 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098833486652800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098833486652800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_489 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098833486652800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098833486652800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098833486652800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6347_1_1189 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_6347_1_1189 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6347_1_1189 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_6347_1_1189 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_6347_1_1189 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6347_1_1189 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6347_1_1189 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6347_1_1189 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6347_1_1189 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003417774111976607749228462080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003417774111976607749228462080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_529 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003417774111976607749228462080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003417774111976607749228462080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_529 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) ec83087_6347_1_529 (ec83087_6347_1_1187 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19014759003417774111976607749228462080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19014759003417774111976607749228462080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19014759003417774111976607749228462080) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6347_1_1206 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_6347_1_1206 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_6347_1_1206 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6347_1_1206 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6347_1_1206 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_6347_1_1206 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6347_1_1206 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_6347_1_1206 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6347_1_1206 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) ec83087_6347_1_79 ec83087_6347_1_516 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_6347_1_79) (Nat.mul n ec83087_6347_1_516) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1195 p ec83087_6347_1_79 ec83087_6347_1_516

omit fit hP hm hL in
private theorem ec83087_6347_1_1219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_6347_1_165 (ec83087_6347_1_882 p)) ec83087_6347_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_165 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_915 p (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec83087_6347_1_1184 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) ec83087_6347_1_79 ec83087_6347_1_548 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_6347_1_79) (Nat.mul n ec83087_6347_1_548) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1215 p ec83087_6347_1_79 ec83087_6347_1_548

omit fit hP hm hL in
private theorem ec83087_6347_1_1222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p)) (ec83087_6347_1_108 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_344 ec83087_6347_1_325) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1081 p ec83087_6347_1_325 (ec83087_6347_1_108 p) (ec83087_6347_1_1051 p) (ec83087_6347_1_1079 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p) ec83087_6347_1_325 (ec83087_6347_1_1051 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1083 p ec83087_6347_1_325 (ec83087_6347_1_108 p) (ec83087_6347_1_1051 p) (ec83087_6347_1_1079 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p) ec83087_6347_1_304 (ec83087_6347_1_1054 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1087 p ec83087_6347_1_304 (ec83087_6347_1_108 p) (ec83087_6347_1_1054 p) (ec83087_6347_1_1091 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p)) (ec83087_6347_1_43 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_369 ec83087_6347_1_350) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1128 p ec83087_6347_1_350 (ec83087_6347_1_43 p) (ec83087_6347_1_1111 p) (ec83087_6347_1_1126 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p) ec83087_6347_1_350 (ec83087_6347_1_1111 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1125 p ec83087_6347_1_350 (ec83087_6347_1_43 p) (ec83087_6347_1_1111 p) (ec83087_6347_1_1126 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p) ec83087_6347_1_284 (ec83087_6347_1_1113 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1139 p ec83087_6347_1_284 (ec83087_6347_1_318 p) (ec83087_6347_1_1113 p) (ec83087_6347_1_1142 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p) ec83087_6347_1_366 (ec83087_6347_1_1118 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1155 p ec83087_6347_1_366 (ec83087_6347_1_108 p) (ec83087_6347_1_1118 p) (ec83087_6347_1_1158 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p) ec83087_6347_1_308 (ec83087_6347_1_1026 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1083 p ec83087_6347_1_308 (ec83087_6347_1_394 p) (ec83087_6347_1_1026 p) (ec83087_6347_1_1223 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p) ec83087_6347_1_283 (ec83087_6347_1_1031 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1087 p ec83087_6347_1_283 (ec83087_6347_1_394 p) (ec83087_6347_1_1031 p) (ec83087_6347_1_1224 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1233 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6347_1_557 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_6347_1_72 ec83087_6347_1_692 (Nat.add ec83087_6347_1_236 ec83087_6347_1_316) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6347_1_557 (nat_lit 0) (ec83087_6347_1_90 ec83087_6347_1_21) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_6347_1_765) (ec83087_6347_1_763 ec83087_6347_1_21 ec83087_6347_1_557 ec83087_6347_1_202 ec83087_6347_1_768) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_6347_1_765 ec83087_6347_1_236 ec83087_6347_1_316 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_6347_1_765 ec83087_6347_1_151 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_6347_1_765 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6347_1_79 (nat_lit 0) ec83087_6347_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_6347_1_765) (ec83087_6347_1_761 (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_6347_1_1016) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_6347_1_765 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_6347_1_79) ec83087_6347_1_557 ec83087_6347_1_166 ec83087_6347_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_6347_1_765 ec83087_6347_1_79 ec83087_6347_1_102 (nat_lit 10000000000) (ec83087_6347_1_763 (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_6347_1_1016)) (ec83087_6347_1_761 ec83087_6347_1_21 ec83087_6347_1_557 ec83087_6347_1_202 ec83087_6347_1_768) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_6347_1_557 ec83087_6347_1_79 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_6347_1_466)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_6347_1_557) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_6347_1_56 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_6347_1_557 (ec83087_6347_1_56 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec83087_6347_1_1233

omit fit hP hm hL in
private theorem ec83087_6347_1_1235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_6347_1_56 p) ec83087_6347_1_70) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_6347_1_291 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6347_1_557 (ec83087_6347_1_56 p) ec83087_6347_1_1233 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1)

omit fit hP hm hL in
private theorem ec83087_6347_1_1236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) (ec83087_6347_1_43 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_489 ec83087_6347_1_472) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1191 p ec83087_6347_1_472 (ec83087_6347_1_43 p) (ec83087_6347_1_1182 p) (ec83087_6347_1_1190 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) ec83087_6347_1_472 (ec83087_6347_1_1182 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1192 p ec83087_6347_1_472 (ec83087_6347_1_43 p) (ec83087_6347_1_1182 p) (ec83087_6347_1_1190 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p) ec83087_6347_1_328 (ec83087_6347_1_1074 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1125 p ec83087_6347_1_328 (ec83087_6347_1_358 p) (ec83087_6347_1_1074 p) (ec83087_6347_1_1228 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) ec83087_6347_1_487 (ec83087_6347_1_1183 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1205 p ec83087_6347_1_487 (ec83087_6347_1_43 p) (ec83087_6347_1_1183 p) (ec83087_6347_1_1204 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p) ec83087_6347_1_288 (ec83087_6347_1_988 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1083 p ec83087_6347_1_288 ec83087_6347_1_587 (ec83087_6347_1_988 p) (ec83087_6347_1_1231 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p) ec83087_6347_1_252 (ec83087_6347_1_1063 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1139 p ec83087_6347_1_252 (ec83087_6347_1_730 p) (ec83087_6347_1_1063 p) (ec83087_6347_1_1229 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p)) (ec83087_6347_1_355 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_327 ec83087_6347_1_240) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1086 p ec83087_6347_1_240 (ec83087_6347_1_355 p) (ec83087_6347_1_1009 p) (ec83087_6347_1_1232 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p) ec83087_6347_1_240 (ec83087_6347_1_1009 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1087 p ec83087_6347_1_240 (ec83087_6347_1_355 p) (ec83087_6347_1_1009 p) (ec83087_6347_1_1232 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p) ec83087_6347_1_347 (ec83087_6347_1_1112 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1155 p ec83087_6347_1_347 (ec83087_6347_1_43 p) (ec83087_6347_1_1112 p) (ec83087_6347_1_1230 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p) ec83087_6347_1_241 (ec83087_6347_1_960 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1083 p ec83087_6347_1_241 ec83087_6347_1_44 (ec83087_6347_1_960 p) (ec83087_6347_1_1240 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p) ec83087_6347_1_228 (ec83087_6347_1_970 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1087 p ec83087_6347_1_228 (ec83087_6347_1_402 p) (ec83087_6347_1_970 p) (ec83087_6347_1_1243 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p) ec83087_6347_1_310 (ec83087_6347_1_1050 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1125 p ec83087_6347_1_310 (ec83087_6347_1_417 p) (ec83087_6347_1_1050 p) (ec83087_6347_1_1238 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p) ec83087_6347_1_231 (ec83087_6347_1_1006 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1139 p ec83087_6347_1_231 (ec83087_6347_1_873 p) (ec83087_6347_1_1006 p) (ec83087_6347_1_1241 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p) ec83087_6347_1_200 ec83087_6347_1_851 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1083 p ec83087_6347_1_200 (ec83087_6347_1_393 p) ec83087_6347_1_851 (ec83087_6347_1_1245 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p) ec83087_6347_1_159 (ec83087_6347_1_881 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1087 p ec83087_6347_1_159 (ec83087_6347_1_393 p) (ec83087_6347_1_881 p) (ec83087_6347_1_1246 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p) ec83087_6347_1_317 (ec83087_6347_1_1075 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1155 p ec83087_6347_1_317 (ec83087_6347_1_394 p) (ec83087_6347_1_1075 p) (ec83087_6347_1_1244 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) ec83087_6347_1_434 (ec83087_6347_1_1174 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1192 p ec83087_6347_1_434 (ec83087_6347_1_358 p) (ec83087_6347_1_1174 p) (ec83087_6347_1_1237 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) (ec83087_6347_1_358 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_489 ec83087_6347_1_434) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1191 p ec83087_6347_1_434 (ec83087_6347_1_358 p) (ec83087_6347_1_1174 p) (ec83087_6347_1_1237 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) ec83087_6347_1_455 (ec83087_6347_1_1176 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1205 p ec83087_6347_1_455 (ec83087_6347_1_358 p) (ec83087_6347_1_1176 p) (ec83087_6347_1_1239 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p) ec83087_6347_1_178 ec83087_6347_1_773 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1083 p ec83087_6347_1_178 ec83087_6347_1_42 ec83087_6347_1_773 (ec83087_6347_1_1249 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p)) (ec83087_6347_1_329 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_311 ec83087_6347_1_164) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1140 p ec83087_6347_1_164 (ec83087_6347_1_329 p) (ec83087_6347_1_980 p) (ec83087_6347_1_1248 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p) ec83087_6347_1_164 (ec83087_6347_1_980 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1139 p ec83087_6347_1_164 (ec83087_6347_1_329 p) (ec83087_6347_1_980 p) (ec83087_6347_1_1248 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p) ec83087_6347_1_290 (ec83087_6347_1_1028 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1125 p ec83087_6347_1_290 (ec83087_6347_1_355 p) (ec83087_6347_1_1028 p) (ec83087_6347_1_1247 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p) ec83087_6347_1_110 (ec83087_6347_1_704 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1087 p ec83087_6347_1_110 ec83087_6347_1_340 (ec83087_6347_1_704 p) (ec83087_6347_1_1250 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p) ec83087_6347_1_95 ec83087_6347_1_668 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1083 p ec83087_6347_1_95 ec83087_6347_1_45 ec83087_6347_1_668 (ec83087_6347_1_1255 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p) ec83087_6347_1_297 (ec83087_6347_1_1052 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1155 p ec83087_6347_1_297 (ec83087_6347_1_358 p) (ec83087_6347_1_1052 p) (ec83087_6347_1_1251 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p) ec83087_6347_1_50 (ec83087_6347_1_606 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1087 p ec83087_6347_1_50 (ec83087_6347_1_103 p) (ec83087_6347_1_606 p) (ec83087_6347_1_1259 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p) ec83087_6347_1_107 (ec83087_6347_1_832 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1139 p ec83087_6347_1_107 (ec83087_6347_1_644 p) (ec83087_6347_1_832 p) (ec83087_6347_1_1257 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p) ec83087_6347_1_244 (ec83087_6347_1_1004 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1125 p ec83087_6347_1_244 (ec83087_6347_1_342 p) (ec83087_6347_1_1004 p) (ec83087_6347_1_1258 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p) ec83087_6347_1_55 ec83087_6347_1_582 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1083 p ec83087_6347_1_55 ec83087_6347_1_47 ec83087_6347_1_582 (ec83087_6347_1_1260 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6347_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_327 ec83087_6347_1_13) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1096 p ec83087_6347_1_13 ec83087_6347_1_79 (ec83087_6347_1_461 p) (ec83087_6347_1_1262 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p) ec83087_6347_1_13 (ec83087_6347_1_461 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1087 p ec83087_6347_1_13 ec83087_6347_1_79 (ec83087_6347_1_461 p) (ec83087_6347_1_1262 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p)) ec83087_6347_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_327 ec83087_6347_1_13) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1086 p ec83087_6347_1_13 ec83087_6347_1_79 (ec83087_6347_1_461 p) (ec83087_6347_1_1262 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) ec83087_6347_1_412 (ec83087_6347_1_1171 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1192 p ec83087_6347_1_412 (ec83087_6347_1_127 p) (ec83087_6347_1_1171 p) (ec83087_6347_1_1252 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p) ec83087_6347_1_59 (ec83087_6347_1_772 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1139 p ec83087_6347_1_59 (ec83087_6347_1_56 p) (ec83087_6347_1_772 p) (ec83087_6347_1_1263 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p) ec83087_6347_1_7 ec83087_6347_1_209 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1083 p ec83087_6347_1_7 ec83087_6347_1_340 ec83087_6347_1_209 (ec83087_6347_1_1265 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6347_1_340) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_344 ec83087_6347_1_7) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1082 p ec83087_6347_1_7 ec83087_6347_1_340 ec83087_6347_1_209 (ec83087_6347_1_1265 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p)) ec83087_6347_1_340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_344 ec83087_6347_1_7) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1081 p ec83087_6347_1_7 ec83087_6347_1_340 ec83087_6347_1_209 (ec83087_6347_1_1265 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p) ec83087_6347_1_287 (ec83087_6347_1_1030 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1155 p ec83087_6347_1_287 (ec83087_6347_1_417 p) (ec83087_6347_1_1030 p) (ec83087_6347_1_1261 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) ec83087_6347_1_430 (ec83087_6347_1_1173 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1205 p ec83087_6347_1_430 (ec83087_6347_1_127 p) (ec83087_6347_1_1173 p) (ec83087_6347_1_1254 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p) ec83087_6347_1_205 (ec83087_6347_1_966 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1125 p ec83087_6347_1_205 (ec83087_6347_1_402 p) (ec83087_6347_1_966 p) (ec83087_6347_1_1264 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p) ec83087_6347_1_18 (ec83087_6347_1_362 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1139 p ec83087_6347_1_18 (ec83087_6347_1_508 p) (ec83087_6347_1_362 p) (ec83087_6347_1_1270 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p) ec83087_6347_1_173 (ec83087_6347_1_879 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1125 p ec83087_6347_1_173 (ec83087_6347_1_353 p) (ec83087_6347_1_879 p) (ec83087_6347_1_1276 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p) ec83087_6347_1_269 (ec83087_6347_1_1007 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1155 p ec83087_6347_1_269 (ec83087_6347_1_342 p) (ec83087_6347_1_1007 p) (ec83087_6347_1_1274 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) ec83087_6347_1_372 (ec83087_6347_1_1138 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1192 p ec83087_6347_1_372 (ec83087_6347_1_417 p) (ec83087_6347_1_1138 p) (ec83087_6347_1_1269 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p) ec83087_6347_1_121 (ec83087_6347_1_705 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1125 p ec83087_6347_1_121 ec83087_6347_1_340 (ec83087_6347_1_705 p) (ec83087_6347_1_1278 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) ec83087_6347_1_408 (ec83087_6347_1_1153 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1205 p ec83087_6347_1_408 (ec83087_6347_1_417 p) (ec83087_6347_1_1153 p) (ec83087_6347_1_1275 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p) ec83087_6347_1_198 (ec83087_6347_1_972 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1155 p ec83087_6347_1_198 (ec83087_6347_1_355 p) (ec83087_6347_1_972 p) (ec83087_6347_1_1279 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p)) (ec83087_6347_1_355 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_397 ec83087_6347_1_198) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1157 p ec83087_6347_1_198 (ec83087_6347_1_355 p) (ec83087_6347_1_972 p) (ec83087_6347_1_1279 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p) ec83087_6347_1_74 (ec83087_6347_1_607 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1125 p ec83087_6347_1_74 (ec83087_6347_1_103 p) (ec83087_6347_1_607 p) (ec83087_6347_1_1281 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p) ec83087_6347_1_158 (ec83087_6347_1_877 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1155 p ec83087_6347_1_158 (ec83087_6347_1_402 p) (ec83087_6347_1_877 p) (ec83087_6347_1_1283 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) ec83087_6347_1_349 (ec83087_6347_1_1115 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1192 p ec83087_6347_1_349 (ec83087_6347_1_355 p) (ec83087_6347_1_1115 p) (ec83087_6347_1_1280 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p)) ec83087_6347_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_369 ec83087_6347_1_17) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1128 p ec83087_6347_1_17 ec83087_6347_1_79 (ec83087_6347_1_471 p) (ec83087_6347_1_1285 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p) ec83087_6347_1_17 (ec83087_6347_1_471 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1125 p ec83087_6347_1_17 ec83087_6347_1_79 (ec83087_6347_1_471 p) (ec83087_6347_1_1285 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) ec83087_6347_1_364 (ec83087_6347_1_1119 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1205 p ec83087_6347_1_364 (ec83087_6347_1_355 p) (ec83087_6347_1_1119 p) (ec83087_6347_1_1282 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (ec83087_6347_1_355 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_529 ec83087_6347_1_364) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1202 p ec83087_6347_1_364 (ec83087_6347_1_355 p) (ec83087_6347_1_1119 p) (ec83087_6347_1_1282 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p) ec83087_6347_1_113 (ec83087_6347_1_706 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1155 p ec83087_6347_1_113 ec83087_6347_1_340 (ec83087_6347_1_706 p) (ec83087_6347_1_1286 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p) ec83087_6347_1_67 (ec83087_6347_1_611 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1155 p ec83087_6347_1_67 (ec83087_6347_1_103 p) (ec83087_6347_1_611 p) (ec83087_6347_1_1292 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) ec83087_6347_1_321 (ec83087_6347_1_1092 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1192 p ec83087_6347_1_321 (ec83087_6347_1_402 p) (ec83087_6347_1_1092 p) (ec83087_6347_1_1287 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) ec83087_6347_1_351 (ec83087_6347_1_1106 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1205 p ec83087_6347_1_351 (ec83087_6347_1_402 p) (ec83087_6347_1_1106 p) (ec83087_6347_1_1290 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p)) ec83087_6347_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_397 ec83087_6347_1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1157 p ec83087_6347_1_39 ec83087_6347_1_79 (ec83087_6347_1_453 p) (ec83087_6347_1_1293 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p) ec83087_6347_1_39 (ec83087_6347_1_453 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1155 p ec83087_6347_1_39 ec83087_6347_1_79 (ec83087_6347_1_453 p) (ec83087_6347_1_1293 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_6347_1_79) (Nat.mul (nat_lit 1048576) ec83087_6347_1_456) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1172 p (nat_lit 1048576) (ec83087_6347_1_1296 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) ec83087_6347_1_303 (ec83087_6347_1_1059 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1192 p ec83087_6347_1_303 (ec83087_6347_1_353 p) (ec83087_6347_1_1059 p) (ec83087_6347_1_1294 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) ec83087_6347_1_320 (ec83087_6347_1_1073 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1205 p ec83087_6347_1_320 (ec83087_6347_1_103 p) (ec83087_6347_1_1073 p) (ec83087_6347_1_1295 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) ec83087_6347_1_289 (ec83087_6347_1_1043 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1192 p ec83087_6347_1_289 (ec83087_6347_1_103 p) (ec83087_6347_1_1043 p) (ec83087_6347_1_1299 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) ec83087_6347_1_302 (ec83087_6347_1_1049 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1205 p ec83087_6347_1_302 (ec83087_6347_1_390 p) (ec83087_6347_1_1049 p) (ec83087_6347_1_1300 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) ec83087_6347_1_249 (ec83087_6347_1_1021 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1192 p ec83087_6347_1_249 (ec83087_6347_1_390 p) (ec83087_6347_1_1021 p) (ec83087_6347_1_1301 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) ec83087_6347_1_282 (ec83087_6347_1_1035 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1205 p ec83087_6347_1_282 (ec83087_6347_1_108 p) (ec83087_6347_1_1035 p) (ec83087_6347_1_1302 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) ec83087_6347_1_223 (ec83087_6347_1_994 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1192 p ec83087_6347_1_223 (ec83087_6347_1_342 p) (ec83087_6347_1_994 p) (ec83087_6347_1_1303 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) ec83087_6347_1_1014 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.add ec83087_6347_1_727 ec83087_6347_1_1014) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1093 p ec83087_6347_1_727 ec83087_6347_1_1014 Bool.true Bool.false (ec83087_6347_1_1094 p ec83087_6347_1_698 Bool.true (nat_lit 316368) (ec83087_6347_1_1085 p ec83087_6347_1_130 ec83087_6347_1_382 ec83087_6347_1_405 ec83087_6347_1_439 (ec83087_6347_1_1089 p ec83087_6347_1_79 ec83087_6347_1_374 (nat_lit 69) (ec83087_6347_1_1082 p (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 305564644)) (ec83087_6347_1_1271 p))) (ec83087_6347_1_1116 p (nat_lit 100) (ec83087_6347_1_1273 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1))

omit fit hP hm hL in
private theorem ec83087_6347_1_1307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_550 ec83087_6347_1_458) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1133 p (ec83087_6347_1_402 p) (ec83087_6347_1_103 p) ec83087_6347_1_550 ec83087_6347_1_458 (ec83087_6347_1_1124 p ec83087_6347_1_205 (ec83087_6347_1_402 p) (ec83087_6347_1_966 p) (ec83087_6347_1_1264 p)) (ec83087_6347_1_1128 p ec83087_6347_1_74 (ec83087_6347_1_103 p) (ec83087_6347_1_607 p) (ec83087_6347_1_1281 p)) (ec83087_6347_1_734 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1308 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6347_1_726 (Nat.add ec83087_6347_1_535 ec83087_6347_1_898) (Bool.or Bool.true Bool.true) :=
  ec83087_6347_1_733 ec83087_6347_1_535 ec83087_6347_1_898 Bool.true Bool.true (ec83087_6347_1_731 ec83087_6347_1_501 Bool.true (nat_lit 12799) (ec83087_6347_1_732 ec83087_6347_1_130 ec83087_6347_1_93 ec83087_6347_1_251 ec83087_6347_1_307 (ec83087_6347_1_836 (nat_lit 69) ec83087_6347_1_1137) (ec83087_6347_1_729 ec83087_6347_1_45 ec83087_6347_1_277 (nat_lit 100) (ec83087_6347_1_718 ec83087_6347_1_71 ec83087_6347_1_45 ec83087_6347_1_335 ec83087_6347_1_1000)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec83087_6347_1_109 ec83087_6347_1_669 (Nat.add ec83087_6347_1_410 ec83087_6347_1_451) ec83087_6347_1_130 ec83087_6347_1_93 (Nat.mul (nat_lit 69) ec83087_6347_1_184) (Nat.mul (nat_lit 100) ec83087_6347_1_254) (ec83087_6347_1_756 ec83087_6347_1_79 ec83087_6347_1_184 (nat_lit 69) (ec83087_6347_1_748 (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_6347_1_1065)) (ec83087_6347_1_752 ec83087_6347_1_45 ec83087_6347_1_254 (nat_lit 100) (ec83087_6347_1_736 ec83087_6347_1_57 ec83087_6347_1_45 ec83087_6347_1_572 ec83087_6347_1_743)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_6347_1_746 ec83087_6347_1_410 ec83087_6347_1_451 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_6347_1_746 ec83087_6347_1_130 ec83087_6347_1_382 ec83087_6347_1_193 ec83087_6347_1_259 (ec83087_6347_1_752 ec83087_6347_1_79 ec83087_6347_1_174 (nat_lit 69) (ec83087_6347_1_736 (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_6347_1_1065)) (ec83087_6347_1_756 ec83087_6347_1_340 ec83087_6347_1_214 (nat_lit 100) (ec83087_6347_1_748 ec83087_6347_1_30 ec83087_6347_1_340 ec83087_6347_1_225 ec83087_6347_1_1012)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_6347_1_746 ec83087_6347_1_407 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_6347_1_746 ec83087_6347_1_340 ec83087_6347_1_45 ec83087_6347_1_217 ec83087_6347_1_247 (ec83087_6347_1_736 ec83087_6347_1_30 ec83087_6347_1_340 ec83087_6347_1_225 ec83087_6347_1_1012) (ec83087_6347_1_748 ec83087_6347_1_57 ec83087_6347_1_45 ec83087_6347_1_572 ec83087_6347_1_743) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec83087_6347_1_733 ec83087_6347_1_559 ec83087_6347_1_693 Bool.true Bool.false (ec83087_6347_1_731 ec83087_6347_1_518 Bool.true (nat_lit 99) (ec83087_6347_1_732 ec83087_6347_1_136 ec83087_6347_1_84 ec83087_6347_1_260 ec83087_6347_1_322 (ec83087_6347_1_836 (nat_lit 20493) ec83087_6347_1_1137) (ec83087_6347_1_729 ec83087_6347_1_42 ec83087_6347_1_306 (nat_lit 1280) (ec83087_6347_1_718 ec83087_6347_1_124 ec83087_6347_1_42 ec83087_6347_1_496 ec83087_6347_1_720)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec83087_6347_1_105 ec83087_6347_1_492 (Nat.add ec83087_6347_1_478 ec83087_6347_1_476) ec83087_6347_1_136 ec83087_6347_1_84 (Nat.mul (nat_lit 20493) ec83087_6347_1_183) (Nat.mul (nat_lit 1280) ec83087_6347_1_229) (ec83087_6347_1_622 ec83087_6347_1_79 ec83087_6347_1_183 (nat_lit 20493) (ec83087_6347_1_610 (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_6347_1_1015)) (ec83087_6347_1_620 ec83087_6347_1_42 ec83087_6347_1_229 (nat_lit 1280) (ec83087_6347_1_609 ec83087_6347_1_36 ec83087_6347_1_42 ec83087_6347_1_201 ec83087_6347_1_951)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_6347_1_615 ec83087_6347_1_478 ec83087_6347_1_476 Bool.true Bool.false (ec83087_6347_1_625 ec83087_6347_1_437 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_6347_1_615 ec83087_6347_1_136 ec83087_6347_1_87 ec83087_6347_1_226 ec83087_6347_1_285 (ec83087_6347_1_620 ec83087_6347_1_79 ec83087_6347_1_152 (nat_lit 20493) (ec83087_6347_1_609 (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_6347_1_1015)) (ec83087_6347_1_622 ec83087_6347_1_44 ec83087_6347_1_250 (nat_lit 12800) (ec83087_6347_1_610 ec83087_6347_1_64 ec83087_6347_1_44 ec83087_6347_1_338 ec83087_6347_1_614)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec83087_6347_1_118 ec83087_6347_1_667 (Nat.add ec83087_6347_1_450 ec83087_6347_1_509) ec83087_6347_1_136 ec83087_6347_1_87 (Nat.mul (nat_lit 20493) ec83087_6347_1_177) (Nat.mul (nat_lit 12800) ec83087_6347_1_256) (ec83087_6347_1_754 ec83087_6347_1_79 ec83087_6347_1_177 (nat_lit 20493) (ec83087_6347_1_745 (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_6347_1_1064)) (ec83087_6347_1_758 ec83087_6347_1_44 ec83087_6347_1_256 (nat_lit 12800) (ec83087_6347_1_741 ec83087_6347_1_62 ec83087_6347_1_44 ec83087_6347_1_583 ec83087_6347_1_740)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_6347_1_750 ec83087_6347_1_450 ec83087_6347_1_509 Bool.true Bool.false (ec83087_6347_1_757 ec83087_6347_1_409 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_6347_1_750 ec83087_6347_1_130 ec83087_6347_1_382 ec83087_6347_1_227 ec83087_6347_1_255 (ec83087_6347_1_758 ec83087_6347_1_79 ec83087_6347_1_148 (nat_lit 69) (ec83087_6347_1_741 (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_6347_1_1064)) (ec83087_6347_1_754 ec83087_6347_1_340 ec83087_6347_1_216 (nat_lit 100) (ec83087_6347_1_745 ec83087_6347_1_15 ec83087_6347_1_340 ec83087_6347_1_196 ec83087_6347_1_1011)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec83087_6347_1_757 ec83087_6347_1_452 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec83087_6347_1_750 ec83087_6347_1_381 ec83087_6347_1_81 ec83087_6347_1_266 ec83087_6347_1_281 (ec83087_6347_1_758 ec83087_6347_1_340 ec83087_6347_1_219 (nat_lit 594) (ec83087_6347_1_741 ec83087_6347_1_15 ec83087_6347_1_340 ec83087_6347_1_196 ec83087_6347_1_1011)) (ec83087_6347_1_754 ec83087_6347_1_44 ec83087_6347_1_248 (nat_lit 256) (ec83087_6347_1_745 ec83087_6347_1_62 ec83087_6347_1_44 ec83087_6347_1_583 ec83087_6347_1_740)) ec83087_6347_1_238)))))) (ec83087_6347_1_625 ec83087_6347_1_440 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_6347_1_615 ec83087_6347_1_94 ec83087_6347_1_42 ec83087_6347_1_279 ec83087_6347_1_222 (ec83087_6347_1_620 ec83087_6347_1_44 ec83087_6347_1_243 (nat_lit 10) (ec83087_6347_1_609 ec83087_6347_1_64 ec83087_6347_1_44 ec83087_6347_1_338 ec83087_6347_1_614)) (ec83087_6347_1_610 ec83087_6347_1_36 ec83087_6347_1_42 ec83087_6347_1_201 ec83087_6347_1_951) ec83087_6347_1_128)))))) (ec83087_6347_1_731 ec83087_6347_1_681 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_6347_1_726 ec83087_6347_1_199 ec83087_6347_1_47 ec83087_6347_1_551 ec83087_6347_1_264 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec83087_6347_1_726 ec83087_6347_1_91 ec83087_6347_1_42 ec83087_6347_1_298 ec83087_6347_1_299 (ec83087_6347_1_728 ec83087_6347_1_45 ec83087_6347_1_273 (nat_lit 10) (ec83087_6347_1_719 ec83087_6347_1_71 ec83087_6347_1_45 ec83087_6347_1_335 ec83087_6347_1_1000)) (ec83087_6347_1_719 ec83087_6347_1_124 ec83087_6347_1_42 ec83087_6347_1_496 ec83087_6347_1_720)) (ec83087_6347_1_718 ec83087_6347_1_27 ec83087_6347_1_47 ec83087_6347_1_207 ec83087_6347_1_1056) ec83087_6347_1_233)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6347_1_730 p) (ec83087_6347_1_77 p (ec83087_6347_1_644 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) (Nat.add ec83087_6347_1_500 ec83087_6347_1_675) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1146 p (ec83087_6347_1_730 p) (ec83087_6347_1_77 p (ec83087_6347_1_644 p)) ec83087_6347_1_500 ec83087_6347_1_675 (ec83087_6347_1_1143 p ec83087_6347_1_252 (ec83087_6347_1_730 p) (ec83087_6347_1_1063 p) (ec83087_6347_1_1229 p)) (ec83087_6347_1_1148 p (ec83087_6347_1_56 p) (ec83087_6347_1_644 p) ec83087_6347_1_379 ec83087_6347_1_403 (ec83087_6347_1_1140 p ec83087_6347_1_59 (ec83087_6347_1_56 p) (ec83087_6347_1_772 p) (ec83087_6347_1_1263 p)) (ec83087_6347_1_1140 p ec83087_6347_1_107 (ec83087_6347_1_644 p) (ec83087_6347_1_832 p) (ec83087_6347_1_1257 p)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) (Nat.add ec83087_6347_1_500 ec83087_6347_1_675) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1309 p (ec83087_6347_1_83 p (ec83087_6347_1_644 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_6347_1_108 p))) (Nat.mul (nat_lit 300) ec83087_6347_1_680) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1209 p (ec83087_6347_1_108 p) ec83087_6347_1_680 (nat_lit 300) (ec83087_6347_1_1203 p ec83087_6347_1_282 (ec83087_6347_1_108 p) (ec83087_6347_1_1035 p) (ec83087_6347_1_1302 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (ec83087_6347_1_495 p) ec83087_6347_1_933 → @LT.lt Real Real.instLT (ec83087_6347_1_421 p) (ec83087_6347_1_495 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_699 ec83087_6347_1_933) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1211 p (ec83087_6347_1_421 p) (ec83087_6347_1_495 p) ec83087_6347_1_699 ec83087_6347_1_933 (ec83087_6347_1_1209 p (ec83087_6347_1_390 p) ec83087_6347_1_689 (nat_lit 65536) (ec83087_6347_1_1203 p ec83087_6347_1_302 (ec83087_6347_1_390 p) (ec83087_6347_1_1049 p) (ec83087_6347_1_1300 p)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.mul (Nat.succ (nat_lit 327679999999)) ec83087_6347_1_803) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1129 p ec83087_6347_1_803 Bool.false (nat_lit 327679999999) (ec83087_6347_1_1307 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (ec83087_6347_1_394 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_529 ec83087_6347_1_245) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1202 p ec83087_6347_1_245 (ec83087_6347_1_394 p) (ec83087_6347_1_1013 p) (ec83087_6347_1_1304 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6347_1_394 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_529 ec83087_6347_1_245) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1203 p ec83087_6347_1_245 (ec83087_6347_1_394 p) (ec83087_6347_1_1013 p) (ec83087_6347_1_1304 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) ec83087_6347_1_245 (ec83087_6347_1_1013 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1205 p ec83087_6347_1_245 (ec83087_6347_1_394 p) (ec83087_6347_1_1013 p) (ec83087_6347_1_1304 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1127 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_353 p) ec83087_6347_1_378) (Nat.add ec83087_6347_1_514 ec83087_6347_1_525) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1134 p (ec83087_6347_1_353 p) ec83087_6347_1_378 ec83087_6347_1_514 ec83087_6347_1_525 (ec83087_6347_1_1128 p ec83087_6347_1_173 (ec83087_6347_1_353 p) (ec83087_6347_1_879 p) (ec83087_6347_1_1276 p)) (ec83087_6347_1_1135 p ec83087_6347_1_340 ec83087_6347_1_502 (nat_lit 2) (ec83087_6347_1_1128 p ec83087_6347_1_121 ec83087_6347_1_340 (ec83087_6347_1_705 p) (ec83087_6347_1_1278 p)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (ec83087_6347_1_495 p) ec83087_6347_1_908 → @LT.lt Real Real.instLT (ec83087_6347_1_421 p) (ec83087_6347_1_495 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_660 ec83087_6347_1_908) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1198 p (ec83087_6347_1_421 p) (ec83087_6347_1_495 p) ec83087_6347_1_660 ec83087_6347_1_908 (ec83087_6347_1_1193 p (ec83087_6347_1_390 p) ec83087_6347_1_652 (nat_lit 65536) (ec83087_6347_1_1188 p ec83087_6347_1_249 (ec83087_6347_1_390 p) (ec83087_6347_1_1021 p) (ec83087_6347_1_1301 p)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6347_1_353 p) (ec83087_6347_1_88 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_673 ec83087_6347_1_791) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1196 p (ec83087_6347_1_353 p) (ec83087_6347_1_88 p) ec83087_6347_1_673 ec83087_6347_1_791 (ec83087_6347_1_1188 p ec83087_6347_1_303 (ec83087_6347_1_353 p) (ec83087_6347_1_1059 p) (ec83087_6347_1_1294 p)) (ec83087_6347_1_1195 p (ec83087_6347_1_43 p) ec83087_6347_1_778 (nat_lit 10) (ec83087_6347_1_1236 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_673 ec83087_6347_1_791) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1319 p (ec83087_6347_1_271 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) (ec83087_6347_1_357 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_489 ec83087_6347_1_157) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1191 p ec83087_6347_1_157 (ec83087_6347_1_357 p) (ec83087_6347_1_957 p) (ec83087_6347_1_1305 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6347_1_357 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_489 ec83087_6347_1_157) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1188 p ec83087_6347_1_157 (ec83087_6347_1_357 p) (ec83087_6347_1_957 p) (ec83087_6347_1_1305 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) ec83087_6347_1_157 (ec83087_6347_1_957 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1192 p ec83087_6347_1_157 (ec83087_6347_1_357 p) (ec83087_6347_1_957 p) (ec83087_6347_1_1305 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_530 p) ec83087_6347_1_378) ec83087_6347_1_854 → @LE.le Real Real.instLE (ec83087_6347_1_342 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_530 p) ec83087_6347_1_378) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_630 ec83087_6347_1_854) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1201 p (ec83087_6347_1_342 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_530 p) ec83087_6347_1_378) ec83087_6347_1_630 ec83087_6347_1_854 (ec83087_6347_1_1188 p ec83087_6347_1_223 (ec83087_6347_1_342 p) (ec83087_6347_1_994 p) (ec83087_6347_1_1303 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) (Nat.mul (Nat.succ (nat_lit 3)) ec83087_6347_1_869) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1144 p ec83087_6347_1_869 Bool.false (nat_lit 3) (ec83087_6347_1_1310 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_390 p) ec83087_6347_1_378) (ec83087_6347_1_393 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) (Nat.add ec83087_6347_1_686 ec83087_6347_1_457) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1101 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_390 p) ec83087_6347_1_378) (ec83087_6347_1_393 p) ec83087_6347_1_686 ec83087_6347_1_457 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_6347_1_1088 p) (ec83087_6347_1_390 p) ec83087_6347_1_378 ec83087_6347_1_343 ec83087_6347_1_474 (ec83087_6347_1_1096 p (nat_lit 1) (ec83087_6347_1_390 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7253554917613988073122156249088)) (ec83087_6347_1_1267 p)) (ec83087_6347_1_1100 p ec83087_6347_1_340 ec83087_6347_1_427 (nat_lit 2) (ec83087_6347_1_1096 p ec83087_6347_1_110 ec83087_6347_1_340 (ec83087_6347_1_704 p) (ec83087_6347_1_1250 p)))) (ec83087_6347_1_1086 p ec83087_6347_1_159 (ec83087_6347_1_393 p) (ec83087_6347_1_881 p) (ec83087_6347_1_1246 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_6347_1_47 ec83087_6347_1_199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.add ec83087_6347_1_782 ec83087_6347_1_438) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1084 p ec83087_6347_1_199 ec83087_6347_1_47 ec83087_6347_1_782 ec83087_6347_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_6347_1_1080 p) ec83087_6347_1_91 ec83087_6347_1_42 ec83087_6347_1_497 ec83087_6347_1_504 (ec83087_6347_1_1089 p ec83087_6347_1_45 ec83087_6347_1_464 (nat_lit 10) (ec83087_6347_1_1082 p ec83087_6347_1_95 ec83087_6347_1_45 ec83087_6347_1_668 (ec83087_6347_1_1255 p))) (ec83087_6347_1_1082 p ec83087_6347_1_178 ec83087_6347_1_42 ec83087_6347_1_773 (ec83087_6347_1_1249 p))) (ec83087_6347_1_1081 p ec83087_6347_1_55 ec83087_6347_1_47 ec83087_6347_1_582 (ec83087_6347_1_1260 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.add ec83087_6347_1_782 ec83087_6347_1_438) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1327 p ec83087_6347_1_233

omit fit hP hm hL in
private theorem ec83087_6347_1_1329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (ec83087_6347_1_394 p) ec83087_6347_1_663 → @Eq Real (ec83087_6347_1_394 p) (ec83087_6347_1_171 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_685 ec83087_6347_1_663) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1214 p (ec83087_6347_1_171 p) (ec83087_6347_1_394 p) ec83087_6347_1_685 ec83087_6347_1_663 (ec83087_6347_1_1311 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1330 :
    @LT.lt Real Real.instLT ec83087_6347_1_144 ec83087_6347_1_86 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec83087_6347_1_179 ec83087_6347_1_643 (Nat.add ec83087_6347_1_535 ec83087_6347_1_898) ec83087_6347_1_144 ec83087_6347_1_86 (Nat.mul (nat_lit 5865) ec83087_6347_1_197) (Nat.mul (nat_lit 256) ec83087_6347_1_265) (ec83087_6347_1_729 ec83087_6347_1_79 ec83087_6347_1_197 (nat_lit 5865) (ec83087_6347_1_718 (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_6347_1_1109)) (ec83087_6347_1_728 ec83087_6347_1_47 ec83087_6347_1_265 (nat_lit 256) (ec83087_6347_1_719 ec83087_6347_1_27 ec83087_6347_1_47 ec83087_6347_1_207 ec83087_6347_1_1056)) (nat_lit 499) ((by decide +kernel)) ec83087_6347_1_1308

omit fit hP hm hL in
private theorem ec83087_6347_1_1331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_6347_1_394 p))) (Nat.mul (nat_lit 65536) ec83087_6347_1_664) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1209 p (ec83087_6347_1_394 p) ec83087_6347_1_664 (nat_lit 65536) (ec83087_6347_1_1315 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) ec83087_6347_1_204 (ec83087_6347_1_986 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1205 p ec83087_6347_1_204 (ec83087_6347_1_342 p) (ec83087_6347_1_986 p) (ec83087_6347_1_1316 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (ec83087_6347_1_342 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_529 ec83087_6347_1_204) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1202 p ec83087_6347_1_204 (ec83087_6347_1_342 p) (ec83087_6347_1_986 p) (ec83087_6347_1_1316 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6347_1_342 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_529 ec83087_6347_1_204) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1203 p ec83087_6347_1_204 (ec83087_6347_1_342 p) (ec83087_6347_1_986 p) (ec83087_6347_1_1316 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.mul (Nat.succ (nat_lit 49)) ec83087_6347_1_961) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1200 p ec83087_6347_1_961 Bool.false (nat_lit 49) (ec83087_6347_1_1320 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6347_1_530 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_489 ec83087_6347_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1188 p ec83087_6347_1_125 (ec83087_6347_1_530 p) (ec83087_6347_1_823 p) (ec83087_6347_1_1323 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) ec83087_6347_1_125 (ec83087_6347_1_823 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1192 p ec83087_6347_1_125 (ec83087_6347_1_530 p) (ec83087_6347_1_823 p) (ec83087_6347_1_1323 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) (ec83087_6347_1_530 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_489 ec83087_6347_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1191 p ec83087_6347_1_125 (ec83087_6347_1_530 p) (ec83087_6347_1_823 p) (ec83087_6347_1_1323 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6347_1_402 p) (ec83087_6347_1_355 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_573 ec83087_6347_1_543) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1166 p (ec83087_6347_1_355 p) (ec83087_6347_1_402 p) ec83087_6347_1_573 ec83087_6347_1_543 (ec83087_6347_1_1159 p ec83087_6347_1_198 (ec83087_6347_1_355 p) (ec83087_6347_1_972 p) (ec83087_6347_1_1279 p)) (ec83087_6347_1_1157 p ec83087_6347_1_158 (ec83087_6347_1_402 p) (ec83087_6347_1_877 p) (ec83087_6347_1_1283 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.mul (Nat.succ (nat_lit 953599)) ec83087_6347_1_900) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1094 p ec83087_6347_1_900 Bool.false (nat_lit 953599) (ec83087_6347_1_1328 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_573 ec83087_6347_1_543) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1339 p (ec83087_6347_1_384 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_358 p) ec83087_6347_1_132) (Nat.add ec83087_6347_1_632 ec83087_6347_1_505) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1165 p (ec83087_6347_1_358 p) ec83087_6347_1_132 ec83087_6347_1_632 ec83087_6347_1_505 (ec83087_6347_1_1157 p ec83087_6347_1_297 (ec83087_6347_1_358 p) (ec83087_6347_1_1052 p) (ec83087_6347_1_1251 p)) (ec83087_6347_1_1298 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) (Nat.add ec83087_6347_1_831 ec83087_6347_1_771) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1102 p ec83087_6347_1_831 ec83087_6347_1_771 Bool.false Bool.false (ec83087_6347_1_1103 p ec83087_6347_1_824 Bool.false (nat_lit 9830399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_6347_1_1088 p) (ec83087_6347_1_393 p) (ec83087_6347_1_160 p) ec83087_6347_1_463 ec83087_6347_1_599 (ec83087_6347_1_1096 p ec83087_6347_1_159 (ec83087_6347_1_393 p) (ec83087_6347_1_881 p) (ec83087_6347_1_1246 p)) (ec83087_6347_1_1099 p (ec83087_6347_1_108 p) ec83087_6347_1_586 (nat_lit 2) (ec83087_6347_1_1086 p ec83087_6347_1_304 (ec83087_6347_1_108 p) (ec83087_6347_1_1054 p) (ec83087_6347_1_1091 p))) (ec83087_6347_1_296 p))) (ec83087_6347_1_1103 p ec83087_6347_1_742 Bool.false (nat_lit 98303999999) (ec83087_6347_1_1101 p (ec83087_6347_1_402 p) (ec83087_6347_1_103 p) ec83087_6347_1_480 ec83087_6347_1_400 (ec83087_6347_1_1096 p ec83087_6347_1_228 (ec83087_6347_1_402 p) (ec83087_6347_1_970 p) (ec83087_6347_1_1243 p)) (ec83087_6347_1_1086 p ec83087_6347_1_50 (ec83087_6347_1_103 p) (ec83087_6347_1_606 p) (ec83087_6347_1_1259 p)) (ec83087_6347_1_734 p)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_891 ec83087_6347_1_894) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1131 p ec83087_6347_1_891 ec83087_6347_1_894 Bool.false Bool.false (ec83087_6347_1_1129 p ec83087_6347_1_887 Bool.false (nat_lit 499) (ec83087_6347_1_1132 p (ec83087_6347_1_358 p) (ec83087_6347_1_417 p) ec83087_6347_1_637 ec83087_6347_1_618 (ec83087_6347_1_1124 p ec83087_6347_1_328 (ec83087_6347_1_358 p) (ec83087_6347_1_1074 p) (ec83087_6347_1_1228 p)) (ec83087_6347_1_1128 p ec83087_6347_1_310 (ec83087_6347_1_417 p) (ec83087_6347_1_1050 p) (ec83087_6347_1_1238 p)) (ec83087_6347_1_385 p))) (ec83087_6347_1_1129 p ec83087_6347_1_885 Bool.false (nat_lit 49) (ec83087_6347_1_1132 p (ec83087_6347_1_89 p) (ec83087_6347_1_342 p) ec83087_6347_1_658 ec83087_6347_1_579 (ec83087_6347_1_1136 p (ec83087_6347_1_43 p) ec83087_6347_1_646 (nat_lit 20) (ec83087_6347_1_1124 p ec83087_6347_1_350 (ec83087_6347_1_43 p) (ec83087_6347_1_1111 p) (ec83087_6347_1_1126 p))) (ec83087_6347_1_1128 p ec83087_6347_1_244 (ec83087_6347_1_342 p) (ec83087_6347_1_1004 p) (ec83087_6347_1_1258 p)) (ec83087_6347_1_270 p)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) ec83087_6347_1_755 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.add ec83087_6347_1_904 ec83087_6347_1_755) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1093 p ec83087_6347_1_904 ec83087_6347_1_755 Bool.false Bool.false (ec83087_6347_1_1340 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.mul (Nat.succ (nat_lit 257698037759999999)) ec83087_6347_1_839) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1162 p ec83087_6347_1_839 Bool.false (nat_lit 257698037759999999) (ec83087_6347_1_1341 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6347_1_342 p)) (ec83087_6347_1_391 ec83087_6347_1_244) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (Nat.add (Nat.add ec83087_6347_1_1121 ec83087_6347_1_1178) (Nat.mul (Nat.succ n) (Nat.add (ec83087_6347_1_391 ec83087_6347_1_244) (Nat.add ec83087_6347_1_514 ec83087_6347_1_525))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p)) (Nat.add ec83087_6347_1_1121 ec83087_6347_1_1178) Bool.true → @LT.lt Real Real.instLT (ec83087_6347_1_647 p) (ec83087_6347_1_342 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p) (Nat.add ec83087_6347_1_1121 ec83087_6347_1_1178) (ec83087_6347_1_647 p) (ec83087_6347_1_342 p) (Nat.add ec83087_6347_1_514 ec83087_6347_1_525) (ec83087_6347_1_391 ec83087_6347_1_244) (ec83087_6347_1_1317 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) (ec83087_6347_1_411 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_489 ec83087_6347_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1191 p ec83087_6347_1_52 (ec83087_6347_1_411 p) ec83087_6347_1_580 (ec83087_6347_1_1337 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) ec83087_6347_1_52 ec83087_6347_1_580 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1192 p ec83087_6347_1_52 (ec83087_6347_1_411 p) ec83087_6347_1_580 (ec83087_6347_1_1337 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6347_1_411 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_489 ec83087_6347_1_52) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1188 p ec83087_6347_1_52 (ec83087_6347_1_411 p) ec83087_6347_1_580 (ec83087_6347_1_1337 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (ec83087_6347_1_490 p) ec83087_6347_1_909 → @LT.lt Real Real.instLT (ec83087_6347_1_425 p) (ec83087_6347_1_490 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_682 ec83087_6347_1_909) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1211 p (ec83087_6347_1_425 p) (ec83087_6347_1_490 p) ec83087_6347_1_682 ec83087_6347_1_909 (ec83087_6347_1_1331 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6347_1_357 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_529 ec83087_6347_1_162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1203 p ec83087_6347_1_162 (ec83087_6347_1_357 p) (ec83087_6347_1_929 p) (ec83087_6347_1_1332 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) ec83087_6347_1_162 (ec83087_6347_1_929 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1205 p ec83087_6347_1_162 (ec83087_6347_1_357 p) (ec83087_6347_1_929 p) (ec83087_6347_1_1332 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (ec83087_6347_1_357 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_529 ec83087_6347_1_162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1202 p ec83087_6347_1_162 (ec83087_6347_1_357 p) (ec83087_6347_1_929 p) (ec83087_6347_1_1332 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) ec83087_6347_1_1062 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) (Nat.add ec83087_6347_1_989 ec83087_6347_1_1062) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1102 p ec83087_6347_1_989 ec83087_6347_1_1062 Bool.false Bool.true (ec83087_6347_1_1343 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) ec83087_6347_1_378 ec83087_6347_1_575 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_530 p) ec83087_6347_1_378) (Nat.add ec83087_6347_1_604 ec83087_6347_1_575) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1197 p (ec83087_6347_1_530 p) ec83087_6347_1_378 ec83087_6347_1_604 ec83087_6347_1_575 (ec83087_6347_1_1338 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_331 p) ec83087_6347_1_378) ec83087_6347_1_866 → @LE.le Real Real.instLE (ec83087_6347_1_342 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_331 p) ec83087_6347_1_378) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_645 ec83087_6347_1_866) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1213 p (ec83087_6347_1_342 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_331 p) ec83087_6347_1_378) ec83087_6347_1_645 ec83087_6347_1_866 (ec83087_6347_1_1334 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) (Nat.add ec83087_6347_1_862 ec83087_6347_1_695) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1102 p ec83087_6347_1_862 ec83087_6347_1_695 Bool.false Bool.false (ec83087_6347_1_1103 p ec83087_6347_1_845 Bool.false (nat_lit 65535) (ec83087_6347_1_1098 p (ec83087_6347_1_171 p) (ec83087_6347_1_394 p) ec83087_6347_1_598 ec83087_6347_1_556 (ec83087_6347_1_1100 p (ec83087_6347_1_108 p) ec83087_6347_1_568 (nat_lit 300) (ec83087_6347_1_1096 p ec83087_6347_1_304 (ec83087_6347_1_108 p) (ec83087_6347_1_1054 p) (ec83087_6347_1_1091 p))) (ec83087_6347_1_1086 p ec83087_6347_1_283 (ec83087_6347_1_394 p) (ec83087_6347_1_1031 p) (ec83087_6347_1_1224 p)) (ec83087_6347_1_295 p))) (ec83087_6347_1_1103 p ec83087_6347_1_670 Bool.false (nat_lit 9830399) (ec83087_6347_1_1098 p (ec83087_6347_1_185 p) (ec83087_6347_1_390 p) ec83087_6347_1_433 ec83087_6347_1_341 (ec83087_6347_1_1100 p (ec83087_6347_1_103 p) ec83087_6347_1_418 (nat_lit 10000) (ec83087_6347_1_1096 p ec83087_6347_1_50 (ec83087_6347_1_103 p) (ec83087_6347_1_606 p) (ec83087_6347_1_1259 p))) (ec83087_6347_1_1086 p (nat_lit 1) (ec83087_6347_1_390 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7253554917613988073122156249088)) (ec83087_6347_1_1267 p)) (ec83087_6347_1_294 p)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_127 p) (ec83087_6347_1_353 p)) (Nat.add ec83087_6347_1_735 ec83087_6347_1_672) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1197 p (ec83087_6347_1_127 p) (ec83087_6347_1_353 p) ec83087_6347_1_735 ec83087_6347_1_672 (ec83087_6347_1_1191 p ec83087_6347_1_412 (ec83087_6347_1_127 p) (ec83087_6347_1_1171 p) (ec83087_6347_1_1252 p)) (ec83087_6347_1_1191 p ec83087_6347_1_303 (ec83087_6347_1_353 p) (ec83087_6347_1_1059 p) (ec83087_6347_1_1294 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (ec83087_6347_1_163 p (ec83087_6347_1_353 p)) ec83087_6347_1_947 → @Eq Real (ec83087_6347_1_530 p) (ec83087_6347_1_163 p (ec83087_6347_1_353 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_592 ec83087_6347_1_947) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1196 p (ec83087_6347_1_530 p) (ec83087_6347_1_163 p (ec83087_6347_1_353 p)) ec83087_6347_1_592 ec83087_6347_1_947 (ec83087_6347_1_1336 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) ec83087_6347_1_937 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_965 ec83087_6347_1_937) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1199 p ec83087_6347_1_965 ec83087_6347_1_937 Bool.false Bool.false (ec83087_6347_1_1335 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1362 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6347_1_841 (Nat.add ec83087_6347_1_210 ec83087_6347_1_267) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_6347_1_841 ec83087_6347_1_144 ec83087_6347_1_86 ec83087_6347_1_210 ec83087_6347_1_267 (ec83087_6347_1_848 ec83087_6347_1_79 ec83087_6347_1_172 (nat_lit 5865) (ec83087_6347_1_843 (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_6347_1_1107)) (ec83087_6347_1_846 ec83087_6347_1_47 ec83087_6347_1_192 (nat_lit 256) (ec83087_6347_1_842 ec83087_6347_1_10 ec83087_6347_1_47 ec83087_6347_1_215 ec83087_6347_1_1040)) ec83087_6347_1_1330

omit fit hP hm hL in
private theorem ec83087_6347_1_1363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6347_1_382 ec83087_6347_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_522 ec83087_6347_1_470) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1130 p ec83087_6347_1_382 ec83087_6347_1_139 ec83087_6347_1_522 ec83087_6347_1_470 (ec83087_6347_1_1136 p ec83087_6347_1_340 ec83087_6347_1_493 (nat_lit 100) (ec83087_6347_1_1124 p ec83087_6347_1_121 ec83087_6347_1_340 (ec83087_6347_1_705 p) (ec83087_6347_1_1278 p))) (ec83087_6347_1_1154 p (nat_lit 70) (ec83087_6347_1_1288 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_522 ec83087_6347_1_470) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1363 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

omit fit hP hm hL in
private theorem ec83087_6347_1_1365 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6347_1_841 ec83087_6347_1_447 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6347_1_841 (Nat.add ec83087_6347_1_395 ec83087_6347_1_447) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_6347_1_841 ec83087_6347_1_395 ec83087_6347_1_447 Bool.true Bool.false ec83087_6347_1_1362

omit fit hP hm hL in
private theorem ec83087_6347_1_1366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) ec83087_6347_1_1022 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_850 ec83087_6347_1_1022) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1161 p ec83087_6347_1_850 ec83087_6347_1_1022 Bool.false Bool.false (ec83087_6347_1_1346 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6347_1_390 p) (ec83087_6347_1_185 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_494 ec83087_6347_1_404) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1132 p (ec83087_6347_1_185 p) (ec83087_6347_1_390 p) ec83087_6347_1_494 ec83087_6347_1_404 (ec83087_6347_1_1136 p (ec83087_6347_1_103 p) ec83087_6347_1_469 (nat_lit 10000) (ec83087_6347_1_1124 p ec83087_6347_1_74 (ec83087_6347_1_103 p) (ec83087_6347_1_607 p) (ec83087_6347_1_1281 p))) (ec83087_6347_1_1128 p (nat_lit 1) (ec83087_6347_1_390 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24178516392292583498055811080800)) (ec83087_6347_1_1289 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_494 ec83087_6347_1_404) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1367 p (ec83087_6347_1_294 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) ec83087_6347_1_340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_489 ec83087_6347_1_4) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1191 p ec83087_6347_1_4 ec83087_6347_1_340 ec83087_6347_1_206 (ec83087_6347_1_1349 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6347_1_340) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_489 ec83087_6347_1_4) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1188 p ec83087_6347_1_4 ec83087_6347_1_340 ec83087_6347_1_206 (ec83087_6347_1_1349 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) ec83087_6347_1_4 ec83087_6347_1_206 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1192 p ec83087_6347_1_4 ec83087_6347_1_340 ec83087_6347_1_206 (ec83087_6347_1_1349 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec83087_6347_1_357 p))) (Nat.mul (nat_lit 256) ec83087_6347_1_635) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1209 p (ec83087_6347_1_357 p) ec83087_6347_1_635 (nat_lit 256) (ec83087_6347_1_1352 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (ec83087_6347_1_357 p) ec83087_6347_1_627 → @Eq Real (ec83087_6347_1_411 p) (ec83087_6347_1_357 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_561 ec83087_6347_1_627) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1196 p (ec83087_6347_1_411 p) (ec83087_6347_1_357 p) ec83087_6347_1_561 ec83087_6347_1_627 (ec83087_6347_1_1350 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6347_1_411 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_529 ec83087_6347_1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1203 p ec83087_6347_1_98 (ec83087_6347_1_411 p) (ec83087_6347_1_795 p) (ec83087_6347_1_1353 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) ec83087_6347_1_98 (ec83087_6347_1_795 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1205 p ec83087_6347_1_98 (ec83087_6347_1_411 p) (ec83087_6347_1_795 p) (ec83087_6347_1_1353 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (ec83087_6347_1_411 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_529 ec83087_6347_1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1202 p ec83087_6347_1_98 (ec83087_6347_1_411 p) (ec83087_6347_1_795 p) (ec83087_6347_1_1353 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_6347_1_402 p) (ec83087_6347_1_103 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_544 ec83087_6347_1_486) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1167 p (ec83087_6347_1_402 p) (ec83087_6347_1_103 p) ec83087_6347_1_544 ec83087_6347_1_486 (ec83087_6347_1_1159 p ec83087_6347_1_158 (ec83087_6347_1_402 p) (ec83087_6347_1_877 p) (ec83087_6347_1_1283 p)) (ec83087_6347_1_1157 p ec83087_6347_1_67 (ec83087_6347_1_103 p) (ec83087_6347_1_611 p) (ec83087_6347_1_1292 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_544 ec83087_6347_1_486) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1377 p (ec83087_6347_1_734 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6347_1_342 p) (ec83087_6347_1_89 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_790 ec83087_6347_1_638) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1194 p (ec83087_6347_1_89 p) (ec83087_6347_1_342 p) ec83087_6347_1_790 ec83087_6347_1_638 (ec83087_6347_1_1193 p (ec83087_6347_1_43 p) ec83087_6347_1_779 (nat_lit 20) (ec83087_6347_1_1188 p ec83087_6347_1_472 (ec83087_6347_1_43 p) (ec83087_6347_1_1182 p) (ec83087_6347_1_1190 p))) (ec83087_6347_1_1191 p ec83087_6347_1_223 (ec83087_6347_1_342 p) (ec83087_6347_1_994 p) (ec83087_6347_1_1303 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_790 ec83087_6347_1_638) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1379 p (ec83087_6347_1_270 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.mul (Nat.succ (nat_lit 32767999)) ec83087_6347_1_749) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1129 p ec83087_6347_1_749 Bool.false (nat_lit 32767999) (ec83087_6347_1_1368 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) (Nat.add ec83087_6347_1_753 ec83087_6347_1_449) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1102 p ec83087_6347_1_753 ec83087_6347_1_449 Bool.true Bool.true (ec83087_6347_1_1103 p ec83087_6347_1_716 Bool.true (nat_lit 196607) (ec83087_6347_1_1104 p ec83087_6347_1_130 ec83087_6347_1_382 ec83087_6347_1_415 ec83087_6347_1_467 (ec83087_6347_1_1110 p (nat_lit 69) (ec83087_6347_1_1266 p)) (ec83087_6347_1_1099 p ec83087_6347_1_340 ec83087_6347_1_442 (nat_lit 100) (ec83087_6347_1_1086 p ec83087_6347_1_110 ec83087_6347_1_340 (ec83087_6347_1_704 p) (ec83087_6347_1_1250 p))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec83087_6347_1_1103 p ec83087_6347_1_420 Bool.true (nat_lit 1813388729403497017985566965759) (ec83087_6347_1_1104 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6347_1_79 (nat_lit 0) ec83087_6347_1_375 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_6347_1_1088 p)) (ec83087_6347_1_1268 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

omit fit hP hm hL in
private theorem ec83087_6347_1_1383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.add ec83087_6347_1_815 ec83087_6347_1_448) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1093 p ec83087_6347_1_815 ec83087_6347_1_448 Bool.false Bool.true (ec83087_6347_1_1094 p ec83087_6347_1_804 Bool.false (nat_lit 37249) (ec83087_6347_1_1095 p ec83087_6347_1_381 ec83087_6347_1_81 ec83087_6347_1_431 ec83087_6347_1_569 (ec83087_6347_1_1089 p ec83087_6347_1_340 ec83087_6347_1_398 (nat_lit 594) (ec83087_6347_1_1272 p)) (ec83087_6347_1_1090 p ec83087_6347_1_44 ec83087_6347_1_542 (nat_lit 256) (ec83087_6347_1_1081 p ec83087_6347_1_241 ec83087_6347_1_44 (ec83087_6347_1_960 p) (ec83087_6347_1_1240 p))) ec83087_6347_1_238)) (ec83087_6347_1_1094 p ec83087_6347_1_406 Bool.true (nat_lit 21829460) (ec83087_6347_1_1085 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6347_1_79 (nat_lit 0) ec83087_6347_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_6347_1_1080 p)) (ec83087_6347_1_1081 p (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 305564644)) (ec83087_6347_1_1271 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

omit fit hP hm hL in
private theorem ec83087_6347_1_1384 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_6347_1_841 (Nat.add ec83087_6347_1_395 ec83087_6347_1_447) (Bool.or Bool.true Bool.false) :=
  ec83087_6347_1_1365 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_6347_1_841 ec83087_6347_1_419 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_6347_1_841 ec83087_6347_1_47 ec83087_6347_1_587 ec83087_6347_1_220 ec83087_6347_1_253 (ec83087_6347_1_843 ec83087_6347_1_10 ec83087_6347_1_47 ec83087_6347_1_215 ec83087_6347_1_1040) (ec83087_6347_1_842 ec83087_6347_1_63 ec83087_6347_1_587 ec83087_6347_1_336 ec83087_6347_1_844) ec83087_6347_1_828))

omit fit hP hm hL in
private theorem ec83087_6347_1_1385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_355 p) ec83087_6347_1_132) (Nat.add ec83087_6347_1_571 ec83087_6347_1_505) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1165 p (ec83087_6347_1_355 p) ec83087_6347_1_132 ec83087_6347_1_571 ec83087_6347_1_505 (ec83087_6347_1_1284 p) (ec83087_6347_1_1298 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6347_1_131 (ec83087_6347_1_355 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_503 ec83087_6347_1_571) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1163 p ec83087_6347_1_131 (ec83087_6347_1_355 p) ec83087_6347_1_503 ec83087_6347_1_571 (ec83087_6347_1_1160 p ec83087_6347_1_79 ec83087_6347_1_473 (nat_lit 18446744073709551616) (ec83087_6347_1_1159 p ec83087_6347_1_39 ec83087_6347_1_79 (ec83087_6347_1_453 p) (ec83087_6347_1_1293 p))) (ec83087_6347_1_1284 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6347_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_489 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1188 p (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14507109835375550098833486652800)) (ec83087_6347_1_1371 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) ec83087_6347_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_489 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1191 p (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14507109835375550098833486652800)) (ec83087_6347_1_1371 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6347_1_402 p) (ec83087_6347_1_355 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_697 ec83087_6347_1_684) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1194 p (ec83087_6347_1_355 p) (ec83087_6347_1_402 p) ec83087_6347_1_697 ec83087_6347_1_684 (ec83087_6347_1_1188 p ec83087_6347_1_349 (ec83087_6347_1_355 p) (ec83087_6347_1_1115 p) (ec83087_6347_1_1280 p)) (ec83087_6347_1_1191 p ec83087_6347_1_321 (ec83087_6347_1_402 p) (ec83087_6347_1_1092 p) (ec83087_6347_1_1287 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_697 ec83087_6347_1_684) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1389 p (ec83087_6347_1_384 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_6347_1_340) (Nat.mul (nat_lit 2) ec83087_6347_1_546) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1195 p ec83087_6347_1_340 ec83087_6347_1_546 (nat_lit 2) (ec83087_6347_1_1369 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_6347_1_340)) (Nat.mul (nat_lit 100) ec83087_6347_1_539) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1193 p ec83087_6347_1_340 ec83087_6347_1_539 (nat_lit 100) (ec83087_6347_1_1370 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.mul (Nat.succ (nat_lit 257698037759999999)) ec83087_6347_1_807) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1162 p ec83087_6347_1_807 Bool.false (nat_lit 257698037759999999) (ec83087_6347_1_1378 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (ec83087_6347_1_331 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_529 ec83087_6347_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1202 p ec83087_6347_1_53 (ec83087_6347_1_331 p) ec83087_6347_1_581 (ec83087_6347_1_1375 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) ec83087_6347_1_53 ec83087_6347_1_581 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1205 p ec83087_6347_1_53 (ec83087_6347_1_331 p) ec83087_6347_1_581 (ec83087_6347_1_1375 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_6347_1_331 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_529 ec83087_6347_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1203 p ec83087_6347_1_53 (ec83087_6347_1_331 p) ec83087_6347_1_581 (ec83087_6347_1_1375 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (ec83087_6347_1_357 p) ec83087_6347_1_633 → @Eq Real (ec83087_6347_1_411 p) (ec83087_6347_1_357 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_617 ec83087_6347_1_633) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1212 p (ec83087_6347_1_411 p) (ec83087_6347_1_357 p) ec83087_6347_1_617 ec83087_6347_1_633 (ec83087_6347_1_1374 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_6347_1_342 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_108 p) ec83087_6347_1_378) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_601 ec83087_6347_1_883) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1167 p (ec83087_6347_1_342 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_108 p) ec83087_6347_1_378) ec83087_6347_1_601 ec83087_6347_1_883 (ec83087_6347_1_1159 p ec83087_6347_1_269 (ec83087_6347_1_342 p) (ec83087_6347_1_1007 p) (ec83087_6347_1_1274 p)) (ec83087_6347_1_1165 p (ec83087_6347_1_108 p) ec83087_6347_1_378 ec83087_6347_1_678 ec83087_6347_1_545 (ec83087_6347_1_1157 p ec83087_6347_1_366 (ec83087_6347_1_108 p) (ec83087_6347_1_1118 p) (ec83087_6347_1_1158 p)) (ec83087_6347_1_1164 p ec83087_6347_1_340 ec83087_6347_1_524 (nat_lit 2) (ec83087_6347_1_1157 p ec83087_6347_1_113 ec83087_6347_1_340 (ec83087_6347_1_706 p) (ec83087_6347_1_1286 p))))

omit fit hP hm hL in
private theorem ec83087_6347_1_1399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6347_1_644 p) (ec83087_6347_1_688 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) (Nat.add ec83087_6347_1_401 ec83087_6347_1_616) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1146 p (ec83087_6347_1_644 p) (ec83087_6347_1_688 p) ec83087_6347_1_401 ec83087_6347_1_616 (ec83087_6347_1_1143 p ec83087_6347_1_107 (ec83087_6347_1_644 p) (ec83087_6347_1_832 p) (ec83087_6347_1_1257 p)) (ec83087_6347_1_1148 p (ec83087_6347_1_312 p) (ec83087_6347_1_508 p) ec83087_6347_1_330 ec83087_6347_1_345 (ec83087_6347_1_1140 p (nat_lit 1) (ec83087_6347_1_312 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 128)) (ec83087_6347_1_1277 p)) (ec83087_6347_1_1140 p ec83087_6347_1_18 (ec83087_6347_1_508 p) (ec83087_6347_1_362 p) (ec83087_6347_1_1270 p)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) ec83087_6347_1_1003 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_769 ec83087_6347_1_1003) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1131 p ec83087_6347_1_769 ec83087_6347_1_1003 Bool.false Bool.false (ec83087_6347_1_1381 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) ec83087_6347_1_1033 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) (Nat.add ec83087_6347_1_889 ec83087_6347_1_1033) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1102 p ec83087_6347_1_889 ec83087_6347_1_1033 Bool.true Bool.false (ec83087_6347_1_1382 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.mul (Nat.succ (nat_lit 49)) ec83087_6347_1_948) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1200 p ec83087_6347_1_948 Bool.false (nat_lit 49) (ec83087_6347_1_1380 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) ec83087_6347_1_1048 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.add ec83087_6347_1_919 ec83087_6347_1_1048) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1093 p ec83087_6347_1_919 ec83087_6347_1_1048 Bool.true Bool.true (ec83087_6347_1_1383 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec83087_6347_1_79)) (Nat.mul (nat_lit 18446744073709551616) ec83087_6347_1_515) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1193 p ec83087_6347_1_79 ec83087_6347_1_515 (nat_lit 18446744073709551616) (ec83087_6347_1_1387 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_6347_1_79) (Nat.mul (nat_lit 1048576) ec83087_6347_1_516) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1216 p (nat_lit 1048576) (ec83087_6347_1_1388 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec83087_6347_1_79) (Nat.mul (nat_lit 70) ec83087_6347_1_516) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1216 p (nat_lit 70) (ec83087_6347_1_1388 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.mul (Nat.succ (nat_lit 196607999999)) ec83087_6347_1_942) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1200 p ec83087_6347_1_942 Bool.false (nat_lit 196607999999) (ec83087_6347_1_1390 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6347_1_402 p) (ec83087_6347_1_355 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_739 ec83087_6347_1_715) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1214 p (ec83087_6347_1_355 p) (ec83087_6347_1_402 p) ec83087_6347_1_739 ec83087_6347_1_715 (ec83087_6347_1_1203 p ec83087_6347_1_364 (ec83087_6347_1_355 p) (ec83087_6347_1_1119 p) (ec83087_6347_1_1282 p)) (ec83087_6347_1_1202 p ec83087_6347_1_351 (ec83087_6347_1_402 p) (ec83087_6347_1_1106 p) (ec83087_6347_1_1290 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) ec83087_6347_1_139 ec83087_6347_1_540 → @LT.lt Real Real.instLT ec83087_6347_1_382 ec83087_6347_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_585 ec83087_6347_1_540) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1198 p ec83087_6347_1_382 ec83087_6347_1_139 ec83087_6347_1_585 ec83087_6347_1_540 (ec83087_6347_1_1392 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_739 ec83087_6347_1_715) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1408 p (ec83087_6347_1_384 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) (Nat.add ec83087_6347_1_401 ec83087_6347_1_616) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1399 p (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_q842 (ec83087_6347_1_75 p) (ec83087_6347_1_499 p) (ec83087_6347_1_77 p (ec83087_6347_1_318 p)) (ec83087_6347_1_644 p) (ec83087_6347_1_688 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec83087_6347_1_644 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add_q842 (ec83087_6347_1_75 p) (ec83087_6347_1_56 p) (ec83087_6347_1_318 p) (ec83087_6347_1_312 p) (ec83087_6347_1_508 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec83087_6347_1_312 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec83087_6347_1_508 p))) (ec83087_6347_1_83 p (ec83087_6347_1_318 p)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6347_1_340) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_529 ec83087_6347_1_34) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1203 p ec83087_6347_1_34 ec83087_6347_1_340 ec83087_6347_1_213 (ec83087_6347_1_1395 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) ec83087_6347_1_34 ec83087_6347_1_213 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1205 p ec83087_6347_1_34 ec83087_6347_1_340 ec83087_6347_1_213 (ec83087_6347_1_1395 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) ec83087_6347_1_340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_529 ec83087_6347_1_34) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1202 p ec83087_6347_1_34 ec83087_6347_1_340 ec83087_6347_1_213 (ec83087_6347_1_1395 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) ec83087_6347_1_378 ec83087_6347_1_596 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_331 p) ec83087_6347_1_378) (Nat.add ec83087_6347_1_595 ec83087_6347_1_596) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1208 p (ec83087_6347_1_331 p) ec83087_6347_1_378 ec83087_6347_1_595 ec83087_6347_1_596 (ec83087_6347_1_1394 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1416 :
    @LT.lt Real Real.instLT ec83087_6347_1_144 ec83087_6347_1_605 :=
  ec83087_6347_1_167 ec83087_6347_1_802 ec83087_6347_1_712 ec83087_6347_1_144 ec83087_6347_1_605 ec83087_6347_1_208 ec83087_6347_1_275 (ec83087_6347_1_846 ec83087_6347_1_79 ec83087_6347_1_175 (nat_lit 5865) (ec83087_6347_1_842 (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_6347_1_1107)) (ec83087_6347_1_848 ec83087_6347_1_587 ec83087_6347_1_246 (nat_lit 256) (ec83087_6347_1_843 ec83087_6347_1_63 ec83087_6347_1_587 ec83087_6347_1_336 ec83087_6347_1_844)) (nat_lit 0) ((by decide +kernel)) ec83087_6347_1_1384

omit fit hP hm hL in
private theorem ec83087_6347_1_1417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (ec83087_6347_1_163 p (ec83087_6347_1_108 p)) ec83087_6347_1_955 → @Eq Real (ec83087_6347_1_331 p) (ec83087_6347_1_163 p (ec83087_6347_1_108 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_602 ec83087_6347_1_955) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1212 p (ec83087_6347_1_331 p) (ec83087_6347_1_163 p (ec83087_6347_1_108 p)) ec83087_6347_1_602 ec83087_6347_1_955 (ec83087_6347_1_1396 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6347_1_79 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add (nat_lit 0) ec83087_6347_1_516) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1198 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6347_1_79 (nat_lit 0) ec83087_6347_1_516 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_6347_1_1189 p)) (ec83087_6347_1_1388 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add (nat_lit 0) ec83087_6347_1_516) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1418 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

omit fit hP hm hL in
private theorem ec83087_6347_1_1420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) (Nat.mul (Nat.succ (nat_lit 3)) ec83087_6347_1_808) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1144 p ec83087_6347_1_808 Bool.false (nat_lit 3) (ec83087_6347_1_1411 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_127 p) (ec83087_6347_1_108 p)) (Nat.add ec83087_6347_1_775 ec83087_6347_1_676) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1208 p (ec83087_6347_1_127 p) (ec83087_6347_1_108 p) ec83087_6347_1_775 ec83087_6347_1_676 (ec83087_6347_1_1202 p ec83087_6347_1_430 (ec83087_6347_1_127 p) (ec83087_6347_1_1173 p) (ec83087_6347_1_1254 p)) (ec83087_6347_1_1202 p ec83087_6347_1_282 (ec83087_6347_1_108 p) (ec83087_6347_1_1035 p) (ec83087_6347_1_1302 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) ec83087_6347_1_925 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_953 ec83087_6347_1_925) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1199 p ec83087_6347_1_953 ec83087_6347_1_925 Bool.false Bool.false (ec83087_6347_1_1402 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6347_1_342 p) (ec83087_6347_1_89 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_809 ec83087_6347_1_655) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1214 p (ec83087_6347_1_89 p) (ec83087_6347_1_342 p) ec83087_6347_1_809 ec83087_6347_1_655 (ec83087_6347_1_1209 p (ec83087_6347_1_43 p) ec83087_6347_1_800 (nat_lit 20) (ec83087_6347_1_1203 p ec83087_6347_1_487 (ec83087_6347_1_43 p) (ec83087_6347_1_1183 p) (ec83087_6347_1_1204 p))) (ec83087_6347_1_1333 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (ec83087_6347_1_355 p) ec83087_6347_1_700 → @LT.lt Real Real.instLT ec83087_6347_1_131 (ec83087_6347_1_355 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_554 ec83087_6347_1_700) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1198 p ec83087_6347_1_131 (ec83087_6347_1_355 p) ec83087_6347_1_554 ec83087_6347_1_700 (ec83087_6347_1_1404 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_809 ec83087_6347_1_655) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1423 p (ec83087_6347_1_270 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6347_1_382 ec83087_6347_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_538 ec83087_6347_1_491) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1163 p ec83087_6347_1_382 ec83087_6347_1_139 ec83087_6347_1_538 ec83087_6347_1_491 (ec83087_6347_1_1160 p ec83087_6347_1_340 ec83087_6347_1_527 (nat_lit 100) (ec83087_6347_1_1159 p ec83087_6347_1_113 ec83087_6347_1_340 (ec83087_6347_1_706 p) (ec83087_6347_1_1286 p))) (ec83087_6347_1_1172 p (nat_lit 70) (ec83087_6347_1_1296 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_538 ec83087_6347_1_491) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1426 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

omit fit hP hm hL in
private theorem ec83087_6347_1_1428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_6347_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_6347_1_529 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1203 p (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19014759003417774111976607749228462080)) (ec83087_6347_1_1413 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) ec83087_6347_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_6347_1_529 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1202 p (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19014759003417774111976607749228462080)) (ec83087_6347_1_1413 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.mul (Nat.succ (nat_lit 257698037759999999)) ec83087_6347_1_958) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1207 p ec83087_6347_1_958 Bool.false (nat_lit 257698037759999999) (ec83087_6347_1_1410 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_6347_1_340)) (Nat.mul (nat_lit 100) ec83087_6347_1_562) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1209 p ec83087_6347_1_340 ec83087_6347_1_562 (nat_lit 100) (ec83087_6347_1_1412 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_6347_1_340) (Nat.mul (nat_lit 2) ec83087_6347_1_563) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1215 p ec83087_6347_1_340 ec83087_6347_1_563 (nat_lit 2) (ec83087_6347_1_1414 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) ec83087_6347_1_793 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) (Nat.add ec83087_6347_1_829 ec83087_6347_1_793) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1149 p ec83087_6347_1_829 ec83087_6347_1_793 Bool.false Bool.true (ec83087_6347_1_1420 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.mul (Nat.succ (nat_lit 3626777458843887524118213427129)) ec83087_6347_1_547) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1200 p ec83087_6347_1_547 Bool.true (nat_lit 3626777458843887524118213427129) (ec83087_6347_1_1419 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6347_1_390 p) (ec83087_6347_1_185 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_517 ec83087_6347_1_445) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1166 p (ec83087_6347_1_185 p) (ec83087_6347_1_390 p) ec83087_6347_1_517 ec83087_6347_1_445 (ec83087_6347_1_1160 p (ec83087_6347_1_103 p) ec83087_6347_1_482 (nat_lit 10000) (ec83087_6347_1_1159 p ec83087_6347_1_67 (ec83087_6347_1_103 p) (ec83087_6347_1_611 p) (ec83087_6347_1_1292 p))) (ec83087_6347_1_1157 p (nat_lit 1) (ec83087_6347_1_390 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19014759003423440951756051323170324480)) (ec83087_6347_1_1297 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_517 ec83087_6347_1_445) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1435 p (ec83087_6347_1_294 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.mul (Nat.succ (nat_lit 393215)) ec83087_6347_1_811) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1162 p ec83087_6347_1_811 Bool.true (nat_lit 393215) (ec83087_6347_1_1427 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec83087_6347_1_959) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1207 p ec83087_6347_1_959 Bool.false (nat_lit 19660799) (ec83087_6347_1_1425 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_6347_1_79) (Nat.mul (nat_lit 1048576) ec83087_6347_1_548) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1220 p (nat_lit 1048576) (ec83087_6347_1_1429 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec83087_6347_1_79) (Nat.mul (nat_lit 70) ec83087_6347_1_548) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1220 p (nat_lit 70) (ec83087_6347_1_1429 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec83087_6347_1_79)) (Nat.mul (nat_lit 18446744073709551616) ec83087_6347_1_537) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1209 p ec83087_6347_1_79 ec83087_6347_1_537 (nat_lit 18446744073709551616) (ec83087_6347_1_1428 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_859 p) (Nat.add ec83087_6347_1_210 ec83087_6347_1_267) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6347_1_859 p) ec83087_6347_1_144 ec83087_6347_1_605 ec83087_6347_1_210 ec83087_6347_1_267 (ec83087_6347_1_863 p ec83087_6347_1_79 ec83087_6347_1_172 (nat_lit 5865) (ec83087_6347_1_853 p (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_6347_1_1120 p))) (ec83087_6347_1_860 p ec83087_6347_1_587 ec83087_6347_1_192 (nat_lit 256) (ec83087_6347_1_856 p ec83087_6347_1_10 ec83087_6347_1_587 ec83087_6347_1_215 (ec83087_6347_1_1045 p))) ec83087_6347_1_1416

omit fit hP hm hL in
private theorem ec83087_6347_1_1443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) ec83087_6347_1_139 ec83087_6347_1_560 → @LT.lt Real Real.instLT ec83087_6347_1_382 ec83087_6347_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_593 ec83087_6347_1_560) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1211 p ec83087_6347_1_382 ec83087_6347_1_139 ec83087_6347_1_593 ec83087_6347_1_560 (ec83087_6347_1_1431 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (Nat.add (Nat.add ec83087_6347_1_1121 ec83087_6347_1_1178) (Nat.mul (Nat.succ n) (Nat.add (ec83087_6347_1_391 ec83087_6347_1_244) (Nat.add ec83087_6347_1_514 ec83087_6347_1_525))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p)) (Nat.add ec83087_6347_1_1121 ec83087_6347_1_1178) Bool.true → @LT.lt Real Real.instLT (ec83087_6347_1_647 p) (ec83087_6347_1_342 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1347 p (ec83087_6347_1_1124 p ec83087_6347_1_244 (ec83087_6347_1_342 p) (ec83087_6347_1_1004 p) (ec83087_6347_1_1258 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (Nat.add (Nat.add ec83087_6347_1_1121 ec83087_6347_1_1178) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (ec83087_6347_1_391 ec83087_6347_1_244) (Nat.add ec83087_6347_1_514 ec83087_6347_1_525))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p)) (Nat.add ec83087_6347_1_1121 ec83087_6347_1_1178) Bool.true → @LT.lt Real Real.instLT (ec83087_6347_1_647 p) (ec83087_6347_1_342 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1444 p (nat_lit 49)

omit fit hP hm hL in
private theorem ec83087_6347_1_1446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_859 p) ec83087_6347_1_447 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_859 p) (Nat.add ec83087_6347_1_395 ec83087_6347_1_447) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6347_1_859 p) ec83087_6347_1_395 ec83087_6347_1_447 Bool.true Bool.false (ec83087_6347_1_1442 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178516392292583498055811080800) ec83087_6347_1_369 (ec83087_6347_1_1117 p)) (Nat.add ec83087_6347_1_1121 ec83087_6347_1_1178) Bool.true → @LT.lt Real Real.instLT (ec83087_6347_1_647 p) (ec83087_6347_1_342 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1445 p ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_6347_1_1448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) ec83087_6347_1_982 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_963 ec83087_6347_1_982) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1210 p ec83087_6347_1_963 ec83087_6347_1_982 Bool.false Bool.false (ec83087_6347_1_1430 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.mul (Nat.succ (nat_lit 25769803775999)) ec83087_6347_1_780) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1162 p ec83087_6347_1_780 Bool.false (nat_lit 25769803775999) (ec83087_6347_1_1436 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_6347_1_421 p) (ec83087_6347_1_495 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_446 ec83087_6347_1_837) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1130 p (ec83087_6347_1_421 p) (ec83087_6347_1_495 p) ec83087_6347_1_446 ec83087_6347_1_837 (ec83087_6347_1_1136 p (ec83087_6347_1_390 p) ec83087_6347_1_414 (nat_lit 65536) (ec83087_6347_1_1124 p (nat_lit 1) (ec83087_6347_1_390 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24178516392292583498055811080800)) (ec83087_6347_1_1289 p))) (ec83087_6347_1_1134 p (ec83087_6347_1_358 p) ec83087_6347_1_132 ec83087_6347_1_631 ec83087_6347_1_468 (ec83087_6347_1_1128 p ec83087_6347_1_328 (ec83087_6347_1_358 p) (ec83087_6347_1_1074 p) (ec83087_6347_1_1228 p)) (ec83087_6347_1_1154 p (nat_lit 1048576) (ec83087_6347_1_1288 p)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_446 ec83087_6347_1_837) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1450 p (ec83087_6347_1_589 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_6347_1_402 p) (ec83087_6347_1_103 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_723 ec83087_6347_1_696) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1213 p (ec83087_6347_1_402 p) (ec83087_6347_1_103 p) ec83087_6347_1_723 ec83087_6347_1_696 (ec83087_6347_1_1203 p ec83087_6347_1_351 (ec83087_6347_1_402 p) (ec83087_6347_1_1106 p) (ec83087_6347_1_1290 p)) (ec83087_6347_1_1202 p ec83087_6347_1_320 (ec83087_6347_1_103 p) (ec83087_6347_1_1073 p) (ec83087_6347_1_1295 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_6347_1_402 p) (ec83087_6347_1_103 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_683 ec83087_6347_1_659) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1201 p (ec83087_6347_1_402 p) (ec83087_6347_1_103 p) ec83087_6347_1_683 ec83087_6347_1_659 (ec83087_6347_1_1188 p ec83087_6347_1_321 (ec83087_6347_1_402 p) (ec83087_6347_1_1092 p) (ec83087_6347_1_1287 p)) (ec83087_6347_1_1191 p ec83087_6347_1_289 (ec83087_6347_1_103 p) (ec83087_6347_1_1043 p) (ec83087_6347_1_1299 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) ec83087_6347_1_1024 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_588 ec83087_6347_1_1024) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1199 p ec83087_6347_1_588 ec83087_6347_1_1024 Bool.true Bool.true (ec83087_6347_1_1434 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_723 ec83087_6347_1_696) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1452 p (ec83087_6347_1_734 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_683 ec83087_6347_1_659) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1453 p (ec83087_6347_1_734 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6347_1_79 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add (nat_lit 0) ec83087_6347_1_548) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1211 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6347_1_79 (nat_lit 0) ec83087_6347_1_548 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_6347_1_1206 p)) (ec83087_6347_1_1429 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add (nat_lit 0) ec83087_6347_1_548) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1457 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

omit fit hP hm hL in
private theorem ec83087_6347_1_1459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (ec83087_6347_1_355 p) ec83087_6347_1_744 → @LT.lt Real Real.instLT ec83087_6347_1_131 (ec83087_6347_1_355 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_576 ec83087_6347_1_744) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1211 p ec83087_6347_1_131 (ec83087_6347_1_355 p) ec83087_6347_1_576 ec83087_6347_1_744 (ec83087_6347_1_1441 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) ec83087_6347_1_830 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_797 ec83087_6347_1_830) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1161 p ec83087_6347_1_797 ec83087_6347_1_830 Bool.false Bool.false (ec83087_6347_1_1449 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.mul (Nat.succ (nat_lit 499)) ec83087_6347_1_935) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1129 p ec83087_6347_1_935 Bool.true (nat_lit 499) (ec83087_6347_1_1451 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (Nat.add (Nat.add ec83087_6347_1_1218 ec83087_6347_1_1225) (Nat.mul (Nat.succ n) (Nat.add (ec83087_6347_1_510 ec83087_6347_1_157) (Nat.mul (nat_lit 4) ec83087_6347_1_767))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) (Nat.add ec83087_6347_1_1218 ec83087_6347_1_1225) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_6347_1_358 p)) (ec83087_6347_1_357 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p) (Nat.add ec83087_6347_1_1218 ec83087_6347_1_1225) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_6347_1_358 p)) (ec83087_6347_1_357 p) (Nat.mul (nat_lit 4) ec83087_6347_1_767) (ec83087_6347_1_510 ec83087_6347_1_157) (ec83087_6347_1_1195 p (ec83087_6347_1_358 p) ec83087_6347_1_767 (nat_lit 4) (ec83087_6347_1_1253 p)) (ec83087_6347_1_1322 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (Nat.add (Nat.add ec83087_6347_1_1218 ec83087_6347_1_1225) (Nat.mul (Nat.succ (nat_lit 49)) (Nat.add (ec83087_6347_1_510 ec83087_6347_1_157) (Nat.mul (nat_lit 4) ec83087_6347_1_767))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) (Nat.add ec83087_6347_1_1218 ec83087_6347_1_1225) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_6347_1_358 p)) (ec83087_6347_1_357 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1462 p (nat_lit 49)

omit fit hP hm hL in
private theorem ec83087_6347_1_1464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) (Nat.add ec83087_6347_1_1218 ec83087_6347_1_1225) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_6347_1_358 p)) (ec83087_6347_1_357 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1463 p ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_6347_1_1465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098833486652800) ec83087_6347_1_489 (ec83087_6347_1_1185 p)) (Nat.add ec83087_6347_1_1218 ec83087_6347_1_1225) Bool.true → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_6347_1_358 p)) (ec83087_6347_1_357 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1464 p Bool.true

omit fit hP hm hL in
private theorem ec83087_6347_1_1466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.mul (Nat.succ (nat_lit 196607999999)) ec83087_6347_1_931) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1200 p ec83087_6347_1_931 Bool.false (nat_lit 196607999999) (ec83087_6347_1_1456 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_6347_1_127 p) (ec83087_6347_1_411 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_747 ec83087_6347_1_584) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1201 p (ec83087_6347_1_127 p) (ec83087_6347_1_411 p) ec83087_6347_1_747 ec83087_6347_1_584 (ec83087_6347_1_1188 p ec83087_6347_1_412 (ec83087_6347_1_127 p) (ec83087_6347_1_1171 p) (ec83087_6347_1_1252 p)) (ec83087_6347_1_1348 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.mul (Nat.succ (nat_lit 257698037759999999)) ec83087_6347_1_952) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1207 p ec83087_6347_1_952 Bool.false (nat_lit 257698037759999999) (ec83087_6347_1_1455 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.mul (Nat.succ (nat_lit 4753689750854443527220619735997349887)) ec83087_6347_1_578) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1207 p ec83087_6347_1_578 Bool.true (nat_lit 4753689750854443527220619735997349887) (ec83087_6347_1_1458 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_747 ec83087_6347_1_584) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) ↦ ec83087_6347_1_1467 p (ec83087_6347_1_1017 p hlen)

omit fit hP hm hL in
private theorem ec83087_6347_1_1471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) ec83087_6347_1_835 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_941 ec83087_6347_1_835) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1131 p ec83087_6347_1_941 ec83087_6347_1_835 Bool.true Bool.true (ec83087_6347_1_1461 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_6347_1_425 p) (ec83087_6347_1_490 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_656 ec83087_6347_1_822) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1163 p (ec83087_6347_1_425 p) (ec83087_6347_1_490 p) ec83087_6347_1_656 ec83087_6347_1_822 (ec83087_6347_1_1160 p (ec83087_6347_1_394 p) ec83087_6347_1_650 (nat_lit 65536) (ec83087_6347_1_1159 p ec83087_6347_1_317 (ec83087_6347_1_394 p) (ec83087_6347_1_1075 p) (ec83087_6347_1_1244 p))) (ec83087_6347_1_1385 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_656 ec83087_6347_1_822) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1472 p (ec83087_6347_1_590 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_892 ec83087_6347_1_902) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1161 p ec83087_6347_1_892 ec83087_6347_1_902 Bool.false Bool.false (ec83087_6347_1_1162 p ec83087_6347_1_884 Bool.false (nat_lit 393215999) (ec83087_6347_1_1166 p (ec83087_6347_1_358 p) (ec83087_6347_1_417 p) ec83087_6347_1_629 ec83087_6347_1_628 (ec83087_6347_1_1159 p ec83087_6347_1_297 (ec83087_6347_1_358 p) (ec83087_6347_1_1052 p) (ec83087_6347_1_1251 p)) (ec83087_6347_1_1157 p ec83087_6347_1_287 (ec83087_6347_1_417 p) (ec83087_6347_1_1030 p) (ec83087_6347_1_1261 p)) (ec83087_6347_1_385 p))) (ec83087_6347_1_1162 p ec83087_6347_1_897 Bool.false (nat_lit 19660799) (ec83087_6347_1_1166 p (ec83087_6347_1_89 p) (ec83087_6347_1_342 p) ec83087_6347_1_677 ec83087_6347_1_597 (ec83087_6347_1_1160 p (ec83087_6347_1_43 p) ec83087_6347_1_665 (nat_lit 20) (ec83087_6347_1_1159 p ec83087_6347_1_347 (ec83087_6347_1_43 p) (ec83087_6347_1_1112 p) (ec83087_6347_1_1230 p))) (ec83087_6347_1_1157 p ec83087_6347_1_269 (ec83087_6347_1_342 p) (ec83087_6347_1_1007 p) (ec83087_6347_1_1274 p)) (ec83087_6347_1_270 p)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_358 p) ec83087_6347_1_132) (Nat.add ec83087_6347_1_767 ec83087_6347_1_553) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1197 p (ec83087_6347_1_358 p) ec83087_6347_1_132 ec83087_6347_1_767 ec83087_6347_1_553 (ec83087_6347_1_1253 p) (ec83087_6347_1_1405 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) ec83087_6347_1_868 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_612 ec83087_6347_1_868) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1210 p ec83087_6347_1_612 ec83087_6347_1_868 Bool.true Bool.true (ec83087_6347_1_1469 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.mul (Nat.succ (nat_lit 49)) ec83087_6347_1_907) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) ↦ ec83087_6347_1_1200 p ec83087_6347_1_907 Bool.false (nat_lit 49) (ec83087_6347_1_1470 p hlen)

omit fit hP hm hL in
private theorem ec83087_6347_1_1478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) ec83087_6347_1_983 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_956 ec83087_6347_1_983) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1210 p ec83087_6347_1_956 ec83087_6347_1_983 Bool.false Bool.false (ec83087_6347_1_1468 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) (Nat.add ec83087_6347_1_814 ec83087_6347_1_987) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1102 p ec83087_6347_1_814 ec83087_6347_1_987 Bool.false Bool.false (ec83087_6347_1_1103 p ec83087_6347_1_801 Bool.false (nat_lit 98303999999) (ec83087_6347_1_1098 p (ec83087_6347_1_355 p) (ec83087_6347_1_402 p) ec83087_6347_1_523 ec83087_6347_1_485 (ec83087_6347_1_1096 p ec83087_6347_1_240 (ec83087_6347_1_355 p) (ec83087_6347_1_1009 p) (ec83087_6347_1_1232 p)) (ec83087_6347_1_1086 p ec83087_6347_1_228 (ec83087_6347_1_402 p) (ec83087_6347_1_970 p) (ec83087_6347_1_1243 p)) (ec83087_6347_1_384 p))) (ec83087_6347_1_1358 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_6347_1_127 p) (ec83087_6347_1_411 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_774 ec83087_6347_1_621) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1213 p (ec83087_6347_1_127 p) (ec83087_6347_1_411 p) ec83087_6347_1_774 ec83087_6347_1_621 (ec83087_6347_1_1203 p ec83087_6347_1_430 (ec83087_6347_1_127 p) (ec83087_6347_1_1173 p) (ec83087_6347_1_1254 p)) (ec83087_6347_1_1376 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_774 ec83087_6347_1_621) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) ↦ ec83087_6347_1_1480 p (ec83087_6347_1_1017 p hlen)

omit fit hP hm hL in
private theorem ec83087_6347_1_1482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_859 p) (Nat.add ec83087_6347_1_395 ec83087_6347_1_447) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1446 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_6347_1_859 p) ec83087_6347_1_419 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6347_1_859 p) ec83087_6347_1_587 (ec83087_6347_1_108 p) ec83087_6347_1_220 ec83087_6347_1_253 (ec83087_6347_1_853 p ec83087_6347_1_10 ec83087_6347_1_587 ec83087_6347_1_215 (ec83087_6347_1_1045 p)) (ec83087_6347_1_856 p ec83087_6347_1_63 (ec83087_6347_1_108 p) ec83087_6347_1_709 (ec83087_6347_1_855 p)) (ec83087_6347_1_1234 p)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_880 ec83087_6347_1_816) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1131 p ec83087_6347_1_880 ec83087_6347_1_816 Bool.false Bool.false (ec83087_6347_1_1129 p ec83087_6347_1_871 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_6347_1_1127 p) (ec83087_6347_1_353 p) (ec83087_6347_1_88 p) ec83087_6347_1_526 ec83087_6347_1_661 (ec83087_6347_1_1124 p ec83087_6347_1_173 (ec83087_6347_1_353 p) (ec83087_6347_1_879 p) (ec83087_6347_1_1276 p)) (ec83087_6347_1_1135 p (ec83087_6347_1_43 p) ec83087_6347_1_649 (nat_lit 10) (ec83087_6347_1_1227 p)) (ec83087_6347_1_271 p))) (ec83087_6347_1_1313 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6347_1_390 p) (ec83087_6347_1_185 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_722 ec83087_6347_1_691) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1214 p (ec83087_6347_1_185 p) (ec83087_6347_1_390 p) ec83087_6347_1_722 ec83087_6347_1_691 (ec83087_6347_1_1209 p (ec83087_6347_1_103 p) ec83087_6347_1_701 (nat_lit 10000) (ec83087_6347_1_1203 p ec83087_6347_1_320 (ec83087_6347_1_103 p) (ec83087_6347_1_1073 p) (ec83087_6347_1_1295 p))) (ec83087_6347_1_1202 p ec83087_6347_1_302 (ec83087_6347_1_390 p) (ec83087_6347_1_1049 p) (ec83087_6347_1_1300 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_722 ec83087_6347_1_691) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1484 p (ec83087_6347_1_294 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.add ec83087_6347_1_727 ec83087_6347_1_1014) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1306 p (ec83087_6347_1_1093 p ec83087_6347_1_888 ec83087_6347_1_867 Bool.false Bool.false (ec83087_6347_1_1094 p ec83087_6347_1_875 Bool.false (nat_lit 3199) (ec83087_6347_1_1084 p (ec83087_6347_1_171 p) (ec83087_6347_1_394 p) ec83087_6347_1_636 ec83087_6347_1_600 (ec83087_6347_1_1089 p (ec83087_6347_1_108 p) ec83087_6347_1_626 (nat_lit 300) (ec83087_6347_1_1082 p ec83087_6347_1_325 (ec83087_6347_1_108 p) (ec83087_6347_1_1051 p) (ec83087_6347_1_1079 p))) (ec83087_6347_1_1081 p ec83087_6347_1_308 (ec83087_6347_1_394 p) (ec83087_6347_1_1026 p) (ec83087_6347_1_1223 p)) (ec83087_6347_1_295 p))) (ec83087_6347_1_1094 p ec83087_6347_1_858 Bool.false (nat_lit 3199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_6347_1_1080 p) (ec83087_6347_1_393 p) (ec83087_6347_1_160 p) ec83087_6347_1_513 ec83087_6347_1_634 (ec83087_6347_1_1082 p ec83087_6347_1_200 (ec83087_6347_1_393 p) ec83087_6347_1_851 (ec83087_6347_1_1245 p)) (ec83087_6347_1_1090 p (ec83087_6347_1_108 p) ec83087_6347_1_619 (nat_lit 2) (ec83087_6347_1_1222 p)) (ec83087_6347_1_296 p))))

omit fit hP hm hL in
private theorem ec83087_6347_1_1487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) (Nat.add ec83087_6347_1_926 ec83087_6347_1_878) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1149 p ec83087_6347_1_926 ec83087_6347_1_878 Bool.false Bool.false (ec83087_6347_1_1144 p ec83087_6347_1_910 Bool.false (nat_lit 3) (ec83087_6347_1_1146 p (ec83087_6347_1_873 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_730 p) (ec83087_6347_1_318 p)) ec83087_6347_1_459 ec83087_6347_1_799 (ec83087_6347_1_1143 p ec83087_6347_1_231 (ec83087_6347_1_873 p) (ec83087_6347_1_1006 p) (ec83087_6347_1_1241 p)) (ec83087_6347_1_1148 p (ec83087_6347_1_730 p) (ec83087_6347_1_318 p) ec83087_6347_1_481 ec83087_6347_1_528 (ec83087_6347_1_1140 p ec83087_6347_1_252 (ec83087_6347_1_730 p) (ec83087_6347_1_1063 p) (ec83087_6347_1_1229 p)) (ec83087_6347_1_1140 p ec83087_6347_1_284 (ec83087_6347_1_318 p) (ec83087_6347_1_1113 p) (ec83087_6347_1_1142 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec83087_6347_1_730 p) (ec83087_6347_1_318 p)))) (ec83087_6347_1_1325 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec83087_6347_1_939) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) ↦ ec83087_6347_1_1207 p ec83087_6347_1_939 Bool.false (nat_lit 19660799) (ec83087_6347_1_1481 p hlen)

omit fit hP hm hL in
private theorem ec83087_6347_1_1489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6347_1_390 p) (ec83087_6347_1_185 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_679 ec83087_6347_1_654) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1194 p (ec83087_6347_1_185 p) (ec83087_6347_1_390 p) ec83087_6347_1_679 ec83087_6347_1_654 (ec83087_6347_1_1193 p (ec83087_6347_1_103 p) ec83087_6347_1_657 (nat_lit 10000) (ec83087_6347_1_1188 p ec83087_6347_1_289 (ec83087_6347_1_103 p) (ec83087_6347_1_1043 p) (ec83087_6347_1_1299 p))) (ec83087_6347_1_1191 p ec83087_6347_1_249 (ec83087_6347_1_390 p) (ec83087_6347_1_1021 p) (ec83087_6347_1_1301 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_679 ec83087_6347_1_654) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1489 p (ec83087_6347_1_294 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6347_1_144 (ec83087_6347_1_155 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_167 (ec83087_6347_1_812 p) ec83087_6347_1_712 ec83087_6347_1_144 (ec83087_6347_1_155 p) ec83087_6347_1_208 ec83087_6347_1_275 (ec83087_6347_1_860 p ec83087_6347_1_79 ec83087_6347_1_175 (nat_lit 5865) (ec83087_6347_1_856 p (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_6347_1_1120 p))) (ec83087_6347_1_863 p (ec83087_6347_1_108 p) ec83087_6347_1_246 (nat_lit 256) (ec83087_6347_1_853 p ec83087_6347_1_63 (ec83087_6347_1_108 p) ec83087_6347_1_709 (ec83087_6347_1_855 p))) (nat_lit 0) ((by decide +kernel)) (ec83087_6347_1_1482 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.mul (Nat.succ (nat_lit 25769803775999)) ec83087_6347_1_946) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1207 p ec83087_6347_1_946 Bool.false (nat_lit 25769803775999) (ec83087_6347_1_1485 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_358 p) ec83087_6347_1_132) (Nat.add ec83087_6347_1_787 ec83087_6347_1_565) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1208 p (ec83087_6347_1_358 p) ec83087_6347_1_132 ec83087_6347_1_787 ec83087_6347_1_565 (ec83087_6347_1_1202 p ec83087_6347_1_455 (ec83087_6347_1_358 p) (ec83087_6347_1_1176 p) (ec83087_6347_1_1239 p)) (ec83087_6347_1_1439 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec83087_6347_1_905) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1200 p ec83087_6347_1_905 Bool.false (nat_lit 19660799) (ec83087_6347_1_1490 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_506 ec83087_6347_1_788) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1131 p ec83087_6347_1_506 ec83087_6347_1_788 Bool.true Bool.true (ec83087_6347_1_1129 p ec83087_6347_1_465 Bool.true (nat_lit 6044629098073145873530355711929) (ec83087_6347_1_1130 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6347_1_79 (nat_lit 0) ec83087_6347_1_426 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_6347_1_1127 p)) (ec83087_6347_1_1288 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec83087_6347_1_1364 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_786 p) (Nat.add ec83087_6347_1_221 ec83087_6347_1_276) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6347_1_786 p) ec83087_6347_1_144 (ec83087_6347_1_155 p) ec83087_6347_1_221 ec83087_6347_1_276 (ec83087_6347_1_794 p ec83087_6347_1_79 ec83087_6347_1_186 (nat_lit 5865) (ec83087_6347_1_785 p (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec83087_6347_1_1078 p))) (ec83087_6347_1_798 p (ec83087_6347_1_108 p) ec83087_6347_1_258 (nat_lit 256) (ec83087_6347_1_789 p ec83087_6347_1_65 (ec83087_6347_1_108 p) (ec83087_6347_1_608 p) (ec83087_6347_1_784 p))) (ec83087_6347_1_1491 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.add ec83087_6347_1_904 ec83087_6347_1_755) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1345 p (ec83087_6347_1_1094 p ec83087_6347_1_724 Bool.false (nat_lit 9535999) (ec83087_6347_1_1084 p ec83087_6347_1_340 ec83087_6347_1_45 ec83087_6347_1_398 ec83087_6347_1_462 (ec83087_6347_1_1272 p) (ec83087_6347_1_1081 p ec83087_6347_1_95 ec83087_6347_1_45 ec83087_6347_1_668 (ec83087_6347_1_1255 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_786 p) (Nat.mul (Nat.succ (nat_lit 299)) ec83087_6347_1_435) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_796 p ec83087_6347_1_435 Bool.true (nat_lit 299) (ec83087_6347_1_1496 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_6347_1_421 p) (ec83087_6347_1_495 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_475 ec83087_6347_1_847) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1163 p (ec83087_6347_1_421 p) (ec83087_6347_1_495 p) ec83087_6347_1_475 ec83087_6347_1_847 (ec83087_6347_1_1160 p (ec83087_6347_1_390 p) ec83087_6347_1_429 (nat_lit 65536) (ec83087_6347_1_1159 p (nat_lit 1) (ec83087_6347_1_390 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19014759003423440951756051323170324480)) (ec83087_6347_1_1297 p))) (ec83087_6347_1_1342 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_475 ec83087_6347_1_847) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1499 p (ec83087_6347_1_589 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_786 p) ec83087_6347_1_479 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_786 p) (Nat.add ec83087_6347_1_477 ec83087_6347_1_479) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6347_1_786 p) ec83087_6347_1_477 ec83087_6347_1_479 Bool.true Bool.false (ec83087_6347_1_1498 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6347_1_131 (ec83087_6347_1_355 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_554 ec83087_6347_1_700) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1424 p (ec83087_6347_1_1191 p ec83087_6347_1_349 (ec83087_6347_1_355 p) (ec83087_6347_1_1115 p) (ec83087_6347_1_1280 p))

omit fit hP hm hL in
private theorem ec83087_6347_1_1503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) ec83087_6347_1_1066 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_914 ec83087_6347_1_1066) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1131 p ec83087_6347_1_914 ec83087_6347_1_1066 Bool.true Bool.false (ec83087_6347_1_1495 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_861 ec83087_6347_1_1019) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1131 p ec83087_6347_1_861 ec83087_6347_1_1019 Bool.false Bool.false (ec83087_6347_1_1129 p ec83087_6347_1_849 Bool.false (nat_lit 327679999999) (ec83087_6347_1_1132 p (ec83087_6347_1_355 p) (ec83087_6347_1_402 p) ec83087_6347_1_591 ec83087_6347_1_541 (ec83087_6347_1_1124 p ec83087_6347_1_290 (ec83087_6347_1_355 p) (ec83087_6347_1_1028 p) (ec83087_6347_1_1247 p)) (ec83087_6347_1_1128 p ec83087_6347_1_205 (ec83087_6347_1_402 p) (ec83087_6347_1_966 p) (ec83087_6347_1_1264 p)) (ec83087_6347_1_384 p))) (ec83087_6347_1_1344 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.mul (Nat.succ (nat_lit 393215999)) ec83087_6347_1_944) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1162 p ec83087_6347_1_944 Bool.true (nat_lit 393215999) (ec83087_6347_1_1500 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_786 p) (Nat.add ec83087_6347_1_477 ec83087_6347_1_479) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1501 p (ec83087_6347_1_796 p ec83087_6347_1_444 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_6347_1_786 p) (ec83087_6347_1_171 p) (ec83087_6347_1_394 p) ec83087_6347_1_274 ec83087_6347_1_191 (ec83087_6347_1_794 p (ec83087_6347_1_108 p) ec83087_6347_1_268 (nat_lit 300) (ec83087_6347_1_785 p ec83087_6347_1_65 (ec83087_6347_1_108 p) (ec83087_6347_1_608 p) (ec83087_6347_1_784 p))) (ec83087_6347_1_789 p ec83087_6347_1_28 (ec83087_6347_1_394 p) ec83087_6347_1_218 (ec83087_6347_1_1020 p)) (ec83087_6347_1_295 p)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) ec83087_6347_1_833 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_949 ec83087_6347_1_833) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1161 p ec83087_6347_1_949 ec83087_6347_1_833 Bool.true Bool.true (ec83087_6347_1_1505 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (Nat.add (Nat.add ec83087_6347_1_1221 ec83087_6347_1_1226) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec83087_6347_1_635) ec83087_6347_1_744)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (Nat.add ec83087_6347_1_1221 ec83087_6347_1_1226) s → @LE.le Real Real.instLE (ec83087_6347_1_355 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec83087_6347_1_357 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p) (Nat.add ec83087_6347_1_1221 ec83087_6347_1_1226) (ec83087_6347_1_355 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec83087_6347_1_357 p)) ec83087_6347_1_744 (Nat.mul (nat_lit 256) ec83087_6347_1_635) (ec83087_6347_1_1291 p) (ec83087_6347_1_1372 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (Nat.add (Nat.add ec83087_6347_1_1221 ec83087_6347_1_1226) (Nat.mul (Nat.succ (nat_lit 76799)) (Nat.add (Nat.mul (nat_lit 256) ec83087_6347_1_635) ec83087_6347_1_744)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (Nat.add ec83087_6347_1_1221 ec83087_6347_1_1226) s → @LE.le Real Real.instLE (ec83087_6347_1_355 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec83087_6347_1_357 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1508 p (nat_lit 76799)

omit fit hP hm hL in
private theorem ec83087_6347_1_1510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (Nat.add ec83087_6347_1_1221 ec83087_6347_1_1226) s → @LE.le Real Real.instLE (ec83087_6347_1_355 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec83087_6347_1_357 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1509 p ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_6347_1_1511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19014759003417774111976607749228462080) ec83087_6347_1_529 (ec83087_6347_1_1187 p)) (Nat.add ec83087_6347_1_1221 ec83087_6347_1_1226) Bool.true → @LE.le Real Real.instLE (ec83087_6347_1_355 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec83087_6347_1_357 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1510 p Bool.true

omit fit hP hm hL in
private theorem ec83087_6347_1_1512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6347_1_394 p) (ec83087_6347_1_171 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_685 ec83087_6347_1_663) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1329 p (ec83087_6347_1_1314 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_685 ec83087_6347_1_663) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1512 p (ec83087_6347_1_295 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6347_1_126 (ec83087_6347_1_424 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec83087_6347_1_117 (ec83087_6347_1_707 p) (Nat.add ec83087_6347_1_477 ec83087_6347_1_479) ec83087_6347_1_126 (ec83087_6347_1_424 p) (Nat.mul (nat_lit 439875) ec83087_6347_1_170) (Nat.mul (nat_lit 64) ec83087_6347_1_230) (ec83087_6347_1_798 p ec83087_6347_1_79 ec83087_6347_1_170 (nat_lit 439875) (ec83087_6347_1_789 p (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec83087_6347_1_1078 p))) (ec83087_6347_1_794 p (ec83087_6347_1_394 p) ec83087_6347_1_230 (nat_lit 64) (ec83087_6347_1_785 p ec83087_6347_1_28 (ec83087_6347_1_394 p) ec83087_6347_1_218 (ec83087_6347_1_1020 p))) (nat_lit 3) ((by decide +kernel)) (ec83087_6347_1_1506 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6347_1_131 (ec83087_6347_1_355 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_576 ec83087_6347_1_744) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1459 p (ec83087_6347_1_1291 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_355 p) ec83087_6347_1_132) (Nat.add ec83087_6347_1_744 ec83087_6347_1_565) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1208 p (ec83087_6347_1_355 p) ec83087_6347_1_132 ec83087_6347_1_744 ec83087_6347_1_565 (ec83087_6347_1_1291 p) (ec83087_6347_1_1439 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec83087_6347_1_930) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1207 p ec83087_6347_1_930 Bool.false (nat_lit 65535) (ec83087_6347_1_1513 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_913 p) (Nat.add ec83087_6347_1_239 ec83087_6347_1_326) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_924 p ec83087_6347_1_126 (ec83087_6347_1_424 p) ec83087_6347_1_239 ec83087_6347_1_326 (ec83087_6347_1_917 p ec83087_6347_1_79 ec83087_6347_1_232 (nat_lit 439875) (ec83087_6347_1_912 p (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec83087_6347_1_1184 p))) (ec83087_6347_1_922 p (ec83087_6347_1_394 p) ec83087_6347_1_300 (nat_lit 64) (ec83087_6347_1_915 p ec83087_6347_1_97 (ec83087_6347_1_394 p) ec83087_6347_1_694 (ec83087_6347_1_916 p))) (ec83087_6347_1_1514 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) ec83087_6347_1_954 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_938 ec83087_6347_1_954) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1210 p ec83087_6347_1_938 ec83087_6347_1_954 Bool.false Bool.false (ec83087_6347_1_1517 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_913 p) (Nat.mul (Nat.succ (nat_lit 9)) ec83087_6347_1_512) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_923 p ec83087_6347_1_512 Bool.true (nat_lit 9) (ec83087_6347_1_1518 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6347_1_411 p) (ec83087_6347_1_357 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_561 ec83087_6347_1_627) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1373 p (ec83087_6347_1_1321 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_913 p) ec83087_6347_1_293 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_913 p) (Nat.add ec83087_6347_1_558 ec83087_6347_1_293) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_918 p ec83087_6347_1_558 ec83087_6347_1_293 Bool.true Bool.true (ec83087_6347_1_1520 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_561 ec83087_6347_1_627) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1521 p (ec83087_6347_1_387 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_533 ec83087_6347_1_827) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1161 p ec83087_6347_1_533 ec83087_6347_1_827 Bool.true Bool.true (ec83087_6347_1_1162 p ec83087_6347_1_483 Bool.true (nat_lit 4753689750855860237165480629561458687) (ec83087_6347_1_1163 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6347_1_79 (nat_lit 0) ec83087_6347_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_6347_1_1156 p)) (ec83087_6347_1_1296 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec83087_6347_1_1437 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.mul (Nat.succ (nat_lit 49)) ec83087_6347_1_865) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1200 p ec83087_6347_1_865 Bool.false (nat_lit 49) (ec83087_6347_1_1523 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6347_1_530 p) (ec83087_6347_1_163 p (ec83087_6347_1_353 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_592 ec83087_6347_1_947) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1360 p (ec83087_6347_1_1359 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_913 p) (Nat.add ec83087_6347_1_558 ec83087_6347_1_293) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1522 p (ec83087_6347_1_923 p ec83087_6347_1_262 Bool.true (nat_lit 4370077) (ec83087_6347_1_924 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6347_1_79 (nat_lit 0) ec83087_6347_1_224 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_6347_1_913 p)) (ec83087_6347_1_1219 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

omit fit hP hm hL in
private theorem ec83087_6347_1_1528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_901 ec83087_6347_1_967) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1161 p ec83087_6347_1_901 ec83087_6347_1_967 Bool.false Bool.true (ec83087_6347_1_1162 p ec83087_6347_1_896 Bool.false (nat_lit 393215999) (ec83087_6347_1_1167 p (ec83087_6347_1_417 p) (ec83087_6347_1_43 p) ec83087_6347_1_624 ec83087_6347_1_662 (ec83087_6347_1_1159 p ec83087_6347_1_287 (ec83087_6347_1_417 p) (ec83087_6347_1_1030 p) (ec83087_6347_1_1261 p)) (ec83087_6347_1_1157 p ec83087_6347_1_347 (ec83087_6347_1_43 p) (ec83087_6347_1_1112 p) (ec83087_6347_1_1230 p)) (ec83087_6347_1_708 p))) (ec83087_6347_1_1473 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_963 ec83087_6347_1_982) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1448 p (ec83087_6347_1_1207 p ec83087_6347_1_976 Bool.false (nat_lit 393215999) (ec83087_6347_1_1214 p (ec83087_6347_1_358 p) (ec83087_6347_1_417 p) ec83087_6347_1_792 ec83087_6347_1_764 (ec83087_6347_1_1203 p ec83087_6347_1_455 (ec83087_6347_1_358 p) (ec83087_6347_1_1176 p) (ec83087_6347_1_1239 p)) (ec83087_6347_1_1202 p ec83087_6347_1_408 (ec83087_6347_1_417 p) (ec83087_6347_1_1153 p) (ec83087_6347_1_1275 p)) (ec83087_6347_1_385 p)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_530 p) ec83087_6347_1_378) (Nat.add ec83087_6347_1_604 ec83087_6347_1_575) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1356 p (ec83087_6347_1_1391 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) ec83087_6347_1_1023 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_1039 ec83087_6347_1_1023) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1161 p ec83087_6347_1_1039 ec83087_6347_1_1023 Bool.true Bool.true (ec83087_6347_1_1528 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6347_1_411 p) (ec83087_6347_1_357 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_617 ec83087_6347_1_633) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1397 p (ec83087_6347_1_1354 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_617 ec83087_6347_1_633) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1532 p (ec83087_6347_1_387 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_956 ec83087_6347_1_983) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1478 p (ec83087_6347_1_1207 p ec83087_6347_1_978 Bool.false (nat_lit 393215999) (ec83087_6347_1_1213 p (ec83087_6347_1_417 p) (ec83087_6347_1_43 p) ec83087_6347_1_760 ec83087_6347_1_805 (ec83087_6347_1_1203 p ec83087_6347_1_408 (ec83087_6347_1_417 p) (ec83087_6347_1_1153 p) (ec83087_6347_1_1275 p)) (ec83087_6347_1_1202 p ec83087_6347_1_487 (ec83087_6347_1_43 p) (ec83087_6347_1_1183 p) (ec83087_6347_1_1204 p)) (ec83087_6347_1_708 p)))

omit fit hP hm hL in
private theorem ec83087_6347_1_1535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.mul (Nat.succ (nat_lit 19660799)) ec83087_6347_1_886) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1207 p ec83087_6347_1_886 Bool.false (nat_lit 19660799) (ec83087_6347_1_1533 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.add ec83087_6347_1_817 ec83087_6347_1_1001) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1093 p ec83087_6347_1_817 ec83087_6347_1_1001 Bool.false Bool.false (ec83087_6347_1_1094 p ec83087_6347_1_806 Bool.false (nat_lit 953599) (ec83087_6347_1_1084 p ec83087_6347_1_47 ec83087_6347_1_587 ec83087_6347_1_428 ec83087_6347_1_566 (ec83087_6347_1_1082 p ec83087_6347_1_55 ec83087_6347_1_47 ec83087_6347_1_582 (ec83087_6347_1_1260 p)) (ec83087_6347_1_1081 p ec83087_6347_1_288 ec83087_6347_1_587 (ec83087_6347_1_988 p) (ec83087_6347_1_1231 p)) ec83087_6347_1_828)) (ec83087_6347_1_1497 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) ec83087_6347_1_964 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_893 ec83087_6347_1_964) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1210 p ec83087_6347_1_893 ec83087_6347_1_964 Bool.false Bool.false (ec83087_6347_1_1535 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) ec83087_6347_1_1108 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_1058 ec83087_6347_1_1108) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1210 p ec83087_6347_1_1058 ec83087_6347_1_1108 Bool.false Bool.true (ec83087_6347_1_1534 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) ec83087_6347_1_1069 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.add ec83087_6347_1_1047 ec83087_6347_1_1069) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1093 p ec83087_6347_1_1047 ec83087_6347_1_1069 Bool.false Bool.false (ec83087_6347_1_1536 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6347_1_382 ec83087_6347_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_585 ec83087_6347_1_540) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1409 p (ec83087_6347_1_1406 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_585 ec83087_6347_1_540) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1540 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

omit fit hP hm hL in
private theorem ec83087_6347_1_1542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_6347_1_421 p) (ec83087_6347_1_495 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_660 ec83087_6347_1_908) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1318 p (ec83087_6347_1_1475 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_660 ec83087_6347_1_908) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1542 p (ec83087_6347_1_589 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_913 p) (Nat.add ec83087_6347_1_702 ec83087_6347_1_703) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_918 p ec83087_6347_1_702 ec83087_6347_1_703 Bool.true Bool.true (ec83087_6347_1_918 p ec83087_6347_1_314 ec83087_6347_1_536 Bool.false Bool.true (ec83087_6347_1_923 p ec83087_6347_1_280 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6347_1_913 p) ec83087_6347_1_133 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_6347_1_257 (nat_lit 0) (ec83087_6347_1_912 p ec83087_6347_1_37 ec83087_6347_1_133 ec83087_6347_1_203 (ec83087_6347_1_1170 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_6347_1_913 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec83087_6347_1_133 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (ec83087_6347_1_923 p ec83087_6347_1_498 Bool.true (nat_lit 4095) (ec83087_6347_1_924 p ec83087_6347_1_368 ec83087_6347_1_129 ec83087_6347_1_301 ec83087_6347_1_242 (ec83087_6347_1_917 p ec83087_6347_1_340 ec83087_6347_1_286 (nat_lit 10) (ec83087_6347_1_912 p ec83087_6347_1_54 ec83087_6347_1_340 ec83087_6347_1_388 (ec83087_6347_1_1077 p))) (ec83087_6347_1_922 p ec83087_6347_1_79 ec83087_6347_1_224 (nat_lit 7) (ec83087_6347_1_1219 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec83087_6347_1_69 ec83087_6347_1_564 (Nat.add ec83087_6347_1_194 ec83087_6347_1_154) ec83087_6347_1_368 ec83087_6347_1_129 (Nat.mul (nat_lit 10) ec83087_6347_1_168) (Nat.mul (nat_lit 7) ec83087_6347_1_122) (ec83087_6347_1_653 ec83087_6347_1_340 ec83087_6347_1_168 (nat_lit 10) (ec83087_6347_1_640 ec83087_6347_1_40 ec83087_6347_1_340 ec83087_6347_1_211 ec83087_6347_1_639)) (ec83087_6347_1_651 ec83087_6347_1_79 ec83087_6347_1_122 (nat_lit 7) (ec83087_6347_1_642 (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_6347_1_975)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_6347_1_641 ec83087_6347_1_382 ec83087_6347_1_139 ec83087_6347_1_194 ec83087_6347_1_154 (ec83087_6347_1_651 ec83087_6347_1_340 ec83087_6347_1_149 (nat_lit 100) (ec83087_6347_1_642 ec83087_6347_1_40 ec83087_6347_1_340 ec83087_6347_1_211 ec83087_6347_1_639)) (ec83087_6347_1_653 ec83087_6347_1_79 ec83087_6347_1_119 (nat_lit 70) (ec83087_6347_1_640 (nat_lit 1) ec83087_6347_1_79 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_6347_1_975)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec83087_6347_1_1527 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) ec83087_6347_1_950 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_838 ec83087_6347_1_950) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1199 p ec83087_6347_1_838 ec83087_6347_1_950 Bool.true Bool.false (ec83087_6347_1_1541 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_6347_1_331 p) (ec83087_6347_1_163 p (ec83087_6347_1_108 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_602 ec83087_6347_1_955) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1417 p (ec83087_6347_1_1421 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_965 ec83087_6347_1_937) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1361 p (ec83087_6347_1_1466 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.mul (Nat.succ (nat_lit 299)) ec83087_6347_1_992) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1200 p ec83087_6347_1_992 Bool.true (nat_lit 299) (ec83087_6347_1_1543 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_6347_1_1206 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_331 p) ec83087_6347_1_378) (Nat.add ec83087_6347_1_595 ec83087_6347_1_596) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1415 p (ec83087_6347_1_1432 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_6347_1_421 p) (ec83087_6347_1_495 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_699 ec83087_6347_1_933) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1312 p (ec83087_6347_1_1493 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_699 ec83087_6347_1_933) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1550 p (ec83087_6347_1_589 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_797 ec83087_6347_1_830) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1460 p (ec83087_6347_1_1393 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_850 ec83087_6347_1_1022) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1366 p (ec83087_6347_1_1474 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) ec83087_6347_1_1071 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_1044 ec83087_6347_1_1071) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1199 p ec83087_6347_1_1044 ec83087_6347_1_1071 Bool.false Bool.true (ec83087_6347_1_1547 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6347_1_507 (ec83087_6347_1_394 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec83087_6347_1_165 (ec83087_6347_1_882 p) (Nat.add ec83087_6347_1_702 ec83087_6347_1_703) ec83087_6347_1_507 (ec83087_6347_1_394 p) (Nat.add ec83087_6347_1_261 ec83087_6347_1_309) (ec83087_6347_1_190 ec83087_6347_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_6347_1_913 p) ec83087_6347_1_133 ec83087_6347_1_376 ec83087_6347_1_261 ec83087_6347_1_309 (ec83087_6347_1_915 p ec83087_6347_1_37 ec83087_6347_1_133 ec83087_6347_1_203 (ec83087_6347_1_1170 p)) (ec83087_6347_1_922 p ec83087_6347_1_340 ec83087_6347_1_278 (nat_lit 64) (ec83087_6347_1_915 p ec83087_6347_1_54 ec83087_6347_1_340 ec83087_6347_1_388 (ec83087_6347_1_1077 p)))) (ec83087_6347_1_912 p ec83087_6347_1_97 (ec83087_6347_1_394 p) ec83087_6347_1_694 (ec83087_6347_1_916 p)) (nat_lit 639) ((by decide +kernel)) (ec83087_6347_1_1544 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.mul (Nat.succ (nat_lit 393215999)) ec83087_6347_1_1008) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1207 p ec83087_6347_1_1008 Bool.true (nat_lit 393215999) (ec83087_6347_1_1551 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6347_1_382 ec83087_6347_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_593 ec83087_6347_1_560) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1443 p (ec83087_6347_1_1440 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_593 ec83087_6347_1_560) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1557 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

omit fit hP hm hL in
private theorem ec83087_6347_1_1559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) (Nat.add ec83087_6347_1_889 ec83087_6347_1_1033) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1401 p (ec83087_6347_1_1479 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.mul (Nat.succ (nat_lit 393215)) ec83087_6347_1_857) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1207 p ec83087_6347_1_857 Bool.true (nat_lit 393215) (ec83087_6347_1_1558 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_769 ec83087_6347_1_1003) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1400 p (ec83087_6347_1_1483 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_6347_1_355 p) ec83087_6347_1_131 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_6347_1_355 p) ec83087_6347_1_131) (ec83087_6347_1_394 p) ec83087_6347_1_507 (ec83087_6347_1_60 (nat_lit 64) (ec83087_6347_1_355 p) ec83087_6347_1_79 (ec83087_6347_1_1235 p)) (ec83087_6347_1_1555 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_6347_1_131 (ec83087_6347_1_355 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec83087_6347_1_355 p) ec83087_6347_1_131 (ec83087_6347_1_1562 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) ec83087_6347_1_1151 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) (Nat.add ec83087_6347_1_1105 ec83087_6347_1_1151) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1102 p ec83087_6347_1_1105 ec83087_6347_1_1151 Bool.true Bool.true (ec83087_6347_1_1559 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.add ec83087_6347_1_919 ec83087_6347_1_1048) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1403 p (ec83087_6347_1_1486 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) ec83087_6347_1_1072 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_1042 ec83087_6347_1_1072) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1131 p ec83087_6347_1_1042 ec83087_6347_1_1072 Bool.false Bool.true (ec83087_6347_1_1561 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) ec83087_6347_1_1177 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1080 p) (Nat.add ec83087_6347_1_1114 ec83087_6347_1_1177) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1093 p ec83087_6347_1_1114 ec83087_6347_1_1177 Bool.true Bool.false (ec83087_6347_1_1565 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_969 ec83087_6347_1_872) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1199 p ec83087_6347_1_969 ec83087_6347_1_872 Bool.false Bool.false (ec83087_6347_1_1200 p ec83087_6347_1_962 Bool.false (nat_lit 499) (ec83087_6347_1_1194 p (ec83087_6347_1_358 p) (ec83087_6347_1_417 p) ec83087_6347_1_762 ec83087_6347_1_725 (ec83087_6347_1_1188 p ec83087_6347_1_434 (ec83087_6347_1_358 p) (ec83087_6347_1_1174 p) (ec83087_6347_1_1237 p)) (ec83087_6347_1_1191 p ec83087_6347_1_372 (ec83087_6347_1_417 p) (ec83087_6347_1_1138 p) (ec83087_6347_1_1269 p)) (ec83087_6347_1_385 p))) (ec83087_6347_1_1525 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_953 ec83087_6347_1_925) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1422 p (ec83087_6347_1_1494 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_6347_1_425 p) (ec83087_6347_1_490 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_682 ec83087_6347_1_909) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1351 p (ec83087_6347_1_1516 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_682 ec83087_6347_1_909) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1570 p (ec83087_6347_1_590 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) ec83087_6347_1_1038 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_1034 ec83087_6347_1_1038) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1199 p ec83087_6347_1_1034 ec83087_6347_1_1038 Bool.false Bool.false (ec83087_6347_1_1568 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) ec83087_6347_1_1010 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_993 ec83087_6347_1_1010) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1210 p ec83087_6347_1_993 ec83087_6347_1_1010 Bool.true Bool.true (ec83087_6347_1_1571 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_932 ec83087_6347_1_991) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1161 p ec83087_6347_1_932 ec83087_6347_1_991 Bool.false Bool.false (ec83087_6347_1_1162 p ec83087_6347_1_920 Bool.false (nat_lit 65535) (ec83087_6347_1_1166 p (ec83087_6347_1_171 p) (ec83087_6347_1_394 p) ec83087_6347_1_690 ec83087_6347_1_648 (ec83087_6347_1_1160 p (ec83087_6347_1_108 p) ec83087_6347_1_674 (nat_lit 300) (ec83087_6347_1_1159 p ec83087_6347_1_366 (ec83087_6347_1_108 p) (ec83087_6347_1_1118 p) (ec83087_6347_1_1158 p))) (ec83087_6347_1_1157 p ec83087_6347_1_317 (ec83087_6347_1_394 p) (ec83087_6347_1_1075 p) (ec83087_6347_1_1244 p)) (ec83087_6347_1_295 p))) (ec83087_6347_1_1552 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_6347_1_342 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_530 p) ec83087_6347_1_378) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_630 ec83087_6347_1_854) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1324 p (ec83087_6347_1_1530 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) ec83087_6347_1_1152 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_1057 ec83087_6347_1_1152) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1161 p ec83087_6347_1_1057 ec83087_6347_1_1152 Bool.false Bool.true (ec83087_6347_1_1574 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_971 ec83087_6347_1_995) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1199 p ec83087_6347_1_971 ec83087_6347_1_995 Bool.false Bool.true (ec83087_6347_1_1200 p ec83087_6347_1_968 Bool.false (nat_lit 499) (ec83087_6347_1_1201 p (ec83087_6347_1_417 p) (ec83087_6347_1_43 p) ec83087_6347_1_717 ec83087_6347_1_778 (ec83087_6347_1_1188 p ec83087_6347_1_372 (ec83087_6347_1_417 p) (ec83087_6347_1_1138 p) (ec83087_6347_1_1269 p)) (ec83087_6347_1_1236 p) (ec83087_6347_1_708 p))) (ec83087_6347_1_1548 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) (Nat.add ec83087_6347_1_416 ec83087_6347_1_520) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1104 p ec83087_6347_1_131 (ec83087_6347_1_355 p) ec83087_6347_1_416 ec83087_6347_1_520 (ec83087_6347_1_1110 p (nat_lit 18446744073709551616) (ec83087_6347_1_1266 p)) (ec83087_6347_1_1242 p) (ec83087_6347_1_1563 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) (Nat.mul (Nat.succ (nat_lit 98303999998)) ec83087_6347_1_766) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1103 p ec83087_6347_1_766 Bool.true (nat_lit 98303999998) (ec83087_6347_1_1578 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) ec83087_6347_1_876 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1088 p) (Nat.add ec83087_6347_1_781 ec83087_6347_1_876) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1102 p ec83087_6347_1_781 ec83087_6347_1_876 Bool.true Bool.false (ec83087_6347_1_1579 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_914 ec83087_6347_1_1066) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1503 p (ec83087_6347_1_1504 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_6347_1_342 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_331 p) ec83087_6347_1_378) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_645 ec83087_6347_1_866) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1357 p (ec83087_6347_1_1549 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_460 ec83087_6347_1_603) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1130 p ec83087_6347_1_131 (ec83087_6347_1_355 p) ec83087_6347_1_460 ec83087_6347_1_603 (ec83087_6347_1_1136 p ec83087_6347_1_79 ec83087_6347_1_443 (nat_lit 18446744073709551616) (ec83087_6347_1_1124 p ec83087_6347_1_17 ec83087_6347_1_79 (ec83087_6347_1_471 p) (ec83087_6347_1_1285 p))) (ec83087_6347_1_1128 p ec83087_6347_1_290 (ec83087_6347_1_355 p) (ec83087_6347_1_1028 p) (ec83087_6347_1_1247 p)) (ec83087_6347_1_1563 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) ec83087_6347_1_1178 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_1121 ec83087_6347_1_1178) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1131 p ec83087_6347_1_1121 ec83087_6347_1_1178 Bool.true Bool.true (ec83087_6347_1_1581 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.mul (Nat.succ (nat_lit 327679999999)) ec83087_6347_1_821) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1129 p ec83087_6347_1_821 Bool.true (nat_lit 327679999999) (ec83087_6347_1_1583 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_938 ec83087_6347_1_954) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1519 p (ec83087_6347_1_1492 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_893 ec83087_6347_1_964) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1537 p (ec83087_6347_1_1438 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_838 ec83087_6347_1_950) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1545 p (ec83087_6347_1_1407 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) ec83087_6347_1_1041 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_1036 ec83087_6347_1_1041) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1210 p ec83087_6347_1_1036 ec83087_6347_1_1041 Bool.false Bool.false (ec83087_6347_1_1587 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_503 ec83087_6347_1_571) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1386 p (ec83087_6347_1_1563 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.mul (Nat.succ (nat_lit 257698037759999998)) ec83087_6347_1_825) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1162 p ec83087_6347_1_825 Bool.true (nat_lit 257698037759999998) (ec83087_6347_1_1590 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_612 ec83087_6347_1_868) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1476 p (ec83087_6347_1_1560 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) ec83087_6347_1_1060 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_974 ec83087_6347_1_1060) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1210 p ec83087_6347_1_974 ec83087_6347_1_1060 Bool.true Bool.false (ec83087_6347_1_1592 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_554 ec83087_6347_1_700) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1502 p (ec83087_6347_1_1563 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.mul (Nat.succ (nat_lit 196607999999)) ec83087_6347_1_895) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1200 p ec83087_6347_1_895 Bool.true (nat_lit 196607999999) (ec83087_6347_1_1594 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) ec83087_6347_1_928 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_903 ec83087_6347_1_928) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1199 p ec83087_6347_1_903 ec83087_6347_1_928 Bool.true Bool.false (ec83087_6347_1_1595 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_576 ec83087_6347_1_744) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1515 p (ec83087_6347_1_1563 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.mul (Nat.succ (nat_lit 257698037759923198)) ec83087_6347_1_906) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1207 p ec83087_6347_1_906 Bool.true (nat_lit 257698037759923198) (ec83087_6347_1_1597 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) ec83087_6347_1_945 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_927 ec83087_6347_1_945) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1210 p ec83087_6347_1_927 ec83087_6347_1_945 Bool.true Bool.false (ec83087_6347_1_1598 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_588 ec83087_6347_1_1024) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1454 p (ec83087_6347_1_1588 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_941 ec83087_6347_1_835) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1471 p (ec83087_6347_1_1585 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) ec83087_6347_1_1168 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_1046 ec83087_6347_1_1168) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1199 p ec83087_6347_1_1046 ec83087_6347_1_1168 Bool.true Bool.false (ec83087_6347_1_1600 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_899 ec83087_6347_1_1018) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1131 p ec83087_6347_1_899 ec83087_6347_1_1018 Bool.false Bool.true (ec83087_6347_1_1129 p ec83087_6347_1_890 Bool.false (nat_lit 499) (ec83087_6347_1_1133 p (ec83087_6347_1_417 p) (ec83087_6347_1_43 p) ec83087_6347_1_623 ec83087_6347_1_649 (ec83087_6347_1_1124 p ec83087_6347_1_310 (ec83087_6347_1_417 p) (ec83087_6347_1_1050 p) (ec83087_6347_1_1238 p)) (ec83087_6347_1_1227 p) (ec83087_6347_1_708 p))) (ec83087_6347_1_1601 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_993 ec83087_6347_1_1010) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1573 p (ec83087_6347_1_1556 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_949 ec83087_6347_1_833) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1507 p (ec83087_6347_1_1591 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_1044 ec83087_6347_1_1071) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1554 p (ec83087_6347_1_1577 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) ec83087_6347_1_1175 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_1179 ec83087_6347_1_1175) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1199 p ec83087_6347_1_1179 ec83087_6347_1_1175 Bool.true Bool.true (ec83087_6347_1_1606 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_1034 ec83087_6347_1_1038) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1572 p (ec83087_6347_1_1569 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_903 ec83087_6347_1_928) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) ↦ ec83087_6347_1_1596 p (ec83087_6347_1_1477 p hlen)

omit fit hP hm hL in
private theorem ec83087_6347_1_1610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) ec83087_6347_1_1076 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_1029 ec83087_6347_1_1076) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) ↦ ec83087_6347_1_1199 p ec83087_6347_1_1029 ec83087_6347_1_1076 Bool.true Bool.false (ec83087_6347_1_1609 p hlen)

omit fit hP hm hL in
private theorem ec83087_6347_1_1611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_927 ec83087_6347_1_945) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) ↦ ec83087_6347_1_1599 p (ec83087_6347_1_1488 p hlen)

omit fit hP hm hL in
private theorem ec83087_6347_1_1612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_974 ec83087_6347_1_1060) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1593 p (ec83087_6347_1_1529 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) ec83087_6347_1_1097 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_1037 ec83087_6347_1_1097) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) ↦ ec83087_6347_1_1210 p ec83087_6347_1_1037 ec83087_6347_1_1097 Bool.true Bool.false (ec83087_6347_1_1611 p hlen)

omit fit hP hm hL in
private theorem ec83087_6347_1_1614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) ec83087_6347_1_1169 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_1123 ec83087_6347_1_1169) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1210 p ec83087_6347_1_1123 ec83087_6347_1_1169 Bool.true Bool.false (ec83087_6347_1_1612 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_1036 ec83087_6347_1_1041) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1589 p (ec83087_6347_1_1586 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_1039 ec83087_6347_1_1023) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1531 p (ec83087_6347_1_1605 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_1058 ec83087_6347_1_1108) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1538 p (ec83087_6347_1_1604 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) ec83087_6347_1_1180 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_1186 ec83087_6347_1_1180) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1210 p ec83087_6347_1_1186 ec83087_6347_1_1180 Bool.true Bool.true (ec83087_6347_1_1617 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_1042 ec83087_6347_1_1072) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1566 p (ec83087_6347_1_1603 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_1046 ec83087_6347_1_1168) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1602 p (ec83087_6347_1_1608 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1156 p) (Nat.add ec83087_6347_1_1057 ec83087_6347_1_1152) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1576 p (ec83087_6347_1_1616 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) ec83087_6347_1_1225 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1189 p) (Nat.add ec83087_6347_1_1218 ec83087_6347_1_1225) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1199 p ec83087_6347_1_1218 ec83087_6347_1_1225 Bool.true Bool.true (ec83087_6347_1_1620 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1127 p) (Nat.add ec83087_6347_1_1121 ec83087_6347_1_1178) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1584 p (ec83087_6347_1_1619 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_6347_1_647 p) (ec83087_6347_1_342 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1447 p (ec83087_6347_1_1623 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), ec83087_6347_1_333 p (ec83087_6347_1_352 p) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (ec83087_6347_1_333 p (ec83087_6347_1_352 p)) (ec83087_6347_1_342 p) (ec83087_6347_1_647 p) (ec83087_6347_1_413 p (ec83087_6347_1_318 p) (ec83087_6347_1_810 p)) (ec83087_6347_1_1624 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_6347_1_352 p) (ec83087_6347_1_329 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec83087_6347_1_329 p) (ec83087_6347_1_352 p) (ec83087_6347_1_1625 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) (Nat.add ec83087_6347_1_555 ec83087_6347_1_441) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1145 p (ec83087_6347_1_352 p) (ec83087_6347_1_329 p) ec83087_6347_1_555 ec83087_6347_1_441 (ec83087_6347_1_1147 p (ec83087_6347_1_318 p) ec83087_6347_1_519 (nat_lit 4) (ec83087_6347_1_1143 p ec83087_6347_1_284 (ec83087_6347_1_318 p) (ec83087_6347_1_1113 p) (ec83087_6347_1_1142 p))) (ec83087_6347_1_1256 p) (ec83087_6347_1_1626 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_1123 ec83087_6347_1_1169) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1614 p (ec83087_6347_1_1615 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) ec83087_6347_1_1226 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1206 p) (Nat.add ec83087_6347_1_1221 ec83087_6347_1_1226) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1210 p ec83087_6347_1_1221 ec83087_6347_1_1226 Bool.true Bool.true (ec83087_6347_1_1628 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) (Nat.add ec83087_6347_1_829 ec83087_6347_1_793) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1433 p (ec83087_6347_1_1627 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) ec83087_6347_1_936 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_6347_1_1141 p) (Nat.add ec83087_6347_1_990 ec83087_6347_1_936) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_6347_1_1149 p ec83087_6347_1_990 ec83087_6347_1_936 Bool.true Bool.true (ec83087_6347_1_1630 p)

omit fit hP hm hL in
private theorem ec83087_6347_1_1632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → ec83087_6347_1_333 p (ec83087_6347_1_531 p) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (h : ec83087_6347_1_333 p (ec83087_6347_1_531 p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 7253554917613988073122156249088) ec83087_6347_1_327 (ec83087_6347_1_1070 p) (Nat.add ec83087_6347_1_1105 ec83087_6347_1_1151) (ec83087_6347_1_1564 p (ec83087_6347_1_1355 p (ec83087_6347_1_1102 p ec83087_6347_1_921 ec83087_6347_1_997 Bool.true Bool.true (ec83087_6347_1_1104 p (ec83087_6347_1_425 p) (ec83087_6347_1_490 p) ec83087_6347_1_567 ec83087_6347_1_759 (ec83087_6347_1_1100 p (ec83087_6347_1_394 p) ec83087_6347_1_552 (nat_lit 65536) (ec83087_6347_1_1096 p ec83087_6347_1_283 (ec83087_6347_1_394 p) (ec83087_6347_1_1031 p) (ec83087_6347_1_1224 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_6347_1_1088 p) (ec83087_6347_1_355 p) ec83087_6347_1_132 ec83087_6347_1_520 ec83087_6347_1_399 (ec83087_6347_1_1242 p) (ec83087_6347_1_1099 p ec83087_6347_1_79 ec83087_6347_1_375 (nat_lit 1048576) (ec83087_6347_1_1268 p))) (ec83087_6347_1_590 p)) (ec83087_6347_1_1580 p (ec83087_6347_1_1103 p ec83087_6347_1_870 Bool.false (nat_lit 9830399) (ec83087_6347_1_1326 p (ec83087_6347_1_46 (nat_lit 2) (nat_lit 0) (ec83087_6347_1_358 p) (ec83087_6347_1_357 p) ((ec83087_6347_1_292 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6347_1_360 p) (ec83087_6347_1_49 p) (ec83087_6347_1_383 p) (ec83087_6347_1_3 p))) (ec83087_6347_1_1465 p (ec83087_6347_1_1622 p (ec83087_6347_1_1607 p (ec83087_6347_1_1610 p hlen (ec83087_6347_1_1199 p ec83087_6347_1_998 ec83087_6347_1_977 Bool.false Bool.false (ec83087_6347_1_1200 p ec83087_6347_1_996 Bool.false (nat_lit 49) (ec83087_6347_1_1526 p ((ec83087_6347_1_143 p (ec83087_6347_1_318 p)).2.2.2.2.2.2.2.2.2.2.1 (ec83087_6347_1_99 (ec83087_6347_1_777 p) ec83087_6347_1_484 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6347_1_508 p) (nat_lit 0) ec83087_6347_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_6347_1_818 p)) (ec83087_6347_1_820 p (nat_lit 1) (ec83087_6347_1_508 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec83087_6347_1_1032 p)) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6347_1_818 p) ec83087_6347_1_212 ec83087_6347_1_324 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6347_1_818 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6347_1_329 p) (nat_lit 0) ec83087_6347_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_6347_1_818 p)) (ec83087_6347_1_819 p ec83087_6347_1_32 (ec83087_6347_1_329 p) (ec83087_6347_1_577 p) (ec83087_6347_1_813 p)) (ec83087_6347_1_810 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6347_1_818 p) (ec83087_6347_1_329 p) (ec83087_6347_1_531 p) ec83087_6347_1_150 ec83087_6347_1_156 (ec83087_6347_1_820 p ec83087_6347_1_32 (ec83087_6347_1_329 p) (ec83087_6347_1_577 p) (ec83087_6347_1_813 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6347_1_818 p) (ec83087_6347_1_508 p) ec83087_6347_1_115 (nat_lit 4) (ec83087_6347_1_819 p (nat_lit 1) (ec83087_6347_1_508 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec83087_6347_1_1032 p))) h)))))) (ec83087_6347_1_1200 p ec83087_6347_1_973 Bool.false (nat_lit 49) (ec83087_6347_1_1575 p (ec83087_6347_1_413 p (ec83087_6347_1_508 p) (ec83087_6347_1_810 p) h))))))))))))))) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_6347_1_1633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → (@LT.lt Real Real.instLT (ec83087_6347_1_531 p) (ec83087_6347_1_329 p) → False) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) ↦ ec83087_6347_1_332 p (ec83087_6347_1_531 p) (ec83087_6347_1_1632 p hlen)

omit fit hP hm hL in
private theorem ec83087_6347_1_1634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → ec83087_6347_1_333 p (ec83087_6347_1_334 p) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (h : ec83087_6347_1_333 p (ec83087_6347_1_334 p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 305564644) ec83087_6347_1_344 (ec83087_6347_1_1068 p) (Nat.add ec83087_6347_1_1114 ec83087_6347_1_1177) (ec83087_6347_1_1567 p (ec83087_6347_1_1539 p (ec83087_6347_1_1093 p ec83087_6347_1_834 ec83087_6347_1_1027 Bool.false Bool.false (ec83087_6347_1_1094 p ec83087_6347_1_826 Bool.false (nat_lit 953599) (ec83087_6347_1_1084 p ec83087_6347_1_94 ec83087_6347_1_42 ec83087_6347_1_570 ec83087_6347_1_488 (ec83087_6347_1_1089 p ec83087_6347_1_44 ec83087_6347_1_549 (nat_lit 10) (ec83087_6347_1_1082 p ec83087_6347_1_241 ec83087_6347_1_44 (ec83087_6347_1_960 p) (ec83087_6347_1_1240 p))) (ec83087_6347_1_1081 p ec83087_6347_1_178 ec83087_6347_1_42 ec83087_6347_1_773 (ec83087_6347_1_1249 p)) ec83087_6347_1_128)) (ec83087_6347_1_1093 p ec83087_6347_1_874 ec83087_6347_1_940 Bool.false Bool.false (ec83087_6347_1_1094 p ec83087_6347_1_864 Bool.false (nat_lit 953599) (ec83087_6347_1_1095 p ec83087_6347_1_587 (ec83087_6347_1_108 p) ec83087_6347_1_574 ec83087_6347_1_619 (ec83087_6347_1_1082 p ec83087_6347_1_288 ec83087_6347_1_587 (ec83087_6347_1_988 p) (ec83087_6347_1_1231 p)) (ec83087_6347_1_1222 p) (ec83087_6347_1_1234 p))) (ec83087_6347_1_1094 p ec83087_6347_1_934 Bool.false (nat_lit 3199) (ec83087_6347_1_1095 p (ec83087_6347_1_394 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_6347_1_393 p) ec83087_6347_1_377) ec83087_6347_1_594 ec83087_6347_1_776 (ec83087_6347_1_1082 p ec83087_6347_1_308 (ec83087_6347_1_394 p) (ec83087_6347_1_1026 p) (ec83087_6347_1_1223 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_6347_1_1080 p) (ec83087_6347_1_393 p) ec83087_6347_1_377 ec83087_6347_1_521 ec83087_6347_1_432 (ec83087_6347_1_1081 p ec83087_6347_1_200 (ec83087_6347_1_393 p) ec83087_6347_1_851 (ec83087_6347_1_1245 p)) (ec83087_6347_1_1116 p (nat_lit 8) (ec83087_6347_1_1273 p))) (ec83087_6347_1_60 (nat_lit 8) (ec83087_6347_1_355 p) (ec83087_6347_1_357 p) (ec83087_6347_1_1235 p) (ec83087_6347_1_1511 p (ec83087_6347_1_1629 p (ec83087_6347_1_1618 p (ec83087_6347_1_1613 p hlen (ec83087_6347_1_1210 p ec83087_6347_1_1005 ec83087_6347_1_985 Bool.false Bool.false (ec83087_6347_1_1207 p ec83087_6347_1_999 Bool.false (nat_lit 19660799) (ec83087_6347_1_1546 p ((ec83087_6347_1_143 p (ec83087_6347_1_56 p)).2.2.2.2.2.2.2.2.2.2.1 (ec83087_6347_1_99 (ec83087_6347_1_666 p) ec83087_6347_1_484 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6347_1_312 p) (nat_lit 0) ec83087_6347_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_6347_1_714 p)) (ec83087_6347_1_713 p (nat_lit 1) (ec83087_6347_1_312 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec83087_6347_1_1002 p)) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_6347_1_714 p) ec83087_6347_1_212 ec83087_6347_1_324 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_6347_1_714 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_6347_1_329 p) (nat_lit 0) ec83087_6347_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_6347_1_714 p)) (ec83087_6347_1_711 p ec83087_6347_1_32 (ec83087_6347_1_329 p) (ec83087_6347_1_370 p) (ec83087_6347_1_710 p)) (ec83087_6347_1_810 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_6347_1_714 p) (ec83087_6347_1_329 p) (ec83087_6347_1_334 p) ec83087_6347_1_150 ec83087_6347_1_156 (ec83087_6347_1_713 p ec83087_6347_1_32 (ec83087_6347_1_329 p) (ec83087_6347_1_370 p) (ec83087_6347_1_710 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_6347_1_714 p) (ec83087_6347_1_312 p) ec83087_6347_1_115 (nat_lit 4) (ec83087_6347_1_711 p (nat_lit 1) (ec83087_6347_1_312 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec83087_6347_1_1002 p))) h)))))) (ec83087_6347_1_1207 p ec83087_6347_1_981 Bool.false (nat_lit 19660799) (ec83087_6347_1_1582 p (ec83087_6347_1_413 p (ec83087_6347_1_312 p) (ec83087_6347_1_810 p) h))))))))))))))) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_6347_1_1635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → (@LT.lt Real Real.instLT (ec83087_6347_1_334 p) (ec83087_6347_1_329 p) → False) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) ↦ ec83087_6347_1_332 p (ec83087_6347_1_334 p) (ec83087_6347_1_1634 p hlen)

omit fit hP hm hL in
private theorem ec83087_6347_1_1636_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) → Not (@LE.le Real Real.instLE (ec83087_6347_1_873 p) (ec83087_6347_1_329 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (hlen : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Transport.wordLength (OAI.NumberTheory.ABC.Effective.Params.s p))) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))) (h : Not (@LE.le Real Real.instLE (ec83087_6347_1_873 p) (ec83087_6347_1_329 p))) ↦ ec83087_6347_1_1635 p hlen fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_6347_1_334 p) (ec83087_6347_1_329 p)) ↦ ec83087_6347_1_1633 p hlen fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_6347_1_531 p) (ec83087_6347_1_329 p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 19014759003423440951756051323170324480) ec83087_6347_1_397 (ec83087_6347_1_1150 p) (Nat.add ec83087_6347_1_1181 ec83087_6347_1_1217) (ec83087_6347_1_1161 p ec83087_6347_1_1181 ec83087_6347_1_1217 Bool.true Bool.true (ec83087_6347_1_1161 p ec83087_6347_1_1053 ec83087_6347_1_1067 Bool.true Bool.false (ec83087_6347_1_1161 p ec83087_6347_1_984 ec83087_6347_1_943 Bool.false Bool.true (ec83087_6347_1_1162 p ec83087_6347_1_979 Bool.false (nat_lit 19660799) (ec83087_6347_1_1398 p (ec83087_6347_1_413 p (ec83087_6347_1_56 p) (ec83087_6347_1_810 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 128) ec83087_6347_1_311 (ec83087_6347_1_1122 p) (Nat.add ec83087_6347_1_1061 ec83087_6347_1_1055) (ec83087_6347_1_329 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec83087_6347_1_56 p)) ec83087_6347_1_441 (Nat.mul (nat_lit 4) ec83087_6347_1_365) (ec83087_6347_1_1256 p) (ec83087_6347_1_1147 p (ec83087_6347_1_56 p) ec83087_6347_1_365 (nat_lit 4) (ec83087_6347_1_1143 p ec83087_6347_1_59 (ec83087_6347_1_56 p) (ec83087_6347_1_772 p) (ec83087_6347_1_1263 p))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec83087_6347_1_1149 p ec83087_6347_1_1061 ec83087_6347_1_1055 Bool.true Bool.true (ec83087_6347_1_1149 p ec83087_6347_1_770 ec83087_6347_1_1025 Bool.true Bool.false (ec83087_6347_1_1144 p ec83087_6347_1_737 Bool.true (nat_lit 3) (ec83087_6347_1_1145 p (ec83087_6347_1_329 p) (ec83087_6347_1_873 p) ec83087_6347_1_436 ec83087_6347_1_454 (ec83087_6347_1_1143 p ec83087_6347_1_164 (ec83087_6347_1_329 p) (ec83087_6347_1_980 p) (ec83087_6347_1_1248 p)) (ec83087_6347_1_1140 p ec83087_6347_1_231 (ec83087_6347_1_873 p) (ec83087_6347_1_1006 p) (ec83087_6347_1_1241 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec83087_6347_1_873 p) (ec83087_6347_1_329 p) h))) (ec83087_6347_1_1487 p)) (ec83087_6347_1_1631 p (ec83087_6347_1_1149 p ec83087_6347_1_671 ec83087_6347_1_687 Bool.true Bool.true (ec83087_6347_1_1145 p (ec83087_6347_1_334 p) (ec83087_6347_1_329 p) ec83087_6347_1_348 ec83087_6347_1_441 (ec83087_6347_1_1147 p (ec83087_6347_1_312 p) ec83087_6347_1_319 (nat_lit 4) (ec83087_6347_1_1143 p (nat_lit 1) (ec83087_6347_1_312 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 128)) (ec83087_6347_1_1277 p))) (ec83087_6347_1_1256 p) h_1) (ec83087_6347_1_1145 p (ec83087_6347_1_531 p) (ec83087_6347_1_329 p) ec83087_6347_1_371 ec83087_6347_1_441 (ec83087_6347_1_1147 p (ec83087_6347_1_508 p) ec83087_6347_1_346 (nat_lit 4) (ec83087_6347_1_1143 p ec83087_6347_1_18 (ec83087_6347_1_508 p) (ec83087_6347_1_362 p) (ec83087_6347_1_1270 p))) (ec83087_6347_1_1256 p) h_2)))))))) (ec83087_6347_1_1524 p)) (ec83087_6347_1_1553 p)) (ec83087_6347_1_1621 p)) ((by decide +kernel))

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.ec83087_6347_1_1636_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.ec83087_6347_1_1636_q842_oai
