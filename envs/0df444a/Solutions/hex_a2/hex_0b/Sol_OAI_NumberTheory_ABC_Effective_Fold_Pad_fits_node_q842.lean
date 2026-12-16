-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Pad.fits_node_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:31:27.289034+00:00
-- url     : https://prove2.me/submissions/b6be8208-827b-4b53-b40f-69f93d533f55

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
import Definitions.hex_c9.hex_5f.Def_OAIQ842AE003
import Definitions.hex_d6.hex_3d.Def_OAIQ842AE005
import Theorems.hex_82.hex_51.Thm_OAI_NumberTheory_ABC_Effective_Fold_Tiny_mono_q842
import Theorems.hex_77.hex_b6.Thm_OAI_NumberTheory_ABC_Effective_Fold_Tiny_mul_q842
import Theorems.hex_4d.hex_28.Thm_OAI_NumberTheory_ABC_Effective_Fold_Tiny_simple_q842
import Theorems.hex_52.hex_44.Thm_OAI_NumberTheory_ABC_Effective_Params_X_pos_q842
import Theorems.hex_63.hex_a1.Thm_OAI_NumberTheory_ABC_Effective_Params_k_le_X_q842
import Theorems.hex_26.hex_f7.Thm_OAI_NumberTheory_ABC_Effective_Params_s_le_k_q842
import Theorems.hex_cd.hex_e8.Thm_OAI_NumberTheory_ABC_Effective_Params_small_mod_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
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
import Theorems.hex_5c.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_98.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_logTwo_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_cf.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_abs_rules_q842
import Theorems.hex_4e.hex_eb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_97.hex_6c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842
import Theorems.hex_7c.hex_ae.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_splitGuard_q842

section
-- module Solutions.OAIQ842AE.ABC_Decoder_Group
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.Slot.central_root
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Root-entry calculations

Multiplication law, elementary transvections and central translations.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.LinearAlgebra

variable {s : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem entry_ext {g h : G s R} (hgh : ∀ r, entry g r = entry h r) : g = h :=
  Unitriangular.ext_lt fun i j hij => hgh ⟨i,j,hij⟩

@[simp] theorem ofEntry_entry (g : G s R) : G.ofEntry (entry g) = g :=
  entry_ext fun _ => entry_ofEntry ..

namespace Root

theorem mat_elem (r : Root s) (x : R) :
    (r.elem x).toMatrix = Matrix.transvection r.i r.j x := rfl

theorem entry_elem (r : Root s) (x : R) (t : Root s) :
    entry (r.elem x) t = if r = t then x else 0 := by
  rw [entry, mat_elem, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply_ne t.lt.ne, zero_add, Matrix.single_apply]
  simp only [Root.ext_iff]

@[simp] theorem elem_zero (r : Root s) : r.elem (0:R) = 1 := by
  apply Unitriangular.toMatrix_injective
  rw [mat_elem, Unitriangular.toMatrix_one, Matrix.transvection_zero]

@[simp] theorem map_elem (f : R →+* S) (r : Root s) (x : R) :
    Unitriangular.map f (r.elem x) = r.elem (f x) :=
  entry_ext fun t => by simp [entry_elem, apply_ite f]

end Root

@[simp] theorem simple_zero (i : Fin s) : simple i (0:R) = 1 := Root.elem_zero ..

@[simp] theorem map_simple (f : R →+* S) (i : Fin s) (x : R) :
    Unitriangular.map f (simple i x) = simple i (f x) :=
  Root.map_elem ..

variable (s) [NeZero s]

@[simp] theorem central_zero : central s (0:R) = 1 := Root.elem_zero ..

@[simp] theorem map_central (f : R →+* S) (x : R) :
    Unitriangular.map f (central s x) = central s (f x) :=
  Root.map_elem ..

end OAI.NumberTheory.ABC.Decoder
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_SmallMasks
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Decoder.Slot.central_root
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tiny masks for folding

* Basic facts on reduction of masks.
* Integer residue mod ℓ^s ≤ exp X²
* Bounds on hub-scale boxes and reduced masks.

The notations here help keep the folding construction separate from
the proof of the bridge.
-/

section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open Real (exp log)
open OAI.LinearAlgebra

variable {s : ℕ} {x y : G s ℤ} {W V : ℝ}

@[simp] lemma reduceHom_simple (ℓ : ℕ) (i : Fin s) (z : ℤ) :
    reduceHom s ℓ (simple i z) = simple i (z : ZMod (ℓ ^ s)) :=
  map_simple ..

@[simp] lemma reduceHom_central [NeZero s] (ℓ : ℕ) (z : ℤ) :
    reduceHom s ℓ (central s z) = central s (z : ZMod (ℓ ^ s)) :=
  map_central ..

@[simp] lemma reduceHom_reduce (ℓ : ℕ) (x : G s ℤ) :
    reduceHom s ℓ (reduce ℓ x) = reduceHom s ℓ x := by
  apply entry_ext
  intro r
  change ((Decoder.entry (reduce ℓ x) r : ℤ) : ZMod (ℓ ^ s)) = _
  rw [reduce, entry_ofEntry, ZMod.intCast_mod]
  rfl

lemma Tiny.of_entry (hW : 0 ≤ W) (h : ∀ r, |((Decoder.entry x r : ℤ) : ℝ)| ≤ exp W) :
    Tiny W x := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h ⟨i, j, hij⟩
  · rw [x.diag_one, Int.cast_one, abs_one]
    exact Real.one_le_exp hW
  · rw [x.below_diag_zero hij, Int.cast_zero, abs_zero]
    exact (Real.exp_pos _).le

end OAI.NumberTheory.ABC.Effective.Fold

namespace OAI.NumberTheory.ABC.Effective.Params
open ABC Decoder Transport Fold Real

variable (p : Params)

lemma tiny_reduce (ℓ : p.primes) (x : G p.s ℤ) :
    Tiny (p.X ^ 2) (reduce ℓ x) := by
  apply Tiny.of_entry (sq_nonneg _)
  intro r
  rw [reduce, entry_ofEntry]
  exact p.small_mod_q842 ℓ _

end OAI.NumberTheory.ABC.Effective.Params
end
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_ElementaryMove
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The folded elementary move

Our padding approach to §9 is described at `Fold.Encoding`. Here we
show that the foldable-ride requirement with that encoding permits elementary
moves (`Pad.canMove`).
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold.Pad
open ABC.Transport ABC.Decoder
open Hermite Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
  {σ : ℝ} {m ν : ℕ}

private theorem ec70722_1642_1_266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)

private theorem ec70722_1642_1_267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)

private theorem ec70722_1642_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)

private theorem ec70722_1642_1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)

private theorem ec70722_1642_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_92 (ec70722_1642_1_263 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_92 (ec70722_1642_1_6 σ) (ec70722_1642_1_263 p σ m) (ec70722_1642_1_268 p σ m)

private theorem ec70722_1642_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_91 (ec70722_1642_1_262 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_91 (ec70722_1642_1_31 p) (ec70722_1642_1_262 p σ m) (ec70722_1642_1_286 p σ m)

private theorem ec70722_1642_1_289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_90 (ec70722_1642_1_261 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_90 (ec70722_1642_1_15 p) (ec70722_1642_1_261 p σ m) (ec70722_1642_1_287 p σ m)

private theorem ec70722_1642_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_89 (ec70722_1642_1_260 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_89 (ec70722_1642_1_64 p) (ec70722_1642_1_260 p σ m) (ec70722_1642_1_289 p σ m)

private theorem ec70722_1642_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_88 (ec70722_1642_1_256 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_88 ec70722_1642_1_9 (ec70722_1642_1_256 p σ m) (ec70722_1642_1_291 p σ m)

private theorem ec70722_1642_1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_86 (ec70722_1642_1_255 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_86 (ec70722_1642_1_73 p) (ec70722_1642_1_255 p σ m) (ec70722_1642_1_295 p σ m)

private theorem ec70722_1642_1_306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_82 (ec70722_1642_1_254 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_82 (ec70722_1642_1_57 σ) (ec70722_1642_1_254 p σ m) (ec70722_1642_1_300 p σ m)

private theorem ec70722_1642_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_81 (ec70722_1642_1_253 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_81 (ec70722_1642_1_62 p) (ec70722_1642_1_253 p σ m) (ec70722_1642_1_306 p σ m)

private theorem ec70722_1642_1_316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_80 (ec70722_1642_1_251 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_80 (ec70722_1642_1_74 p) (ec70722_1642_1_251 p σ m) (ec70722_1642_1_311 p σ m)

private theorem ec70722_1642_1_323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_77 (ec70722_1642_1_248 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_77 (ec70722_1642_1_56 p) (ec70722_1642_1_248 p σ m) (ec70722_1642_1_316 p σ m)

private theorem ec70722_1642_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_76 (ec70722_1642_1_246 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_76 (ec70722_1642_1_68 p) (ec70722_1642_1_246 p σ m) (ec70722_1642_1_323 p σ m)

private theorem ec70722_1642_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_75 (ec70722_1642_1_243 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_75 (ec70722_1642_1_71 σ) (ec70722_1642_1_243 p σ m) (ec70722_1642_1_334 p σ m)

private theorem ec70722_1642_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_72 (ec70722_1642_1_238 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_72 (ec70722_1642_1_96 p) (ec70722_1642_1_238 p σ m) (ec70722_1642_1_341 p σ m)

private theorem ec70722_1642_1_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_66 (ec70722_1642_1_231 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_66 (ec70722_1642_1_145 p σ) (ec70722_1642_1_231 p m) (ec70722_1642_1_347 p σ m)

private theorem ec70722_1642_1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_54 (ec70722_1642_1_227 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_54 ec70722_1642_1_11 (ec70722_1642_1_227 p m) (ec70722_1642_1_354 p σ m)

private theorem ec70722_1642_1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 ec70722_1642_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m ec70722_1642_1_54 ec70722_1642_1_11 (ec70722_1642_1_227 p m) (ec70722_1642_1_354 p σ m)

private theorem ec70722_1642_1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) ec70722_1642_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 ec70722_1642_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_266 p σ m ec70722_1642_1_54 ec70722_1642_1_11 (ec70722_1642_1_227 p m) (ec70722_1642_1_354 p σ m)

private theorem ec70722_1642_1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) (Nat.mul (nat_lit 256) ec70722_1642_1_133) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_279 p σ m ec70722_1642_1_11 ec70722_1642_1_133 (nat_lit 256) (ec70722_1642_1_359 p σ m)

private theorem ec70722_1642_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_11)) (Nat.mul (nat_lit 10) ec70722_1642_1_132) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_272 p σ m ec70722_1642_1_11 ec70722_1642_1_132 (nat_lit 10) (ec70722_1642_1_358 p σ m)

private theorem ec70722_1642_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) ec70722_1642_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 ec70722_1642_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_266 p σ m ec70722_1642_1_49 ec70722_1642_1_14 (ec70722_1642_1_223 p m) (ec70722_1642_1_357 p σ m)

private theorem ec70722_1642_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 ec70722_1642_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m ec70722_1642_1_49 ec70722_1642_1_14 (ec70722_1642_1_223 p m) (ec70722_1642_1_357 p σ m)

private theorem ec70722_1642_1_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_49 (ec70722_1642_1_223 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_49 ec70722_1642_1_14 (ec70722_1642_1_223 p m) (ec70722_1642_1_357 p σ m)

private theorem ec70722_1642_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) ec70722_1642_1_14 ec70722_1642_1_130 → @Eq Real ec70722_1642_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_134 ec70722_1642_1_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_278 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_11) ec70722_1642_1_14 ec70722_1642_1_134 ec70722_1642_1_130 (ec70722_1642_1_363 p σ m)

private theorem ec70722_1642_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_47 (ec70722_1642_1_210 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_47 ec70722_1642_1_8 (ec70722_1642_1_210 p m) (ec70722_1642_1_366 p σ m)

private theorem ec70722_1642_1_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) ec70722_1642_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 ec70722_1642_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_266 p σ m ec70722_1642_1_47 ec70722_1642_1_8 (ec70722_1642_1_210 p m) (ec70722_1642_1_366 p σ m)

private theorem ec70722_1642_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_45 (ec70722_1642_1_199 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_45 (ec70722_1642_1_24 m) (ec70722_1642_1_199 p) (ec70722_1642_1_368 p σ m)

private theorem ec70722_1642_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_40 ec70722_1642_1_174 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_40 (ec70722_1642_1_85 p) ec70722_1642_1_174 (ec70722_1642_1_374 p σ m)

private theorem ec70722_1642_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_36 ec70722_1642_1_123 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_36 ec70722_1642_1_87 ec70722_1642_1_123 (ec70722_1642_1_375 p σ m)

private theorem ec70722_1642_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 ec70722_1642_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m ec70722_1642_1_30 ec70722_1642_1_63 ec70722_1642_1_79 (ec70722_1642_1_381 p σ m)

private theorem ec70722_1642_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_30 ec70722_1642_1_79 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_30 ec70722_1642_1_63 ec70722_1642_1_79 (ec70722_1642_1_381 p σ m)

private theorem ec70722_1642_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_19 ec70722_1642_1_58 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_19 ec70722_1642_1_16 ec70722_1642_1_58 (ec70722_1642_1_385 p σ m)

private theorem ec70722_1642_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1642_1_63)) (Nat.mul (nat_lit 594) ec70722_1642_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_272 p σ m ec70722_1642_1_63 ec70722_1642_1_112 (nat_lit 594) (ec70722_1642_1_384 p σ m)

private theorem ec70722_1642_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_5 ec70722_1642_1_35 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_5 ec70722_1642_1_25 ec70722_1642_1_35 (ec70722_1642_1_388 p σ m)

private theorem ec70722_1642_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) ec70722_1642_1_135 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1642_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_117 ec70722_1642_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_275 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1642_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) ec70722_1642_1_117 ec70722_1642_1_135 (ec70722_1642_1_390 p σ m)

private theorem ec70722_1642_1_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m (nat_lit 1) ec70722_1642_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 543506214516)) (ec70722_1642_1_395 p σ m)

private theorem ec70722_1642_1_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_13)) (Nat.mul (nat_lit 10) ec70722_1642_1_99) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_272 p σ m ec70722_1642_1_13 ec70722_1642_1_99 (nat_lit 10) (ec70722_1642_1_403 p σ m)

private theorem ec70722_1642_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_14) ec70722_1642_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14)) (Nat.add ec70722_1642_1_102 ec70722_1642_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec70722_1642_1_270 p σ m) ec70722_1642_1_26 ec70722_1642_1_14 ec70722_1642_1_102 ec70722_1642_1_131 (ec70722_1642_1_412 p σ m)

private theorem ec70722_1642_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @Eq Real ec70722_1642_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_134 ec70722_1642_1_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_367 p σ m (ec70722_1642_1_364 p σ m)

private theorem ec70722_1642_1_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_134 ec70722_1642_1_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_442 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec70722_1642_1_450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1642_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_117 ec70722_1642_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_399 p σ m (ec70722_1642_1_362 p σ m)

private theorem ec70722_1642_1_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_117 ec70722_1642_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_450 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec70722_1642_1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14)) (Nat.add ec70722_1642_1_102 ec70722_1642_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_420 p σ m (ec70722_1642_1_365 p σ m)

private theorem ec70722_1642_1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) ec70722_1642_1_8 ec70722_1642_1_129 → @Eq Real ec70722_1642_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_180 ec70722_1642_1_129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_278 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14) ec70722_1642_1_8 ec70722_1642_1_180 ec70722_1642_1_129 (ec70722_1642_1_454 p σ m)

private theorem ec70722_1642_1_478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @Eq Real ec70722_1642_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_180 ec70722_1642_1_129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_455 p σ m (ec70722_1642_1_369 p σ m)

private theorem ec70722_1642_1_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_180 ec70722_1642_1_129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_478 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec70722_3027_1_29 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec70722_3027_1_41 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec70722_3027_1_64 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec70722_3027_1_41 (nat_lit 1)

private theorem ec70722_3027_1_93 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec70722_3027_1_106 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec70722_3027_1_73) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_3027_1_73 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec70722_3027_1_73

private theorem ec70722_3027_1_112 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec70722_3027_1_73) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_3027_1_73 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec70722_3027_1_73

private theorem ec70722_3027_1_113 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec70722_3027_1_73) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_3027_1_73 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_3027_1_73 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec70722_3027_1_73 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_3027_1_73 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec70722_3027_1_73

private theorem ec70722_3027_1_115 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec70722_3027_1_73), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 s ec70722_3027_1_73 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec70722_3027_1_73

private theorem ec70722_3027_1_129 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec70722_3027_1_73) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec70722_3027_1_73

private theorem ec70722_3027_1_130 :
    ∀ (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec70722_3027_1_88 m ν j)) :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec70722_3027_1_88 m ν j)).1

private theorem ec70722_3027_1_174 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec70722_3027_1_179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3027_1_34)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3027_1_34)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_3027_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3027_1_34) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_3027_1_29 p ec70722_3027_1_34 ((by decide +kernel))).2

private theorem ec70722_3027_1_180 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec70722_3027_1_181 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3027_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3027_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_3027_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3027_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_3027_1_29 p ec70722_3027_1_30 ((by decide +kernel))).2

private theorem ec70722_3027_1_211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3027_1_34)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_3027_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_3027_1_179 p).2.1

private theorem ec70722_3027_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec70722_3027_1_260 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec70722_3027_1_260 p))) (ec70722_3027_1_260 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec70722_3027_1_260 p)

private theorem ec70722_3027_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec70722_3027_1_260 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_3027_1_268 p).1

private theorem ec70722_3027_1_273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec70722_3027_1_265 p))) (ec70722_3027_1_265 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec70722_3027_1_265 p)).2

private theorem ec70722_3027_1_274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec70722_3027_1_260 p))) (ec70722_3027_1_260 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_3027_1_268 p).2

private theorem ec70722_3027_1_348 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec70722_3027_1_252 ec70722_3027_1_32) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec70722_3027_1_32) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec70722_3027_1_32) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec70722_3027_1_252 ec70722_3027_1_32 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec70722_3027_1_404 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec70722_3027_1_66 ec70722_3027_1_367 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec70722_3027_1_66 ec70722_3027_1_367 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec70722_3027_1_66 ec70722_3027_1_367

private theorem ec70722_3027_1_405 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec70722_3027_1_66 ec70722_3027_1_367 ec70722_3027_1_66 ec70722_3027_1_367 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec70722_3027_1_66 ec70722_3027_1_367

private theorem ec70722_3027_1_406 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec70722_3027_1_66 ec70722_3027_1_367 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec70722_3027_1_66 ec70722_3027_1_367) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec70722_3027_1_66 ec70722_3027_1_367

private theorem ec70722_3027_1_408 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec70722_3027_1_66 ec70722_3027_1_367 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec70722_3027_1_66 ec70722_3027_1_367) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec70722_3027_1_66 ec70722_3027_1_367

private theorem ec70722_3027_1_413 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_409 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec70722_3027_1_409

private theorem ec70722_3027_1_414 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_3027_1_409

private theorem ec70722_3027_1_416 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3027_1_409 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3027_1_409 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_3027_1_409

private theorem ec70722_3027_1_418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_382 p) ec70722_3027_1_73 (ec70722_3027_1_382 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_115 (ec70722_3027_1_382 p)

private theorem ec70722_3027_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_382 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_382 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_73 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_106 (ec70722_3027_1_382 p)

private theorem ec70722_3027_1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_382 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_382 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_73 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_112 (ec70722_3027_1_382 p)

private theorem ec70722_3027_1_424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_382 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_382 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_129 (ec70722_3027_1_382 p)

private theorem ec70722_3027_1_425 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70722_3027_1_46 ec70722_3027_1_392 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec70722_3027_1_46 ec70722_3027_1_392) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_46 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec70722_3027_1_46 ec70722_3027_1_392

private theorem ec70722_3027_1_427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_420 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_420 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_3027_1_420 p)

private theorem ec70722_3027_1_430 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70722_3027_1_46 ec70722_3027_1_392 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec70722_3027_1_46 ec70722_3027_1_392) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_46 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec70722_3027_1_46 ec70722_3027_1_392

private theorem ec70722_3027_1_431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_420 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_420 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_3027_1_420 p)

private theorem ec70722_3027_1_432 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70722_3027_1_46 ec70722_3027_1_392 ec70722_3027_1_46 ec70722_3027_1_392 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec70722_3027_1_46 ec70722_3027_1_392

private theorem ec70722_3027_1_434 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_428 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_428 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_3027_1_428

private theorem ec70722_3027_1_436 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_428 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_428 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec70722_3027_1_428

private theorem ec70722_3027_1_461 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec70722_3027_1_121 ec70722_3027_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec70722_3027_1_121 ec70722_3027_1_429) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_121 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec70722_3027_1_121 ec70722_3027_1_429

private theorem ec70722_3027_1_463 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec70722_3027_1_121 ec70722_3027_1_429 ec70722_3027_1_121 ec70722_3027_1_429 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec70722_3027_1_121 ec70722_3027_1_429

private theorem ec70722_3027_1_464 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec70722_3027_1_121 ec70722_3027_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec70722_3027_1_121 ec70722_3027_1_429 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec70722_3027_1_121 ec70722_3027_1_429

private theorem ec70722_3027_1_465 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec70722_3027_1_121 ec70722_3027_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec70722_3027_1_121 ec70722_3027_1_429) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_121 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec70722_3027_1_121 ec70722_3027_1_429

private theorem ec70722_3027_1_470 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_462 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_462 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_3027_1_462

private theorem ec70722_3027_1_471 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_462 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_462 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec70722_3027_1_462

private theorem ec70722_3027_1_473 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_462 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_462 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3027_1_462 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_3027_1_462

private theorem ec70722_3027_1_474 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3027_1_462 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3027_1_462 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_3027_1_462

private theorem ec70722_3027_1_475 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3027_1_462 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3027_1_462 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3027_1_462 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_3027_1_462

private theorem ec70722_3027_1_476 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70722_3027_1_78 ec70722_3027_1_445 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec70722_3027_1_78 ec70722_3027_1_445) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec70722_3027_1_78 ec70722_3027_1_445

private theorem ec70722_3027_1_477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec70722_3027_1_77 (ec70722_3027_1_442 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec70722_3027_1_77 (ec70722_3027_1_442 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 49992) ec70722_3027_1_77 (ec70722_3027_1_442 p)

private theorem ec70722_3027_1_478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec70722_3027_1_77 (ec70722_3027_1_442 p) ec70722_3027_1_77 (ec70722_3027_1_442 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 49992) ec70722_3027_1_77 (ec70722_3027_1_442 p)

private theorem ec70722_3027_1_479 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70722_3027_1_76 ec70722_3027_1_443 ec70722_3027_1_76 ec70722_3027_1_443 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec70722_3027_1_76 ec70722_3027_1_443

private theorem ec70722_3027_1_480 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70722_3027_1_76 ec70722_3027_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec70722_3027_1_76 ec70722_3027_1_443) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec70722_3027_1_76 ec70722_3027_1_443

private theorem ec70722_3027_1_481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec70722_3027_1_77 (ec70722_3027_1_442 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49992) ec70722_3027_1_77 (ec70722_3027_1_442 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_77 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 49992) ec70722_3027_1_77 (ec70722_3027_1_442 p)

private theorem ec70722_3027_1_483 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70722_3027_1_78 ec70722_3027_1_445 ec70722_3027_1_78 ec70722_3027_1_445 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec70722_3027_1_78 ec70722_3027_1_445

private theorem ec70722_3027_1_484 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70722_3027_1_76 ec70722_3027_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec70722_3027_1_76 ec70722_3027_1_443) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_76 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec70722_3027_1_76 ec70722_3027_1_443

private theorem ec70722_3027_1_485 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70722_3027_1_76 ec70722_3027_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70722_3027_1_76 ec70722_3027_1_443 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec70722_3027_1_76 ec70722_3027_1_443

private theorem ec70722_3027_1_486 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70722_3027_1_78 ec70722_3027_1_445 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec70722_3027_1_78 ec70722_3027_1_445) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec70722_3027_1_78 ec70722_3027_1_445

private theorem ec70722_3027_1_488 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70722_3027_1_78 ec70722_3027_1_445 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70722_3027_1_78 ec70722_3027_1_445 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec70722_3027_1_78 ec70722_3027_1_445

private theorem ec70722_3027_1_489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 49992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec70722_3027_1_77 (ec70722_3027_1_442 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 49992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 49992) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 49992) ec70722_3027_1_77 (ec70722_3027_1_442 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_77 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 49992) ec70722_3027_1_77 (ec70722_3027_1_442 p)

private theorem ec70722_3027_1_493 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_491 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_491 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_3027_1_491

private theorem ec70722_3027_1_494 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_491 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_491 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec70722_3027_1_491

private theorem ec70722_3027_1_495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_482 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_482 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_3027_1_482 p)

private theorem ec70722_3027_1_496 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3027_1_487 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3027_1_487 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_3027_1_487

private theorem ec70722_3027_1_498 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_3027_1_487

private theorem ec70722_3027_1_499 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_487 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec70722_3027_1_487

private theorem ec70722_3027_1_500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_482 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_482 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_3027_1_482 p)

private theorem ec70722_3027_1_501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_482 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_482 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_3027_1_482 p)

private theorem ec70722_3027_1_504 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_3027_1_45 ec70722_3027_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_3027_1_45 ec70722_3027_1_451) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_45 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec70722_3027_1_45 ec70722_3027_1_451

private theorem ec70722_3027_1_506 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_3027_1_45 ec70722_3027_1_451 ec70722_3027_1_45 ec70722_3027_1_451 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec70722_3027_1_45 ec70722_3027_1_451

private theorem ec70722_3027_1_507 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_3027_1_45 ec70722_3027_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_3027_1_45 ec70722_3027_1_451) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_45 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec70722_3027_1_45 ec70722_3027_1_451

private theorem ec70722_3027_1_523 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70722_3027_1_388) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec70722_3027_1_388 Bool.false (nat_lit 10000000000) (nat_lit 1) ec70722_3027_1_348

private theorem ec70722_3027_1_529 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_462 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_3027_1_62) ec70722_3027_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_462 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec70722_3027_1_62)) (Nat.mul n ec70722_3027_1_136) :=
  ec70722_3027_1_470 ec70722_3027_1_62 ec70722_3027_1_136

private theorem ec70722_3027_1_530 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 ec70722_3027_1_514 ec70722_3027_1_73 ec70722_3027_1_514 :=
  ec70722_3027_1_115 ec70722_3027_1_514

private theorem ec70722_3027_1_532 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 ec70722_3027_1_514 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 ec70722_3027_1_514 d t :=
  ec70722_3027_1_129 ec70722_3027_1_514

private theorem ec70722_3027_1_534 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 ec70722_3027_1_514 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_3027_1_73 ec70722_3027_1_514) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_73 d) :=
  ec70722_3027_1_106 ec70722_3027_1_514

private theorem ec70722_3027_1_535 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 ec70722_3027_1_514 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_3027_1_73 ec70722_3027_1_514) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_73 d) :=
  ec70722_3027_1_112 ec70722_3027_1_514

private theorem ec70722_3027_1_536 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_531 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_531 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec70722_3027_1_531

private theorem ec70722_3027_1_538 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_531 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3027_1_531 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_3027_1_531

private theorem ec70722_3027_1_542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_520 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_520 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_73 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_112 (ec70722_3027_1_520 p)

private theorem ec70722_3027_1_543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_520 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_520 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_129 (ec70722_3027_1_520 p)

private theorem ec70722_3027_1_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_520 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_520 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_73 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_106 (ec70722_3027_1_520 p)

private theorem ec70722_3027_1_546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_520 p) ec70722_3027_1_73 (ec70722_3027_1_520 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_115 (ec70722_3027_1_520 p)

private theorem ec70722_3027_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_541 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_541 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_3027_1_541 p)

private theorem ec70722_3027_1_552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_541 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_541 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_3027_1_541 p)

private theorem ec70722_3027_1_562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec70722_3027_1_123 (ec70722_3027_1_555 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec70722_3027_1_123 (ec70722_3027_1_555 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 572520) ec70722_3027_1_123 (ec70722_3027_1_555 p)

private theorem ec70722_3027_1_564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec70722_3027_1_123 (ec70722_3027_1_555 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 572520) ec70722_3027_1_123 (ec70722_3027_1_555 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_123 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 572520) ec70722_3027_1_123 (ec70722_3027_1_555 p)

private theorem ec70722_3027_1_565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec70722_3027_1_123 (ec70722_3027_1_555 p) ec70722_3027_1_123 (ec70722_3027_1_555 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 572520) ec70722_3027_1_123 (ec70722_3027_1_555 p)

private theorem ec70722_3027_1_567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 572520) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec70722_3027_1_123 (ec70722_3027_1_555 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 572520) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 572520) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 572520) ec70722_3027_1_123 (ec70722_3027_1_555 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_123 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 572520) ec70722_3027_1_123 (ec70722_3027_1_555 p)

private theorem ec70722_3027_1_569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_563 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_563 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_563 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_3027_1_563 p)

private theorem ec70722_3027_1_570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_563 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_563 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_563 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_3027_1_563 p)

private theorem ec70722_3027_1_572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_563 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_563 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_3027_1_563 p)

private theorem ec70722_3027_1_573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_563 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_563 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_3027_1_563 p)

private theorem ec70722_3027_1_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_563 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_563 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_3027_1_563 p)

private theorem ec70722_3027_1_581 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec70722_3027_1_66 ec70722_3027_1_367 ec70722_3027_1_43 ec70722_3027_1_267 :=
  ec70722_3027_1_404 ec70722_3027_1_43 ec70722_3027_1_26 ec70722_3027_1_267 ec70722_3027_1_405

private theorem ec70722_3027_1_584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_3027_1_289 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_3027_1_265 p) (ec70722_3027_1_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3027_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 1))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec70722_3027_1_289 p) (ec70722_3027_1_265 p) (ec70722_3027_1_273 p))

private theorem ec70722_3027_1_587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_382 p) ec70722_3027_1_37 (ec70722_3027_1_266 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_424 p ec70722_3027_1_37 (ec70722_3027_1_75 p) (ec70722_3027_1_266 p) (ec70722_3027_1_418 p)

private theorem ec70722_3027_1_588 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec70722_3027_1_46 ec70722_3027_1_392 ec70722_3027_1_20 ec70722_3027_1_172 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec70722_3027_1_46 ec70722_3027_1_392 ec70722_3027_1_20 ec70722_3027_1_278 ec70722_3027_1_172 ec70722_3027_1_432

private theorem ec70722_3027_1_597 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec70722_3027_1_121 ec70722_3027_1_429 ec70722_3027_1_72 ec70722_3027_1_360 :=
  ec70722_3027_1_464 ec70722_3027_1_72 ec70722_3027_1_28 ec70722_3027_1_360 ec70722_3027_1_463

private theorem ec70722_3027_1_599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec70722_3027_1_77 (ec70722_3027_1_442 p) ec70722_3027_1_39 (ec70722_3027_1_391 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_477 p ec70722_3027_1_39 (ec70722_3027_1_25 p) (ec70722_3027_1_391 p) (ec70722_3027_1_478 p)

private theorem ec70722_3027_1_600 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70722_3027_1_76 ec70722_3027_1_443 ec70722_3027_1_33 ec70722_3027_1_396 :=
  ec70722_3027_1_485 ec70722_3027_1_33 ec70722_3027_1_26 ec70722_3027_1_396 ec70722_3027_1_479

private theorem ec70722_3027_1_601 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70722_3027_1_78 ec70722_3027_1_445 ec70722_3027_1_44 ec70722_3027_1_393 :=
  ec70722_3027_1_488 ec70722_3027_1_44 ec70722_3027_1_27 ec70722_3027_1_393 ec70722_3027_1_483

private theorem ec70722_3027_1_602 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec70722_3027_1_66 ec70722_3027_1_367 ec70722_3027_1_18 ec70722_3027_1_160 :=
  ec70722_3027_1_404 ec70722_3027_1_18 ec70722_3027_1_28 ec70722_3027_1_160 ec70722_3027_1_581

private theorem ec70722_3027_1_605 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_3027_1_45 ec70722_3027_1_451 ec70722_3027_1_3 ec70722_3027_1_141 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec70722_3027_1_45 ec70722_3027_1_451 ec70722_3027_1_3 ec70722_3027_1_388 ec70722_3027_1_141 ec70722_3027_1_506

private theorem ec70722_3027_1_607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_382 p) ec70722_3027_1_12 ec70722_3027_1_151 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_424 p ec70722_3027_1_12 (ec70722_3027_1_25 p) ec70722_3027_1_151 (ec70722_3027_1_587 p)

private theorem ec70722_3027_1_612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_144 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ)

private theorem ec70722_3027_1_613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_144 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ)

private theorem ec70722_3027_1_614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) d t_1 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ)

private theorem ec70722_3027_1_615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ)

private theorem ec70722_3027_1_616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_3027_1_611 p m ν t j ℓ)

private theorem ec70722_3027_1_617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec70722_3027_1_611 p m ν t j ℓ)

private theorem ec70722_3027_1_618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_3027_1_611 p m ν t j ℓ)

private theorem ec70722_3027_1_619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_3027_1_611 p m ν t j ℓ)

private theorem ec70722_3027_1_620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_3027_1_611 p m ν t j ℓ)

private theorem ec70722_3027_1_624 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 ec70722_3027_1_514 ec70722_3027_1_37 ec70722_3027_1_458 :=
  ec70722_3027_1_532 ec70722_3027_1_37 ec70722_3027_1_24 ec70722_3027_1_458 ec70722_3027_1_530

private theorem ec70722_3027_1_626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_520 p) ec70722_3027_1_37 (ec70722_3027_1_300 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_543 p ec70722_3027_1_37 ec70722_3027_1_398 (ec70722_3027_1_300 p) (ec70722_3027_1_546 p)

private theorem ec70722_3027_1_627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649200) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_221 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ)

private theorem ec70722_3027_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649200) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) d t_1 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ)

private theorem ec70722_3027_1_629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649200) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_221 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ)

private theorem ec70722_3027_1_630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ)

private theorem ec70722_3027_1_632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_631 p t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_631 p t ℓ) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_3027_1_631 p t ℓ)

private theorem ec70722_3027_1_633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_631 p t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_631 p t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_3027_1_631 p t ℓ)

private theorem ec70722_3027_1_634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_3027_1_631 p t ℓ)

private theorem ec70722_3027_1_635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_3027_1_631 p t ℓ)

private theorem ec70722_3027_1_636 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_631 p t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_631 p t ℓ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_3027_1_631 p t ℓ)

private theorem ec70722_3027_1_637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_631 p t ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_631 p t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_3027_1_631 p t ℓ)

private theorem ec70722_3027_1_640 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec70722_3027_1_121 ec70722_3027_1_429 ec70722_3027_1_38 ec70722_3027_1_269 :=
  ec70722_3027_1_464 ec70722_3027_1_38 ec70722_3027_1_27 ec70722_3027_1_269 ec70722_3027_1_597

private theorem ec70722_3027_1_644 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec70722_3027_1_76 ec70722_3027_1_443 ec70722_3027_1_15 ec70722_3027_1_167 :=
  ec70722_3027_1_485 ec70722_3027_1_15 ec70722_3027_1_278 ec70722_3027_1_167 ec70722_3027_1_600

private theorem ec70722_3027_1_645 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec70722_3027_1_78 ec70722_3027_1_445 ec70722_3027_1_14 ec70722_3027_1_139 :=
  ec70722_3027_1_488 ec70722_3027_1_14 ec70722_3027_1_278 ec70722_3027_1_139 ec70722_3027_1_601

private theorem ec70722_3027_1_646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 49992) ec70722_3027_1_77 (ec70722_3027_1_442 p) ec70722_3027_1_1 ec70722_3027_1_168 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_477 p ec70722_3027_1_1 (ec70722_3027_1_284 p) ec70722_3027_1_168 (ec70722_3027_1_599 p)

private theorem ec70722_3027_1_648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec70722_3027_1_123 (ec70722_3027_1_555 p) ec70722_3027_1_79 ec70722_3027_1_452 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_562 p ec70722_3027_1_79 (ec70722_3027_1_284 p) ec70722_3027_1_452 (ec70722_3027_1_565 p)

private theorem ec70722_3027_1_652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649600) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_234 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ)

private theorem ec70722_3027_1_653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649600) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_234 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ)

private theorem ec70722_3027_1_654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ)

private theorem ec70722_3027_1_656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649600) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) d t_1 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ)

private theorem ec70722_3027_1_657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_655 p m ν t j ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_655 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_3027_1_655 p m ν t j ℓ)

private theorem ec70722_3027_1_658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_3027_1_655 p m ν t j ℓ)

private theorem ec70722_3027_1_659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_655 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_655 p m ν t j ℓ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_3027_1_655 p m ν t j ℓ)

private theorem ec70722_3027_1_660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_655 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_655 p m ν t j ℓ) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_3027_1_655 p m ν t j ℓ)

private theorem ec70722_3027_1_661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_3027_1_655 p m ν t j ℓ)

private theorem ec70722_3027_1_662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_655 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_655 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_3027_1_655 p m ν t j ℓ)

private theorem ec70722_3027_1_663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_294 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p)

private theorem ec70722_3027_1_665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_294 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p)

private theorem ec70722_3027_1_666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p) ec70722_3027_1_294 (ec70722_3027_1_649 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p)

private theorem ec70722_3027_1_667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2161236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p)

private theorem ec70722_3027_1_668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_664 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_664 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_3027_1_664 p)

private theorem ec70722_3027_1_669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_664 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_664 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_3027_1_664 p)

private theorem ec70722_3027_1_670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_664 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_664 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_3027_1_664 p)

private theorem ec70722_3027_1_671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_664 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_664 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_3027_1_664 p)

private theorem ec70722_3027_1_672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_3027_1_664 p)

private theorem ec70722_3027_1_673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_3027_1_664 p)

private theorem ec70722_3027_1_674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_664 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_664 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_3027_1_664 p)

private theorem ec70722_3027_1_675 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec70722_3027_1_121 ec70722_3027_1_429 ec70722_3027_1_9 ec70722_3027_1_145 :=
  ec70722_3027_1_464 ec70722_3027_1_9 ec70722_3027_1_24 ec70722_3027_1_145 ec70722_3027_1_640

private theorem ec70722_3027_1_676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 (ec70722_3027_1_520 p) ec70722_3027_1_12 ec70722_3027_1_151 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_543 p ec70722_3027_1_12 (ec70722_3027_1_75 p) ec70722_3027_1_151 (ec70722_3027_1_626 p)

private theorem ec70722_3027_1_677 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec70722_3027_1_73 ec70722_3027_1_514 ec70722_3027_1_12 ec70722_3027_1_151 :=
  ec70722_3027_1_532 ec70722_3027_1_12 ec70722_3027_1_398 ec70722_3027_1_151 ec70722_3027_1_624

private theorem ec70722_3027_1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_664 p) ec70722_3027_1_278 ec70722_3027_1_335 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_664 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec70722_3027_1_278) (Nat.mul n ec70722_3027_1_335) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_669 p ec70722_3027_1_278 ec70722_3027_1_335

private theorem ec70722_3027_1_679 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec70722_3027_1_121 ec70722_3027_1_429) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_3027_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_121 (nat_lit 1)) :=
  ec70722_3027_1_461 (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec70722_3027_1_675

private theorem ec70722_3027_1_681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) ec70722_3027_1_566 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec70722_3027_1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_672 p ec70722_3027_1_566 Bool.false (nat_lit 6399)

private theorem ec70722_3027_1_682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec70722_3027_1_123 (ec70722_3027_1_555 p) ec70722_3027_1_42 ec70722_3027_1_305 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_562 p ec70722_3027_1_42 ec70722_3027_1_278 ec70722_3027_1_305 (ec70722_3027_1_648 p)

private theorem ec70722_3027_1_683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 572520) ec70722_3027_1_123 (ec70722_3027_1_555 p) ec70722_3027_1_17 ec70722_3027_1_162 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_562 p ec70722_3027_1_17 ec70722_3027_1_98 ec70722_3027_1_162 (ec70722_3027_1_682 p)

private theorem ec70722_3027_1_685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ)) (ec70722_3027_1_539 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_144 ec70722_3027_1_118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_613 p m ν t j ℓ ec70722_3027_1_118 (ec70722_3027_1_539 p m ν t j ℓ) (ec70722_3027_1_579 p m ν t j ℓ) (ec70722_3027_1_615 p m ν t j ℓ)

private theorem ec70722_3027_1_686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) ec70722_3027_1_118 (ec70722_3027_1_579 p m ν t j ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_614 p m ν t j ℓ ec70722_3027_1_118 (ec70722_3027_1_539 p m ν t j ℓ) (ec70722_3027_1_579 p m ν t j ℓ) (ec70722_3027_1_615 p m ν t j ℓ)

private theorem ec70722_3027_1_687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 572520) ec70722_3027_1_123 (ec70722_3027_1_555 p)) ec70722_3027_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_123 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_564 p (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 572520)) (ec70722_3027_1_683 p)

private theorem ec70722_3027_1_688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) ec70722_3027_1_196 (ec70722_3027_1_598 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_628 p t ℓ ec70722_3027_1_196 (ec70722_3027_1_358 p t ℓ) (ec70722_3027_1_598 p) (ec70722_3027_1_630 p t ℓ)

private theorem ec70722_3027_1_689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) ec70722_3027_1_216 (ec70722_3027_1_642 p m ν t j ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_656 p m ν t j ℓ ec70722_3027_1_216 (ec70722_3027_1_265 p) (ec70722_3027_1_642 p m ν t j ℓ) (ec70722_3027_1_654 p m ν t j ℓ)

private theorem ec70722_3027_1_690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ)) (ec70722_3027_1_265 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_234 ec70722_3027_1_216) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_653 p m ν t j ℓ ec70722_3027_1_216 (ec70722_3027_1_265 p) (ec70722_3027_1_642 p m ν t j ℓ) (ec70722_3027_1_654 p m ν t j ℓ)

private theorem ec70722_3027_1_691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p) ec70722_3027_1_281 (ec70722_3027_1_643 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_667 p ec70722_3027_1_281 ec70722_3027_1_26 (ec70722_3027_1_643 p) (ec70722_3027_1_666 p)

private theorem ec70722_3027_1_692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) ec70722_3027_1_81 (ec70722_3027_1_528 p m ν t j ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_614 p m ν t j ℓ ec70722_3027_1_81 (ec70722_3027_1_271 p) (ec70722_3027_1_528 p m ν t j ℓ) (ec70722_3027_1_686 p m ν t j ℓ)

private theorem ec70722_3027_1_693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ)) (ec70722_3027_1_265 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_221 ec70722_3027_1_146) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_627 p t ℓ ec70722_3027_1_146 (ec70722_3027_1_265 p) (ec70722_3027_1_590 p) (ec70722_3027_1_688 p t ℓ)

private theorem ec70722_3027_1_694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) ec70722_3027_1_146 (ec70722_3027_1_590 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_628 p t ℓ ec70722_3027_1_146 (ec70722_3027_1_265 p) (ec70722_3027_1_590 p) (ec70722_3027_1_688 p t ℓ)

private theorem ec70722_3027_1_695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) ec70722_3027_1_35 (ec70722_3027_1_399 m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_614 p m ν t j ℓ ec70722_3027_1_35 (ec70722_3027_1_337 p t ℓ) (ec70722_3027_1_399 m ν j) (ec70722_3027_1_692 p m ν t j ℓ)

private theorem ec70722_3027_1_696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p)) (Nat.add ec70722_3027_1_680 ec70722_3027_1_684) Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2161236) ec70722_3027_1_294 (Nat.add ec70722_3027_1_680 ec70722_3027_1_684)) Bool.true → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p) (Nat.add ec70722_3027_1_680 ec70722_3027_1_684)

private theorem ec70722_3027_1_697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) ec70722_3027_1_104 (ec70722_3027_1_574 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_628 p t ℓ ec70722_3027_1_104 (ec70722_3027_1_289 p) (ec70722_3027_1_574 p) (ec70722_3027_1_694 p t ℓ)

private theorem ec70722_3027_1_698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) ec70722_3027_1_0 (ec70722_3027_1_291 m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_614 p m ν t j ℓ ec70722_3027_1_0 (ec70722_3027_1_135 m ν j) (ec70722_3027_1_291 m ν j) (ec70722_3027_1_695 p m ν t j ℓ)

private theorem ec70722_3027_1_699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) ec70722_3027_1_195 (ec70722_3027_1_623 p m ν t j ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_656 p m ν t j ℓ ec70722_3027_1_195 (ec70722_3027_1_289 p) (ec70722_3027_1_623 p m ν t j ℓ) (ec70722_3027_1_689 p m ν t j ℓ)

private theorem ec70722_3027_1_700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p) ec70722_3027_1_249 (ec70722_3027_1_638 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_667 p ec70722_3027_1_249 ec70722_3027_1_28 (ec70722_3027_1_638 p) (ec70722_3027_1_691 p)

private theorem ec70722_3027_1_701 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3027_1_388 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec70722_3027_1_45 ec70722_3027_1_451 (Nat.add ec70722_3027_1_178 ec70722_3027_1_262) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3027_1_388 (nat_lit 0) (ec70722_3027_1_63 ec70722_3027_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec70722_3027_1_505) (ec70722_3027_1_507 ec70722_3027_1_3 ec70722_3027_1_388 ec70722_3027_1_141 ec70722_3027_1_506) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_3027_1_505 ec70722_3027_1_178 ec70722_3027_1_262 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_3027_1_505 ec70722_3027_1_127 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_3027_1_505 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3027_1_62 (nat_lit 0) ec70722_3027_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec70722_3027_1_505) (ec70722_3027_1_504 (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec70722_3027_1_605) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_3027_1_505 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec70722_3027_1_62) ec70722_3027_1_388 ec70722_3027_1_122 ec70722_3027_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_3027_1_505 ec70722_3027_1_62 ec70722_3027_1_69 (nat_lit 10000000000) (ec70722_3027_1_507 (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec70722_3027_1_605)) (ec70722_3027_1_504 ec70722_3027_1_3 ec70722_3027_1_388 ec70722_3027_1_141 ec70722_3027_1_506) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec70722_3027_1_388 ec70722_3027_1_62 Bool.false (nat_lit 10000000000) (nat_lit 0) ec70722_3027_1_348)))

private theorem ec70722_3027_1_702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_3027_1_48 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3027_1_388 (ec70722_3027_1_48 p) ec70722_3027_1_701 (OAI.NumberTheory.ABC.Effective.Params.s_lo p)

private theorem ec70722_3027_1_703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70722_3027_1_388) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_3027_1_48 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec70722_3027_1_388 (ec70722_3027_1_48 p) (OAI.NumberTheory.ABC.Effective.Params.s_lo p) ec70722_3027_1_701

private theorem ec70722_3027_1_704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_3027_1_48 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec70722_3027_1_702 p) sx

private theorem ec70722_3027_1_705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70722_3027_1_48 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec70722_3027_1_48 p) (OAI.NumberTheory.ABC.Effective.Params.X p) sx (ec70722_3027_1_702 p)

private theorem ec70722_3027_1_706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) ec70722_3027_1_67 (ec70722_3027_1_512 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_628 p t ℓ ec70722_3027_1_67 ec70722_3027_1_278 (ec70722_3027_1_512 p) (ec70722_3027_1_697 p t ℓ)

private theorem ec70722_3027_1_707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70722_3027_1_260 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70722_3027_1_265 p))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec70722_3027_1_260 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec70722_3027_1_265 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_64 (ec70722_3027_1_260 p) (ec70722_3027_1_265 p) ((ec70722_3027_1_181 p).1 (ec70722_3027_1_704 p sx))

private theorem ec70722_3027_1_708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) ec70722_3027_1_165 (ec70722_3027_1_586 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_656 p m ν t j ℓ ec70722_3027_1_165 (ec70722_3027_1_551 p m ν t j ℓ) (ec70722_3027_1_586 p m ν j) (ec70722_3027_1_699 p m ν t j ℓ)

private theorem ec70722_3027_1_709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) ec70722_3027_1_40 (ec70722_3027_1_400 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_628 p t ℓ ec70722_3027_1_40 (ec70722_3027_1_260 p) (ec70722_3027_1_400 p) (ec70722_3027_1_706 p t ℓ)

private theorem ec70722_3027_1_710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p) ec70722_3027_1_245 (ec70722_3027_1_621 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_667 p ec70722_3027_1_245 ec70722_3027_1_27 (ec70722_3027_1_621 p) (ec70722_3027_1_700 p)

private theorem ec70722_3027_1_711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) ec70722_3027_1_5 ec70722_3027_1_149 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_628 p t ℓ ec70722_3027_1_5 (ec70722_3027_1_290 p) ec70722_3027_1_149 (ec70722_3027_1_709 p t ℓ)

private theorem ec70722_3027_1_712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) ec70722_3027_1_125 (ec70722_3027_1_568 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_656 p m ν t j ℓ ec70722_3027_1_125 (ec70722_3027_1_210 m ν j) (ec70722_3027_1_568 p) (ec70722_3027_1_708 p m ν t j ℓ)

private theorem ec70722_3027_1_713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ)) ec70722_3027_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_221 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_627 p t ℓ (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820649200)) (ec70722_3027_1_711 p t ℓ)

private theorem ec70722_3027_1_714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p) ec70722_3027_1_228 (ec70722_3027_1_608 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_667 p ec70722_3027_1_228 ec70722_3027_1_24 (ec70722_3027_1_608 p) (ec70722_3027_1_710 p)

private theorem ec70722_3027_1_715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) ec70722_3027_1_74 (ec70722_3027_1_511 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_656 p m ν t j ℓ ec70722_3027_1_74 ec70722_3027_1_278 (ec70722_3027_1_511 p) (ec70722_3027_1_712 p m ν t j ℓ)

private theorem ec70722_3027_1_716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p) ec70722_3027_1_183 (ec70722_3027_1_592 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_667 p ec70722_3027_1_183 ec70722_3027_1_398 (ec70722_3027_1_592 p) (ec70722_3027_1_714 p)

private theorem ec70722_3027_1_717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) ec70722_3027_1_36 (ec70722_3027_1_397 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_656 p m ν t j ℓ ec70722_3027_1_36 (ec70722_3027_1_260 p) (ec70722_3027_1_397 p) (ec70722_3027_1_715 p m ν t j ℓ)

private theorem ec70722_3027_1_718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p) ec70722_3027_1_156 (ec70722_3027_1_582 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_667 p ec70722_3027_1_156 (ec70722_3027_1_75 p) (ec70722_3027_1_582 p) (ec70722_3027_1_716 p)

private theorem ec70722_3027_1_719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) ec70722_3027_1_13 ec70722_3027_1_169 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_656 p m ν t j ℓ ec70722_3027_1_13 (ec70722_3027_1_290 p) ec70722_3027_1_169 (ec70722_3027_1_717 p m ν t j ℓ)

private theorem ec70722_3027_1_720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ)) ec70722_3027_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_234 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_653 p m ν t j ℓ (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820649600)) (ec70722_3027_1_719 p m ν t j ℓ)

private theorem ec70722_3027_1_721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p) ec70722_3027_1_116 (ec70722_3027_1_548 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_667 p ec70722_3027_1_116 (ec70722_3027_1_286 p) (ec70722_3027_1_548 p) (ec70722_3027_1_718 p)

private theorem ec70722_3027_1_722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p) ec70722_3027_1_68 (ec70722_3027_1_515 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_667 p ec70722_3027_1_68 (ec70722_3027_1_25 p) (ec70722_3027_1_515 p) (ec70722_3027_1_721 p)

private theorem ec70722_3027_1_723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p)) (ec70722_3027_1_25 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_294 ec70722_3027_1_68) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_665 p ec70722_3027_1_68 (ec70722_3027_1_25 p) (ec70722_3027_1_515 p) (ec70722_3027_1_721 p)

private theorem ec70722_3027_1_724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p) ec70722_3027_1_47 ec70722_3027_1_395 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_667 p ec70722_3027_1_47 (ec70722_3027_1_284 p) ec70722_3027_1_395 (ec70722_3027_1_722 p)

private theorem ec70722_3027_1_725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_3027_1_278) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_294 ec70722_3027_1_7) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_663 p ec70722_3027_1_7 ec70722_3027_1_278 ec70722_3027_1_157 (ec70722_3027_1_724 p)

private theorem ec70722_3027_1_726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p)) ec70722_3027_1_278 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_294 ec70722_3027_1_7) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_665 p ec70722_3027_1_7 ec70722_3027_1_278 ec70722_3027_1_157 (ec70722_3027_1_724 p)

private theorem ec70722_3027_1_727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2161236) ec70722_3027_1_294 (ec70722_3027_1_649 p) ec70722_3027_1_7 ec70722_3027_1_157 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_667 p ec70722_3027_1_7 ec70722_3027_1_278 ec70722_3027_1_157 (ec70722_3027_1_724 p)

private theorem ec70722_3027_1_728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) ec70722_3027_1_604 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add ec70722_3027_1_540 ec70722_3027_1_604) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_673 p ec70722_3027_1_540 ec70722_3027_1_604 Bool.false Bool.false (ec70722_3027_1_672 p ec70722_3027_1_527 Bool.false (nat_lit 6399) (ec70722_3027_1_668 p ec70722_3027_1_398 (ec70722_3027_1_75 p) ec70722_3027_1_394 ec70722_3027_1_385 (ec70722_3027_1_663 p ec70722_3027_1_183 ec70722_3027_1_398 (ec70722_3027_1_592 p) (ec70722_3027_1_714 p)) (ec70722_3027_1_665 p ec70722_3027_1_156 (ec70722_3027_1_75 p) (ec70722_3027_1_582 p) (ec70722_3027_1_716 p)) (ec70722_3027_1_703 p)))

private theorem ec70722_3027_1_729 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3027_1_462 (Nat.add ec70722_3027_1_383 ec70722_3027_1_559) (Bool.or Bool.true Bool.true) :=
  ec70722_3027_1_475 ec70722_3027_1_383 ec70722_3027_1_559 Bool.true Bool.true (ec70722_3027_1_474 ec70722_3027_1_361 Bool.true (nat_lit 12799) (ec70722_3027_1_473 ec70722_3027_1_94 ec70722_3027_1_56 ec70722_3027_1_193 ec70722_3027_1_233 (ec70722_3027_1_529 (nat_lit 69) ec70722_3027_1_679) (ec70722_3027_1_471 ec70722_3027_1_27 ec70722_3027_1_220 (nat_lit 100) (ec70722_3027_1_465 ec70722_3027_1_38 ec70722_3027_1_27 ec70722_3027_1_269 ec70722_3027_1_597)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec70722_3027_1_78 ec70722_3027_1_445 (Nat.add ec70722_3027_1_312 ec70722_3027_1_340) ec70722_3027_1_94 ec70722_3027_1_56 (Nat.mul (nat_lit 69) ec70722_3027_1_102) (Nat.mul (nat_lit 100) ec70722_3027_1_189) (ec70722_3027_1_494 ec70722_3027_1_62 ec70722_3027_1_102 (nat_lit 69) (ec70722_3027_1_476 (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec70722_3027_1_645)) (ec70722_3027_1_493 ec70722_3027_1_27 ec70722_3027_1_189 (nat_lit 100) (ec70722_3027_1_486 ec70722_3027_1_44 ec70722_3027_1_27 ec70722_3027_1_393 ec70722_3027_1_483)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_3027_1_491 ec70722_3027_1_312 ec70722_3027_1_340 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_3027_1_491 ec70722_3027_1_94 ec70722_3027_1_295 ec70722_3027_1_147 ec70722_3027_1_202 (ec70722_3027_1_493 ec70722_3027_1_62 ec70722_3027_1_105 (nat_lit 69) (ec70722_3027_1_486 (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec70722_3027_1_645)) (ec70722_3027_1_494 ec70722_3027_1_278 ec70722_3027_1_138 (nat_lit 100) (ec70722_3027_1_476 ec70722_3027_1_14 ec70722_3027_1_278 ec70722_3027_1_139 ec70722_3027_1_601)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_3027_1_491 ec70722_3027_1_314 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_3027_1_491 ec70722_3027_1_278 ec70722_3027_1_27 ec70722_3027_1_140 ec70722_3027_1_199 (ec70722_3027_1_486 ec70722_3027_1_14 ec70722_3027_1_278 ec70722_3027_1_139 ec70722_3027_1_601) (ec70722_3027_1_476 ec70722_3027_1_44 ec70722_3027_1_27 ec70722_3027_1_393 ec70722_3027_1_483) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec70722_3027_1_475 ec70722_3027_1_387 ec70722_3027_1_450 Bool.true Bool.false (ec70722_3027_1_474 ec70722_3027_1_375 Bool.true (nat_lit 99) (ec70722_3027_1_473 ec70722_3027_1_87 ec70722_3027_1_54 ec70722_3027_1_182 ec70722_3027_1_254 (ec70722_3027_1_529 (nat_lit 20493) ec70722_3027_1_679) (ec70722_3027_1_471 ec70722_3027_1_28 ec70722_3027_1_238 (nat_lit 1280) (ec70722_3027_1_465 ec70722_3027_1_72 ec70722_3027_1_28 ec70722_3027_1_360 ec70722_3027_1_463)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec70722_3027_1_66 ec70722_3027_1_367 (Nat.add ec70722_3027_1_355 ec70722_3027_1_356) ec70722_3027_1_87 ec70722_3027_1_54 (Nat.mul (nat_lit 20493) ec70722_3027_1_108) (Nat.mul (nat_lit 1280) ec70722_3027_1_173) (ec70722_3027_1_413 ec70722_3027_1_62 ec70722_3027_1_108 (nat_lit 20493) (ec70722_3027_1_406 (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec70722_3027_1_602)) (ec70722_3027_1_414 ec70722_3027_1_28 ec70722_3027_1_173 (nat_lit 1280) (ec70722_3027_1_408 ec70722_3027_1_18 ec70722_3027_1_28 ec70722_3027_1_160 ec70722_3027_1_581)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_3027_1_409 ec70722_3027_1_355 ec70722_3027_1_356 Bool.true Bool.false (ec70722_3027_1_416 ec70722_3027_1_330 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_3027_1_409 ec70722_3027_1_87 ec70722_3027_1_61 ec70722_3027_1_161 ec70722_3027_1_226 (ec70722_3027_1_414 ec70722_3027_1_62 ec70722_3027_1_114 (nat_lit 20493) (ec70722_3027_1_408 (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec70722_3027_1_602)) (ec70722_3027_1_413 ec70722_3027_1_26 ec70722_3027_1_208 (nat_lit 12800) (ec70722_3027_1_406 ec70722_3027_1_43 ec70722_3027_1_26 ec70722_3027_1_267 ec70722_3027_1_405)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec70722_3027_1_76 ec70722_3027_1_443 (Nat.add ec70722_3027_1_339 ec70722_3027_1_370) ec70722_3027_1_87 ec70722_3027_1_61 (Nat.mul (nat_lit 20493) ec70722_3027_1_110) (Nat.mul (nat_lit 12800) ec70722_3027_1_206) (ec70722_3027_1_499 ec70722_3027_1_62 ec70722_3027_1_110 (nat_lit 20493) (ec70722_3027_1_480 (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec70722_3027_1_644)) (ec70722_3027_1_498 ec70722_3027_1_26 ec70722_3027_1_206 (nat_lit 12800) (ec70722_3027_1_484 ec70722_3027_1_33 ec70722_3027_1_26 ec70722_3027_1_396 ec70722_3027_1_479)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_3027_1_487 ec70722_3027_1_339 ec70722_3027_1_370 Bool.true Bool.false (ec70722_3027_1_496 ec70722_3027_1_318 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_3027_1_487 ec70722_3027_1_94 ec70722_3027_1_295 ec70722_3027_1_170 ec70722_3027_1_191 (ec70722_3027_1_498 ec70722_3027_1_62 ec70722_3027_1_128 (nat_lit 69) (ec70722_3027_1_484 (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec70722_3027_1_644)) (ec70722_3027_1_499 ec70722_3027_1_278 ec70722_3027_1_166 (nat_lit 100) (ec70722_3027_1_480 ec70722_3027_1_15 ec70722_3027_1_278 ec70722_3027_1_167 ec70722_3027_1_600)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec70722_3027_1_496 ec70722_3027_1_344 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec70722_3027_1_487 ec70722_3027_1_296 ec70722_3027_1_52 ec70722_3027_1_200 ec70722_3027_1_227 (ec70722_3027_1_498 ec70722_3027_1_278 ec70722_3027_1_143 (nat_lit 594) (ec70722_3027_1_484 ec70722_3027_1_15 ec70722_3027_1_278 ec70722_3027_1_167 ec70722_3027_1_600)) (ec70722_3027_1_499 ec70722_3027_1_26 ec70722_3027_1_192 (nat_lit 256) (ec70722_3027_1_480 ec70722_3027_1_33 ec70722_3027_1_26 ec70722_3027_1_396 ec70722_3027_1_479)) ec70722_3027_1_180)))))) (ec70722_3027_1_416 ec70722_3027_1_326 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_3027_1_409 ec70722_3027_1_58 ec70722_3027_1_28 ec70722_3027_1_218 ec70722_3027_1_163 (ec70722_3027_1_414 ec70722_3027_1_26 ec70722_3027_1_203 (nat_lit 10) (ec70722_3027_1_408 ec70722_3027_1_43 ec70722_3027_1_26 ec70722_3027_1_267 ec70722_3027_1_405)) (ec70722_3027_1_406 ec70722_3027_1_18 ec70722_3027_1_28 ec70722_3027_1_160 ec70722_3027_1_581) ec70722_3027_1_93)))))) (ec70722_3027_1_474 ec70722_3027_1_447 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_3027_1_462 ec70722_3027_1_159 ec70722_3027_1_24 ec70722_3027_1_384 ec70722_3027_1_190 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec70722_3027_1_462 ec70722_3027_1_49 ec70722_3027_1_28 ec70722_3027_1_235 ec70722_3027_1_239 (ec70722_3027_1_470 ec70722_3027_1_27 ec70722_3027_1_214 (nat_lit 10) (ec70722_3027_1_461 ec70722_3027_1_38 ec70722_3027_1_27 ec70722_3027_1_269 ec70722_3027_1_597)) (ec70722_3027_1_461 ec70722_3027_1_72 ec70722_3027_1_28 ec70722_3027_1_360 ec70722_3027_1_463)) (ec70722_3027_1_465 ec70722_3027_1_9 ec70722_3027_1_24 ec70722_3027_1_145 ec70722_3027_1_640) ec70722_3027_1_174)))

private theorem ec70722_3027_1_730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_664 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_3027_1_284 p) ec70722_3027_1_301) (Nat.add ec70722_3027_1_341 ec70722_3027_1_343) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_3027_1_664 p) (ec70722_3027_1_284 p) ec70722_3027_1_301 ec70722_3027_1_341 ec70722_3027_1_343 (ec70722_3027_1_665 p ec70722_3027_1_47 (ec70722_3027_1_284 p) ec70722_3027_1_395 (ec70722_3027_1_722 p)) (ec70722_3027_1_678 p (nat_lit 1) (ec70722_3027_1_726 p))

private theorem ec70722_3027_1_731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) ec70722_3027_1_596 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add ec70722_3027_1_516 ec70722_3027_1_596) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_673 p ec70722_3027_1_516 ec70722_3027_1_596 Bool.false Bool.false (ec70722_3027_1_672 p ec70722_3027_1_510 Bool.false (nat_lit 6399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec70722_3027_1_664 p) (ec70722_3027_1_284 p) (ec70722_3027_1_57 p) ec70722_3027_1_347 ec70722_3027_1_376 (ec70722_3027_1_663 p ec70722_3027_1_47 (ec70722_3027_1_284 p) ec70722_3027_1_395 (ec70722_3027_1_722 p)) (ec70722_3027_1_669 p (ec70722_3027_1_25 p) ec70722_3027_1_368 (nat_lit 2) (ec70722_3027_1_723 p)) (ec70722_3027_1_211 p)))

private theorem ec70722_3027_1_732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) ec70722_3027_1_577 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add ec70722_3027_1_524 ec70722_3027_1_577) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_673 p ec70722_3027_1_524 ec70722_3027_1_577 Bool.false Bool.false (ec70722_3027_1_672 p ec70722_3027_1_517 Bool.false (nat_lit 6399) (ec70722_3027_1_668 p (ec70722_3027_1_75 p) (ec70722_3027_1_25 p) ec70722_3027_1_386 ec70722_3027_1_368 (ec70722_3027_1_663 p ec70722_3027_1_156 (ec70722_3027_1_75 p) (ec70722_3027_1_582 p) (ec70722_3027_1_716 p)) (ec70722_3027_1_723 p) (ec70722_3027_1_705 p sx)))

private theorem ec70722_3027_1_733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) (Nat.add ec70722_3027_1_519 ec70722_3027_1_444) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_658 p m ν t j ℓ ec70722_3027_1_519 ec70722_3027_1_444 Bool.false Bool.false (ec70722_3027_1_661 p m ν t j ℓ ec70722_3027_1_513 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec70722_3027_1_655 p m ν t j ℓ) (ec70722_3027_1_289 p) (ec70722_3027_1_265 p) ec70722_3027_1_362 ec70722_3027_1_373 (ec70722_3027_1_652 p m ν t j ℓ ec70722_3027_1_195 (ec70722_3027_1_289 p) (ec70722_3027_1_623 p m ν t j ℓ) (ec70722_3027_1_689 p m ν t j ℓ)) (ec70722_3027_1_690 p m ν t j ℓ) (ec70722_3027_1_273 p))) (ec70722_3027_1_661 p m ν t j ℓ ec70722_3027_1_433 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_3027_1_655 p m ν t j ℓ) (ec70722_3027_1_260 p) (ec70722_3027_1_290 p) ec70722_3027_1_293 ec70722_3027_1_276 (ec70722_3027_1_652 p m ν t j ℓ ec70722_3027_1_36 (ec70722_3027_1_260 p) (ec70722_3027_1_397 p) (ec70722_3027_1_715 p m ν t j ℓ)) (ec70722_3027_1_653 p m ν t j ℓ ec70722_3027_1_13 (ec70722_3027_1_290 p) ec70722_3027_1_169 (ec70722_3027_1_717 p m ν t j ℓ)) (ec70722_3027_1_274 p)))

private theorem ec70722_3027_1_734 :
    @LT.lt Real Real.instLT ec70722_3027_1_96 ec70722_3027_1_59 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec70722_3027_1_121 ec70722_3027_1_429 (Nat.add ec70722_3027_1_383 ec70722_3027_1_559) ec70722_3027_1_96 ec70722_3027_1_59 (Nat.mul (nat_lit 5865) ec70722_3027_1_158) (Nat.mul (nat_lit 256) ec70722_3027_1_186) (ec70722_3027_1_471 ec70722_3027_1_62 ec70722_3027_1_158 (nat_lit 5865) (ec70722_3027_1_465 (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec70722_3027_1_675)) (ec70722_3027_1_470 ec70722_3027_1_24 ec70722_3027_1_186 (nat_lit 256) (ec70722_3027_1_461 ec70722_3027_1_9 ec70722_3027_1_24 ec70722_3027_1_145 ec70722_3027_1_640)) (nat_lit 499) ((by decide +kernel)) ec70722_3027_1_729

private theorem ec70722_3027_1_735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec70722_3027_1_94 ec70722_3027_1_295 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add ec70722_3027_1_336 ec70722_3027_1_350) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_671 p ec70722_3027_1_94 ec70722_3027_1_295 ec70722_3027_1_336 ec70722_3027_1_350 (ec70722_3027_1_670 p ec70722_3027_1_62 ec70722_3027_1_315 (nat_lit 69) (ec70722_3027_1_663 p (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2161236)) (ec70722_3027_1_727 p))) (ec70722_3027_1_678 p (nat_lit 100) (ec70722_3027_1_726 p))

private theorem ec70722_3027_1_736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add ec70722_3027_1_336 ec70722_3027_1_350) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_735 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec70722_3027_1_737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.mul (Nat.succ (nat_lit 2060)) ec70722_3027_1_490) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_672 p ec70722_3027_1_490 Bool.true (nat_lit 2060) (ec70722_3027_1_736 p)

private theorem ec70722_3027_1_738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add ec70722_3027_1_525 ec70722_3027_1_571) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_673 p ec70722_3027_1_525 ec70722_3027_1_571 Bool.false Bool.false (ec70722_3027_1_672 p ec70722_3027_1_521 Bool.false (nat_lit 63999) (ec70722_3027_1_674 p ec70722_3027_1_278 ec70722_3027_1_27 ec70722_3027_1_327 ec70722_3027_1_412 (ec70722_3027_1_725 p) (ec70722_3027_1_665 p ec70722_3027_1_245 ec70722_3027_1_27 (ec70722_3027_1_621 p) (ec70722_3027_1_700 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))) (ec70722_3027_1_672 p ec70722_3027_1_561 Bool.false (nat_lit 6399) (ec70722_3027_1_674 p ec70722_3027_1_58 ec70722_3027_1_28 ec70722_3027_1_441 ec70722_3027_1_422 (ec70722_3027_1_670 p ec70722_3027_1_26 ec70722_3027_1_437 (nat_lit 10) (ec70722_3027_1_663 p ec70722_3027_1_281 ec70722_3027_1_26 (ec70722_3027_1_643 p) (ec70722_3027_1_666 p))) (ec70722_3027_1_665 p ec70722_3027_1_249 ec70722_3027_1_28 (ec70722_3027_1_638 p) (ec70722_3027_1_691 p)) ec70722_3027_1_93))

private theorem ec70722_3027_1_739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) (Nat.add ec70722_3027_1_292 ec70722_3027_1_580) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_635 p t ℓ ec70722_3027_1_292 ec70722_3027_1_580 Bool.true Bool.true (ec70722_3027_1_634 p t ℓ ec70722_3027_1_261 Bool.true (nat_lit 1844674407370955161529) (ec70722_3027_1_636 p t ℓ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3027_1_62 (nat_lit 0) ec70722_3027_1_244 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_3027_1_631 p t ℓ)) (ec70722_3027_1_713 p t ℓ) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec70722_3027_1_635 p t ℓ ec70722_3027_1_435 ec70722_3027_1_472 Bool.true Bool.false (ec70722_3027_1_636 p t ℓ ec70722_3027_1_295 ec70722_3027_1_90 ec70722_3027_1_311 ec70722_3027_1_256 (ec70722_3027_1_633 p t ℓ ec70722_3027_1_278 ec70722_3027_1_304 (nat_lit 100) (ec70722_3027_1_629 p t ℓ ec70722_3027_1_67 ec70722_3027_1_278 (ec70722_3027_1_512 p) (ec70722_3027_1_697 p t ℓ))) (ec70722_3027_1_637 p t ℓ ec70722_3027_1_62 ec70722_3027_1_244 (nat_lit 70) (ec70722_3027_1_713 p t ℓ)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2) (ec70722_3027_1_634 p t ℓ ec70722_3027_1_454 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec70722_3027_1_631 p t ℓ) (ec70722_3027_1_289 p) (ec70722_3027_1_265 p) ec70722_3027_1_317 ec70722_3027_1_329 (ec70722_3027_1_629 p t ℓ ec70722_3027_1_104 (ec70722_3027_1_289 p) (ec70722_3027_1_574 p) (ec70722_3027_1_694 p t ℓ)) (ec70722_3027_1_693 p t ℓ) (ec70722_3027_1_273 p))))

private theorem ec70722_3027_1_740 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3027_1_531 (Nat.add ec70722_3027_1_137 ec70722_3027_1_219) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_3027_1_531 ec70722_3027_1_96 ec70722_3027_1_59 ec70722_3027_1_137 ec70722_3027_1_219 (ec70722_3027_1_538 ec70722_3027_1_62 ec70722_3027_1_103 (nat_lit 5865) (ec70722_3027_1_535 (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec70722_3027_1_677)) (ec70722_3027_1_536 ec70722_3027_1_24 ec70722_3027_1_197 (nat_lit 256) (ec70722_3027_1_534 ec70722_3027_1_37 ec70722_3027_1_24 ec70722_3027_1_458 ec70722_3027_1_530)) ec70722_3027_1_734

private theorem ec70722_3027_1_741 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3027_1_531 ec70722_3027_1_338 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3027_1_531 (Nat.add ec70722_3027_1_322 ec70722_3027_1_338) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_3027_1_531 ec70722_3027_1_322 ec70722_3027_1_338 Bool.true Bool.false ec70722_3027_1_740

private theorem ec70722_3027_1_742 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) ec70722_3027_1_639 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) (Nat.add ec70722_3027_1_589 ec70722_3027_1_639) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_635 p t ℓ ec70722_3027_1_589 ec70722_3027_1_639 Bool.true Bool.true (ec70722_3027_1_739 p t ℓ)

private theorem ec70722_3027_1_743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) (Nat.add ec70722_3027_1_306 ec70722_3027_1_446) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_658 p m ν t j ℓ ec70722_3027_1_306 ec70722_3027_1_446 Bool.true Bool.true (ec70722_3027_1_661 p m ν t j ℓ ec70722_3027_1_275 Bool.true (nat_lit 1844674407370955161529) (ec70722_3027_1_659 p m ν t j ℓ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3027_1_62 (nat_lit 0) ec70722_3027_1_255 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_3027_1_655 p m ν t j ℓ)) (ec70722_3027_1_720 p m ν t j ℓ) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec70722_3027_1_659 p m ν t j ℓ ec70722_3027_1_295 ec70722_3027_1_90 ec70722_3027_1_334 ec70722_3027_1_288 (ec70722_3027_1_662 p m ν t j ℓ ec70722_3027_1_278 ec70722_3027_1_321 (nat_lit 100) (ec70722_3027_1_652 p m ν t j ℓ ec70722_3027_1_74 ec70722_3027_1_278 (ec70722_3027_1_511 p) (ec70722_3027_1_712 p m ν t j ℓ))) (ec70722_3027_1_657 p m ν t j ℓ ec70722_3027_1_62 ec70722_3027_1_255 (nat_lit 70) (ec70722_3027_1_720 p m ν t j ℓ)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2)

private theorem ec70722_3027_1_744 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3027_1_531 (Nat.add ec70722_3027_1_322 ec70722_3027_1_338) (Bool.or Bool.true Bool.false) :=
  ec70722_3027_1_741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_3027_1_531 ec70722_3027_1_310 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_3027_1_531 ec70722_3027_1_24 ec70722_3027_1_398 ec70722_3027_1_194 ec70722_3027_1_150 (ec70722_3027_1_535 ec70722_3027_1_37 ec70722_3027_1_24 ec70722_3027_1_458 ec70722_3027_1_530) (ec70722_3027_1_534 ec70722_3027_1_12 ec70722_3027_1_398 ec70722_3027_1_151 ec70722_3027_1_624) ec70722_3027_1_523))

private theorem ec70722_3027_1_745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) ec70722_3027_1_585 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) (Nat.add ec70722_3027_1_533 ec70722_3027_1_585) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_658 p m ν t j ℓ ec70722_3027_1_533 ec70722_3027_1_585 Bool.true Bool.false (ec70722_3027_1_743 p m ν t j ℓ)

private theorem ec70722_3027_1_746 :
    @LT.lt Real Real.instLT ec70722_3027_1_96 ec70722_3027_1_407 :=
  ec70722_3027_1_113 ec70722_3027_1_514 ec70722_3027_1_469 ec70722_3027_1_96 ec70722_3027_1_407 ec70722_3027_1_152 ec70722_3027_1_207 (ec70722_3027_1_536 ec70722_3027_1_62 ec70722_3027_1_107 (nat_lit 5865) (ec70722_3027_1_534 (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec70722_3027_1_677)) (ec70722_3027_1_538 ec70722_3027_1_398 ec70722_3027_1_171 (nat_lit 256) (ec70722_3027_1_535 ec70722_3027_1_12 ec70722_3027_1_398 ec70722_3027_1_151 ec70722_3027_1_624)) (nat_lit 0) ((by decide +kernel)) ec70722_3027_1_744

private theorem ec70722_3027_1_747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec70722_3027_1_286 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_3027_1_284 p) ec70722_3027_1_301) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add ec70722_3027_1_379 ec70722_3027_1_503) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_668 p (ec70722_3027_1_286 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_3027_1_284 p) ec70722_3027_1_301) ec70722_3027_1_379 ec70722_3027_1_503 (ec70722_3027_1_663 p ec70722_3027_1_116 (ec70722_3027_1_286 p) (ec70722_3027_1_548 p) (ec70722_3027_1_718 p)) (ec70722_3027_1_730 p)

private theorem ec70722_3027_1_748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_541 p) (Nat.add ec70722_3027_1_137 ec70722_3027_1_219) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_3027_1_541 p) ec70722_3027_1_96 ec70722_3027_1_407 ec70722_3027_1_137 ec70722_3027_1_219 (ec70722_3027_1_550 p ec70722_3027_1_62 ec70722_3027_1_103 (nat_lit 5865) (ec70722_3027_1_542 p (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec70722_3027_1_676 p))) (ec70722_3027_1_552 p ec70722_3027_1_398 ec70722_3027_1_197 (nat_lit 256) (ec70722_3027_1_545 p ec70722_3027_1_37 ec70722_3027_1_398 (ec70722_3027_1_300 p) (ec70722_3027_1_546 p))) ec70722_3027_1_746

private theorem ec70722_3027_1_749 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_541 p) ec70722_3027_1_338 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_541 p) (Nat.add ec70722_3027_1_322 ec70722_3027_1_338) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_3027_1_541 p) ec70722_3027_1_322 ec70722_3027_1_338 Bool.true Bool.false (ec70722_3027_1_748 p)

private theorem ec70722_3027_1_750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add ec70722_3027_1_522 ec70722_3027_1_553) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_673 p ec70722_3027_1_522 ec70722_3027_1_553 Bool.false Bool.false (ec70722_3027_1_672 p ec70722_3027_1_518 Bool.false (nat_lit 6399) (ec70722_3027_1_674 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70722_3027_1_25 p)) (ec70722_3027_1_286 p) ec70722_3027_1_372 ec70722_3027_1_378 (ec70722_3027_1_670 p (ec70722_3027_1_25 p) ec70722_3027_1_364 (nat_lit 3) (ec70722_3027_1_663 p ec70722_3027_1_68 (ec70722_3027_1_25 p) (ec70722_3027_1_515 p) (ec70722_3027_1_721 p))) (ec70722_3027_1_665 p ec70722_3027_1_116 (ec70722_3027_1_286 p) (ec70722_3027_1_548 p) (ec70722_3027_1_718 p)) (ec70722_3027_1_181 p).2.1)) (ec70722_3027_1_672 p ec70722_3027_1_547 Bool.false (nat_lit 6399) (ec70722_3027_1_674 p ec70722_3027_1_24 ec70722_3027_1_398 ec70722_3027_1_403 ec70722_3027_1_390 (ec70722_3027_1_663 p ec70722_3027_1_228 ec70722_3027_1_24 (ec70722_3027_1_608 p) (ec70722_3027_1_710 p)) (ec70722_3027_1_665 p ec70722_3027_1_183 ec70722_3027_1_398 (ec70722_3027_1_592 p) (ec70722_3027_1_714 p)) ec70722_3027_1_523))

private theorem ec70722_3027_1_751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_541 p) (Nat.add ec70722_3027_1_322 ec70722_3027_1_338) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_749 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_3027_1_541 p) ec70722_3027_1_310 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_3027_1_541 p) ec70722_3027_1_398 (ec70722_3027_1_75 p) ec70722_3027_1_194 ec70722_3027_1_150 (ec70722_3027_1_542 p ec70722_3027_1_37 ec70722_3027_1_398 (ec70722_3027_1_300 p) (ec70722_3027_1_546 p)) (ec70722_3027_1_545 p ec70722_3027_1_12 (ec70722_3027_1_75 p) ec70722_3027_1_151 (ec70722_3027_1_626 p)) (ec70722_3027_1_703 p)))

private theorem ec70722_3027_1_752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add ec70722_3027_1_359 ec70722_3027_1_508) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_673 p ec70722_3027_1_359 ec70722_3027_1_508 Bool.true Bool.true (ec70722_3027_1_672 p ec70722_3027_1_324 Bool.true (nat_lit 142208) (ec70722_3027_1_671 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3027_1_62 (nat_lit 0) ec70722_3027_1_319 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_3027_1_664 p)) (ec70722_3027_1_665 p (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2161236)) (ec70722_3027_1_727 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec70722_3027_1_737 p)

private theorem ec70722_3027_1_753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec70722_3027_1_96 (ec70722_3027_1_101 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_113 (ec70722_3027_1_520 p) ec70722_3027_1_469 ec70722_3027_1_96 (ec70722_3027_1_101 p) ec70722_3027_1_152 ec70722_3027_1_207 (ec70722_3027_1_552 p ec70722_3027_1_62 ec70722_3027_1_107 (nat_lit 5865) (ec70722_3027_1_545 p (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec70722_3027_1_676 p))) (ec70722_3027_1_550 p (ec70722_3027_1_75 p) ec70722_3027_1_171 (nat_lit 256) (ec70722_3027_1_542 p ec70722_3027_1_12 (ec70722_3027_1_75 p) ec70722_3027_1_151 (ec70722_3027_1_626 p))) (nat_lit 0) ((by decide +kernel)) (ec70722_3027_1_751 p)

private theorem ec70722_3027_1_754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_420 p) (Nat.add ec70722_3027_1_137 ec70722_3027_1_219) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_3027_1_420 p) ec70722_3027_1_96 (ec70722_3027_1_101 p) ec70722_3027_1_137 ec70722_3027_1_219 (ec70722_3027_1_431 p ec70722_3027_1_62 ec70722_3027_1_103 (nat_lit 5865) (ec70722_3027_1_421 p (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec70722_3027_1_607 p))) (ec70722_3027_1_427 p (ec70722_3027_1_75 p) ec70722_3027_1_197 (nat_lit 256) (ec70722_3027_1_419 p ec70722_3027_1_37 (ec70722_3027_1_75 p) (ec70722_3027_1_266 p) (ec70722_3027_1_418 p))) (ec70722_3027_1_753 p)

private theorem ec70722_3027_1_755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_420 p) ec70722_3027_1_338 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_420 p) (Nat.add ec70722_3027_1_322 ec70722_3027_1_338) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_3027_1_420 p) ec70722_3027_1_322 ec70722_3027_1_338 Bool.true Bool.false (ec70722_3027_1_754 p)

private theorem ec70722_3027_1_756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add ec70722_3027_1_593 ec70722_3027_1_603) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_673 p ec70722_3027_1_593 ec70722_3027_1_603 Bool.false Bool.false (ec70722_3027_1_672 p ec70722_3027_1_591 Bool.false (nat_lit 6399) (ec70722_3027_1_674 p ec70722_3027_1_159 ec70722_3027_1_24 ec70722_3027_1_557 ec70722_3027_1_401 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec70722_3027_1_664 p) ec70722_3027_1_49 ec70722_3027_1_28 ec70722_3027_1_417 ec70722_3027_1_423 (ec70722_3027_1_670 p ec70722_3027_1_27 ec70722_3027_1_410 (nat_lit 10) (ec70722_3027_1_663 p ec70722_3027_1_245 ec70722_3027_1_27 (ec70722_3027_1_621 p) (ec70722_3027_1_700 p))) (ec70722_3027_1_663 p ec70722_3027_1_249 ec70722_3027_1_28 (ec70722_3027_1_638 p) (ec70722_3027_1_691 p))) (ec70722_3027_1_665 p ec70722_3027_1_228 ec70722_3027_1_24 (ec70722_3027_1_608 p) (ec70722_3027_1_710 p)) ec70722_3027_1_174)) (ec70722_3027_1_738 p)

private theorem ec70722_3027_1_757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) ec70722_3027_1_641 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add ec70722_3027_1_651 ec70722_3027_1_641) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_673 p ec70722_3027_1_651 ec70722_3027_1_641 Bool.false Bool.false (ec70722_3027_1_756 p)

private theorem ec70722_3027_1_758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_420 p) (Nat.add ec70722_3027_1_322 ec70722_3027_1_338) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_755 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_3027_1_420 p) ec70722_3027_1_310 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_3027_1_420 p) (ec70722_3027_1_75 p) (ec70722_3027_1_25 p) ec70722_3027_1_194 ec70722_3027_1_150 (ec70722_3027_1_421 p ec70722_3027_1_37 (ec70722_3027_1_75 p) (ec70722_3027_1_266 p) (ec70722_3027_1_418 p)) (ec70722_3027_1_419 p ec70722_3027_1_12 (ec70722_3027_1_25 p) ec70722_3027_1_151 (ec70722_3027_1_587 p)) (ec70722_3027_1_705 p sx)))

private theorem ec70722_3027_1_759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT ec70722_3027_1_96 (ec70722_3027_1_50 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_113 (ec70722_3027_1_382 p) ec70722_3027_1_469 ec70722_3027_1_96 (ec70722_3027_1_50 p) ec70722_3027_1_152 ec70722_3027_1_207 (ec70722_3027_1_427 p ec70722_3027_1_62 ec70722_3027_1_107 (nat_lit 5865) (ec70722_3027_1_419 p (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec70722_3027_1_607 p))) (ec70722_3027_1_431 p (ec70722_3027_1_25 p) ec70722_3027_1_171 (nat_lit 256) (ec70722_3027_1_421 p ec70722_3027_1_12 (ec70722_3027_1_25 p) ec70722_3027_1_151 (ec70722_3027_1_587 p))) (nat_lit 0) ((by decide +kernel)) (ec70722_3027_1_758 p sx)

private theorem ec70722_3027_1_760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_482 p) (Nat.add ec70722_3027_1_154 ec70722_3027_1_222) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_3027_1_482 p) ec70722_3027_1_96 (ec70722_3027_1_50 p) ec70722_3027_1_154 ec70722_3027_1_222 (ec70722_3027_1_501 p ec70722_3027_1_62 ec70722_3027_1_120 (nat_lit 5865) (ec70722_3027_1_481 p (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49992)) (ec70722_3027_1_646 p))) (ec70722_3027_1_495 p (ec70722_3027_1_25 p) ec70722_3027_1_209 (nat_lit 256) (ec70722_3027_1_489 p ec70722_3027_1_39 (ec70722_3027_1_25 p) (ec70722_3027_1_391 p) (ec70722_3027_1_478 p))) (ec70722_3027_1_759 p sx)

private theorem ec70722_3027_1_761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_482 p) (Nat.mul (Nat.succ (nat_lit 1)) ec70722_3027_1_325) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_500 p ec70722_3027_1_325 Bool.true (nat_lit 1) (ec70722_3027_1_760 p sx)

private theorem ec70722_3027_1_762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_482 p) ec70722_3027_1_357 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_482 p) (Nat.add ec70722_3027_1_353 ec70722_3027_1_357) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_3027_1_482 p) ec70722_3027_1_353 ec70722_3027_1_357 Bool.true Bool.false (ec70722_3027_1_761 p sx)

private theorem ec70722_3027_1_763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_482 p) (Nat.add ec70722_3027_1_353 ec70722_3027_1_357) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_762 p sx (ec70722_3027_1_500 p ec70722_3027_1_331 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_3027_1_482 p) (ec70722_3027_1_57 p) (ec70722_3027_1_284 p) ec70722_3027_1_215 ec70722_3027_1_153 (ec70722_3027_1_501 p (ec70722_3027_1_25 p) ec70722_3027_1_184 (nat_lit 2) (ec70722_3027_1_481 p ec70722_3027_1_39 (ec70722_3027_1_25 p) (ec70722_3027_1_391 p) (ec70722_3027_1_478 p))) (ec70722_3027_1_489 p ec70722_3027_1_1 (ec70722_3027_1_284 p) ec70722_3027_1_168 (ec70722_3027_1_599 p)) (ec70722_3027_1_211 p)))

private theorem ec70722_3027_1_764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) (Nat.add ec70722_3027_1_533 ec70722_3027_1_585) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_745 p m ν t j ℓ (ec70722_3027_1_733 p m ν t j ℓ)

private theorem ec70722_3027_1_765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) ec70722_3027_1_647 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) (Nat.add ec70722_3027_1_610 ec70722_3027_1_647) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_658 p m ν t j ℓ ec70722_3027_1_610 ec70722_3027_1_647 Bool.true Bool.true (ec70722_3027_1_764 p m ν t j ℓ)

private theorem ec70722_3027_1_766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT ec70722_3027_1_96 (ec70722_3027_1_297 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 49992) ec70722_3027_1_77 (ec70722_3027_1_442 p) (Nat.add ec70722_3027_1_353 ec70722_3027_1_357) ec70722_3027_1_96 (ec70722_3027_1_297 p) (Nat.mul (nat_lit 5865) ec70722_3027_1_117) (Nat.mul (nat_lit 128) ec70722_3027_1_164) (ec70722_3027_1_495 p ec70722_3027_1_62 ec70722_3027_1_117 (nat_lit 5865) (ec70722_3027_1_489 p (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 49992)) (ec70722_3027_1_646 p))) (ec70722_3027_1_501 p (ec70722_3027_1_284 p) ec70722_3027_1_164 (nat_lit 128) (ec70722_3027_1_481 p ec70722_3027_1_1 (ec70722_3027_1_284 p) ec70722_3027_1_168 (ec70722_3027_1_599 p))) (nat_lit 1) ((by decide +kernel)) (ec70722_3027_1_763 p sx)

private theorem ec70722_3027_1_767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add ec70722_3027_1_554 ec70722_3027_1_560) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_673 p ec70722_3027_1_554 ec70722_3027_1_560 Bool.false Bool.true (ec70722_3027_1_672 p ec70722_3027_1_544 Bool.false (nat_lit 249) (ec70722_3027_1_668 p ec70722_3027_1_296 ec70722_3027_1_52 ec70722_3027_1_342 ec70722_3027_1_440 (ec70722_3027_1_670 p ec70722_3027_1_278 ec70722_3027_1_327 (nat_lit 594) (ec70722_3027_1_725 p)) (ec70722_3027_1_669 p ec70722_3027_1_26 ec70722_3027_1_438 (nat_lit 256) (ec70722_3027_1_665 p ec70722_3027_1_281 ec70722_3027_1_26 (ec70722_3027_1_643 p) (ec70722_3027_1_666 p))) ec70722_3027_1_180)) (ec70722_3027_1_752 p)

private theorem ec70722_3027_1_768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_563 p) (Nat.add ec70722_3027_1_185 ec70722_3027_1_258) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_569 p ec70722_3027_1_96 (ec70722_3027_1_297 p) ec70722_3027_1_185 ec70722_3027_1_258 (ec70722_3027_1_575 p ec70722_3027_1_62 ec70722_3027_1_148 (nat_lit 5865) (ec70722_3027_1_567 p (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 572520)) (ec70722_3027_1_683 p))) (ec70722_3027_1_573 p (ec70722_3027_1_284 p) ec70722_3027_1_243 (nat_lit 128) (ec70722_3027_1_564 p ec70722_3027_1_79 (ec70722_3027_1_284 p) ec70722_3027_1_452 (ec70722_3027_1_565 p))) (ec70722_3027_1_766 p sx)

private theorem ec70722_3027_1_769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add ec70722_3027_1_516 ec70722_3027_1_596) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_731 p (ec70722_3027_1_750 p)

private theorem ec70722_3027_1_770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_563 p) (Nat.mul (Nat.succ (nat_lit 9)) ec70722_3027_1_377) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_572 p ec70722_3027_1_377 Bool.true (nat_lit 9) (ec70722_3027_1_768 p sx)

private theorem ec70722_3027_1_771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_563 p) ec70722_3027_1_231 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_563 p) (Nat.add ec70722_3027_1_389 ec70722_3027_1_231) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_570 p ec70722_3027_1_389 ec70722_3027_1_231 Bool.true Bool.true (ec70722_3027_1_770 p sx)

private theorem ec70722_3027_1_772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) ec70722_3027_1_625 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add ec70722_3027_1_606 ec70722_3027_1_625) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_673 p ec70722_3027_1_606 ec70722_3027_1_625 Bool.true Bool.false (ec70722_3027_1_767 p)

private theorem ec70722_3027_1_773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_563 p) (Nat.add ec70722_3027_1_389 ec70722_3027_1_231) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_771 p sx (ec70722_3027_1_572 p ec70722_3027_1_205 Bool.true (nat_lit 1305) (ec70722_3027_1_569 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3027_1_62 (nat_lit 0) ec70722_3027_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_3027_1_563 p)) (ec70722_3027_1_687 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec70722_3027_1_774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_563 p) (Nat.add ec70722_3027_1_455 ec70722_3027_1_453) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_570 p ec70722_3027_1_455 ec70722_3027_1_453 Bool.true Bool.true (ec70722_3027_1_570 p ec70722_3027_1_246 ec70722_3027_1_380 Bool.false Bool.true (ec70722_3027_1_572 p ec70722_3027_1_223 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_3027_1_563 p) ec70722_3027_1_98 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3027_1_198 (nat_lit 0) (ec70722_3027_1_567 p ec70722_3027_1_17 ec70722_3027_1_98 ec70722_3027_1_162 (ec70722_3027_1_682 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec70722_3027_1_563 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec70722_3027_1_98 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (ec70722_3027_1_572 p ec70722_3027_1_366 Bool.true (nat_lit 8191) (ec70722_3027_1_569 p ec70722_3027_1_299 ec70722_3027_1_83 ec70722_3027_1_236 ec70722_3027_1_188 (ec70722_3027_1_575 p ec70722_3027_1_278 ec70722_3027_1_225 (nat_lit 10) (ec70722_3027_1_567 p ec70722_3027_1_42 ec70722_3027_1_278 ec70722_3027_1_305 (ec70722_3027_1_648 p))) (ec70722_3027_1_573 p ec70722_3027_1_62 ec70722_3027_1_142 (nat_lit 7) (ec70722_3027_1_687 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec70722_3027_1_46 ec70722_3027_1_392 (Nat.add ec70722_3027_1_155 ec70722_3027_1_109) ec70722_3027_1_299 ec70722_3027_1_83 (Nat.mul (nat_lit 10) ec70722_3027_1_126) (Nat.mul (nat_lit 7) ec70722_3027_1_80) (ec70722_3027_1_436 ec70722_3027_1_278 ec70722_3027_1_126 (nat_lit 10) (ec70722_3027_1_430 ec70722_3027_1_20 ec70722_3027_1_278 ec70722_3027_1_172 ec70722_3027_1_432)) (ec70722_3027_1_434 ec70722_3027_1_62 ec70722_3027_1_80 (nat_lit 7) (ec70722_3027_1_425 (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec70722_3027_1_588)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_3027_1_428 ec70722_3027_1_295 ec70722_3027_1_90 ec70722_3027_1_155 ec70722_3027_1_109 (ec70722_3027_1_434 ec70722_3027_1_278 ec70722_3027_1_119 (nat_lit 100) (ec70722_3027_1_425 ec70722_3027_1_20 ec70722_3027_1_278 ec70722_3027_1_172 ec70722_3027_1_432)) (ec70722_3027_1_436 ec70722_3027_1_62 ec70722_3027_1_70 (nat_lit 70) (ec70722_3027_1_430 (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec70722_3027_1_588)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec70722_3027_1_773 p sx)

private theorem ec70722_3027_1_775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT ec70722_3027_1_369 (ec70722_3027_1_284 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 572520) ec70722_3027_1_123 (ec70722_3027_1_555 p) (Nat.add ec70722_3027_1_455 ec70722_3027_1_453) ec70722_3027_1_369 (ec70722_3027_1_284 p) (Nat.add ec70722_3027_1_201 ec70722_3027_1_242) (ec70722_3027_1_131 ec70722_3027_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_3027_1_563 p) ec70722_3027_1_98 ec70722_3027_1_298 ec70722_3027_1_201 ec70722_3027_1_242 (ec70722_3027_1_564 p ec70722_3027_1_17 ec70722_3027_1_98 ec70722_3027_1_162 (ec70722_3027_1_682 p)) (ec70722_3027_1_573 p ec70722_3027_1_278 ec70722_3027_1_217 (nat_lit 64) (ec70722_3027_1_564 p ec70722_3027_1_42 ec70722_3027_1_278 ec70722_3027_1_305 (ec70722_3027_1_648 p)))) (ec70722_3027_1_567 p ec70722_3027_1_79 (ec70722_3027_1_284 p) ec70722_3027_1_452 (ec70722_3027_1_565 p)) (nat_lit 1279) ((by decide +kernel)) (ec70722_3027_1_774 p sx)

private theorem ec70722_3027_1_776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70722_3027_1_265 p) ec70722_3027_1_82 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70722_3027_1_265 p) ec70722_3027_1_82) (ec70722_3027_1_284 p) ec70722_3027_1_369 (ec70722_3027_1_41 (nat_lit 64) (ec70722_3027_1_265 p) ec70722_3027_1_62 ((ec70722_3027_1_179 p).1 (ec70722_3027_1_704 p sx))) (ec70722_3027_1_775 p sx)

private theorem ec70722_3027_1_777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT ec70722_3027_1_82 (ec70722_3027_1_265 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec70722_3027_1_265 p) ec70722_3027_1_82 (ec70722_3027_1_776 p sx)

private theorem ec70722_3027_1_778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) (Nat.add ec70722_3027_1_257 ec70722_3027_1_329) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_636 p t ℓ ec70722_3027_1_82 (ec70722_3027_1_265 p) ec70722_3027_1_257 ec70722_3027_1_329 (ec70722_3027_1_633 p t ℓ ec70722_3027_1_62 ec70722_3027_1_232 (nat_lit 18446744073709551616) (ec70722_3027_1_629 p t ℓ (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820649200)) (ec70722_3027_1_711 p t ℓ))) (ec70722_3027_1_693 p t ℓ) (ec70722_3027_1_777 p sx)

private theorem ec70722_3027_1_779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) (Nat.mul (Nat.succ (nat_lit 99)) ec70722_3027_1_439) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_634 p t ℓ ec70722_3027_1_439 Bool.true (nat_lit 99) (ec70722_3027_1_778 p t ℓ sx)

private theorem ec70722_3027_1_780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) (Nat.add ec70722_3027_1_282 ec70722_3027_1_373) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_659 p m ν t j ℓ ec70722_3027_1_82 (ec70722_3027_1_265 p) ec70722_3027_1_282 ec70722_3027_1_373 (ec70722_3027_1_662 p m ν t j ℓ ec70722_3027_1_62 ec70722_3027_1_264 (nat_lit 18446744073709551616) (ec70722_3027_1_652 p m ν t j ℓ (nat_lit 1) ec70722_3027_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820649600)) (ec70722_3027_1_719 p m ν t j ℓ))) (ec70722_3027_1_690 p m ν t j ℓ) (ec70722_3027_1_777 p sx)

private theorem ec70722_3027_1_781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) (Nat.mul (Nat.succ (nat_lit 99)) ec70722_3027_1_460) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_661 p m ν t j ℓ ec70722_3027_1_460 Bool.true (nat_lit 99) (ec70722_3027_1_780 p m ν t j ℓ sx)

private theorem ec70722_3027_1_782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) (Nat.add ec70722_3027_1_426 ec70722_3027_1_448) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_635 p t ℓ ec70722_3027_1_426 ec70722_3027_1_448 Bool.false Bool.true (ec70722_3027_1_634 p t ℓ ec70722_3027_1_411 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_3027_1_631 p t ℓ) (ec70722_3027_1_260 p) (ec70722_3027_1_290 p) ec70722_3027_1_280 ec70722_3027_1_251 (ec70722_3027_1_629 p t ℓ ec70722_3027_1_40 (ec70722_3027_1_260 p) (ec70722_3027_1_400 p) (ec70722_3027_1_706 p t ℓ)) (ec70722_3027_1_627 p t ℓ ec70722_3027_1_5 (ec70722_3027_1_290 p) ec70722_3027_1_149 (ec70722_3027_1_709 p t ℓ)) (ec70722_3027_1_274 p))) (ec70722_3027_1_779 p t ℓ sx)

private theorem ec70722_3027_1_783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) ec70722_3027_1_594 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) (Nat.add ec70722_3027_1_576 ec70722_3027_1_594) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_635 p t ℓ ec70722_3027_1_576 ec70722_3027_1_594 Bool.true Bool.false (ec70722_3027_1_782 p t ℓ sx)

private theorem ec70722_3027_1_784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add ec70722_3027_1_606 ec70722_3027_1_625) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_772 p (ec70722_3027_1_769 p)

private theorem ec70722_3027_1_785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) ec70722_3027_1_684 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add ec70722_3027_1_680 ec70722_3027_1_684) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3027_1_673 p ec70722_3027_1_680 ec70722_3027_1_684 Bool.true Bool.false (ec70722_3027_1_784 p)

private theorem ec70722_3027_1_795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70722_3027_1_260 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70722_3027_1_265 p))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec70722_3027_1_260 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec70722_3027_1_265 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_707 p sx

private theorem ec70722_3027_1_796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) ec70722_3027_1_577 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_664 p) (Nat.add ec70722_3027_1_524 ec70722_3027_1_577) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3027_1_732 p sx

private theorem ec70722_3027_1_799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_631 p t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_631 p t ℓ) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_632 p t ℓ

private theorem ec70722_3027_1_802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_634 p t ℓ

private theorem ec70722_3027_1_804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649200) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_221 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_627 p t ℓ

private theorem ec70722_3027_1_807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649200) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_221 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_629 p t ℓ

private theorem ec70722_3027_1_809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_630 p t ℓ

private theorem ec70722_3027_1_810 :
    ∀ (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec70722_3027_1_88 m ν j)) :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec70722_3027_1_130 m ν j

private theorem ec70722_3027_1_812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) ec70722_3027_1_35 (ec70722_3027_1_399 m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_695 p m ν t j ℓ

private theorem ec70722_3027_1_815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) ec70722_3027_1_195 (ec70722_3027_1_623 p m ν t j ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_699 p m ν t j ℓ

private theorem ec70722_3027_1_816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_658 p m ν t j ℓ

private theorem ec70722_3027_1_817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_620 p m ν t j ℓ

private theorem ec70722_3027_1_818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) ec70722_3027_1_81 (ec70722_3027_1_528 p m ν t j ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_692 p m ν t j ℓ

private theorem ec70722_3027_1_819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_618 p m ν t j ℓ

private theorem ec70722_3027_1_821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_616 p m ν t j ℓ

private theorem ec70722_3027_1_822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_617 p m ν t j ℓ

private theorem ec70722_3027_1_823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_661 p m ν t j ℓ

private theorem ec70722_3027_1_824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) ec70722_3027_1_0 (ec70722_3027_1_291 m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_698 p m ν t j ℓ

private theorem ec70722_3027_1_825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) ec70722_3027_1_165 (ec70722_3027_1_586 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_708 p m ν t j ℓ

private theorem ec70722_3027_1_826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_619 p m ν t j ℓ

private theorem ec70722_3027_1_827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649600) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_234 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_652 p m ν t j ℓ

private theorem ec70722_3027_1_828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_144 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_613 p m ν t j ℓ

private theorem ec70722_3027_1_829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649600) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_234 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_653 p m ν t j ℓ

private theorem ec70722_3027_1_830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) ec70722_3027_1_118 (ec70722_3027_1_579 p m ν t j ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_686 p m ν t j ℓ

private theorem ec70722_3027_1_831 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_655 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_655 p m ν t j ℓ) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_660 p m ν t j ℓ

private theorem ec70722_3027_1_832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ)) (ec70722_3027_1_539 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_144 ec70722_3027_1_118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_685 p m ν t j ℓ

private theorem ec70722_3027_1_833 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_144 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_612 p m ν t j ℓ

private theorem ec70722_3027_1_834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real Real.lattice)))) (ec70722_3027_1_539 p m ν t j ℓ) (ec70722_3027_1_271 p)) → @LT.lt Real Real.instLT (ec70722_3027_1_271 p) (ec70722_3027_1_814 p m ν t j ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (h : Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real Real.lattice)))) (ec70722_3027_1_539 p m ν t j ℓ) (ec70722_3027_1_271 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec70722_3027_1_814 p m ν t j ℓ) (ec70722_3027_1_271 p) h

private theorem ec70722_3027_1_835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649200) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_221 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_804 p t ℓ

private theorem ec70722_3027_1_836 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_809 p t ℓ

private theorem ec70722_3027_1_837 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_631 p t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_631 p t ℓ) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_799 p t ℓ

private theorem ec70722_3027_1_838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649200) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_221 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_807 p t ℓ

private theorem ec70722_3027_1_841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_631 p t ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (t : Int) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_802 p t ℓ

private theorem ec70722_3027_1_847 :
    ∀ (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec70722_3027_1_88 m ν j)) :=
  fun (m ν : Nat) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) ↦ ec70722_3027_1_810 m ν j

private theorem ec70722_3027_1_850 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) ec70722_3027_1_81 (ec70722_3027_1_528 p m ν t j ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_818 p m ν t j ℓ

private theorem ec70722_3027_1_851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_826 p m ν t j ℓ

private theorem ec70722_3027_1_852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) ec70722_3027_1_165 (ec70722_3027_1_586 p m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_825 p m ν t j ℓ

private theorem ec70722_3027_1_853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_819 p m ν t j ℓ

private theorem ec70722_3027_1_854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_144 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_833 p m ν t j ℓ

private theorem ec70722_3027_1_855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_817 p m ν t j ℓ

private theorem ec70722_3027_1_856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_823 p m ν t j ℓ

private theorem ec70722_3027_1_859 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) ec70722_3027_1_35 (ec70722_3027_1_399 m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_812 p m ν t j ℓ

private theorem ec70722_3027_1_860 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_655 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_655 p m ν t j ℓ) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_831 p m ν t j ℓ

private theorem ec70722_3027_1_861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649600) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_234 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_829 p m ν t j ℓ

private theorem ec70722_3027_1_862 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) ec70722_3027_1_0 (ec70722_3027_1_291 m ν j) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_824 p m ν t j ℓ

private theorem ec70722_3027_1_863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7378697629483820649600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7378697629483820649600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7378697629483820649600) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3027_1_234 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_827 p m ν t j ℓ

private theorem ec70722_3027_1_864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_655 p m ν t j ℓ) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_816 p m ν t j ℓ

private theorem ec70722_3027_1_865 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_144 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_828 p m ν t j ℓ

private theorem ec70722_3027_1_866 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) ec70722_3027_1_118 (ec70722_3027_1_579 p m ν t j ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_830 p m ν t j ℓ

private theorem ec70722_3027_1_867 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) ec70722_3027_1_195 (ec70722_3027_1_623 p m ν t j ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_815 p m ν t j ℓ

private theorem ec70722_3027_1_868 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3027_1_611 p m ν t j ℓ) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_822 p m ν t j ℓ

private theorem ec70722_3027_1_869 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3027_1_611 p m ν t j ℓ) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_821 p m ν t j ℓ

private theorem ec70722_3027_1_871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ)) (ec70722_3027_1_539 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3027_1_144 ec70722_3027_1_118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec70722_3027_1_832 p m ν t j ℓ

private theorem ec70722_3027_1_872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real Real.lattice)))) (ec70722_3027_1_539 p m ν t j ℓ) (ec70722_3027_1_271 p)) → @LT.lt Real Real.instLT (ec70722_3027_1_271 p) (ec70722_3027_1_814 p m ν t j ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (j : OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (h : Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real Real.lattice)))) (ec70722_3027_1_539 p m ν t j ℓ) (ec70722_3027_1_271 p))) ↦ ec70722_3027_1_834 p m ν t j ℓ h

private theorem ec70722_3156_1_29 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec70722_3156_1_31 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.true Bool.false Bool.false (nat_lit 0)

private theorem ec70722_3156_1_80 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec70722_3156_1_88 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec70722_3156_1_59) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec70722_3156_1_59 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec70722_3156_1_59 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9012) ec70722_3156_1_59 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec70722_3156_1_59 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 9012) ec70722_3156_1_59

private theorem ec70722_3156_1_89 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec70722_3156_1_59), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 s ec70722_3156_1_59 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 9012) ec70722_3156_1_59

private theorem ec70722_3156_1_90 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec70722_3156_1_59) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec70722_3156_1_59 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 9012) ec70722_3156_1_59

private theorem ec70722_3156_1_93 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec70722_3156_1_59) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec70722_3156_1_59 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 9012) ec70722_3156_1_59

private theorem ec70722_3156_1_101 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) ec70722_3156_1_59) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 9012) ec70722_3156_1_59

private theorem ec70722_3156_1_149 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec70722_3156_1_153 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3156_1_35)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3156_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_3156_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3156_1_35) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_3156_1_29 p ec70722_3156_1_35 ((by decide +kernel))).2

private theorem ec70722_3156_1_154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3156_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3156_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_3156_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3156_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_3156_1_29 p ec70722_3156_1_30 ((by decide +kernel))).2

private theorem ec70722_3156_1_155 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec70722_3156_1_180 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3156_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_3156_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_3156_1_153 p).2.1

private theorem ec70722_3156_1_181 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3156_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_3156_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_3156_1_154 p).2.1

private theorem ec70722_3156_1_226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (b : Real), (@LE.le Real Real.instLE (ec70722_3156_1_221 p) b → False) → @LT.lt Real Real.instLT b (ec70722_3156_1_221 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec70722_3156_1_221 p)

private theorem ec70722_3156_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70722_3156_1_219 p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70722_3156_1_219 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec70722_3156_1_219 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 2) y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_31 (nat_lit 2) (ec70722_3156_1_219 p)

private theorem ec70722_3156_1_301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec70722_3156_1_212 ec70722_3156_1_30) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec70722_3156_1_30) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec70722_3156_1_30) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec70722_3156_1_212 ec70722_3156_1_30 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec70722_3156_1_330 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec70722_3156_1_235) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec70722_3156_1_56)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec70722_3156_1_235 ec70722_3156_1_56 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo_q842

private theorem ec70722_3156_1_373 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec70722_3156_1_71 ec70722_3156_1_327 ec70722_3156_1_71 ec70722_3156_1_327 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17512) ec70722_3156_1_71 ec70722_3156_1_327

private theorem ec70722_3156_1_375 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec70722_3156_1_71 ec70722_3156_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec70722_3156_1_71 ec70722_3156_1_327) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17512) ec70722_3156_1_71 ec70722_3156_1_327

private theorem ec70722_3156_1_376 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec70722_3156_1_71 ec70722_3156_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec70722_3156_1_71 ec70722_3156_1_327 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17512) ec70722_3156_1_71 ec70722_3156_1_327

private theorem ec70722_3156_1_377 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec70722_3156_1_71 ec70722_3156_1_327 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17512) ec70722_3156_1_71 ec70722_3156_1_327) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17512) ec70722_3156_1_71 ec70722_3156_1_327

private theorem ec70722_3156_1_383 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3156_1_378 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3156_1_378 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_3156_1_378

private theorem ec70722_3156_1_385 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_378 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec70722_3156_1_378

private theorem ec70722_3156_1_390 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_378 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_3156_1_378

private theorem ec70722_3156_1_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_345 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_345 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_59 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_93 (ec70722_3156_1_345 p)

private theorem ec70722_3156_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_345 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_345 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_101 (ec70722_3156_1_345 p)

private theorem ec70722_3156_1_396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_345 p) ec70722_3156_1_59 (ec70722_3156_1_345 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_89 (ec70722_3156_1_345 p)

private theorem ec70722_3156_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_345 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_345 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_59 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_90 (ec70722_3156_1_345 p)

private theorem ec70722_3156_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_398 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_398 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_3156_1_398 p)

private theorem ec70722_3156_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_398 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_398 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_3156_1_398 p)

private theorem ec70722_3156_1_402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_398 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_398 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_398 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_3156_1_398 p)

private theorem ec70722_3156_1_434 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec70722_3156_1_104 ec70722_3156_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec70722_3156_1_104 ec70722_3156_1_403 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 11572) ec70722_3156_1_104 ec70722_3156_1_403

private theorem ec70722_3156_1_435 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec70722_3156_1_104 ec70722_3156_1_403 ec70722_3156_1_104 ec70722_3156_1_403 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 11572) ec70722_3156_1_104 ec70722_3156_1_403

private theorem ec70722_3156_1_437 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec70722_3156_1_104 ec70722_3156_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec70722_3156_1_104 ec70722_3156_1_403) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_104 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 11572) ec70722_3156_1_104 ec70722_3156_1_403

private theorem ec70722_3156_1_440 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11572) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec70722_3156_1_104 ec70722_3156_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11572) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11572) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec70722_3156_1_104 ec70722_3156_1_403) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_104 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 11572) ec70722_3156_1_104 ec70722_3156_1_403

private theorem ec70722_3156_1_443 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3156_1_441 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3156_1_441 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3156_1_441 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_3156_1_441

private theorem ec70722_3156_1_444 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3156_1_441 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3156_1_441 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_3156_1_441

private theorem ec70722_3156_1_445 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_441 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec70722_3156_1_441

private theorem ec70722_3156_1_446 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_441 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3156_1_441 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec70722_3156_1_441

private theorem ec70722_3156_1_447 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_441 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_3156_1_441

private theorem ec70722_3156_1_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17768) ec70722_3156_1_63 (ec70722_3156_1_416 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17768) ec70722_3156_1_63 (ec70722_3156_1_416 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_63 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17768) ec70722_3156_1_63 (ec70722_3156_1_416 p)

private theorem ec70722_3156_1_450 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70722_3156_1_62 ec70722_3156_1_417 ec70722_3156_1_62 ec70722_3156_1_417 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 5776) ec70722_3156_1_62 ec70722_3156_1_417

private theorem ec70722_3156_1_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17768) ec70722_3156_1_63 (ec70722_3156_1_416 p) ec70722_3156_1_63 (ec70722_3156_1_416 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17768) ec70722_3156_1_63 (ec70722_3156_1_416 p)

private theorem ec70722_3156_1_452 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70722_3156_1_62 ec70722_3156_1_417 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70722_3156_1_62 ec70722_3156_1_417 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 5776) ec70722_3156_1_62 ec70722_3156_1_417

private theorem ec70722_3156_1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17768) ec70722_3156_1_63 (ec70722_3156_1_416 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17768) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17768) ec70722_3156_1_63 (ec70722_3156_1_416 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17768) ec70722_3156_1_63 (ec70722_3156_1_416 p)

private theorem ec70722_3156_1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17768) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17768) ec70722_3156_1_63 (ec70722_3156_1_416 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17768) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17768) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17768) ec70722_3156_1_63 (ec70722_3156_1_416 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_63 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17768) ec70722_3156_1_63 (ec70722_3156_1_416 p)

private theorem ec70722_3156_1_456 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70722_3156_1_62 ec70722_3156_1_417 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec70722_3156_1_62 ec70722_3156_1_417) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_62 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 5776) ec70722_3156_1_62 ec70722_3156_1_417

private theorem ec70722_3156_1_457 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70722_3156_1_62 ec70722_3156_1_417 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec70722_3156_1_62 ec70722_3156_1_417) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_62 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 5776) ec70722_3156_1_62 ec70722_3156_1_417

private theorem ec70722_3156_1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_453 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_453 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_3156_1_453 p)

private theorem ec70722_3156_1_461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_453 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_453 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_3156_1_453 p)

private theorem ec70722_3156_1_462 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_448 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_448 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec70722_3156_1_448

private theorem ec70722_3156_1_463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_453 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_453 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_3156_1_453 p)

private theorem ec70722_3156_1_464 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_448 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_448 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_3156_1_448

private theorem ec70722_3156_1_465 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_448 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_448 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3156_1_448 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec70722_3156_1_448

private theorem ec70722_3156_1_468 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_3156_1_37 ec70722_3156_1_429 ec70722_3156_1_37 ec70722_3156_1_429 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec70722_3156_1_37 ec70722_3156_1_429

private theorem ec70722_3156_1_470 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_3156_1_37 ec70722_3156_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_3156_1_37 ec70722_3156_1_429) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec70722_3156_1_37 ec70722_3156_1_429

private theorem ec70722_3156_1_473 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_3156_1_37 ec70722_3156_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_3156_1_37 ec70722_3156_1_429) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec70722_3156_1_37 ec70722_3156_1_429

private theorem ec70722_3156_1_475 :
    @LE.le Real Real.instLE ec70722_3156_1_56 ec70722_3156_1_235 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec70722_3156_1_235 ec70722_3156_1_56 ec70722_3156_1_330

private theorem ec70722_3156_1_497 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70722_3156_1_354) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.true ec70722_3156_1_354 Bool.false (nat_lit 10000000000) (nat_lit 1) ec70722_3156_1_301

private theorem ec70722_3156_1_505 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 ec70722_3156_1_483 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec70722_3156_1_59 ec70722_3156_1_483) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_59 d) :=
  ec70722_3156_1_93 ec70722_3156_1_483

private theorem ec70722_3156_1_506 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 ec70722_3156_1_483 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 ec70722_3156_1_483 d t :=
  ec70722_3156_1_101 ec70722_3156_1_483

private theorem ec70722_3156_1_507 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 ec70722_3156_1_483 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec70722_3156_1_59 ec70722_3156_1_483) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_59 d) :=
  ec70722_3156_1_90 ec70722_3156_1_483

private theorem ec70722_3156_1_508 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 ec70722_3156_1_483 ec70722_3156_1_59 ec70722_3156_1_483 :=
  ec70722_3156_1_89 ec70722_3156_1_483

private theorem ec70722_3156_1_510 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_503 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_503 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec70722_3156_1_503

private theorem ec70722_3156_1_511 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_503 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70722_3156_1_503 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_3156_1_503

private theorem ec70722_3156_1_517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_492 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_492 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_101 (ec70722_3156_1_492 p)

private theorem ec70722_3156_1_518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_492 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_492 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_59 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_93 (ec70722_3156_1_492 p)

private theorem ec70722_3156_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_492 p) ec70722_3156_1_59 (ec70722_3156_1_492 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_89 (ec70722_3156_1_492 p)

private theorem ec70722_3156_1_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_492 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_492 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_59 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_90 (ec70722_3156_1_492 p)

private theorem ec70722_3156_1_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_522 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_522 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_3156_1_522 p)

private theorem ec70722_3156_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_522 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_522 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_3156_1_522 p)

private theorem ec70722_3156_1_528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_522 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_522 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_522 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_3156_1_522 p)

private theorem ec70722_3156_1_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16948) ec70722_3156_1_96 (ec70722_3156_1_534 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16948) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16948) ec70722_3156_1_96 (ec70722_3156_1_534 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_96 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 16948) ec70722_3156_1_96 (ec70722_3156_1_534 p)

private theorem ec70722_3156_1_548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16948) ec70722_3156_1_96 (ec70722_3156_1_534 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16948) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16948) ec70722_3156_1_96 (ec70722_3156_1_534 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 16948) ec70722_3156_1_96 (ec70722_3156_1_534 p)

private theorem ec70722_3156_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16948) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16948) ec70722_3156_1_96 (ec70722_3156_1_534 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16948) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16948) ec70722_3156_1_96 (ec70722_3156_1_534 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_96 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 16948) ec70722_3156_1_96 (ec70722_3156_1_534 p)

private theorem ec70722_3156_1_551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16948) ec70722_3156_1_96 (ec70722_3156_1_534 p) ec70722_3156_1_96 (ec70722_3156_1_534 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 16948) ec70722_3156_1_96 (ec70722_3156_1_534 p)

private theorem ec70722_3156_1_553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_549 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_549 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_3156_1_549 p)

private theorem ec70722_3156_1_554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_549 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_549 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_549 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_3156_1_549 p)

private theorem ec70722_3156_1_555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_549 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_549 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_3156_1_549 p)

private theorem ec70722_3156_1_557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_549 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_549 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_549 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_3156_1_549 p)

private theorem ec70722_3156_1_565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec70722_3156_1_71 ec70722_3156_1_327 ec70722_3156_1_33 ec70722_3156_1_227 :=
  ec70722_3156_1_376 ec70722_3156_1_33 ec70722_3156_1_27 ec70722_3156_1_227 ec70722_3156_1_373

private theorem ec70722_3156_1_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_345 p) ec70722_3156_1_39 (ec70722_3156_1_257 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_395 p ec70722_3156_1_39 (ec70722_3156_1_28 p) (ec70722_3156_1_257 p) (ec70722_3156_1_396 p)

private theorem ec70722_3156_1_590 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec70722_3156_1_104 ec70722_3156_1_403 ec70722_3156_1_70 ec70722_3156_1_319 :=
  ec70722_3156_1_434 ec70722_3156_1_70 ec70722_3156_1_23 ec70722_3156_1_319 ec70722_3156_1_435

private theorem ec70722_3156_1_595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17768) ec70722_3156_1_63 (ec70722_3156_1_416 p) ec70722_3156_1_34 (ec70722_3156_1_224 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_454 p ec70722_3156_1_34 (ec70722_3156_1_229 p) (ec70722_3156_1_224 p) (ec70722_3156_1_451 p)

private theorem ec70722_3156_1_596 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70722_3156_1_62 ec70722_3156_1_417 ec70722_3156_1_40 ec70722_3156_1_356 :=
  ec70722_3156_1_452 ec70722_3156_1_40 ec70722_3156_1_27 ec70722_3156_1_356 ec70722_3156_1_450

private theorem ec70722_3156_1_599 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17512) ec70722_3156_1_71 ec70722_3156_1_327 ec70722_3156_1_2 ec70722_3156_1_133 :=
  ec70722_3156_1_376 ec70722_3156_1_2 ec70722_3156_1_23 ec70722_3156_1_133 ec70722_3156_1_565

private theorem ec70722_3156_1_600 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_3156_1_37 ec70722_3156_1_429 ec70722_3156_1_4 ec70722_3156_1_129 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec70722_3156_1_37 ec70722_3156_1_429 ec70722_3156_1_4 ec70722_3156_1_354 ec70722_3156_1_129 ec70722_3156_1_468

private theorem ec70722_3156_1_605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_345 p) ec70722_3156_1_13 ec70722_3156_1_126 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_395 p ec70722_3156_1_13 (ec70722_3156_1_67 p) ec70722_3156_1_126 (ec70722_3156_1_575 p)

private theorem ec70722_3156_1_613 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 ec70722_3156_1_483 ec70722_3156_1_39 ec70722_3156_1_433 :=
  ec70722_3156_1_506 ec70722_3156_1_39 ec70722_3156_1_24 ec70722_3156_1_433 ec70722_3156_1_508

private theorem ec70722_3156_1_615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_492 p) ec70722_3156_1_39 (ec70722_3156_1_245 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_517 p ec70722_3156_1_39 ec70722_3156_1_364 (ec70722_3156_1_245 p) (ec70722_3156_1_519 p)

private theorem ec70722_3156_1_619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17768) ec70722_3156_1_63 (ec70722_3156_1_416 p) ec70722_3156_1_9 ec70722_3156_1_120 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_454 p ec70722_3156_1_9 (ec70722_3156_1_28 p) ec70722_3156_1_120 (ec70722_3156_1_595 p)

private theorem ec70722_3156_1_621 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec70722_3156_1_104 ec70722_3156_1_403 ec70722_3156_1_32 ec70722_3156_1_228 :=
  ec70722_3156_1_434 ec70722_3156_1_32 ec70722_3156_1_26 ec70722_3156_1_228 ec70722_3156_1_590

private theorem ec70722_3156_1_623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_188 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p)

private theorem ec70722_3156_1_624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825984) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p)

private theorem ec70722_3156_1_625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p) ec70722_3156_1_188 (ec70722_3156_1_616 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p)

private theorem ec70722_3156_1_626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_188 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p)

private theorem ec70722_3156_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_3156_1_627 p)

private theorem ec70722_3156_1_629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_627 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_627 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_3156_1_627 p)

private theorem ec70722_3156_1_630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_627 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_627 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec70722_3156_1_627 p)

private theorem ec70722_3156_1_631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_627 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_627 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_627 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_3156_1_627 p)

private theorem ec70722_3156_1_632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_3156_1_627 p)

private theorem ec70722_3156_1_633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_627 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_627 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_3156_1_627 p)

private theorem ec70722_3156_1_635 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70722_3156_1_62 ec70722_3156_1_417 ec70722_3156_1_14 ec70722_3156_1_131 :=
  ec70722_3156_1_452 ec70722_3156_1_14 ec70722_3156_1_235 ec70722_3156_1_131 ec70722_3156_1_596

private theorem ec70722_3156_1_638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48336) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p)

private theorem ec70722_3156_1_640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48336) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_234 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p)

private theorem ec70722_3156_1_641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48336) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48336) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48336) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_234 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p)

private theorem ec70722_3156_1_642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p) ec70722_3156_1_234 (ec70722_3156_1_618 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p)

private theorem ec70722_3156_1_643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_3156_1_639 p)

private theorem ec70722_3156_1_644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_639 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_639 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_3156_1_639 p)

private theorem ec70722_3156_1_645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_639 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_639 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_3156_1_639 p)

private theorem ec70722_3156_1_646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_639 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_639 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_3156_1_639 p)

private theorem ec70722_3156_1_647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_3156_1_639 p)

private theorem ec70722_3156_1_649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16948) ec70722_3156_1_96 (ec70722_3156_1_534 p) ec70722_3156_1_64 ec70722_3156_1_425 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_548 p ec70722_3156_1_64 (ec70722_3156_1_229 p) ec70722_3156_1_425 (ec70722_3156_1_551 p)

private theorem ec70722_3156_1_653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46928) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46928) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p)

private theorem ec70722_3156_1_654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p) ec70722_3156_1_244 (ec70722_3156_1_651 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p)

private theorem ec70722_3156_1_656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46928) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46928) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_244 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p)

private theorem ec70722_3156_1_657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 46928) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 46928) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 46928) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_244 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p)

private theorem ec70722_3156_1_658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_655 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_655 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_3156_1_655 p)

private theorem ec70722_3156_1_659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_3156_1_655 p)

private theorem ec70722_3156_1_660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_655 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_655 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_3156_1_655 p)

private theorem ec70722_3156_1_661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_3156_1_655 p)

private theorem ec70722_3156_1_662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_655 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_655 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_3156_1_655 p)

private theorem ec70722_3156_1_663 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_655 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_655 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_3156_1_655 p)

private theorem ec70722_3156_1_664 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p) ec70722_3156_1_247 (ec70722_3156_1_652 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p)

private theorem ec70722_3156_1_666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329136) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329136) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_247 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p)

private theorem ec70722_3156_1_667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329136) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329136) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_247 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p)

private theorem ec70722_3156_1_668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 329136) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 329136) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 329136) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p)

private theorem ec70722_3156_1_669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_665 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_665 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_3156_1_665 p)

private theorem ec70722_3156_1_670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_665 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_665 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_3156_1_665 p)

private theorem ec70722_3156_1_671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_3156_1_665 p)

private theorem ec70722_3156_1_672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_665 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_665 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_3156_1_665 p)

private theorem ec70722_3156_1_673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_3156_1_665 p)

private theorem ec70722_3156_1_674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_665 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_3156_1_665 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_3156_1_665 p)

private theorem ec70722_3156_1_675 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 11572) ec70722_3156_1_104 ec70722_3156_1_403 ec70722_3156_1_20 ec70722_3156_1_132 :=
  ec70722_3156_1_434 ec70722_3156_1_20 ec70722_3156_1_24 ec70722_3156_1_132 ec70722_3156_1_621

private theorem ec70722_3156_1_676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 (ec70722_3156_1_492 p) ec70722_3156_1_13 (ec70722_3156_1_145 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_517 p ec70722_3156_1_13 ec70722_3156_1_56 (ec70722_3156_1_145 p) (ec70722_3156_1_615 p)

private theorem ec70722_3156_1_677 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9012) ec70722_3156_1_59 ec70722_3156_1_483 ec70722_3156_1_13 ec70722_3156_1_126 :=
  ec70722_3156_1_506 ec70722_3156_1_13 ec70722_3156_1_364 ec70722_3156_1_126 ec70722_3156_1_613

private theorem ec70722_3156_1_681 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11572) ec70722_3156_1_104 ec70722_3156_1_403) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_3156_1_56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_104 (nat_lit 1)) :=
  ec70722_3156_1_440 (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec70722_3156_1_675

private theorem ec70722_3156_1_682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16948) ec70722_3156_1_96 (ec70722_3156_1_534 p) ec70722_3156_1_42 ec70722_3156_1_262 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_548 p ec70722_3156_1_42 ec70722_3156_1_235 ec70722_3156_1_262 (ec70722_3156_1_649 p)

private theorem ec70722_3156_1_686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16948) ec70722_3156_1_96 (ec70722_3156_1_534 p) ec70722_3156_1_11 ec70722_3156_1_144 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_548 p ec70722_3156_1_11 ec70722_3156_1_85 ec70722_3156_1_144 (ec70722_3156_1_682 p)

private theorem ec70722_3156_1_687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16948) ec70722_3156_1_96 (ec70722_3156_1_534 p)) ec70722_3156_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_96 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_547 p (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16948)) (ec70722_3156_1_686 p)

private theorem ec70722_3156_1_688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p) ec70722_3156_1_160 (ec70722_3156_1_606 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_624 p ec70722_3156_1_160 (ec70722_3156_1_221 p) (ec70722_3156_1_606 p) (ec70722_3156_1_625 p)

private theorem ec70722_3156_1_689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p)) (ec70722_3156_1_221 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_188 ec70722_3156_1_160) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_626 p ec70722_3156_1_160 (ec70722_3156_1_221 p) (ec70722_3156_1_606 p) (ec70722_3156_1_625 p)

private theorem ec70722_3156_1_690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p) ec70722_3156_1_220 (ec70722_3156_1_607 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_638 p ec70722_3156_1_220 (ec70722_3156_1_229 p) (ec70722_3156_1_607 p) (ec70722_3156_1_642 p)

private theorem ec70722_3156_1_691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p) ec70722_3156_1_233 (ec70722_3156_1_620 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_653 p ec70722_3156_1_233 (ec70722_3156_1_229 p) (ec70722_3156_1_620 p) (ec70722_3156_1_654 p)

private theorem ec70722_3156_1_692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p) ec70722_3156_1_238 (ec70722_3156_1_617 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_668 p ec70722_3156_1_238 (ec70722_3156_1_254 p) (ec70722_3156_1_617 p) (ec70722_3156_1_664 p)

private theorem ec70722_3156_1_693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p) ec70722_3156_1_123 (ec70722_3156_1_594 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_624 p ec70722_3156_1_123 (ec70722_3156_1_240 p) (ec70722_3156_1_594 p) (ec70722_3156_1_688 p)

private theorem ec70722_3156_1_694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p) ec70722_3156_1_206 (ec70722_3156_1_602 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_638 p ec70722_3156_1_206 (ec70722_3156_1_28 p) (ec70722_3156_1_602 p) (ec70722_3156_1_690 p)

private theorem ec70722_3156_1_695 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p) ec70722_3156_1_217 (ec70722_3156_1_611 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_653 p ec70722_3156_1_217 (ec70722_3156_1_28 p) (ec70722_3156_1_611 p) (ec70722_3156_1_691 p)

private theorem ec70722_3156_1_696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p)) (ec70722_3156_1_28 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_244 ec70722_3156_1_217) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_657 p ec70722_3156_1_217 (ec70722_3156_1_28 p) (ec70722_3156_1_611 p) (ec70722_3156_1_691 p)

private theorem ec70722_3156_1_697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p) ec70722_3156_1_215 (ec70722_3156_1_609 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_668 p ec70722_3156_1_215 (ec70722_3156_1_28 p) (ec70722_3156_1_609 p) (ec70722_3156_1_692 p)

private theorem ec70722_3156_1_698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p)) (ec70722_3156_1_28 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_247 ec70722_3156_1_215) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_667 p ec70722_3156_1_215 (ec70722_3156_1_28 p) (ec70722_3156_1_609 p) (ec70722_3156_1_692 p)

private theorem ec70722_3156_1_699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p) ec70722_3156_1_94 (ec70722_3156_1_574 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_624 p ec70722_3156_1_94 (ec70722_3156_1_320 p) (ec70722_3156_1_574 p) (ec70722_3156_1_693 p)

private theorem ec70722_3156_1_700 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3156_1_354 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec70722_3156_1_37 ec70722_3156_1_429 (Nat.add ec70722_3156_1_152 ec70722_3156_1_218) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3156_1_354 (nat_lit 0) (ec70722_3156_1_54 ec70722_3156_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec70722_3156_1_472) (ec70722_3156_1_470 ec70722_3156_1_4 ec70722_3156_1_354 ec70722_3156_1_129 ec70722_3156_1_468) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_3156_1_472 ec70722_3156_1_152 ec70722_3156_1_218 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_3156_1_472 ec70722_3156_1_95 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_3156_1_472 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3156_1_56 (nat_lit 0) ec70722_3156_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec70722_3156_1_472) (ec70722_3156_1_473 (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec70722_3156_1_600) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_3156_1_472 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec70722_3156_1_56) ec70722_3156_1_354 ec70722_3156_1_97 ec70722_3156_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_3156_1_472 ec70722_3156_1_56 ec70722_3156_1_66 (nat_lit 10000000000) (ec70722_3156_1_470 (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec70722_3156_1_600)) (ec70722_3156_1_473 ec70722_3156_1_4 ec70722_3156_1_354 ec70722_3156_1_129 ec70722_3156_1_468) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec70722_3156_1_354 ec70722_3156_1_56 Bool.false (nat_lit 10000000000) (nat_lit 0) ec70722_3156_1_301)))

private theorem ec70722_3156_1_701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p) ec70722_3156_1_193 (ec70722_3156_1_589 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_638 p ec70722_3156_1_193 ec70722_3156_1_27 (ec70722_3156_1_589 p) (ec70722_3156_1_694 p)

private theorem ec70722_3156_1_702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70722_3156_1_354) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_3156_1_36 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.true ec70722_3156_1_354 (ec70722_3156_1_36 p) (OAI.NumberTheory.ABC.Effective.Params.s_lo p) ec70722_3156_1_700

private theorem ec70722_3156_1_703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_3156_1_36 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3156_1_354 (ec70722_3156_1_36 p) ec70722_3156_1_700 (OAI.NumberTheory.ABC.Effective.Params.s_lo p)

private theorem ec70722_3156_1_704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_3156_1_36 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.true (ec70722_3156_1_36 p) (OAI.NumberTheory.ABC.Effective.Params.X p) sx (ec70722_3156_1_703 p)

private theorem ec70722_3156_1_705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_3156_1_36 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec70722_3156_1_703 p) sx

private theorem ec70722_3156_1_706 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3156_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ (ec70722_3156_1_153 p).1 (ec70722_3156_1_705 p sx)

private theorem ec70722_3156_1_707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_3156_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ (ec70722_3156_1_154 p).1 (ec70722_3156_1_705 p sx)

private theorem ec70722_3156_1_708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p) ec70722_3156_1_65 (ec70722_3156_1_414 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_624 p ec70722_3156_1_65 (ec70722_3156_1_467 p) (ec70722_3156_1_414 p) (ec70722_3156_1_699 p)

private theorem ec70722_3156_1_709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p) ec70722_3156_1_204 (ec70722_3156_1_603 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_653 p ec70722_3156_1_204 (ec70722_3156_1_237 p) (ec70722_3156_1_603 p) (ec70722_3156_1_695 p)

private theorem ec70722_3156_1_710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p) ec70722_3156_1_208 (ec70722_3156_1_604 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_668 p ec70722_3156_1_208 (ec70722_3156_1_237 p) (ec70722_3156_1_604 p) (ec70722_3156_1_697 p)

private theorem ec70722_3156_1_711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p) ec70722_3156_1_162 (ec70722_3156_1_581 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_638 p ec70722_3156_1_162 ec70722_3156_1_23 (ec70722_3156_1_581 p) (ec70722_3156_1_701 p)

private theorem ec70722_3156_1_712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p)) (ec70722_3156_1_219 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_188 ec70722_3156_1_46) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_626 p ec70722_3156_1_46 (ec70722_3156_1_219 p) (ec70722_3156_1_230 p) (ec70722_3156_1_708 p)

private theorem ec70722_3156_1_713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p) ec70722_3156_1_46 (ec70722_3156_1_230 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_624 p ec70722_3156_1_46 (ec70722_3156_1_219 p) (ec70722_3156_1_230 p) (ec70722_3156_1_708 p)

private theorem ec70722_3156_1_714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p) ec70722_3156_1_186 (ec70722_3156_1_587 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_653 p ec70722_3156_1_186 ec70722_3156_1_27 (ec70722_3156_1_587 p) (ec70722_3156_1_709 p)

private theorem ec70722_3156_1_715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p) ec70722_3156_1_125 (ec70722_3156_1_572 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_638 p ec70722_3156_1_125 ec70722_3156_1_26 (ec70722_3156_1_572 p) (ec70722_3156_1_711 p)

private theorem ec70722_3156_1_716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p) ec70722_3156_1_187 (ec70722_3156_1_588 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_668 p ec70722_3156_1_187 ec70722_3156_1_27 (ec70722_3156_1_588 p) (ec70722_3156_1_710 p)

private theorem ec70722_3156_1_717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p) ec70722_3156_1_22 ec70722_3156_1_136 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_624 p ec70722_3156_1_22 (ec70722_3156_1_36 p) ec70722_3156_1_136 (ec70722_3156_1_713 p)

private theorem ec70722_3156_1_718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p) ec70722_3156_1_98 (ec70722_3156_1_562 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_638 p ec70722_3156_1_98 ec70722_3156_1_24 (ec70722_3156_1_562 p) (ec70722_3156_1_715 p)

private theorem ec70722_3156_1_719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p) ec70722_3156_1_173 (ec70722_3156_1_580 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_653 p ec70722_3156_1_173 ec70722_3156_1_23 (ec70722_3156_1_580 p) (ec70722_3156_1_714 p)

private theorem ec70722_3156_1_720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p) ec70722_3156_1_161 (ec70722_3156_1_582 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_668 p ec70722_3156_1_161 ec70722_3156_1_23 (ec70722_3156_1_582 p) (ec70722_3156_1_716 p)

private theorem ec70722_3156_1_721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_3156_1_235) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_234 ec70722_3156_1_73) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_641 p ec70722_3156_1_73 ec70722_3156_1_235 (ec70722_3156_1_491 p) (ec70722_3156_1_718 p)

private theorem ec70722_3156_1_722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p) ec70722_3156_1_73 (ec70722_3156_1_491 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_638 p ec70722_3156_1_73 ec70722_3156_1_235 (ec70722_3156_1_491 p) (ec70722_3156_1_718 p)

private theorem ec70722_3156_1_723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p) ec70722_3156_1_134 (ec70722_3156_1_571 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_653 p ec70722_3156_1_134 ec70722_3156_1_26 (ec70722_3156_1_571 p) (ec70722_3156_1_719 p)

private theorem ec70722_3156_1_724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p) ec70722_3156_1_143 (ec70722_3156_1_573 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_668 p ec70722_3156_1_143 ec70722_3156_1_26 (ec70722_3156_1_573 p) (ec70722_3156_1_720 p)

private theorem ec70722_3156_1_725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p) ec70722_3156_1_44 (ec70722_3156_1_246 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_638 p ec70722_3156_1_44 ec70722_3156_1_364 (ec70722_3156_1_246 p) (ec70722_3156_1_722 p)

private theorem ec70722_3156_1_726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p) ec70722_3156_1_102 (ec70722_3156_1_560 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_653 p ec70722_3156_1_102 ec70722_3156_1_24 (ec70722_3156_1_560 p) (ec70722_3156_1_723 p)

private theorem ec70722_3156_1_727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p) ec70722_3156_1_109 (ec70722_3156_1_561 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_668 p ec70722_3156_1_109 ec70722_3156_1_24 (ec70722_3156_1_561 p) (ec70722_3156_1_724 p)

private theorem ec70722_3156_1_728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p) ec70722_3156_1_8 (ec70722_3156_1_147 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_638 p ec70722_3156_1_8 ec70722_3156_1_56 (ec70722_3156_1_147 p) (ec70722_3156_1_725 p)

private theorem ec70722_3156_1_729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p)) (ec70722_3156_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_234 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_640 p (nat_lit 1) (ec70722_3156_1_67 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48336)) (ec70722_3156_1_728 p)

private theorem ec70722_3156_1_730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p) ec70722_3156_1_61 (ec70722_3156_1_493 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_653 p ec70722_3156_1_61 ec70722_3156_1_235 (ec70722_3156_1_493 p) (ec70722_3156_1_726 p)

private theorem ec70722_3156_1_731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p)) ec70722_3156_1_235 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_244 ec70722_3156_1_61) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_657 p ec70722_3156_1_61 ec70722_3156_1_235 (ec70722_3156_1_493 p) (ec70722_3156_1_726 p)

private theorem ec70722_3156_1_732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_3156_1_235) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_244 ec70722_3156_1_61) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_656 p ec70722_3156_1_61 ec70722_3156_1_235 (ec70722_3156_1_493 p) (ec70722_3156_1_726 p)

private theorem ec70722_3156_1_733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p) ec70722_3156_1_69 (ec70722_3156_1_490 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_668 p ec70722_3156_1_69 ec70722_3156_1_235 (ec70722_3156_1_490 p) (ec70722_3156_1_727 p)

private theorem ec70722_3156_1_734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p)) ec70722_3156_1_235 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_3156_1_247 ec70722_3156_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_667 p ec70722_3156_1_69 ec70722_3156_1_235 (ec70722_3156_1_490 p) (ec70722_3156_1_727 p)

private theorem ec70722_3156_1_735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_3156_1_235) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_3156_1_247 ec70722_3156_1_69) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_666 p ec70722_3156_1_69 ec70722_3156_1_235 (ec70722_3156_1_490 p) (ec70722_3156_1_727 p)

private theorem ec70722_3156_1_736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p) ec70722_3156_1_43 (ec70722_3156_1_250 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_653 p ec70722_3156_1_43 ec70722_3156_1_364 (ec70722_3156_1_250 p) (ec70722_3156_1_730 p)

private theorem ec70722_3156_1_737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p) ec70722_3156_1_45 (ec70722_3156_1_259 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_668 p ec70722_3156_1_45 ec70722_3156_1_364 (ec70722_3156_1_259 p) (ec70722_3156_1_733 p)

private theorem ec70722_3156_1_738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p) ec70722_3156_1_10 (ec70722_3156_1_146 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_653 p ec70722_3156_1_10 ec70722_3156_1_56 (ec70722_3156_1_146 p) (ec70722_3156_1_736 p)

private theorem ec70722_3156_1_739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p) ec70722_3156_1_17 (ec70722_3156_1_151 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_668 p ec70722_3156_1_17 ec70722_3156_1_56 (ec70722_3156_1_151 p) (ec70722_3156_1_737 p)

private theorem ec70722_3156_1_740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec70722_3156_1_364 (ec70722_3156_1_67 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add ec70722_3156_1_300 ec70722_3156_1_268) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_669 p ec70722_3156_1_364 (ec70722_3156_1_67 p) ec70722_3156_1_300 ec70722_3156_1_268 (ec70722_3156_1_666 p ec70722_3156_1_45 ec70722_3156_1_364 (ec70722_3156_1_259 p) (ec70722_3156_1_733 p)) (ec70722_3156_1_667 p (nat_lit 1) (ec70722_3156_1_67 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 329136)) (ec70722_3156_1_739 p))

private theorem ec70722_3156_1_741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) ec70722_3156_1_484 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) (Nat.add ec70722_3156_1_432 ec70722_3156_1_484) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_643 p ec70722_3156_1_432 ec70722_3156_1_484 Bool.false Bool.false (ec70722_3156_1_647 p ec70722_3156_1_424 Bool.false (nat_lit 127) (ec70722_3156_1_645 p ec70722_3156_1_364 (ec70722_3156_1_67 p) ec70722_3156_1_293 ec70722_3156_1_253 (ec70722_3156_1_641 p ec70722_3156_1_44 ec70722_3156_1_364 (ec70722_3156_1_246 p) (ec70722_3156_1_722 p)) (ec70722_3156_1_729 p) (ec70722_3156_1_702 p)))

private theorem ec70722_3156_1_742 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70722_3156_1_503 (Nat.add ec70722_3156_1_295 ec70722_3156_1_296) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_3156_1_503 ec70722_3156_1_295 ec70722_3156_1_296 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec70722_3156_1_503 ec70722_3156_1_84 ec70722_3156_1_55 ec70722_3156_1_142 ec70722_3156_1_189 (ec70722_3156_1_511 ec70722_3156_1_56 ec70722_3156_1_103 (nat_lit 2125) (ec70722_3156_1_507 (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec70722_3156_1_677)) (ec70722_3156_1_510 ec70722_3156_1_24 ec70722_3156_1_159 (nat_lit 64) (ec70722_3156_1_505 ec70722_3156_1_39 ec70722_3156_1_24 ec70722_3156_1_433 ec70722_3156_1_508)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 11572) ec70722_3156_1_104 ec70722_3156_1_403 (Nat.add ec70722_3156_1_313 ec70722_3156_1_538) ec70722_3156_1_84 ec70722_3156_1_55 (Nat.mul (nat_lit 2125) ec70722_3156_1_137) (Nat.mul (nat_lit 64) ec70722_3156_1_175) (ec70722_3156_1_445 ec70722_3156_1_56 ec70722_3156_1_137 (nat_lit 2125) (ec70722_3156_1_437 (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11572)) ec70722_3156_1_675)) (ec70722_3156_1_447 ec70722_3156_1_24 ec70722_3156_1_175 (nat_lit 64) (ec70722_3156_1_440 ec70722_3156_1_20 ec70722_3156_1_24 ec70722_3156_1_132 ec70722_3156_1_621)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec70722_3156_1_443 ec70722_3156_1_313 ec70722_3156_1_538 Bool.false Bool.false (ec70722_3156_1_444 ec70722_3156_1_289 Bool.false (nat_lit 639) (ec70722_3156_1_446 ec70722_3156_1_56 ec70722_3156_1_26 ec70722_3156_1_135 ec70722_3156_1_191 ec70722_3156_1_681 (ec70722_3156_1_437 ec70722_3156_1_32 ec70722_3156_1_26 ec70722_3156_1_228 ec70722_3156_1_590) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 ec70722_3156_1_56 ec70722_3156_1_235 ec70722_3156_1_26 ec70722_3156_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec70722_3156_1_26 ec70722_3156_1_235 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.true))))) (ec70722_3156_1_443 ec70722_3156_1_336 ec70722_3156_1_428 Bool.false Bool.false (ec70722_3156_1_446 ec70722_3156_1_76 ec70722_3156_1_52 ec70722_3156_1_165 ec70722_3156_1_214 (ec70722_3156_1_447 ec70722_3156_1_56 ec70722_3156_1_135 (nat_lit 1485) ec70722_3156_1_681) (ec70722_3156_1_445 ec70722_3156_1_23 ec70722_3156_1_201 (nat_lit 64) (ec70722_3156_1_437 ec70722_3156_1_70 ec70722_3156_1_23 ec70722_3156_1_319 ec70722_3156_1_435)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 17512) ec70722_3156_1_71 ec70722_3156_1_327 (Nat.add ec70722_3156_1_317 ec70722_3156_1_315) ec70722_3156_1_76 ec70722_3156_1_52 (Nat.mul (nat_lit 1485) ec70722_3156_1_110) (Nat.mul (nat_lit 64) ec70722_3156_1_119) (ec70722_3156_1_385 ec70722_3156_1_56 ec70722_3156_1_110 (nat_lit 1485) (ec70722_3156_1_377 (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec70722_3156_1_599)) (ec70722_3156_1_390 ec70722_3156_1_23 ec70722_3156_1_119 (nat_lit 64) (ec70722_3156_1_375 ec70722_3156_1_2 ec70722_3156_1_23 ec70722_3156_1_133 ec70722_3156_1_565)) (nat_lit 1) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_3156_1_378 ec70722_3156_1_317 ec70722_3156_1_315 Bool.false Bool.false (ec70722_3156_1_383 ec70722_3156_1_281 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec70722_3156_1_378 ec70722_3156_1_77 ec70722_3156_1_48 ec70722_3156_1_127 ec70722_3156_1_190 (ec70722_3156_1_390 ec70722_3156_1_56 ec70722_3156_1_105 (nat_lit 297) (ec70722_3156_1_375 (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17512)) ec70722_3156_1_599)) (ec70722_3156_1_385 ec70722_3156_1_27 ec70722_3156_1_158 (nat_lit 128) (ec70722_3156_1_377 ec70722_3156_1_33 ec70722_3156_1_27 ec70722_3156_1_227 ec70722_3156_1_373)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 5776) ec70722_3156_1_62 ec70722_3156_1_417 (Nat.add ec70722_3156_1_265 ec70722_3156_1_308) ec70722_3156_1_77 ec70722_3156_1_48 (Nat.mul (nat_lit 297) ec70722_3156_1_111) (Nat.mul (nat_lit 128) ec70722_3156_1_171) (ec70722_3156_1_462 ec70722_3156_1_56 ec70722_3156_1_111 (nat_lit 297) (ec70722_3156_1_456 (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec70722_3156_1_635)) (ec70722_3156_1_464 ec70722_3156_1_27 ec70722_3156_1_171 (nat_lit 128) (ec70722_3156_1_457 ec70722_3156_1_40 ec70722_3156_1_27 ec70722_3156_1_356 ec70722_3156_1_450)) (nat_lit 1) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_3156_1_448 ec70722_3156_1_265 ec70722_3156_1_308 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_3156_1_448 ec70722_3156_1_231 Bool.false (nat_lit 593) (ec70722_3156_1_465 ec70722_3156_1_56 ec70722_3156_1_235 ec70722_3156_1_107 ec70722_3156_1_121 (ec70722_3156_1_457 (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec70722_3156_1_635) (ec70722_3156_1_456 ec70722_3156_1_14 ec70722_3156_1_235 ec70722_3156_1_131 ec70722_3156_1_596) ec70722_3156_1_475)) (ec70722_3156_1_465 ec70722_3156_1_260 ec70722_3156_1_47 ec70722_3156_1_170 ec70722_3156_1_194 (ec70722_3156_1_464 ec70722_3156_1_235 ec70722_3156_1_138 (nat_lit 594) (ec70722_3156_1_457 ec70722_3156_1_14 ec70722_3156_1_235 ec70722_3156_1_131 ec70722_3156_1_596)) (ec70722_3156_1_462 ec70722_3156_1_27 ec70722_3156_1_167 (nat_lit 256) (ec70722_3156_1_456 ec70722_3156_1_40 ec70722_3156_1_27 ec70722_3156_1_356 ec70722_3156_1_450)) ec70722_3156_1_155))))) (ec70722_3156_1_383 ec70722_3156_1_283 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_3156_1_378 ec70722_3156_1_49 ec70722_3156_1_23 ec70722_3156_1_192 ec70722_3156_1_128 (ec70722_3156_1_390 ec70722_3156_1_27 ec70722_3156_1_157 (nat_lit 10) (ec70722_3156_1_375 ec70722_3156_1_33 ec70722_3156_1_27 ec70722_3156_1_227 ec70722_3156_1_373)) (ec70722_3156_1_377 ec70722_3156_1_2 ec70722_3156_1_23 ec70722_3156_1_133 ec70722_3156_1_565) ec70722_3156_1_80))))) (ec70722_3156_1_444 ec70722_3156_1_419 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_3156_1_441 ec70722_3156_1_118 ec70722_3156_1_24 ec70722_3156_1_353 ec70722_3156_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec70722_3156_1_441 ec70722_3156_1_50 ec70722_3156_1_23 ec70722_3156_1_200 ec70722_3156_1_205 (ec70722_3156_1_447 ec70722_3156_1_26 ec70722_3156_1_196 (nat_lit 10) (ec70722_3156_1_440 ec70722_3156_1_32 ec70722_3156_1_26 ec70722_3156_1_228 ec70722_3156_1_590)) (ec70722_3156_1_440 ec70722_3156_1_70 ec70722_3156_1_23 ec70722_3156_1_319 ec70722_3156_1_435)) (ec70722_3156_1_437 ec70722_3156_1_20 ec70722_3156_1_24 ec70722_3156_1_132 ec70722_3156_1_621) ec70722_3156_1_149)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_3156_1_503 ec70722_3156_1_274 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_3156_1_503 ec70722_3156_1_24 ec70722_3156_1_364 ec70722_3156_1_179 ec70722_3156_1_124 (ec70722_3156_1_507 ec70722_3156_1_39 ec70722_3156_1_24 ec70722_3156_1_433 ec70722_3156_1_508) (ec70722_3156_1_505 ec70722_3156_1_13 ec70722_3156_1_364 ec70722_3156_1_126 ec70722_3156_1_613) ec70722_3156_1_497))

private theorem ec70722_3156_1_743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec70722_3156_1_24 ec70722_3156_1_118 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_514 ec70722_3156_1_339) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_662 p ec70722_3156_1_118 ec70722_3156_1_24 ec70722_3156_1_514 ec70722_3156_1_339 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec70722_3156_1_655 p) ec70722_3156_1_50 ec70722_3156_1_23 ec70722_3156_1_359 ec70722_3156_1_362 (ec70722_3156_1_658 p ec70722_3156_1_26 ec70722_3156_1_349 (nat_lit 10) (ec70722_3156_1_656 p ec70722_3156_1_134 ec70722_3156_1_26 (ec70722_3156_1_571 p) (ec70722_3156_1_719 p))) (ec70722_3156_1_656 p ec70722_3156_1_173 ec70722_3156_1_23 (ec70722_3156_1_580 p) (ec70722_3156_1_714 p))) (ec70722_3156_1_657 p ec70722_3156_1_102 ec70722_3156_1_24 (ec70722_3156_1_560 p) (ec70722_3156_1_723 p))

private theorem ec70722_3156_1_744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_514 ec70722_3156_1_339) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_743 p ec70722_3156_1_149

private theorem ec70722_3156_1_745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec70722_3156_1_24 ec70722_3156_1_118 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add ec70722_3156_1_515 ec70722_3156_1_335) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_674 p ec70722_3156_1_118 ec70722_3156_1_24 ec70722_3156_1_515 ec70722_3156_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec70722_3156_1_665 p) ec70722_3156_1_50 ec70722_3156_1_23 ec70722_3156_1_363 ec70722_3156_1_357 (ec70722_3156_1_670 p ec70722_3156_1_26 ec70722_3156_1_351 (nat_lit 10) (ec70722_3156_1_666 p ec70722_3156_1_143 ec70722_3156_1_26 (ec70722_3156_1_573 p) (ec70722_3156_1_720 p))) (ec70722_3156_1_666 p ec70722_3156_1_161 ec70722_3156_1_23 (ec70722_3156_1_582 p) (ec70722_3156_1_716 p))) (ec70722_3156_1_667 p ec70722_3156_1_109 ec70722_3156_1_24 (ec70722_3156_1_561 p) (ec70722_3156_1_724 p))

private theorem ec70722_3156_1_746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add ec70722_3156_1_515 ec70722_3156_1_335) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_745 p ec70722_3156_1_149

private theorem ec70722_3156_1_747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) (Nat.add ec70722_3156_1_485 ec70722_3156_1_526) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_643 p ec70722_3156_1_485 ec70722_3156_1_526 Bool.false Bool.false (ec70722_3156_1_647 p ec70722_3156_1_480 Bool.false (nat_lit 1279) (ec70722_3156_1_644 p ec70722_3156_1_235 ec70722_3156_1_26 ec70722_3156_1_311 ec70722_3156_1_343 (ec70722_3156_1_721 p) (ec70722_3156_1_640 p ec70722_3156_1_125 ec70722_3156_1_26 (ec70722_3156_1_572 p) (ec70722_3156_1_711 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.true))) (ec70722_3156_1_647 p ec70722_3156_1_516 Bool.false (nat_lit 127) (ec70722_3156_1_644 p ec70722_3156_1_49 ec70722_3156_1_23 ec70722_3156_1_370 ec70722_3156_1_348 (ec70722_3156_1_646 p ec70722_3156_1_27 ec70722_3156_1_360 (nat_lit 10) (ec70722_3156_1_641 p ec70722_3156_1_193 ec70722_3156_1_27 (ec70722_3156_1_589 p) (ec70722_3156_1_694 p))) (ec70722_3156_1_640 p ec70722_3156_1_162 ec70722_3156_1_23 (ec70722_3156_1_581 p) (ec70722_3156_1_701 p)) ec70722_3156_1_80))

private theorem ec70722_3156_1_748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.mul (Nat.succ (nat_lit 127)) ec70722_3156_1_566) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_661 p ec70722_3156_1_566 Bool.false (nat_lit 127) (ec70722_3156_1_744 p)

private theorem ec70722_3156_1_749 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.mul (Nat.succ (nat_lit 895)) ec70722_3156_1_567) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_673 p ec70722_3156_1_567 Bool.false (nat_lit 895) (ec70722_3156_1_746 p)

private theorem ec70722_3156_1_750 :
    @LE.le Real Real.instLE ec70722_3156_1_84 ec70722_3156_1_374 :=
  ec70722_3156_1_88 ec70722_3156_1_483 (Nat.add ec70722_3156_1_295 ec70722_3156_1_296) ec70722_3156_1_84 ec70722_3156_1_374 ec70722_3156_1_130 (Nat.mul (nat_lit 64) ec70722_3156_1_140) (ec70722_3156_1_510 ec70722_3156_1_56 ec70722_3156_1_100 (nat_lit 2125) (ec70722_3156_1_505 (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) ec70722_3156_1_677)) (ec70722_3156_1_511 ec70722_3156_1_364 ec70722_3156_1_140 (nat_lit 64) (ec70722_3156_1_507 ec70722_3156_1_13 ec70722_3156_1_364 ec70722_3156_1_126 ec70722_3156_1_613)) (nat_lit 0) ((by decide +kernel)) Bool.false ec70722_3156_1_742

private theorem ec70722_3156_1_751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_299 ec70722_3156_1_277) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_663 p ec70722_3156_1_364 (ec70722_3156_1_67 p) ec70722_3156_1_299 ec70722_3156_1_277 (ec70722_3156_1_656 p ec70722_3156_1_43 ec70722_3156_1_364 (ec70722_3156_1_250 p) (ec70722_3156_1_730 p)) (ec70722_3156_1_657 p (nat_lit 1) (ec70722_3156_1_67 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46928)) (ec70722_3156_1_738 p)) (ec70722_3156_1_702 p)

private theorem ec70722_3156_1_752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add ec70722_3156_1_300 ec70722_3156_1_268) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_740 p (ec70722_3156_1_702 p)

private theorem ec70722_3156_1_753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) ec70722_3156_1_608 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) (Nat.add ec70722_3156_1_586 ec70722_3156_1_608) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_643 p ec70722_3156_1_586 ec70722_3156_1_608 Bool.false Bool.false (ec70722_3156_1_747 p)

private theorem ec70722_3156_1_754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.mul (Nat.succ (nat_lit 127)) ec70722_3156_1_436) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_661 p ec70722_3156_1_436 Bool.false (nat_lit 127) (ec70722_3156_1_751 p)

private theorem ec70722_3156_1_755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) ec70722_3156_1_593 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_570 ec70722_3156_1_593) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_659 p ec70722_3156_1_570 ec70722_3156_1_593 Bool.false Bool.false (ec70722_3156_1_748 p)

private theorem ec70722_3156_1_756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.mul (Nat.succ (nat_lit 895)) ec70722_3156_1_438) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_673 p ec70722_3156_1_438 Bool.false (nat_lit 895) (ec70722_3156_1_752 p)

private theorem ec70722_3156_1_757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) ec70722_3156_1_592 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add ec70722_3156_1_569 ec70722_3156_1_592) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_671 p ec70722_3156_1_569 ec70722_3156_1_592 Bool.false Bool.false (ec70722_3156_1_749 p)

private theorem ec70722_3156_1_758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) ec70722_3156_1_502 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_466 ec70722_3156_1_502) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_659 p ec70722_3156_1_466 ec70722_3156_1_502 Bool.false Bool.false (ec70722_3156_1_754 p)

private theorem ec70722_3156_1_759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_522 p) (Nat.add ec70722_3156_1_169 ec70722_3156_1_189) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_528 p ec70722_3156_1_84 ec70722_3156_1_374 ec70722_3156_1_169 ec70722_3156_1_189 (ec70722_3156_1_525 p ec70722_3156_1_56 ec70722_3156_1_140 (nat_lit 2125) (ec70722_3156_1_520 p ec70722_3156_1_13 ec70722_3156_1_56 (ec70722_3156_1_145 p) (ec70722_3156_1_615 p))) (ec70722_3156_1_523 p ec70722_3156_1_364 ec70722_3156_1_159 (nat_lit 64) (ec70722_3156_1_518 p ec70722_3156_1_39 ec70722_3156_1_364 (ec70722_3156_1_245 p) (ec70722_3156_1_519 p))) ec70722_3156_1_750

private theorem ec70722_3156_1_760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) ec70722_3156_1_501 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add ec70722_3156_1_459 ec70722_3156_1_501) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_671 p ec70722_3156_1_459 ec70722_3156_1_501 Bool.false Bool.false (ec70722_3156_1_756 p)

private theorem ec70722_3156_1_761 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) (Nat.add ec70722_3156_1_312 ec70722_3156_1_460) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_643 p ec70722_3156_1_312 ec70722_3156_1_460 Bool.true Bool.false (ec70722_3156_1_647 p ec70722_3156_1_292 Bool.true (nat_lit 4249) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_3156_1_639 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3156_1_56 (nat_lit 0) ec70722_3156_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_3156_1_639 p)) (ec70722_3156_1_640 p ec70722_3156_1_8 ec70722_3156_1_56 (ec70722_3156_1_147 p) (ec70722_3156_1_725 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec70722_3156_1_647 p ec70722_3156_1_439 Bool.false (nat_lit 4249) (ec70722_3156_1_644 p ec70722_3156_1_56 ec70722_3156_1_235 ec70722_3156_1_273 ec70722_3156_1_310 (ec70722_3156_1_641 p ec70722_3156_1_8 ec70722_3156_1_56 (ec70722_3156_1_147 p) (ec70722_3156_1_725 p)) (ec70722_3156_1_640 p ec70722_3156_1_73 ec70722_3156_1_235 (ec70722_3156_1_491 p) (ec70722_3156_1_718 p)) ec70722_3156_1_330))

private theorem ec70722_3156_1_762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_522 p) ec70722_3156_1_280 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_522 p) (Nat.add ec70722_3156_1_304 ec70722_3156_1_280) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_3156_1_522 p) ec70722_3156_1_304 ec70722_3156_1_280 Bool.false Bool.false (ec70722_3156_1_759 p)

private theorem ec70722_3156_1_763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_556 ec70722_3156_1_486) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_659 p ec70722_3156_1_556 ec70722_3156_1_486 Bool.false Bool.false (ec70722_3156_1_661 p ec70722_3156_1_546 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec70722_3156_1_655 p) (ec70722_3156_1_229 p) (ec70722_3156_1_51 p) ec70722_3156_1_409 ec70722_3156_1_411 (ec70722_3156_1_656 p ec70722_3156_1_233 (ec70722_3156_1_229 p) (ec70722_3156_1_620 p) (ec70722_3156_1_654 p)) (ec70722_3156_1_660 p (ec70722_3156_1_28 p) ec70722_3156_1_392 (nat_lit 2) (ec70722_3156_1_696 p)) (ec70722_3156_1_180 p))) (ec70722_3156_1_661 p ec70722_3156_1_481 Bool.false (nat_lit 127) (ec70722_3156_1_662 p ec70722_3156_1_24 ec70722_3156_1_364 ec70722_3156_1_344 ec70722_3156_1_306 (ec70722_3156_1_656 p ec70722_3156_1_102 ec70722_3156_1_24 (ec70722_3156_1_560 p) (ec70722_3156_1_723 p)) (ec70722_3156_1_657 p ec70722_3156_1_43 ec70722_3156_1_364 (ec70722_3156_1_250 p) (ec70722_3156_1_730 p)) ec70722_3156_1_497))

private theorem ec70722_3156_1_764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add ec70722_3156_1_552 ec70722_3156_1_487) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_671 p ec70722_3156_1_552 ec70722_3156_1_487 Bool.false Bool.false (ec70722_3156_1_673 p ec70722_3156_1_545 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec70722_3156_1_665 p) (ec70722_3156_1_254 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70722_3156_1_28 p)) ec70722_3156_1_407 ec70722_3156_1_410 (ec70722_3156_1_666 p ec70722_3156_1_238 (ec70722_3156_1_254 p) (ec70722_3156_1_617 p) (ec70722_3156_1_664 p)) (ec70722_3156_1_672 p (ec70722_3156_1_28 p) ec70722_3156_1_393 (nat_lit 3) (ec70722_3156_1_698 p)) (ec70722_3156_1_29 p ec70722_3156_1_41 ((by decide +kernel))).2.2.1)) (ec70722_3156_1_673 p ec70722_3156_1_479 Bool.false (nat_lit 895) (ec70722_3156_1_674 p ec70722_3156_1_24 ec70722_3156_1_364 ec70722_3156_1_342 ec70722_3156_1_303 (ec70722_3156_1_666 p ec70722_3156_1_109 ec70722_3156_1_24 (ec70722_3156_1_561 p) (ec70722_3156_1_724 p)) (ec70722_3156_1_667 p ec70722_3156_1_45 ec70722_3156_1_364 (ec70722_3156_1_259 p) (ec70722_3156_1_733 p)) ec70722_3156_1_497))

private theorem ec70722_3156_1_765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) ec70722_3156_1_637 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) (Nat.add ec70722_3156_1_542 ec70722_3156_1_637) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_643 p ec70722_3156_1_542 ec70722_3156_1_637 Bool.true Bool.false (ec70722_3156_1_761 p)

private theorem ec70722_3156_1_766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_496 ec70722_3156_1_536) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_659 p ec70722_3156_1_496 ec70722_3156_1_536 Bool.false Bool.false (ec70722_3156_1_661 p ec70722_3156_1_489 Bool.false (nat_lit 1279) (ec70722_3156_1_662 p ec70722_3156_1_235 ec70722_3156_1_26 ec70722_3156_1_323 ec70722_3156_1_347 (ec70722_3156_1_732 p) (ec70722_3156_1_657 p ec70722_3156_1_134 ec70722_3156_1_26 (ec70722_3156_1_571 p) (ec70722_3156_1_719 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.true))) (ec70722_3156_1_661 p ec70722_3156_1_530 Bool.false (nat_lit 127) (ec70722_3156_1_662 p ec70722_3156_1_49 ec70722_3156_1_23 ec70722_3156_1_389 ec70722_3156_1_355 (ec70722_3156_1_658 p ec70722_3156_1_27 ec70722_3156_1_366 (nat_lit 10) (ec70722_3156_1_656 p ec70722_3156_1_186 ec70722_3156_1_27 (ec70722_3156_1_587 p) (ec70722_3156_1_709 p))) (ec70722_3156_1_657 p ec70722_3156_1_173 ec70722_3156_1_23 (ec70722_3156_1_580 p) (ec70722_3156_1_714 p)) ec70722_3156_1_80))

private theorem ec70722_3156_1_767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_522 p) (Nat.add ec70722_3156_1_304 ec70722_3156_1_280) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_762 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_3156_1_522 p) ec70722_3156_1_249 Bool.false (nat_lit 63) (ec70722_3156_1_528 p ec70722_3156_1_364 (ec70722_3156_1_67 p) ec70722_3156_1_179 ec70722_3156_1_100 (ec70722_3156_1_520 p ec70722_3156_1_39 ec70722_3156_1_364 (ec70722_3156_1_245 p) (ec70722_3156_1_519 p)) (ec70722_3156_1_518 p (nat_lit 1) (ec70722_3156_1_67 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec70722_3156_1_676 p)) (ec70722_3156_1_702 p)))

private theorem ec70722_3156_1_768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add ec70722_3156_1_498 ec70722_3156_1_535) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_671 p ec70722_3156_1_498 ec70722_3156_1_535 Bool.false Bool.false (ec70722_3156_1_673 p ec70722_3156_1_488 Bool.false (nat_lit 8959) (ec70722_3156_1_674 p ec70722_3156_1_235 ec70722_3156_1_26 ec70722_3156_1_318 ec70722_3156_1_346 (ec70722_3156_1_735 p) (ec70722_3156_1_667 p ec70722_3156_1_143 ec70722_3156_1_26 (ec70722_3156_1_573 p) (ec70722_3156_1_720 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.true))) (ec70722_3156_1_673 p ec70722_3156_1_532 Bool.false (nat_lit 895) (ec70722_3156_1_674 p ec70722_3156_1_49 ec70722_3156_1_23 ec70722_3156_1_384 ec70722_3156_1_361 (ec70722_3156_1_670 p ec70722_3156_1_27 ec70722_3156_1_369 (nat_lit 10) (ec70722_3156_1_666 p ec70722_3156_1_187 ec70722_3156_1_27 (ec70722_3156_1_588 p) (ec70722_3156_1_710 p))) (ec70722_3156_1_667 p ec70722_3156_1_161 ec70722_3156_1_23 (ec70722_3156_1_582 p) (ec70722_3156_1_716 p)) ec70722_3156_1_80))

private theorem ec70722_3156_1_769 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_332 ec70722_3156_1_478) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_659 p ec70722_3156_1_332 ec70722_3156_1_478 Bool.true Bool.false (ec70722_3156_1_661 p ec70722_3156_1_309 Bool.true (nat_lit 4217) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_3156_1_655 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3156_1_56 (nat_lit 0) ec70722_3156_1_294 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_3156_1_655 p)) (ec70722_3156_1_657 p ec70722_3156_1_10 ec70722_3156_1_56 (ec70722_3156_1_146 p) (ec70722_3156_1_736 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec70722_3156_1_661 p ec70722_3156_1_474 Bool.false (nat_lit 4217) (ec70722_3156_1_662 p ec70722_3156_1_56 ec70722_3156_1_235 ec70722_3156_1_286 ec70722_3156_1_325 (ec70722_3156_1_656 p ec70722_3156_1_10 ec70722_3156_1_56 (ec70722_3156_1_146 p) (ec70722_3156_1_736 p)) (ec70722_3156_1_731 p) ec70722_3156_1_330))

private theorem ec70722_3156_1_770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add ec70722_3156_1_329 ec70722_3156_1_477) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_671 p ec70722_3156_1_329 ec70722_3156_1_477 Bool.true Bool.false (ec70722_3156_1_673 p ec70722_3156_1_302 Bool.true (nat_lit 29493) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_3156_1_665 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3156_1_56 (nat_lit 0) ec70722_3156_1_282 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_3156_1_665 p)) (ec70722_3156_1_667 p ec70722_3156_1_17 ec70722_3156_1_56 (ec70722_3156_1_151 p) (ec70722_3156_1_737 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec70722_3156_1_673 p ec70722_3156_1_471 Bool.false (nat_lit 29493) (ec70722_3156_1_674 p ec70722_3156_1_56 ec70722_3156_1_235 ec70722_3156_1_288 ec70722_3156_1_326 (ec70722_3156_1_666 p ec70722_3156_1_17 ec70722_3156_1_56 (ec70722_3156_1_151 p) (ec70722_3156_1_737 p)) (ec70722_3156_1_734 p) ec70722_3156_1_330))

private theorem ec70722_3156_1_771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) (Nat.add ec70722_3156_1_476 ec70722_3156_1_564) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_643 p ec70722_3156_1_476 ec70722_3156_1_564 Bool.false Bool.false (ec70722_3156_1_647 p ec70722_3156_1_469 Bool.false (nat_lit 127) (ec70722_3156_1_644 p ec70722_3156_1_24 ec70722_3156_1_364 ec70722_3156_1_324 ec70722_3156_1_290 (ec70722_3156_1_641 p ec70722_3156_1_98 ec70722_3156_1_24 (ec70722_3156_1_562 p) (ec70722_3156_1_715 p)) (ec70722_3156_1_640 p ec70722_3156_1_44 ec70722_3156_1_364 (ec70722_3156_1_246 p) (ec70722_3156_1_722 p)) ec70722_3156_1_497)) (ec70722_3156_1_647 p ec70722_3156_1_563 Bool.false (nat_lit 127) (ec70722_3156_1_644 p ec70722_3156_1_118 ec70722_3156_1_24 ec70722_3156_1_499 ec70722_3156_1_321 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec70722_3156_1_639 p) ec70722_3156_1_50 ec70722_3156_1_23 ec70722_3156_1_350 ec70722_3156_1_352 (ec70722_3156_1_646 p ec70722_3156_1_26 ec70722_3156_1_334 (nat_lit 10) (ec70722_3156_1_641 p ec70722_3156_1_125 ec70722_3156_1_26 (ec70722_3156_1_572 p) (ec70722_3156_1_711 p))) (ec70722_3156_1_641 p ec70722_3156_1_162 ec70722_3156_1_23 (ec70722_3156_1_581 p) (ec70722_3156_1_701 p))) (ec70722_3156_1_640 p ec70722_3156_1_98 ec70722_3156_1_24 (ec70722_3156_1_562 p) (ec70722_3156_1_715 p)) ec70722_3156_1_149))

private theorem ec70722_3156_1_772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec70722_3156_1_84 (ec70722_3156_1_91 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_88 (ec70722_3156_1_492 p) (Nat.add ec70722_3156_1_304 ec70722_3156_1_280) ec70722_3156_1_84 (ec70722_3156_1_91 p) (Nat.mul (nat_lit 2125) ec70722_3156_1_124) (Nat.mul (nat_lit 64) ec70722_3156_1_103) (ec70722_3156_1_523 p ec70722_3156_1_56 ec70722_3156_1_124 (nat_lit 2125) (ec70722_3156_1_518 p ec70722_3156_1_13 ec70722_3156_1_56 (ec70722_3156_1_145 p) (ec70722_3156_1_615 p))) (ec70722_3156_1_525 p (ec70722_3156_1_67 p) ec70722_3156_1_103 (nat_lit 64) (ec70722_3156_1_520 p (nat_lit 1) (ec70722_3156_1_67 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec70722_3156_1_676 p))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec70722_3156_1_767 p)

private theorem ec70722_3156_1_773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) ec70722_3156_1_634 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_558 ec70722_3156_1_634) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_659 p ec70722_3156_1_558 ec70722_3156_1_634 Bool.true Bool.false (ec70722_3156_1_769 p)

private theorem ec70722_3156_1_774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_398 p) (Nat.add ec70722_3156_1_142 ec70722_3156_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_402 p ec70722_3156_1_84 (ec70722_3156_1_91 p) ec70722_3156_1_142 ec70722_3156_1_156 (ec70722_3156_1_401 p ec70722_3156_1_56 ec70722_3156_1_103 (nat_lit 2125) (ec70722_3156_1_399 p (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec70722_3156_1_605 p))) (ec70722_3156_1_400 p (ec70722_3156_1_67 p) ec70722_3156_1_124 (nat_lit 64) (ec70722_3156_1_394 p ec70722_3156_1_13 (ec70722_3156_1_67 p) ec70722_3156_1_126 (ec70722_3156_1_575 p))) (ec70722_3156_1_772 p)

private theorem ec70722_3156_1_775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_398 p) ec70722_3156_1_297 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_398 p) (Nat.add ec70722_3156_1_271 ec70722_3156_1_297) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_3156_1_398 p) ec70722_3156_1_271 ec70722_3156_1_297 Bool.false Bool.false (ec70722_3156_1_774 p)

private theorem ec70722_3156_1_776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) (Nat.add ec70722_3156_1_432 ec70722_3156_1_484) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_741 p (ec70722_3156_1_647 p ec70722_3156_1_482 Bool.false (nat_lit 255) (ec70722_3156_1_645 p (ec70722_3156_1_67 p) (ec70722_3156_1_28 p) ec70722_3156_1_256 ec70722_3156_1_365 (ec70722_3156_1_641 p (nat_lit 1) (ec70722_3156_1_67 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48336)) (ec70722_3156_1_728 p)) (ec70722_3156_1_640 p ec70722_3156_1_206 (ec70722_3156_1_28 p) (ec70722_3156_1_602 p) (ec70722_3156_1_690 p)) (ec70722_3156_1_704 p sx)))

private theorem ec70722_3156_1_777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_544 ec70722_3156_1_597) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_659 p ec70722_3156_1_544 ec70722_3156_1_597 Bool.false Bool.false (ec70722_3156_1_661 p ec70722_3156_1_541 Bool.false (nat_lit 15) (ec70722_3156_1_662 p (ec70722_3156_1_57 p) (ec70722_3156_1_237 p) ec70722_3156_1_408 ec70722_3156_1_388 (ec70722_3156_1_658 p (ec70722_3156_1_28 p) ec70722_3156_1_397 (nat_lit 10) (ec70722_3156_1_656 p ec70722_3156_1_217 (ec70722_3156_1_28 p) (ec70722_3156_1_611 p) (ec70722_3156_1_691 p))) (ec70722_3156_1_657 p ec70722_3156_1_204 (ec70722_3156_1_237 p) (ec70722_3156_1_603 p) (ec70722_3156_1_695 p)) (ec70722_3156_1_181 p))) (ec70722_3156_1_763 p)

private theorem ec70722_3156_1_778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add ec70722_3156_1_543 ec70722_3156_1_598) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_671 p ec70722_3156_1_543 ec70722_3156_1_598 Bool.false Bool.false (ec70722_3156_1_673 p ec70722_3156_1_540 Bool.false (nat_lit 127) (ec70722_3156_1_674 p (ec70722_3156_1_57 p) (ec70722_3156_1_237 p) ec70722_3156_1_406 ec70722_3156_1_379 (ec70722_3156_1_670 p (ec70722_3156_1_28 p) ec70722_3156_1_391 (nat_lit 10) (ec70722_3156_1_666 p ec70722_3156_1_215 (ec70722_3156_1_28 p) (ec70722_3156_1_609 p) (ec70722_3156_1_692 p))) (ec70722_3156_1_667 p ec70722_3156_1_208 (ec70722_3156_1_237 p) (ec70722_3156_1_604 p) (ec70722_3156_1_697 p)) (ec70722_3156_1_181 p))) (ec70722_3156_1_764 p)

private theorem ec70722_3156_1_779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_398 p) (Nat.add ec70722_3156_1_271 ec70722_3156_1_297) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_775 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_3156_1_398 p) ec70722_3156_1_272 Bool.false (nat_lit 63) (ec70722_3156_1_402 p (ec70722_3156_1_67 p) (ec70722_3156_1_28 p) ec70722_3156_1_140 ec70722_3156_1_159 (ec70722_3156_1_399 p ec70722_3156_1_13 (ec70722_3156_1_67 p) ec70722_3156_1_126 (ec70722_3156_1_575 p)) (ec70722_3156_1_394 p ec70722_3156_1_39 (ec70722_3156_1_28 p) (ec70722_3156_1_257 p) (ec70722_3156_1_396 p)) (ec70722_3156_1_704 p sx)))

private theorem ec70722_3156_1_780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) (Nat.add ec70722_3156_1_539 ec70722_3156_1_601) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_643 p ec70722_3156_1_539 ec70722_3156_1_601 Bool.false Bool.false (ec70722_3156_1_647 p ec70722_3156_1_537 Bool.false (nat_lit 127) (ec70722_3156_1_644 p (ec70722_3156_1_51 p) (ec70722_3156_1_229 p) ec70722_3156_1_382 ec70722_3156_1_386 (ec70722_3156_1_646 p (ec70722_3156_1_28 p) ec70722_3156_1_367 (nat_lit 2) (ec70722_3156_1_641 p ec70722_3156_1_206 (ec70722_3156_1_28 p) (ec70722_3156_1_602 p) (ec70722_3156_1_690 p))) (ec70722_3156_1_640 p ec70722_3156_1_220 (ec70722_3156_1_229 p) (ec70722_3156_1_607 p) (ec70722_3156_1_642 p)) (ec70722_3156_1_180 p))) (ec70722_3156_1_771 p)

private theorem ec70722_3156_1_781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE ec70722_3156_1_84 (ec70722_3156_1_53 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_88 (ec70722_3156_1_345 p) (Nat.add ec70722_3156_1_271 ec70722_3156_1_297) ec70722_3156_1_84 (ec70722_3156_1_53 p) ec70722_3156_1_130 (Nat.mul (nat_lit 64) ec70722_3156_1_179) (ec70722_3156_1_400 p ec70722_3156_1_56 ec70722_3156_1_100 (nat_lit 2125) (ec70722_3156_1_394 p (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec70722_3156_1_605 p))) (ec70722_3156_1_401 p (ec70722_3156_1_28 p) ec70722_3156_1_179 (nat_lit 64) (ec70722_3156_1_399 p ec70722_3156_1_39 (ec70722_3156_1_28 p) (ec70722_3156_1_257 p) (ec70722_3156_1_396 p))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec70722_3156_1_779 p sx)

private theorem ec70722_3156_1_782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_453 p) (Nat.add ec70722_3156_1_117 ec70722_3156_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_3156_1_453 p) ec70722_3156_1_84 (ec70722_3156_1_53 p) ec70722_3156_1_117 ec70722_3156_1_172 (ec70722_3156_1_458 p ec70722_3156_1_56 ec70722_3156_1_106 (nat_lit 2125) (ec70722_3156_1_455 p (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17768)) (ec70722_3156_1_619 p))) (ec70722_3156_1_463 p (ec70722_3156_1_28 p) ec70722_3156_1_116 (nat_lit 64) (ec70722_3156_1_449 p ec70722_3156_1_9 (ec70722_3156_1_28 p) ec70722_3156_1_120 (ec70722_3156_1_595 p))) (ec70722_3156_1_781 p sx)

private theorem ec70722_3156_1_783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_453 p) (Nat.mul (Nat.succ (nat_lit 1)) ec70722_3156_1_278) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_461 p ec70722_3156_1_278 Bool.false (nat_lit 1) (ec70722_3156_1_782 p sx)

private theorem ec70722_3156_1_784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_453 p) ec70722_3156_1_316 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_453 p) (Nat.add ec70722_3156_1_298 ec70722_3156_1_316) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_3156_1_453 p) ec70722_3156_1_298 ec70722_3156_1_316 Bool.false Bool.false (ec70722_3156_1_783 p sx)

private theorem ec70722_3156_1_785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_453 p) (Nat.add ec70722_3156_1_298 ec70722_3156_1_316) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_784 p sx (ec70722_3156_1_461 p ec70722_3156_1_291 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_3156_1_453 p) (ec70722_3156_1_51 p) (ec70722_3156_1_229 p) ec70722_3156_1_174 ec70722_3156_1_178 (ec70722_3156_1_458 p (ec70722_3156_1_28 p) ec70722_3156_1_139 (nat_lit 2) (ec70722_3156_1_455 p ec70722_3156_1_9 (ec70722_3156_1_28 p) ec70722_3156_1_120 (ec70722_3156_1_595 p))) (ec70722_3156_1_449 p ec70722_3156_1_34 (ec70722_3156_1_229 p) (ec70722_3156_1_224 p) (ec70722_3156_1_451 p)) (ec70722_3156_1_180 p)))

private theorem ec70722_3156_1_786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_466 ec70722_3156_1_502) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_758 p (ec70722_3156_1_661 p ec70722_3156_1_495 Bool.false (nat_lit 127) (ec70722_3156_1_663 p (ec70722_3156_1_67 p) (ec70722_3156_1_28 p) ec70722_3156_1_270 ec70722_3156_1_392 (ec70722_3156_1_656 p (nat_lit 1) (ec70722_3156_1_67 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46928)) (ec70722_3156_1_738 p)) (ec70722_3156_1_696 p) (ec70722_3156_1_704 p sx)))

private theorem ec70722_3156_1_787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add ec70722_3156_1_459 ec70722_3156_1_501) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_760 p (ec70722_3156_1_673 p ec70722_3156_1_494 Bool.false (nat_lit 895) (ec70722_3156_1_669 p (ec70722_3156_1_67 p) (ec70722_3156_1_28 p) ec70722_3156_1_267 ec70722_3156_1_393 (ec70722_3156_1_666 p (nat_lit 1) (ec70722_3156_1_67 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 329136)) (ec70722_3156_1_739 p)) (ec70722_3156_1_698 p) (ec70722_3156_1_704 p sx)))

private theorem ec70722_3156_1_788 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE ec70722_3156_1_84 (ec70722_3156_1_258 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 17768) ec70722_3156_1_63 (ec70722_3156_1_416 p) (Nat.add ec70722_3156_1_298 ec70722_3156_1_316) ec70722_3156_1_84 (ec70722_3156_1_258 p) (Nat.mul (nat_lit 2125) ec70722_3156_1_92) (Nat.mul (nat_lit 32) ec70722_3156_1_168) (ec70722_3156_1_463 p ec70722_3156_1_56 ec70722_3156_1_92 (nat_lit 2125) (ec70722_3156_1_449 p (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17768)) (ec70722_3156_1_619 p))) (ec70722_3156_1_458 p (ec70722_3156_1_229 p) ec70722_3156_1_168 (nat_lit 32) (ec70722_3156_1_455 p ec70722_3156_1_34 (ec70722_3156_1_229 p) (ec70722_3156_1_224 p) (ec70722_3156_1_451 p))) (nat_lit 1) ((by decide +kernel)) Bool.false (ec70722_3156_1_785 p sx)

private theorem ec70722_3156_1_789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_549 p) (Nat.add ec70722_3156_1_166 ec70722_3156_1_216) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_557 p ec70722_3156_1_84 (ec70722_3156_1_258 p) ec70722_3156_1_166 ec70722_3156_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_3156_1_549 p) ec70722_3156_1_56 ec70722_3156_1_141 (nat_lit 2125) (ec70722_3156_1_550 p (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16948)) (ec70722_3156_1_686 p))) (ec70722_3156_1_555 p (ec70722_3156_1_229 p) ec70722_3156_1_203 (nat_lit 32) (ec70722_3156_1_547 p ec70722_3156_1_64 (ec70722_3156_1_229 p) ec70722_3156_1_425 (ec70722_3156_1_551 p))) (ec70722_3156_1_788 p sx)

private theorem ec70722_3156_1_790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_549 p) ec70722_3156_1_198 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_549 p) (Nat.add ec70722_3156_1_340 ec70722_3156_1_198) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_554 p ec70722_3156_1_340 ec70722_3156_1_198 Bool.false Bool.true (ec70722_3156_1_789 p sx)

private theorem ec70722_3156_1_791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) (Nat.add ec70722_3156_1_504 ec70722_3156_1_576) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_643 p ec70722_3156_1_504 ec70722_3156_1_576 Bool.false Bool.false (ec70722_3156_1_647 p ec70722_3156_1_500 Bool.false (nat_lit 4) (ec70722_3156_1_645 p ec70722_3156_1_260 ec70722_3156_1_47 ec70722_3156_1_328 ec70722_3156_1_371 (ec70722_3156_1_646 p ec70722_3156_1_235 ec70722_3156_1_311 (nat_lit 594) (ec70722_3156_1_721 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_3156_1_639 p) ec70722_3156_1_27 ec70722_3156_1_358 (nat_lit 256) (ec70722_3156_1_640 p ec70722_3156_1_193 ec70722_3156_1_27 (ec70722_3156_1_589 p) (ec70722_3156_1_694 p))) ec70722_3156_1_155)) (ec70722_3156_1_776 p sx)

private theorem ec70722_3156_1_792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_549 p) (Nat.add ec70722_3156_1_340 ec70722_3156_1_198) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_790 p sx (ec70722_3156_1_553 p ec70722_3156_1_163 Bool.true (nat_lit 76) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_3156_1_549 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3156_1_56 (nat_lit 0) ec70722_3156_1_122 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_3156_1_549 p)) (ec70722_3156_1_687 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec70722_3156_1_793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_549 p) (Nat.add ec70722_3156_1_418 ec70722_3156_1_423) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_554 p ec70722_3156_1_418 ec70722_3156_1_423 Bool.false Bool.true (ec70722_3156_1_554 p ec70722_3156_1_210 ec70722_3156_1_314 Bool.false Bool.false (ec70722_3156_1_553 p ec70722_3156_1_184 Bool.false (nat_lit 31) (ec70722_3156_1_557 p ec70722_3156_1_85 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3156_1_177 (nat_lit 0) (ec70722_3156_1_550 p ec70722_3156_1_11 ec70722_3156_1_85 ec70722_3156_1_144 (ec70722_3156_1_682 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec70722_3156_1_549 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec70722_3156_1_85 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.true)))) (ec70722_3156_1_553 p ec70722_3156_1_284 Bool.false (nat_lit 2047) (ec70722_3156_1_557 p ec70722_3156_1_235 ec70722_3156_1_56 ec70722_3156_1_195 ec70722_3156_1_122 (ec70722_3156_1_550 p ec70722_3156_1_42 ec70722_3156_1_235 ec70722_3156_1_262 (ec70722_3156_1_649 p)) (ec70722_3156_1_687 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec70722_3156_1_235 ec70722_3156_1_56 ec70722_3156_1_330)))) (ec70722_3156_1_792 p sx)

private theorem ec70722_3156_1_794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_570 ec70722_3156_1_593) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_755 p (ec70722_3156_1_766 p)

private theorem ec70722_3156_1_795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add ec70722_3156_1_569 ec70722_3156_1_592) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_757 p (ec70722_3156_1_768 p)

private theorem ec70722_3156_1_796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) ec70722_3156_1_612 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_650 ec70722_3156_1_612) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_659 p ec70722_3156_1_650 ec70722_3156_1_612 Bool.false Bool.false (ec70722_3156_1_794 p)

private theorem ec70722_3156_1_797 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) ec70722_3156_1_610 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add ec70722_3156_1_648 ec70722_3156_1_610) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_671 p ec70722_3156_1_648 ec70722_3156_1_610 Bool.false Bool.false (ec70722_3156_1_795 p)

private theorem ec70722_3156_1_798 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT ec70722_3156_1_331 (ec70722_3156_1_229 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 16948) ec70722_3156_1_96 (ec70722_3156_1_534 p) (Nat.add ec70722_3156_1_418 ec70722_3156_1_423) ec70722_3156_1_331 (ec70722_3156_1_229 p) (Nat.add ec70722_3156_1_176 ec70722_3156_1_207) (ec70722_3156_1_115 ec70722_3156_1_64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_3156_1_549 p) ec70722_3156_1_85 ec70722_3156_1_255 ec70722_3156_1_176 ec70722_3156_1_207 (ec70722_3156_1_547 p ec70722_3156_1_11 ec70722_3156_1_85 ec70722_3156_1_144 (ec70722_3156_1_682 p)) (ec70722_3156_1_555 p ec70722_3156_1_235 ec70722_3156_1_185 (nat_lit 64) (ec70722_3156_1_547 p ec70722_3156_1_42 ec70722_3156_1_235 ec70722_3156_1_262 (ec70722_3156_1_649 p)))) (ec70722_3156_1_550 p ec70722_3156_1_64 (ec70722_3156_1_229 p) ec70722_3156_1_425 (ec70722_3156_1_551 p)) (nat_lit 31) ((by decide +kernel)) (ec70722_3156_1_793 p sx)

private theorem ec70722_3156_1_799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_524 ec70722_3156_1_585) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_659 p ec70722_3156_1_524 ec70722_3156_1_585 Bool.false Bool.false (ec70722_3156_1_661 p ec70722_3156_1_509 Bool.false (nat_lit 4) (ec70722_3156_1_663 p ec70722_3156_1_260 ec70722_3156_1_47 ec70722_3156_1_341 ec70722_3156_1_387 (ec70722_3156_1_658 p ec70722_3156_1_235 ec70722_3156_1_323 (nat_lit 594) (ec70722_3156_1_732 p)) (ec70722_3156_1_660 p ec70722_3156_1_27 ec70722_3156_1_368 (nat_lit 256) (ec70722_3156_1_657 p ec70722_3156_1_186 ec70722_3156_1_27 (ec70722_3156_1_587 p) (ec70722_3156_1_709 p))) ec70722_3156_1_155)) (ec70722_3156_1_786 p sx)

private theorem ec70722_3156_1_800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add ec70722_3156_1_527 ec70722_3156_1_584) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_671 p ec70722_3156_1_527 ec70722_3156_1_584 Bool.false Bool.false (ec70722_3156_1_673 p ec70722_3156_1_512 Bool.false (nat_lit 34) (ec70722_3156_1_669 p ec70722_3156_1_260 ec70722_3156_1_47 ec70722_3156_1_337 ec70722_3156_1_381 (ec70722_3156_1_670 p ec70722_3156_1_235 ec70722_3156_1_318 (nat_lit 594) (ec70722_3156_1_735 p)) (ec70722_3156_1_672 p ec70722_3156_1_27 ec70722_3156_1_372 (nat_lit 256) (ec70722_3156_1_667 p ec70722_3156_1_187 ec70722_3156_1_27 (ec70722_3156_1_588 p) (ec70722_3156_1_710 p))) ec70722_3156_1_155)) (ec70722_3156_1_787 p sx)

private theorem ec70722_3156_1_801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → ec70722_3156_1_225 p ec70722_3156_1_74 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (ec70722_3156_1_225 p ec70722_3156_1_74) (ec70722_3156_1_229 p) ec70722_3156_1_331 (ec70722_3156_1_31 (nat_lit 64) (ec70722_3156_1_221 p) ec70722_3156_1_56 (ec70722_3156_1_706 p sx)) (ec70722_3156_1_798 p sx)

private theorem ec70722_3156_1_802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT ec70722_3156_1_74 (ec70722_3156_1_221 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_226 p ec70722_3156_1_74 (ec70722_3156_1_801 p sx)

private theorem ec70722_3156_1_803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) (Nat.add ec70722_3156_1_542 ec70722_3156_1_637) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_765 p (ec70722_3156_1_780 p)

private theorem ec70722_3156_1_804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) ec70722_3156_1_678 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) (Nat.add ec70722_3156_1_679 ec70722_3156_1_678) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_643 p ec70722_3156_1_679 ec70722_3156_1_678 Bool.true Bool.false (ec70722_3156_1_803 p)

private theorem ec70722_3156_1_805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) (Nat.add ec70722_3156_1_223 ec70722_3156_1_305) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_629 p ec70722_3156_1_74 (ec70722_3156_1_221 p) ec70722_3156_1_223 ec70722_3156_1_305 (ec70722_3156_1_633 p ec70722_3156_1_56 ec70722_3156_1_209 (nat_lit 18446744073709551616) (ec70722_3156_1_623 p (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 295147905179352825984)) (ec70722_3156_1_717 p))) (ec70722_3156_1_689 p) (ec70722_3156_1_802 p sx)

private theorem ec70722_3156_1_806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_558 ec70722_3156_1_634) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_773 p (ec70722_3156_1_777 p)

private theorem ec70722_3156_1_807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) (Nat.mul (Nat.succ (nat_lit 3)) ec70722_3156_1_421) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_632 p ec70722_3156_1_421 Bool.true (nat_lit 3) (ec70722_3156_1_805 p sx)

private theorem ec70722_3156_1_808 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) ec70722_3156_1_684 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_680 ec70722_3156_1_684) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_3156_1_659 p ec70722_3156_1_680 ec70722_3156_1_684 Bool.true Bool.false (ec70722_3156_1_806 p)

private theorem ec70722_3156_1_809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) (Nat.add ec70722_3156_1_586 ec70722_3156_1_608) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_753 p (ec70722_3156_1_791 p sx)

private theorem ec70722_3156_1_810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) (Nat.add ec70722_3156_1_529 ec70722_3156_1_426) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_628 p ec70722_3156_1_529 ec70722_3156_1_426 Bool.false Bool.true (ec70722_3156_1_632 p ec70722_3156_1_513 Bool.false (nat_lit 3) (ec70722_3156_1_630 p (ec70722_3156_1_320 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_3156_1_36 p) (ec70722_3156_1_221 p)) ec70722_3156_1_279 ec70722_3156_1_420 (ec70722_3156_1_623 p ec70722_3156_1_94 (ec70722_3156_1_320 p) (ec70722_3156_1_574 p) (ec70722_3156_1_693 p)) (ec70722_3156_1_631 p (ec70722_3156_1_36 p) (ec70722_3156_1_221 p) ec70722_3156_1_222 ec70722_3156_1_305 (ec70722_3156_1_626 p ec70722_3156_1_22 (ec70722_3156_1_36 p) ec70722_3156_1_136 (ec70722_3156_1_713 p)) (ec70722_3156_1_689 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec70722_3156_1_36 p) (ec70722_3156_1_221 p)))) (ec70722_3156_1_807 p sx)

private theorem ec70722_3156_1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) ec70722_3156_1_568 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) (Nat.add ec70722_3156_1_583 ec70722_3156_1_568) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_628 p ec70722_3156_1_583 ec70722_3156_1_568 Bool.true Bool.true (ec70722_3156_1_810 p sx)

private theorem ec70722_3156_1_812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_650 ec70722_3156_1_612) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_796 p (ec70722_3156_1_799 p sx)

private theorem ec70722_3156_1_813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_665 p) (Nat.add ec70722_3156_1_648 ec70722_3156_1_610) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_797 p (ec70722_3156_1_800 p sx)

private theorem ec70722_3156_1_814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_639 p) (Nat.add ec70722_3156_1_679 ec70722_3156_1_678) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_804 p (ec70722_3156_1_809 p sx)

private theorem ec70722_3156_1_815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (ec70722_3156_1_67 p) (ec70722_3156_1_229 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 48336) ec70722_3156_1_234 (ec70722_3156_1_618 p) (Nat.add ec70722_3156_1_679 ec70722_3156_1_678) (ec70722_3156_1_67 p) (ec70722_3156_1_229 p) ec70722_3156_1_253 (ec70722_3156_1_243 ec70722_3156_1_220) (ec70722_3156_1_729 p) (ec70722_3156_1_641 p ec70722_3156_1_220 (ec70722_3156_1_229 p) (ec70722_3156_1_607 p) (ec70722_3156_1_642 p)) (nat_lit 127) ((by decide +kernel)) (ec70722_3156_1_814 p sx)

private theorem ec70722_3156_1_816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → ec70722_3156_1_225 p (ec70722_3156_1_36 p) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (ec70722_3156_1_225 p (ec70722_3156_1_36 p)) (ec70722_3156_1_229 p) (ec70722_3156_1_67 p) (ec70722_3156_1_31 (nat_lit 0) (ec70722_3156_1_221 p) (ec70722_3156_1_36 p) (ec70722_3156_1_706 p sx)) (ec70722_3156_1_815 p sx)

private theorem ec70722_3156_1_817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (ec70722_3156_1_36 p) (ec70722_3156_1_221 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_226 p (ec70722_3156_1_36 p) (ec70722_3156_1_816 p sx)

private theorem ec70722_3156_1_818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) (Nat.add ec70722_3156_1_213 ec70722_3156_1_305) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_629 p (ec70722_3156_1_36 p) (ec70722_3156_1_221 p) ec70722_3156_1_213 ec70722_3156_1_305 (ec70722_3156_1_623 p ec70722_3156_1_22 (ec70722_3156_1_36 p) ec70722_3156_1_136 (ec70722_3156_1_713 p)) (ec70722_3156_1_689 p) (ec70722_3156_1_817 p sx)

private theorem ec70722_3156_1_819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) (Nat.mul (Nat.succ (nat_lit 3)) ec70722_3156_1_422) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_632 p ec70722_3156_1_422 Bool.true (nat_lit 3) (ec70722_3156_1_818 p sx)

private theorem ec70722_3156_1_820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_655 p) (Nat.add ec70722_3156_1_680 ec70722_3156_1_684) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_808 p (ec70722_3156_1_812 p sx)

private theorem ec70722_3156_1_821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (ec70722_3156_1_412 p) (ec70722_3156_1_237 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 46928) ec70722_3156_1_244 (ec70722_3156_1_651 p) (Nat.add ec70722_3156_1_680 ec70722_3156_1_684) (ec70722_3156_1_412 p) (ec70722_3156_1_237 p) (Nat.add ec70722_3156_1_404 ec70722_3156_1_338) (ec70722_3156_1_266 ec70722_3156_1_204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_3156_1_655 p) (ec70722_3156_1_229 p) ec70722_3156_1_251 ec70722_3156_1_404 ec70722_3156_1_338 (ec70722_3156_1_657 p ec70722_3156_1_233 (ec70722_3156_1_229 p) (ec70722_3156_1_620 p) (ec70722_3156_1_654 p)) (ec70722_3156_1_660 p ec70722_3156_1_235 ec70722_3156_1_325 (nat_lit 2) (ec70722_3156_1_731 p))) (ec70722_3156_1_656 p ec70722_3156_1_204 (ec70722_3156_1_237 p) (ec70722_3156_1_603 p) (ec70722_3156_1_695 p)) (nat_lit 15) ((by decide +kernel)) (ec70722_3156_1_820 p sx)

private theorem ec70722_3156_1_822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70722_3156_1_219 p) (ec70722_3156_1_232 p) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70722_3156_1_219 p) (ec70722_3156_1_232 p)) (ec70722_3156_1_237 p) (ec70722_3156_1_412 p) (ec70722_3156_1_275 p (ec70722_3156_1_221 p) (ec70722_3156_1_707 p sx)) (ec70722_3156_1_821 p sx)

private theorem ec70722_3156_1_823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (ec70722_3156_1_232 p) (ec70722_3156_1_219 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec70722_3156_1_219 p) (ec70722_3156_1_232 p) (ec70722_3156_1_822 p sx)

private theorem ec70722_3156_1_824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) (Nat.add ec70722_3156_1_322 ec70722_3156_1_236) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_629 p (ec70722_3156_1_232 p) (ec70722_3156_1_219 p) ec70722_3156_1_322 ec70722_3156_1_236 (ec70722_3156_1_633 p (ec70722_3156_1_221 p) ec70722_3156_1_307 (nat_lit 4) (ec70722_3156_1_623 p ec70722_3156_1_160 (ec70722_3156_1_221 p) (ec70722_3156_1_606 p) (ec70722_3156_1_625 p))) (ec70722_3156_1_712 p) (ec70722_3156_1_823 p sx)

private theorem ec70722_3156_1_825 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) (Nat.mul (Nat.succ (nat_lit 2)) ec70722_3156_1_430) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_632 p ec70722_3156_1_430 Bool.true (nat_lit 2) (ec70722_3156_1_824 p sx)

private theorem ec70722_3156_1_826 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) ec70722_3156_1_427 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) (Nat.add ec70722_3156_1_442 ec70722_3156_1_427) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_628 p ec70722_3156_1_442 ec70722_3156_1_427 Bool.true Bool.true (ec70722_3156_1_825 p sx)

private theorem ec70722_3156_1_827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) (Nat.add ec70722_3156_1_442 ec70722_3156_1_427) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_826 p sx (ec70722_3156_1_819 p sx)

private theorem ec70722_3156_1_828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_3156_1_627 p) (Nat.add ec70722_3156_1_583 ec70722_3156_1_568) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) ↦ ec70722_3156_1_811 p sx (ec70722_3156_1_827 p sx)

private theorem ec70722_3156_1_829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p) → Not (@LE.le Real Real.instLE (ec70722_3156_1_467 p) (ec70722_3156_1_219 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (sx : @LE.le Real (@Preorder.toLE Real Real.instPreorder) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.X p)) (h : Not (@LE.le Real Real.instLE (ec70722_3156_1_467 p) (ec70722_3156_1_219 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 329136) ec70722_3156_1_247 (ec70722_3156_1_652 p) (Nat.add ec70722_3156_1_683 ec70722_3156_1_685) (ec70722_3156_1_671 p ec70722_3156_1_683 ec70722_3156_1_685 Bool.true Bool.false (ec70722_3156_1_671 p ec70722_3156_1_614 ec70722_3156_1_636 Bool.true Bool.false (ec70722_3156_1_671 p ec70722_3156_1_578 ec70722_3156_1_559 Bool.false Bool.true (ec70722_3156_1_673 p ec70722_3156_1_577 Bool.false (nat_lit 127) (ec70722_3156_1_669 p (ec70722_3156_1_237 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_3156_1_254 p) ec70722_3156_1_251) ec70722_3156_1_380 ec70722_3156_1_531 (ec70722_3156_1_666 p ec70722_3156_1_208 (ec70722_3156_1_237 p) (ec70722_3156_1_604 p) (ec70722_3156_1_697 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_3156_1_665 p) (ec70722_3156_1_254 p) ec70722_3156_1_251 ec70722_3156_1_405 ec70722_3156_1_333 (ec70722_3156_1_667 p ec70722_3156_1_238 (ec70722_3156_1_254 p) (ec70722_3156_1_617 p) (ec70722_3156_1_664 p)) (ec70722_3156_1_672 p ec70722_3156_1_235 ec70722_3156_1_326 (nat_lit 2) (ec70722_3156_1_734 p))) (ec70722_3156_1_275 p (ec70722_3156_1_240 p) (ec70722_3156_1_707 p sx) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 295147905179352825984) ec70722_3156_1_188 (ec70722_3156_1_616 p) (Nat.add ec70722_3156_1_591 ec70722_3156_1_622) (ec70722_3156_1_219 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec70722_3156_1_240 p)) ec70722_3156_1_236 (Nat.mul (nat_lit 4) ec70722_3156_1_285) (ec70722_3156_1_712 p) (ec70722_3156_1_633 p (ec70722_3156_1_240 p) ec70722_3156_1_285 (nat_lit 4) (ec70722_3156_1_623 p ec70722_3156_1_123 (ec70722_3156_1_240 p) (ec70722_3156_1_594 p) (ec70722_3156_1_688 p))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec70722_3156_1_628 p ec70722_3156_1_591 ec70722_3156_1_622 Bool.true Bool.true (ec70722_3156_1_628 p ec70722_3156_1_241 ec70722_3156_1_579 Bool.true Bool.true (ec70722_3156_1_632 p ec70722_3156_1_211 Bool.true (nat_lit 73786976294838206463) (ec70722_3156_1_629 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_3156_1_56 (nat_lit 0) ec70722_3156_1_202 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_3156_1_627 p)) (ec70722_3156_1_626 p (nat_lit 1) ec70722_3156_1_56 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 295147905179352825984)) (ec70722_3156_1_717 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec70722_3156_1_628 p ec70722_3156_1_415 ec70722_3156_1_533 Bool.true Bool.false (ec70722_3156_1_632 p ec70722_3156_1_413 Bool.true (nat_lit 3) (ec70722_3156_1_629 p (ec70722_3156_1_219 p) (ec70722_3156_1_467 p) ec70722_3156_1_239 ec70722_3156_1_248 (ec70722_3156_1_623 p ec70722_3156_1_46 (ec70722_3156_1_219 p) (ec70722_3156_1_230 p) (ec70722_3156_1_708 p)) (ec70722_3156_1_626 p ec70722_3156_1_65 (ec70722_3156_1_467 p) (ec70722_3156_1_414 p) (ec70722_3156_1_699 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec70722_3156_1_467 p) (ec70722_3156_1_219 p) h))) (ec70722_3156_1_632 p ec70722_3156_1_521 Bool.false (nat_lit 3) (ec70722_3156_1_630 p (ec70722_3156_1_467 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_3156_1_320 p) (ec70722_3156_1_240 p)) ec70722_3156_1_252 ec70722_3156_1_431 (ec70722_3156_1_623 p ec70722_3156_1_65 (ec70722_3156_1_467 p) (ec70722_3156_1_414 p) (ec70722_3156_1_699 p)) (ec70722_3156_1_631 p (ec70722_3156_1_320 p) (ec70722_3156_1_240 p) ec70722_3156_1_269 ec70722_3156_1_287 (ec70722_3156_1_626 p ec70722_3156_1_94 (ec70722_3156_1_320 p) (ec70722_3156_1_574 p) (ec70722_3156_1_693 p)) (ec70722_3156_1_626 p ec70722_3156_1_123 (ec70722_3156_1_240 p) (ec70722_3156_1_594 p) (ec70722_3156_1_688 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec70722_3156_1_320 p) (ec70722_3156_1_240 p)))))) (ec70722_3156_1_828 p sx)))))) (ec70722_3156_1_770 p)) (ec70722_3156_1_778 p)) (ec70722_3156_1_813 p sx)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma fits_node_q842_oai (A : Affordable p m ν) (g : G p.s ℤ) (k : Fin p.s) (t : ℤ) (j : _root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) :
    FitsLabel (node g k t j) := by
  intro ℓ
  refine ⟨?_, ?_⟩
  · unfold node
    have hj : (j.1.val : ℝ) ≤ exp (p.X ^ 2) :=
      (Nat.cast_le.mpr j.1.isLt.le).trans A.small
    have ht : |(shift t (some ℓ) : ℝ)| ≤ exp (p.X ^ 2) := p.small_mod_q842 ..
    have sx := p.s_le_k_q842.trans p.k_le_X_q842
    have bound : |((shift t (some ℓ) + (j.1.val : ℤ) : ℤ) : ℝ)| ≤ exp (p.X ^ 3) := by
      push_cast
      refine (abs_add_le ..).trans ?_
      exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real Real.lattice)))) (ec70722_3027_1_539 p m ν t j ℓ) (ec70722_3027_1_271 p)) fun (h : Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real Real.lattice)))) (ec70722_3027_1_539 p m ν t j ℓ) (ec70722_3027_1_271 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard_q842 (ec70722_3027_1_271 p) (ec70722_3027_1_806 p t ℓ) (fun (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70722_3027_1_271 p) (ec70722_3027_1_806 p t ℓ)) ↦ ec70722_3027_1_696 p (ec70722_3027_1_785 p (ec70722_3027_1_757 p (ec70722_3027_1_728 p (ec70722_3027_1_796 p sx (ec70722_3027_1_681 p (ec70722_3027_1_747 p (ec70722_3027_1_795 p sx (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 7378697629483820649200) ec70722_3027_1_221 (ec70722_3027_1_622 p t ℓ) (Nat.add ec70722_3027_1_589 ec70722_3027_1_639) (ec70722_3027_1_260 p) (ec70722_3027_1_285 p) (ec70722_3027_1_229 ec70722_3027_1_40) (Nat.mul (nat_lit 2) ec70722_3027_1_328) (ec70722_3027_1_835 p t ℓ ec70722_3027_1_40 (ec70722_3027_1_260 p) (ec70722_3027_1_400 p) (ec70722_3027_1_706 p t ℓ)) (ec70722_3027_1_633 p t ℓ (ec70722_3027_1_265 p) ec70722_3027_1_328 (nat_lit 2) (ec70722_3027_1_838 p t ℓ ec70722_3027_1_146 (ec70722_3027_1_265 p) (ec70722_3027_1_590 p) (ec70722_3027_1_688 p t ℓ))) (nat_lit 99) ((by decide +kernel)) Bool.true (ec70722_3027_1_742 p t ℓ (ec70722_3027_1_783 p t ℓ sx (ec70722_3027_1_635 p t ℓ ec70722_3027_1_492 ec70722_3027_1_549 Bool.false Bool.false (ec70722_3027_1_841 p t ℓ ec70722_3027_1_467 Bool.false (nat_lit 99) (ec70722_3027_1_837 p t ℓ (ec70722_3027_1_839 p t ℓ) (ec70722_3027_1_289 p) ec70722_3027_1_346 ec70722_3027_1_316 (ec70722_3027_1_838 p t ℓ ec70722_3027_1_196 (ec70722_3027_1_839 p t ℓ) (ec70722_3027_1_598 p) (ec70722_3027_1_836 p t ℓ)) (ec70722_3027_1_835 p t ℓ ec70722_3027_1_104 (ec70722_3027_1_289 p) (ec70722_3027_1_574 p) (ec70722_3027_1_694 p t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le_q842 Bool.false (ec70722_3027_1_840 p t ℓ) (ec70722_3027_1_270 p) ht (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules_q842 Bool.false (ec70722_3027_1_307 p t ℓ)).1 (ec70722_3027_1_584 p)))) (ec70722_3027_1_841 p t ℓ ec70722_3027_1_537 Bool.false (nat_lit 99) (ec70722_3027_1_837 p t ℓ (ec70722_3027_1_290 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_3027_1_839 p t ℓ) ec70722_3027_1_301) ec70722_3027_1_253 ec70722_3027_1_459 (ec70722_3027_1_838 p t ℓ ec70722_3027_1_5 (ec70722_3027_1_290 p) ec70722_3027_1_149 (ec70722_3027_1_709 p t ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_3027_1_631 p t ℓ) (ec70722_3027_1_839 p t ℓ) ec70722_3027_1_301 ec70722_3027_1_349 ec70722_3027_1_320 (ec70722_3027_1_835 p t ℓ ec70722_3027_1_196 (ec70722_3027_1_839 p t ℓ) (ec70722_3027_1_598 p) (ec70722_3027_1_836 p t ℓ)) (ec70722_3027_1_637 p t ℓ ec70722_3027_1_278 ec70722_3027_1_303 (nat_lit 1) (ec70722_3027_1_835 p t ℓ ec70722_3027_1_67 ec70722_3027_1_278 (ec70722_3027_1_512 p) (ec70722_3027_1_697 p t ℓ)))) (ec70722_3027_1_64 (ec70722_3027_1_271 p) (ec70722_3027_1_840 p t ℓ) (ec70722_3027_1_272 p) h)))))))))))))) ((by decide +kernel))) fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec70722_3027_1_806 p t ℓ) (ec70722_3027_1_271 p)) ↦ ec70722_3027_1_696 p (ec70722_3027_1_785 p (ec70722_3027_1_757 p (ec70722_3027_1_728 p (ec70722_3027_1_796 p sx (ec70722_3027_1_681 p (ec70722_3027_1_747 p (ec70722_3027_1_795 p sx (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 7378697629483820649600) ec70722_3027_1_234 (ec70722_3027_1_650 p m ν t j ℓ) (Nat.add ec70722_3027_1_610 ec70722_3027_1_647) (ec70722_3027_1_260 p) (ec70722_3027_1_285 p) (ec70722_3027_1_247 ec70722_3027_1_36) (Nat.mul (nat_lit 2) ec70722_3027_1_374) (ec70722_3027_1_861 p m ν t j ℓ ec70722_3027_1_36 (ec70722_3027_1_260 p) (ec70722_3027_1_397 p) (ec70722_3027_1_715 p m ν t j ℓ)) (ec70722_3027_1_662 p m ν t j ℓ (ec70722_3027_1_265 p) ec70722_3027_1_374 (nat_lit 2) (ec70722_3027_1_863 p m ν t j ℓ ec70722_3027_1_216 (ec70722_3027_1_265 p) (ec70722_3027_1_642 p m ν t j ℓ) (ec70722_3027_1_654 p m ν t j ℓ))) (nat_lit 99) ((by decide +kernel)) Bool.true (ec70722_3027_1_765 p m ν t j ℓ (ec70722_3027_1_864 p m ν t j ℓ ec70722_3027_1_583 ec70722_3027_1_595 Bool.true Bool.false (ec70722_3027_1_864 p m ν t j ℓ ec70722_3027_1_457 ec70722_3027_1_497 Bool.true Bool.true (ec70722_3027_1_856 p m ν t j ℓ ec70722_3027_1_449 Bool.true (nat_lit 99) (ec70722_3027_1_659 p m ν t j ℓ (ec70722_3027_1_290 p) (ec70722_3027_1_870 p m ν t j ℓ) ec70722_3027_1_279 ec70722_3027_1_351 (ec70722_3027_1_863 p m ν t j ℓ ec70722_3027_1_13 (ec70722_3027_1_290 p) ec70722_3027_1_169 (ec70722_3027_1_717 p m ν t j ℓ)) (ec70722_3027_1_861 p m ν t j ℓ ec70722_3027_1_165 (ec70722_3027_1_870 p m ν t j ℓ) (ec70722_3027_1_849 p m ν j) (ec70722_3027_1_867 p m ν t j ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec70722_3027_1_271 p) (ec70722_3027_1_857 p m ν t j ℓ) (ec70722_3027_1_872 p m ν t j ℓ h) (ec70722_3027_1_272 p)))) (ec70722_3027_1_781 p m ν t j ℓ sx)) (ec70722_3027_1_864 p m ν t j ℓ ec70722_3027_1_509 ec70722_3027_1_558 Bool.false Bool.false (ec70722_3027_1_856 p m ν t j ℓ ec70722_3027_1_502 Bool.false (nat_lit 99) (ec70722_3027_1_860 p m ν t j ℓ (ec70722_3027_1_846 m ν j) (ec70722_3027_1_289 p) ec70722_3027_1_332 ec70722_3027_1_365 (ec70722_3027_1_863 p m ν t j ℓ ec70722_3027_1_125 (ec70722_3027_1_846 m ν j) (ec70722_3027_1_568 p) (ec70722_3027_1_852 p m ν t j ℓ)) (ec70722_3027_1_861 p m ν t j ℓ ec70722_3027_1_195 (ec70722_3027_1_289 p) (ec70722_3027_1_623 p m ν t j ℓ) (ec70722_3027_1_689 p m ν t j ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le_q842 Bool.false (ec70722_3027_1_843 m ν j) (ec70722_3027_1_270 p) hj (ec70722_3027_1_847 m ν j) (ec70722_3027_1_584 p)))) (ec70722_3027_1_856 p m ν t j ℓ ec70722_3027_1_556 Bool.false (nat_lit 99) (ec70722_3027_1_860 p m ν t j ℓ (ec70722_3027_1_870 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_3027_1_846 m ν j) ec70722_3027_1_301) ec70722_3027_1_352 ec70722_3027_1_466 (ec70722_3027_1_863 p m ν t j ℓ ec70722_3027_1_165 (ec70722_3027_1_870 p m ν t j ℓ) (ec70722_3027_1_849 p m ν j) (ec70722_3027_1_867 p m ν t j ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_3027_1_655 p m ν t j ℓ) (ec70722_3027_1_846 m ν j) ec70722_3027_1_301 ec70722_3027_1_333 ec70722_3027_1_323 (ec70722_3027_1_861 p m ν t j ℓ ec70722_3027_1_125 (ec70722_3027_1_846 m ν j) (ec70722_3027_1_568 p) (ec70722_3027_1_852 p m ν t j ℓ)) (ec70722_3027_1_657 p m ν t j ℓ ec70722_3027_1_278 ec70722_3027_1_313 (nat_lit 1) (ec70722_3027_1_861 p m ν t j ℓ ec70722_3027_1_74 ec70722_3027_1_278 (ec70722_3027_1_511 p) (ec70722_3027_1_712 p m ν t j ℓ)))) (ec70722_3027_1_64 (ec70722_3027_1_857 p m ν t j ℓ) (ec70722_3027_1_843 m ν j) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_3027_1_271 p) (ec70722_3027_1_857 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_3027_1_271 p) (ec70722_3027_1_272 p)) (ec70722_3027_1_872 p m ν t j ℓ h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 36) ec70722_3027_1_144 (ec70722_3027_1_609 p m ν t j ℓ) (Nat.add ec70722_3027_1_578 ec70722_3027_1_526) (ec70722_3027_1_857 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70722_3027_1_843 m ν j)) ec70722_3027_1_283 (Nat.mul (nat_lit 2) ec70722_3027_1_224) (ec70722_3027_1_871 p m ν t j ℓ) (ec70722_3027_1_851 p m ν t j ℓ (ec70722_3027_1_843 m ν j) ec70722_3027_1_224 (nat_lit 2) (ec70722_3027_1_854 p m ν t j ℓ ec70722_3027_1_0 (ec70722_3027_1_843 m ν j) (ec70722_3027_1_844 m ν j) (ec70722_3027_1_859 p m ν t j ℓ))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec70722_3027_1_869 p m ν t j ℓ ec70722_3027_1_578 ec70722_3027_1_526 Bool.true Bool.true (ec70722_3027_1_869 p m ν t j ℓ ec70722_3027_1_415 ec70722_3027_1_468 Bool.true Bool.false (ec70722_3027_1_853 p m ν t j ℓ (ec70722_3027_1_271 p) (ec70722_3027_1_857 p m ν t j ℓ) ec70722_3027_1_259 ec70722_3027_1_283 (ec70722_3027_1_854 p m ν t j ℓ ec70722_3027_1_81 (ec70722_3027_1_271 p) (ec70722_3027_1_858 p m ν t j ℓ) (ec70722_3027_1_866 p m ν t j ℓ)) (ec70722_3027_1_871 p m ν t j ℓ) (ec70722_3027_1_872 p m ν t j ℓ h)) (ec70722_3027_1_855 p m ν t j ℓ ec70722_3027_1_456 Bool.false (nat_lit 1) (ec70722_3027_1_868 p m ν t j ℓ (ec70722_3027_1_857 p m ν t j ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_3027_1_845 p t ℓ) (ec70722_3027_1_842 m ν j)) ec70722_3027_1_277 ec70722_3027_1_363 (ec70722_3027_1_854 p m ν t j ℓ ec70722_3027_1_118 (ec70722_3027_1_857 p m ν t j ℓ) (ec70722_3027_1_579 p m ν t j ℓ) (ec70722_3027_1_615 p m ν t j ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_3027_1_611 p m ν t j ℓ) (ec70722_3027_1_845 p t ℓ) (ec70722_3027_1_842 m ν j) ec70722_3027_1_237 ec70722_3027_1_204 (ec70722_3027_1_865 p m ν t j ℓ ec70722_3027_1_35 (ec70722_3027_1_845 p t ℓ) (ec70722_3027_1_848 m ν j) (ec70722_3027_1_850 p m ν t j ℓ)) (ec70722_3027_1_865 p m ν t j ℓ (nat_lit 1) (ec70722_3027_1_842 m ν j) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec70722_3027_1_862 p m ν t j ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec70722_3027_1_381 p t ℓ) (ec70722_3027_1_302 m ν j))))) (ec70722_3027_1_869 p m ν t j ℓ ec70722_3027_1_371 ec70722_3027_1_402 Bool.false Bool.true (ec70722_3027_1_855 p m ν t j ℓ ec70722_3027_1_345 Bool.false (nat_lit 1) (ec70722_3027_1_868 p m ν t j ℓ (ec70722_3027_1_842 m ν j) (ec70722_3027_1_843 m ν j) ec70722_3027_1_187 ec70722_3027_1_213 (ec70722_3027_1_854 p m ν t j ℓ (nat_lit 1) (ec70722_3027_1_842 m ν j) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36)) (ec70722_3027_1_862 p m ν t j ℓ)) (ec70722_3027_1_865 p m ν t j ℓ ec70722_3027_1_0 (ec70722_3027_1_843 m ν j) (ec70722_3027_1_844 m ν j) (ec70722_3027_1_859 p m ν t j ℓ)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules_q842 Bool.false (ec70722_3027_1_843 m ν j)).2.2.2.1 (ec70722_3027_1_847 m ν j)))) (ec70722_3027_1_853 p m ν t j ℓ (ec70722_3027_1_806 p t ℓ) (ec70722_3027_1_271 p) ec70722_3027_1_263 ec70722_3027_1_250 (ec70722_3027_1_851 p m ν t j ℓ (ec70722_3027_1_845 p t ℓ) ec70722_3027_1_241 (nat_lit 2) (ec70722_3027_1_854 p m ν t j ℓ ec70722_3027_1_35 (ec70722_3027_1_845 p t ℓ) (ec70722_3027_1_848 m ν j) (ec70722_3027_1_850 p m ν t j ℓ))) (ec70722_3027_1_865 p m ν t j ℓ ec70722_3027_1_81 (ec70722_3027_1_271 p) (ec70722_3027_1_858 p m ν t j ℓ) (ec70722_3027_1_866 p m ν t j ℓ)) h_1)))))))))))))))))) ((by decide +kernel)))
    refine ((p.tiny_reduce ℓ g).mul_q842 (Tiny.simple_q842 k (pow_nonneg p.X_pos_q842.le _) bound)).mono_q842 ?_
    exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec70722_3156_1_467 p) (ec70722_3156_1_219 p)) (ec70722_3156_1_829 p sx))
  · simp only [node, shift, rep, map_mul, reduceHom_reduce, reduceHom_simple, Int.cast_add,
      ZMod.intCast_mod]

end OAI.NumberTheory.ABC.Effective.Fold.Pad
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Pad.fits_node_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Pad.fits_node_q842_oai
