-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Pad.move_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:31:28.817967+00:00
-- url     : https://prove2.me/submissions/3e792cbd-d99e-4a11-95a6-c9cab7b24224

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
import Definitions.hex_7d.hex_7a.Def_OAIQ842AE007
import Theorems.hex_41.hex_db.Thm_OAI_NumberTheory_ABC_Decoder_simple_add_q842
import Theorems.hex_8a.hex_ca.Thm_OAI_NumberTheory_ABC_Effective_Fold_FamilyTrip_leftTranslate_q842
import Theorems.hex_a2.hex_0b.Thm_OAI_NumberTheory_ABC_Effective_Fold_Pad_fits_node_q842
import Theorems.hex_82.hex_51.Thm_OAI_NumberTheory_ABC_Effective_Fold_Tiny_mono_q842
import Theorems.hex_52.hex_44.Thm_OAI_NumberTheory_ABC_Effective_Params_X_pos_q842
import Theorems.hex_63.hex_a1.Thm_OAI_NumberTheory_ABC_Effective_Params_k_le_X_q842
import Theorems.hex_98.hex_c5.Thm_OAI_NumberTheory_ABC_Effective_Params_one_le_X_q842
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
import Theorems.hex_b1.hex_5b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_q842
import Theorems.hex_e7.hex_af.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLt_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_98.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_logTwo_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_4e.hex_eb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842
import Theorems.hex_2c.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLt_q842
import Theorems.hex_21.hex_9a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_skipGuard_q842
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
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_Encoding
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding masks along a folded path

At the target we multiply each mask on the left by a buffer mask.
At a replacement prime `ℓ` we first reduce the entries modulo `ℓ^s`.
Matches between lists survive this encoding.

Reduction to chosen representatives need not preserve multiplication.
The additional buffer index lets us pass between small representatives
of a single residue class using `Pad.to_enc` and `Pad.of_enc`.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}

lemma fits_rep (x : G p.s ℤ) : FitsLabel (rep x) :=
  fun ℓ => ⟨(p.tiny_reduce ℓ x).mono_q842 (pow_le_pow_right₀ p.one_le_X_q842 (by decide)),
    reduceHom_reduce _ x⟩

namespace Pad

variable (b : Pad p P L)

variable {x y : p.Label → G p.s ℤ}

/-- Pay for a repair, except in the original scenario where identity suffices. -/
private lemma amendment (hx : FitsLabel x) (hy : FitsLabel y) (h : x none = y none) :
    FamilyTrip P Subtype.val (fun i j => b.mask j * x i) (fun i j => b.mask j * y i)
      (labelCost 0 (p.q * p.X ^ 200)) (1 / p.X ^ 50) := by
  classical
  choose R good rid using fun ℓ =>
    b.repair ℓ (hx ℓ).1 (hy ℓ).1 (by rw [(hx ℓ).2, (hy ℓ).2, h])
  refine ⟨fun i => i.elim 1 R, ?_, fun ℓ => (rid ℓ).trans (red_one ℓ.val).symm⟩
  rintro (_ | ℓ)
  · apply Good.one
    have := p.X_pos_q842
    simp [h]
    positivity
  · exact good ℓ

/-- Pass to canonical representatives, with padding. -/
theorem to_enc (hx : FitsLabel x) :
    FamilyTrip P Subtype.val (fun i j => b.mask j * x i) (fun i j => b.enc i (x none) j)
      (labelCost 0 (p.q * p.X ^ 200)) (1 / p.X ^ 50) :=
  b.amendment hx (fits_rep (x none)) rfl

/-- Pass to any tiny representatives, with padding. -/
theorem of_enc (hx : FitsLabel x) :
    FamilyTrip P Subtype.val (fun i j => b.enc i (x none) j) (fun i j => b.mask j * x i)
      (labelCost 0 (p.q * p.X ^ 200)) (1 / p.X ^ 50) :=
  b.amendment (fits_rep (x none)) hx rfl

end Pad
end OAI.NumberTheory.ABC.Effective.Fold
end
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Hermite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Hermite interpolation in characteristic zero

The confluent Vandermonde system has independent rows and columns:
a polynomial of degree less than the number of jet conditions
is uniquely determined by the data and any data is realized.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Hermite

open Polynomial

variable {K ι : Type*} [Field K] [Fintype ι]

theorem sum_multiplicity_le (p : K[X]) {x : ι → K} (hx : Function.Injective x) :
    ∑ i, p.rootMultiplicity (x i) ≤ p.natDegree := by
  classical
  rw [← Finset.sum_image (f := fun a => p.rootMultiplicity a) hx.injOn]
  let s := Finset.univ.image x
  calc
    _ ≤ ∑ a ∈ s ∪ p.roots.toFinset, p.rootMultiplicity a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => Nat.zero_le _)
    _ = Multiset.card p.roots := by
      simp_rw [← count_roots]
      exact Multiset.sum_count_eq_card
        (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' _

end OAI.NumberTheory.Transcendence.Hermite
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_HermiteMatrix
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral Hermite transport matrix

This is the node-change matrix for §7 (`transport:hermite`) with a
per-node change of input basis, to keep it integral.

Taylor sampling determines a polynomial of degree less than the total number
of sample slots, over any field, provided the nodes are distinct. For each
input slot we exhibit an integral polynomial of such degree: its samples vanish
at every other input node, and the samples for its own node give an invertible
triangular block. Our matrix consists of the samples of these polynomials at
the *output* nodes; in other words this implements the node change of the manuscript
after independent mixing at each input node.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial

variable {R : Type*} [CommRing R] {m ν : ℕ}

lemma sample_apply (x : R) (f : R[X]) (j : Slot m ν) :
    sample x f j = (taylor (x + j.1.val) f).coeff j.2.val := rfl

variable {K : Type*} [Field K]

lemma zero_of_sample_zero
    (hinj : Function.Injective (fun j : Fin m => (j.val : K)))
    (x : K) (f : K[X]) (hd : f.degree < (↑(m * ν) : WithBot ℕ))
    (hf : sample (m := m) (ν := ν) x f = 0) :
    f = 0 := by
  by_contra hn
  rw [degree_eq_natDegree hn, Nat.cast_lt] at hd
  have hinj' : Function.Injective (fun j : Fin m => x + (j.val : K)) :=
    fun _ _ e => hinj (add_left_cancel e)
  have ha := OAI.NumberTheory.Transcendence.Hermite.sum_multiplicity_le f hinj'
  refine (ha.trans_lt hd).not_ge ?_
  calc
    m * ν = ∑ _j : Fin m, ν := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      by_contra! hc
      have hz := congrFun hf (j, ⟨_, hc⟩)
      exact hn ((taylor_eq_zero _ _).mp (trailingCoeff_eq_zero.mp hz))

lemma matrix_map {S : Type*} [CommRing S] (x : R) (φ : R →+* S) :
    (matrix (m := m) (ν := ν) x).map φ = matrix (φ x) := by
  ext i j
  simp only [matrix, Matrix.map_apply, Matrix.of_apply, sample_apply, ← coeff_map,
    map_taylor, fundamental, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_prod, map_X, _root_.map_add, map_natCast φ, map_C]

lemma slot_bound (j : Slot m ν) : j.2.val + (m - 1) * ν < m * ν := by
  have hm : 0 < m := j.1.pos
  calc
    _ < ν + (m - 1) * ν := Nat.add_lt_add_right j.2.isLt _
    _ = _ := by rw [← one_add_mul, show 1 + (m - 1) = m by omega]

lemma fundamental_degree (j : Slot m ν) :
    (fundamental R j).degree < ↑(m * ν) := by
  have hx (i h : ℕ) : ((X - C (i : R)) ^ h).natDegree ≤ h :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left h (natDegree_X_sub_C_le (i : R)))
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
  refine lt_of_le_of_lt ?_ (slot_bound j)
  exact natDegree_mul_le.trans (Nat.add_le_add (hx ..)
    ((natDegree_prod_le ..).trans <| (Finset.sum_le_sum fun i _ => hx i.val ν).trans (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)))

lemma fundamental_off (i j : Slot m ν) (h : i.1 ≠ j.1) :
    sample (0 : R) (fundamental R j) i = 0 := by
  have hi : i.1 ∈ Finset.univ.erase j.1 := by simpa using h
  obtain ⟨g, hg⟩ : (X - C (i.1.val : R)) ^ ν ∣ fundamental R j :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
  rw [sample_apply, zero_add, hg, taylor_mul, taylor_pow, map_sub, taylor_X,
    taylor_C, add_sub_cancel_right, coeff_X_pow_mul', ite_eq_right i.2.isLt.not_ge]

/-- Linear independence via dual functionals separating pivots of any given weight
while killing vectors of strictly higher weight. -/
lemma independent_triangle {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module K M]
    {v : ι → M} (w : ι → ℕ) (d : ι → M →ₗ[K] K)
    (diag : ∀ i, d i (v i) ≠ 0) (off : ∀ i j, i ≠ j → w i ≤ w j → d i (v j) = 0) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  induction i using (measure w).wf.induction with
  | h i ih =>
    have hi := congrArg (d i) h
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_] at hi
    · exact (mul_eq_zero.mp hi).resolve_right (diag i)
    · intro j _ hj
      rcases lt_or_ge (w j) (w i) with hj' | hj'
      · rw [ih j hj', zero_mul]
      · rw [off i j (Ne.symm hj) hj', mul_zero]

lemma ker_sampleLT (hinj : Function.Injective (fun j : Fin m => (j.val : K))) (x : K) :
    (sampleLT (ν := ν) (m := m) x).ker = ⊥ :=
  LinearMap.ker_eq_bot'.mpr fun f h =>
    Subtype.ext (zero_of_sample_zero hinj x _ (mem_degreeLT.mp f.2) h)

lemma det_ne_zero (hinj : Function.Injective (fun j : Fin m => (j.val : K))) (x : K) :
    (matrix (m := m) (ν := ν) x).det ≠ 0 := by
  let v : Slot m ν → degreeLT K (m * ν) :=
    fun j => ⟨fundamental K j, mem_degreeLT.mpr (fundamental_degree j)⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff]
  change LinearIndependent K (sampleLT x ∘ v)
  refine LinearIndependent.map' ?_ _ (ker_sampleLT hinj x)
  refine independent_triangle (fun j => j.2.val)
    (fun j => (LinearMap.proj j).comp (sampleLT 0)) ?_ ?_
  · intro j
    change sample (0 : K) (fundamental K j) j ≠ 0
    rw [sample_apply, zero_add, fundamental, taylor_mul, taylor_pow, map_sub, taylor_X,
      taylor_C, add_sub_cancel_right, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      taylor_coeff_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hi).1.symm))
  · intro i j h hj
    change sample (0 : K) (fundamental K j) i = 0
    by_cases hi : i.1 = j.1
    · rw [sample_apply, zero_add, hi, fundamental, taylor_mul, taylor_pow, map_sub,
        taylor_X, taylor_C, add_sub_cancel_right, coeff_X_pow_mul', ite_eq_right]
      exact fun h' => h (Prod.ext hi (Fin.ext (le_antisymm hj h')))
    exact fundamental_off _ _ hi

lemma det_ne_zero_int (t : ℤ) : (matrix (m := m) (ν := ν) t).det ≠ 0 := by
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  intro h
  apply det_ne_zero (m := m) (ν := ν)
    (fun _ _ e => Fin.ext (Nat.cast_injective e)) (φ t)
  rw [← matrix_map]
  change (φ.mapMatrix _).det = 0
  rw [← φ.map_det, h, map_zero]

end OAI.NumberTheory.ABC.Transport.Hermite
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_HermiteHeight
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height of Hermite transport

Each linear factor of a basis polynomial costs at most `2 + m + |t|` as a
multiplier on the absolute coefficients after any of the translations
needed for the samples. We just pay the product over the fewer than
`m * ν` factors; passing to row sums costs at most one more such exponential.
The resulting bound works simultaneously on arbitrarily many blocks
(with `|t|` replaced by an upper bound). In contrast to the direct
node-change matrix there are no denominators to account for.
-/

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial

variable {m ν : ℕ}

private lemma factor {x A B k : ℝ} {p : ℝ[X]} (hp : Bound x p B)
    (h : 1 + |x - k| ≤ A) :
    Bound x ((X - C k) * p) (A * B) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  intro d
  rw [taylor_mul, map_sub, taylor_X, taylor_C, add_sub_assoc, ← map_sub,
    add_mul, coeff_add, coeff_C_mul]
  refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h hB))
  rw [add_mul, one_mul, abs_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _))
  cases d with
  | zero => simpa using hB
  | succ d => simpa only [coeff_X_mul] using hp d

private lemma factor_pow {x A k : ℝ} {p : ℝ[X]} {b : ℕ} (hp : Bound x p (A ^ b))
    (h : 1 + |x - k| ≤ A) (r : ℕ) :
    Bound x ((X - C k) ^ r * p) (A ^ (r + b)) := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
    rw [pow_succ', mul_assoc, Nat.succ_add, pow_succ']
    exact factor ih h

private lemma fundamental_bound {x A : ℝ} (h : ∀ i : Fin m, 1 + |x - i.val| ≤ A)
    (j : Slot m ν) :
    Bound x (fundamental ℝ j) (A ^ (m * ν)) := by
  have prod (s : Finset (Fin m)) :
      Bound x (∏ i ∈ s, (X - C (i.val : ℝ)) ^ ν) (A ^ (s.card * ν)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, zero_mul, pow_zero]
      intro d
      rw [taylor_one, coeff_C]
      split <;> simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
      exact factor_pow ih (h i) ν
  intro d
  refine (factor_pow (prod _) (h j.1) j.2.val d).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_right₀ ((le_add_of_nonneg_right (abs_nonneg _)).trans (h j.1))
    (slot_bound j).le

lemma matrix_height (t : ℤ) (i : Slot m ν) :
    ∑ j : Slot m ν, |((matrix t i j : ℤ) : ℝ)| ≤
      Real.exp (10 * m * ν * Real.log (2 + m + |(t : ℝ)|)) := by
  let A := 2 + (m : ℝ) + |(t : ℝ)|
  have hA : 2 ≤ A :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
  have h (k : Fin m) : 1 + |(t : ℝ) + i.1.val - k.val| ≤ A := by
    have bd (j : Fin m) : (j.val : ℝ) < m := Nat.cast_lt.mpr j.isLt
    dsimp [A]
    rw [← le_sub_iff_add_le', abs_le]
    constructor
    · linarith only [bd k, Nat.cast_nonneg (α := ℝ) i.1.val, neg_le_abs (t : ℝ)]
    · linarith only [bd i.1, Nat.cast_nonneg (α := ℝ) k.val, le_abs_self (t : ℝ)]
  have unit (j : Slot m ν) : |((matrix t i j : ℤ) : ℝ)| ≤ A ^ (m * ν) := by
    change |(matrix t).map (Int.castRingHom ℝ) i j| ≤ _
    rw [matrix_map]
    exact fundamental_bound h j _
  refine (Finset.sum_le_sum fun j _ => unit j).trans ?_
  have size : ↑(m * ν) ≤ A ^ (m * ν) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hA _)
    exact_mod_cast (Nat.lt_two_pow_self (n := m * ν)).le
  simp only [Finset.sum_const, Finset.card_univ, Slot, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : 0 < A := lt_of_lt_of_le (by norm_num) hA
  refine (mul_le_mul_of_nonneg_right size (pow_nonneg hpos.le _)).trans ?_
  rw [← pow_add, show (10 : ℝ) * m * ν = ↑(10 * (m * ν)) by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log hpos]
  exact pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 2).trans hA) (by omega)

end OAI.NumberTheory.ABC.Transport.Hermite
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_HermiteLeakage
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial

open Module (finrank)

namespace Line

variable {K V B : Type} [Field K] [Fintype V] [Fintype B] [DecidableEq B]
  {ν D : ℕ} {η : ℝ} (L : Line K V B ν D η)

private lemma col_mem (z : ℤ) (b : B) : (L.F z).col b ∈ L.plus z :=
  L.sub z ⟨_, (L.F z).mulVec_single_one b⟩

private lemma project_col (z : ℤ) (b : B) :
    L.π.mulVecLin ((L.F z).col b) = Pi.single b 1 := by
  rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, L.left_inv,
    Matrix.one_mulVec]

variable (m : ℕ)

omit [Fintype V] in
private lemma stack_apply (t : ℤ) (f : V → degreeLT K (m * ν)) (i : Slot m ν) (v : V) :
    stack m t f i v = sample (t : K) (f v) i := rfl

omit [Fintype V] in
private lemma stack_ker (t : ℤ) (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    (stack (ν := ν) (K := K) (V := V) m t).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  funext v
  exact LinearMap.ker_eq_bot'.mp (ker_sampleLT hinj (t : K)) (f v)
    (funext fun i => congrFun (congrFun hf i) v)

private lemma plusSpace_size (t : ℤ) :
    (finrank K (L.plusSpace m t) : ℝ) ≤ ↑(m * ν) * ((1 + η) * Fintype.card B) := by
  let f : (L.plusSpace m t) →ₗ[K] ((i : Slot m ν) → L.plus (t + i.1.val)) :=
    LinearMap.pi fun i =>
      ((LinearMap.proj i).comp (L.plusSpace m t).subtype).codRestrict _ fun x =>
        Submodule.mem_pi.mp x.2 i (Set.mem_univ _)
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  refine (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hi)).trans ?_
  rw [Module.finrank_pi_fintype, Nat.cast_sum]
  refine (Finset.sum_le_sum (fun i _ => L.size _)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Slot]

private lemma transported_size (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    finrank K (L.transported m t) ≤ finrank K (L.plusSpace m 0) := by
  have := Module.Finite.equiv (degreeLTEquiv K (m * ν)).symm
  refine (Submodule.finrank_map_le ..).trans (LinearMap.finrank_le_finrank_of_injective
    (f := (stack m 0).restrict (fun _ h => h)) ?_)
  intro _ _ h
  exact Subtype.ext (LinearMap.ker_eq_bot.mp (stack_ker m 0 hinj) (congrArg Subtype.val h))

private lemma family_mem (t : ℤ) (j : Fin (m * ν - D) × B) :
    stack m t (L.family m j) ∈ L.plusSpace m t := by
  refine Submodule.mem_pi.mpr fun i _ => ?_
  let z : ℤ := t + i.1.val
  have eq : stack m t (L.family m j) i =
      ∑ d ∈ Finset.HasAntidiagonal.antidiagonal i.2.val, (taylor (z : K) (X ^ j.1.val)).coeff d.1 •
        (fun v => (taylor (z : K) (L.w j.2 v)).coeff d.2) := by
    funext v
    simp only [stack_apply, sample_apply, family, taylor_mul, coeff_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, z, Int.cast_add, Int.cast_natCast]
  rw [eq]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (L.samples _ _ _ ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
  exact lt_of_le_of_lt ((Nat.le_add_left _ _).trans_eq this) i.2.isLt

private lemma family_independent : LinearIndependent K (L.family m) := by
  let c (h : ℕ) : (V → degreeLT K (m * ν)) →ₗ[K] (V → K) :=
    ((lcoeff K h).comp (degreeLT K _).subtype).compLeft V
  have lead (j : Fin (m * ν - D) × B) : c j.1.val (L.family m j) = (L.F 0).col j.2 := by
    funext v
    change (X ^ _ * L.w _ v).coeff _ = _
    rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, L.constantCoeff]
    rfl
  refine independent_triangle (fun j => j.1.val)
    (fun j => LinearMap.proj j.2 ∘ₗ L.π.mulVecLin ∘ₗ c j.1.val) ?_ ?_
  · intro j
    change L.π.mulVecLin (c _ _) _ ≠ 0
    rw [lead, L.project_col, Pi.single_eq_same]
    exact one_ne_zero
  · intro i j hij h
    change L.π.mulVecLin (c _ _) _ = 0
    rcases h.eq_or_lt with h | h
    · rw [h, lead, L.project_col, Pi.single_eq_of_ne]
      exact fun e => hij (Prod.ext (Fin.ext h) e)
    · have hz : c i.1.val (L.family m j) = 0 := by
        funext v
        exact (coeff_X_pow_mul' _ _ _).trans (ite_eq_right h.not_ge)
      rw [hz, map_zero, Pi.zero_apply]

private lemma intersection_lower (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    (m * ν - D) * Fintype.card B ≤ finrank K ↥(L.transported m t ⊓ L.plusSpace m t) := by
  have h := (L.family_independent m).map' (stack m t) (stack_ker m t hinj)
  have eq := finrank_span_eq_card h
  rw [Fintype.card_prod, Fintype.card_fin] at eq
  rw [← eq]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨_, L.family_mem m 0 j, rfl⟩, L.family_mem m t j⟩

private lemma project_joint (t : ℤ) : (L.joint m t).map (L.project m) = ⊤ := by
  apply top_unique
  intro y _
  refine ⟨(fun i => (L.F (t + i.1.val)).mulVec (y i)),
    Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ => L.sub _ ⟨_, rfl⟩), ?_⟩
  funext i
  change L.π.mulVec ((L.F _).mulVec (y i)) = y i
  rw [Matrix.mulVec_mulVec, L.left_inv, Matrix.one_mulVec]

private lemma in_transported (t : ℤ) (j : Slot m ν) (b : B) :
    (fun i => matrix (t : K) i j • (L.F j.1.val).col b) ∈ L.transported m t := by
  let f : V → degreeLT K (m * ν) := fun v =>
    ⟨(L.F j.1.val) v b • fundamental K j,
      (degreeLT K _).smul_mem _ (mem_degreeLT.mpr (fundamental_degree _))⟩
  have entry (u : ℤ) (i : Slot m ν) :
      stack m u f i = matrix (u : K) i j • (L.F j.1.val).col b := by
    funext v
    rw [stack_apply]
    change sample _ (L.F _ v b • fundamental K j) i = _
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  refine ⟨f, Submodule.mem_comap.mpr (Submodule.mem_pi.mpr ?_), funext (entry t)⟩
  intro i _
  rw [entry, Int.cast_zero, zero_add]
  by_cases hi : i.1 = j.1
  · rw [hi]
    exact Submodule.smul_mem _ _ (L.col_mem _ _)
  · have hz : matrix (0 : K) i j = 0 := fundamental_off i j hi
    rw [hz, zero_smul]
    exact Submodule.zero_mem _

private lemma col_delta (t : ℤ) (j : Slot m ν) (b : B) :
    LinearEquiv.curry K K _ _ ((L.delta m t).col (j, b)) ∈
      L.joint m t ⊓ (L.project m).ker := by
  have eq : LinearEquiv.curry K K _ _ ((L.delta m t).col (j, b)) =
      (fun i => matrix (t : K) i j • (L.F j.1.val).col b) -
      (fun i => matrix (t : K) i j • (L.F (t + i.1.val)).col b) := by
    funext i v
    exact mul_sub _ _ _
  rw [eq]
  constructor
  · exact Submodule.sub_mem _ (Submodule.mem_sup_left (L.in_transported m t j b))
      (Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ =>
        Submodule.smul_mem _ _ (L.col_mem _ _)))
  · apply LinearMap.mem_ker.mpr
    funext i
    change L.π.mulVecLin (_ • _ - _ • _) = 0
    rw [map_sub, map_smul, map_smul, L.project_col, L.project_col, sub_self]

private lemma rank_joint (t : ℤ) :
    (m * ν) * Fintype.card B + (L.delta m t).rank ≤ finrank K (L.joint m t) := by
  let e := LinearEquiv.curry K K (Slot m ν) V
  have h : (L.delta m t).rank ≤ finrank K ↥(L.joint m t ⊓ (L.project m).ker) := by
    rw [Matrix.rank_eq_finrank_span_cols, ← e.finrank_map_eq]
    refine Submodule.finrank_mono
      (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
    rintro _ ⟨⟨j, b⟩, rfl⟩
    exact L.col_delta m t j b
  have eq := ((L.project m).domRestrict (L.joint m t)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, L.project_joint, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
    finrank_top, Module.finrank_pi_fintype] at eq
  simp only [Module.finrank_pi, Finset.sum_const, Finset.card_univ, Slot,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at eq
  exact eq ▸ Nat.add_le_add_left h _

private lemma rank_count (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    m * ν * Fintype.card B + (L.delta m t).rank + m * ν * Fintype.card B ≤
      finrank K (L.plusSpace m 0) + finrank K (L.plusSpace m t) + D * Fintype.card B := by
  have h := L.intersection_lower m t hinj
  rw [Nat.sub_mul] at h
  have h' := L.rank_joint m t
  unfold joint at h'
  have h'' := L.transported_size m t hinj
  have eq := (L.transported m t).finrank_sup_add_finrank_inf_eq (L.plusSpace m t)
  omega

private lemma rank_estimate (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    ((L.delta m t).rank : ℝ) ≤ (2 * η * (m * ν) + D) * Fintype.card B := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (L.rank_count m t hinj)
  have h₁ := L.plusSpace_size m 0
  have h₂ := L.plusSpace_size m t
  push_cast at h h₁ h₂
  linarith only [h, h₁, h₂]

/-- Leakage numerator for the Hermite matrix: cost for two packet
enlargements plus the relative degree loss for interpolation. -/
lemma rank_bound (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    ((discrepancy (fun j : Slot m ν => L.F j.1.val) (fun i => L.F (t + i.1.val))
      (matrix (t : K))).rank : ℝ) ≤ (2 * η * (m * ν) + D) * Fintype.card B :=
  L.rank_estimate m t hinj

end Line
end OAI.NumberTheory.ABC.Transport.Hermite
end
end

section
-- module Solutions.OAIQ842AE.ABC_Transport_HermiteMain
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Effective.Fold.reduceHom_reduce
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing the Hermite move

Apply the integral matrix and leakage lemmas from this directory with
aperture growth coming from strong packets; this proves `Hermite.Spec`.
Our node count is chosen via the aperture budget alone (rather than
defining it in terms of the multiplicity); only multiplicity grows with q.
-/

namespace OAI.NumberTheory.ABC.Transport.Hermite
open Decoder Filter

variable {s m ν q : ℕ} {a σ : ℝ}

private lemma leakage {p : ℕ} [Fact p.Prime] (fit : Fits s a σ q m ν)
    (P : Packet (G s ℤ) p) (str : P.Strong a q) (large : m ≤ p)
    (i : Fin s) (g : G s ℤ) (t : ℤ) :
    Leaks P (fun j : Slot m ν => g * simple i (j.1.val : ℤ))
      (fun j => g * simple i (t + j.1.val)) (matrix t)
      (10 * (s : ℝ)^3 * σ / a) := by
  obtain ⟨B, hsub, hsize, hw⟩ := str.line σ fit.σpos fit.small fit.large
  choose w wd we ws using hw g i 0
  let L : Line (ZMod p) P.V P.B ν (4 * s^2 * q) (4 * (s : ℝ)^3 * σ / a) :=
    { F := fun z => P.F (g * simple i z)
      π := P.π
      left_inv := fun _ => P.left_inv _
      plus := fun z => B (g * simple i z)
      sub := fun _ => hsub _
      size := fun _ => hsize _
      w := w
      degree := wd
      constantCoeff := fun b v => by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simpa only [Int.cast_zero] using we b v
      samples := fun b z h lh => ws b z h
        ((show (h : ℝ) + 1 ≤ ν by exact_mod_cast lh).trans fit.many) }
  have hinj : Function.Injective (fun j : Fin m => (j.val : ZMod p)) := by
    intro j k e
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (j.isLt.trans_le large),
        ZMod.val_natCast_of_lt (k.isLt.trans_le large)] at hv
    exact Fin.ext hv
  unfold Leaks OAI.NumberTheory.Transcendence.MatrixApprox.LowRank red
  rw [matrix_map]
  refine (L.rank_bound m t hinj).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show Fintype.card (Slot m ν) = m * ν by simp [Slot]]
  push_cast
  exact (add_le_add_right fit.loss _).trans (le_of_eq (by ring))

/-- Good transport at all shifts, with transport matrix specified. -/
lemma Fits.good (fit : Fits s a σ q m ν) (P : PacketSys (G s ℤ))
    (str : P.Strong a q) (i : Fin s) (g : G s ℤ) (t : ℤ) :
    Good P (fun j : Slot m ν => g * simple i (j.1.val : ℤ))
      (fun j => g * simple i (t + j.1.val)) (matrix t)
      (10 * m * ν * Real.log (2 + m + |(t : ℝ)|)) (10 * (s : ℝ)^3 * σ / a) := by
  refine ⟨?_, matrix_height t, ?_⟩
  · let d₀ : DecidableEq (Slot m ν) := inferInstance
    intro d
    have hd : d = d₀ := Subsingleton.elim _ _
    subst d
    exact det_ne_zero_int t
  · filter_upwards [eventually_ge_atTop m] with p hp
    intro _ k
    simpa only [mul_assoc] using leakage fit (P p) (str p) hp i (k * g) t

end OAI.NumberTheory.ABC.Transport.Hermite
end

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_ElementaryMove
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

lemma shift_zero (i : p.Label) : shift 0 i = 0 := by cases i <;> simp [shift]

lemma shift_red (t : ℤ) (ℓ : p.primes) :
    (shift t (some ℓ) : ZMod ℓ) = t := by
  -- reducing mod ℓ^s preserves mod ℓ
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
  exact dvd_trans (b := ((ℓ.val ^ p.s : ℕ) : ℤ))
    (by exact_mod_cast dvd_pow_self ℓ.val (NeZero.ne p.s))
    (by unfold shift; exact Int.dvd_self_sub_emod ..)

variable (b : Pad p P L) (str : P.Strong p.σ.a p.q)
  (fit : Fits p.s p.σ.a σ p.q m ν) (A : Affordable p m ν)
include str fit A

local notation "baseLeak" => 10 * (p.s : ℝ) ^ 3 * σ / p.σ.a
local notation "totalLeak" => baseLeak + 1 / p.X ^ 40
local notation "moveCost(" t ")" => labelCost (cost m ν t) (p.q * p.X ^ 600)

/-- Hermite matrix in each scenario, congruent to the original because determined mod
`ℓ` by the shift mod `ℓ`. This already gives the required transport between the
lists defined with the `node` representatives. -/
lemma raw (g : G p.s ℤ) (k : Fin p.s) (t : ℤ) :
    FamilyTrip P Subtype.val
      (fun i (j : _root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν) => node g k 0 j i)
      (fun i j => node g k t j i)
      (labelCost (cost m ν t) (p.q * p.X ^ 570)) baseLeak := by
  refine ⟨fun i => matrix (shift t i), fun i => ?_, fun ℓ => ?_⟩
  · simp only [node, shift_zero, zero_add]
    refine (fit.good P str k (rep g i) _).mono ?_ le_rfl
    cases i with
    | none => exact le_rfl
    | some ℓ => exact A.budget t ℓ
  · simp only [red, matrix_map]
    simp only [Int.coe_castRingHom, shift_red]
    rfl

omit str fit A in
private theorem ec70722_5296_1_1 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (@LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p)

omit str fit A in
private theorem ec70722_5296_1_16 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.q p)).1

omit str fit A in
private theorem ec70722_5296_1_17 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)

omit str fit A in
private theorem ec70722_5296_1_31 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.true Bool.false Bool.false (nat_lit 0)

omit str fit A in
private theorem ec70722_5296_1_57 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.true (ec70722_5296_1_33 p)

omit str fit A in
private theorem ec70722_5296_1_59 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

omit str fit A in
private theorem ec70722_5296_1_70 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_5296_1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_5296_1_1 p ec70722_5296_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 285))).1

omit str fit A in
private theorem ec70722_5296_1_84 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

omit str fit A in
private theorem ec70722_5296_1_89 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_5296_1_32)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_5296_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_5296_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_5296_1_32) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_5296_1_17 p ec70722_5296_1_32 ((by decide +kernel))).2

omit str fit A in
private theorem ec70722_5296_1_90 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

omit str fit A in
private theorem ec70722_5296_1_91 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_5296_1_36)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_5296_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_5296_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_5296_1_36) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_5296_1_17 p ec70722_5296_1_36 ((by decide +kernel))).2

omit str fit A in
private theorem ec70722_5296_1_92 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_5296_1_25)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_5296_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_5296_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_5296_1_25) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_5296_1_17 p ec70722_5296_1_25 ((by decide +kernel))).2

omit str fit A in
private theorem ec70722_5296_1_102 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_5296_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_5296_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_5296_1_89 p).2.1

omit str fit A in
private theorem ec70722_5296_1_126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec70722_5296_1_28 p) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @LE.le.trans Real Real.instPreorder (ec70722_5296_1_28 p) (ec70722_5296_1_2 (OAI.NumberTheory.ABC.Effective.Params.k p)) (OAI.NumberTheory.ABC.Effective.Params.X p) (OAI.NumberTheory.ABC.Effective.Params.s_le_k_q842 p) (OAI.NumberTheory.ABC.Effective.Params.k_le_X_q842 p)

omit str fit A in
private theorem ec70722_5296_1_149 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_131 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LT.lt Real Real.instLT (ec70722_5296_1_131 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_131 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec70722_5296_1_131 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_131 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (ec70722_5296_1_131 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_131 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec70722_5296_1_131 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_131 p) → @LE.le Real Real.instLE (ec70722_5296_1_131 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_131 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_131 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_57 p (ec70722_5296_1_131 p)

omit str fit A in
private theorem ec70722_5296_1_150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_124 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LT.lt Real Real.instLT (ec70722_5296_1_124 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_124 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec70722_5296_1_124 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_124 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (ec70722_5296_1_124 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_124 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec70722_5296_1_124 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_124 p) → @LE.le Real Real.instLE (ec70722_5296_1_124 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_124 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_124 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_57 p (ec70722_5296_1_124 p)

omit str fit A in
private theorem ec70722_5296_1_151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_120 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LT.lt Real Real.instLT (ec70722_5296_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_120 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec70722_5296_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_120 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (ec70722_5296_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_120 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec70722_5296_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_120 p) → @LE.le Real Real.instLE (ec70722_5296_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_120 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_120 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_57 p (ec70722_5296_1_120 p)

omit str fit A in
private theorem ec70722_5296_1_154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_131 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (ec70722_5296_1_131 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_131 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec70722_5296_1_131 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_131 p) → @LE.le Real Real.instLE (ec70722_5296_1_131 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_131 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_131 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_5296_1_149 p).2.2.2.2

omit str fit A in
private theorem ec70722_5296_1_155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_120 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (ec70722_5296_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_120 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec70722_5296_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_120 p) → @LE.le Real Real.instLE (ec70722_5296_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_120 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_120 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_5296_1_151 p).2.2.2.2

omit str fit A in
private theorem ec70722_5296_1_157 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_120 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec70722_5296_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_120 p) → @LE.le Real Real.instLE (ec70722_5296_1_120 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_120 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_120 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_120 p)))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_5296_1_155 p).2.2

omit str fit A in
private theorem ec70722_5296_1_158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_124 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec70722_5296_1_124 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_33 p) → @LE.le Real Real.instLE (ec70722_5296_1_33 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5296_1_124 p) → @LE.le Real Real.instLE (ec70722_5296_1_124 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_124 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_124 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_124 p)))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_5296_1_150 p).2.2.2.2.2.2

omit str fit A in
private theorem ec70722_5296_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec70722_5296_1_127 ec70722_5296_1_37) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec70722_5296_1_37) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec70722_5296_1_37) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec70722_5296_1_127 ec70722_5296_1_37 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit str fit A in
private theorem ec70722_5296_1_174 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec70722_5296_1_136) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec70722_5296_1_40)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec70722_5296_1_136 ec70722_5296_1_40 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo_q842

omit str fit A in
private theorem ec70722_5296_1_216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec70722_5296_1_15 (ec70722_5296_1_199 p) ec70722_5296_1_15 (ec70722_5296_1_199 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4) ec70722_5296_1_15 (ec70722_5296_1_199 p)

omit str fit A in
private theorem ec70722_5296_1_270 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_5296_1_27 ec70722_5296_1_250 ec70722_5296_1_27 ec70722_5296_1_250 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec70722_5296_1_27 ec70722_5296_1_250

omit str fit A in
private theorem ec70722_5296_1_273 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_5296_1_27 ec70722_5296_1_250 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_5296_1_27 ec70722_5296_1_250) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5296_1_27 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec70722_5296_1_27 ec70722_5296_1_250

omit str fit A in
private theorem ec70722_5296_1_276 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_5296_1_27 ec70722_5296_1_250 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_5296_1_27 ec70722_5296_1_250) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_27 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec70722_5296_1_27 ec70722_5296_1_250

omit str fit A in
private theorem ec70722_5296_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec70722_5296_1_173 p) (ec70722_5296_1_168 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5296_1_173 p) (ec70722_5296_1_168 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec70722_5296_1_173 p) (ec70722_5296_1_168 p)

omit str fit A in
private theorem ec70722_5296_1_287 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70722_5296_1_201) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.true ec70722_5296_1_201 Bool.false (nat_lit 10000000000) (nat_lit 1) ec70722_5296_1_160

omit str fit A in
private theorem ec70722_5296_1_330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec70722_5296_1_168 p) (ec70722_5296_1_286 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5296_1_168 p) (ec70722_5296_1_286 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec70722_5296_1_168 p) (ec70722_5296_1_286 p)

omit str fit A in
private theorem ec70722_5296_1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_5296_1_52 (ec70722_5296_1_356 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_5296_1_52 (ec70722_5296_1_356 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec70722_5296_1_52 (ec70722_5296_1_356 p)

omit str fit A in
private theorem ec70722_5296_1_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_5296_1_52 (ec70722_5296_1_356 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70722_5296_1_52 (ec70722_5296_1_356 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_52 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec70722_5296_1_52 (ec70722_5296_1_356 p)

omit str fit A in
private theorem ec70722_5296_1_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_5296_1_52 (ec70722_5296_1_356 p) ec70722_5296_1_52 (ec70722_5296_1_356 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec70722_5296_1_52 (ec70722_5296_1_356 p)

omit str fit A in
private theorem ec70722_5296_1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_5296_1_52 (ec70722_5296_1_356 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70722_5296_1_52 (ec70722_5296_1_356 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5296_1_52 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec70722_5296_1_52 (ec70722_5296_1_356 p)

omit str fit A in
private theorem ec70722_5296_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_358 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec70722_5296_1_358 p)

omit str fit A in
private theorem ec70722_5296_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_358 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_358 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_358 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_5296_1_358 p)

omit str fit A in
private theorem ec70722_5296_1_369 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_5296_1_27 ec70722_5296_1_250 ec70722_5296_1_5 ec70722_5296_1_75 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec70722_5296_1_27 ec70722_5296_1_250 ec70722_5296_1_5 ec70722_5296_1_201 ec70722_5296_1_75 ec70722_5296_1_270

omit str fit A in
private theorem ec70722_5296_1_398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5296_1_79 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p)

omit str fit A in
private theorem ec70722_5296_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_78 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p)

omit str fit A in
private theorem ec70722_5296_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p)

omit str fit A in
private theorem ec70722_5296_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5296_1_78 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p)

omit str fit A in
private theorem ec70722_5296_1_402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_79 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p)

omit str fit A in
private theorem ec70722_5296_1_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p) ec70722_5296_1_79 (ec70722_5296_1_391 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p)

omit str fit A in
private theorem ec70722_5296_1_404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p) ec70722_5296_1_78 (ec70722_5296_1_392 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p)

omit str fit A in
private theorem ec70722_5296_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p)

omit str fit A in
private theorem ec70722_5296_1_407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_405 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_405 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_5296_1_405 p)

omit str fit A in
private theorem ec70722_5296_1_408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_405 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_405 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_5296_1_405 p)

omit str fit A in
private theorem ec70722_5296_1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_397 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_397 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_397 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_5296_1_397 p)

omit str fit A in
private theorem ec70722_5296_1_410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_405 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_405 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_405 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_5296_1_405 p)

omit str fit A in
private theorem ec70722_5296_1_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_405 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_405 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_405 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec70722_5296_1_405 p)

omit str fit A in
private theorem ec70722_5296_1_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_5296_1_397 p)

omit str fit A in
private theorem ec70722_5296_1_413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_405 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_405 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_405 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_5296_1_405 p)

omit str fit A in
private theorem ec70722_5296_1_414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_405 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_405 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_405 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_5296_1_405 p)

omit str fit A in
private theorem ec70722_5296_1_415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_397 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_397 p) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_397 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_5296_1_397 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

omit str fit A in
private theorem ec70722_5296_1_428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_5296_1_52 (ec70722_5296_1_356 p) ec70722_5296_1_30 (ec70722_5296_1_288 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_359 p ec70722_5296_1_30 (ec70722_5296_1_286 p) (ec70722_5296_1_288 p) (ec70722_5296_1_361 p)

omit str fit A in
private theorem ec70722_5296_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 848944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 848944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p)

omit str fit A in
private theorem ec70722_5296_1_430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) ec70722_5296_1_161 (ec70722_5296_1_424 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p)

omit str fit A in
private theorem ec70722_5296_1_431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 848944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 848944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5296_1_161 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p)

omit str fit A in
private theorem ec70722_5296_1_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) ec70722_5296_1_159 (ec70722_5296_1_423 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p)

omit str fit A in
private theorem ec70722_5296_1_434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1176496) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1176496) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5296_1_159 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p)

omit str fit A in
private theorem ec70722_5296_1_435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1176496) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1176496) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_159 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p)

omit str fit A in
private theorem ec70722_5296_1_436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 848944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 848944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 848944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_161 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p)

omit str fit A in
private theorem ec70722_5296_1_437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1176496) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1176496) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1176496) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p)

omit str fit A in
private theorem ec70722_5296_1_439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_5296_1_438 p)

omit str fit A in
private theorem ec70722_5296_1_440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_5296_1_438 p)

omit str fit A in
private theorem ec70722_5296_1_441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec70722_5296_1_438 p)

omit str fit A in
private theorem ec70722_5296_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_5296_1_438 p)

omit str fit A in
private theorem ec70722_5296_1_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_5296_1_438 p)

omit str fit A in
private theorem ec70722_5296_1_444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec70722_5296_1_438 p)

omit str fit A in
private theorem ec70722_5296_1_445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_5296_1_432 p)

omit str fit A in
private theorem ec70722_5296_1_446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_5296_1_438 p)

omit str fit A in
private theorem ec70722_5296_1_447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_5296_1_438 p)

omit str fit A in
private theorem ec70722_5296_1_448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_5296_1_432 p)

omit str fit A in
private theorem ec70722_5296_1_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_5296_1_432 p)

omit str fit A in
private theorem ec70722_5296_1_450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_5296_1_432 p)

omit str fit A in
private theorem ec70722_5296_1_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_5296_1_432 p)

omit str fit A in
private theorem ec70722_5296_1_452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_5296_1_432 p)

omit str fit A in
private theorem ec70722_5296_1_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec70722_5296_1_432 p)

omit str fit A in
private theorem ec70722_5296_1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_5296_1_432 p)

omit str fit A in
private theorem ec70722_5296_1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec70722_5296_1_432 p)

omit str fit A in
private theorem ec70722_5296_1_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_5296_1_438 p)

omit str fit A in
private theorem ec70722_5296_1_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70722_5296_1_52 (ec70722_5296_1_356 p) ec70722_5296_1_11 (ec70722_5296_1_202 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_359 p ec70722_5296_1_11 (ec70722_5296_1_168 p) (ec70722_5296_1_202 p) (ec70722_5296_1_428 p)

omit str fit A in
private theorem ec70722_5296_1_462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p) ec70722_5296_1_68 (ec70722_5296_1_381 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_406 p ec70722_5296_1_68 (ec70722_5296_1_286 p) (ec70722_5296_1_381 p) (ec70722_5296_1_404 p)

omit str fit A in
private theorem ec70722_5296_1_463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p)) (ec70722_5296_1_286 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_79 ec70722_5296_1_62) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_402 p ec70722_5296_1_62 (ec70722_5296_1_286 p) (ec70722_5296_1_382 p) (ec70722_5296_1_403 p)

omit str fit A in
private theorem ec70722_5296_1_464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p) ec70722_5296_1_62 (ec70722_5296_1_382 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_400 p ec70722_5296_1_62 (ec70722_5296_1_286 p) (ec70722_5296_1_382 p) (ec70722_5296_1_403 p)

omit str fit A in
private theorem ec70722_5296_1_465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) ec70722_5296_1_153 (ec70722_5296_1_421 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_429 p ec70722_5296_1_153 ec70722_5296_1_22 (ec70722_5296_1_421 p) (ec70722_5296_1_430 p)

omit str fit A in
private theorem ec70722_5296_1_466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) ec70722_5296_1_152 (ec70722_5296_1_422 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_437 p ec70722_5296_1_152 ec70722_5296_1_22 (ec70722_5296_1_422 p) (ec70722_5296_1_433 p)

omit str fit A in
private theorem ec70722_5296_1_467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p) ec70722_5296_1_54 (ec70722_5296_1_371 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_400 p ec70722_5296_1_54 (ec70722_5296_1_168 p) (ec70722_5296_1_371 p) (ec70722_5296_1_464 p)

omit str fit A in
private theorem ec70722_5296_1_468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p)) (ec70722_5296_1_168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_78 ec70722_5296_1_51) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_399 p ec70722_5296_1_51 (ec70722_5296_1_168 p) (ec70722_5296_1_372 p) (ec70722_5296_1_462 p)

omit str fit A in
private theorem ec70722_5296_1_469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p) ec70722_5296_1_51 (ec70722_5296_1_372 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_406 p ec70722_5296_1_51 (ec70722_5296_1_168 p) (ec70722_5296_1_372 p) (ec70722_5296_1_462 p)

omit str fit A in
private theorem ec70722_5296_1_470 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_5296_1_201 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec70722_5296_1_27 ec70722_5296_1_250 (Nat.add ec70722_5296_1_81 ec70722_5296_1_123) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_5296_1_201 (nat_lit 0) (ec70722_5296_1_42 ec70722_5296_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec70722_5296_1_272) (ec70722_5296_1_273 ec70722_5296_1_5 ec70722_5296_1_201 ec70722_5296_1_75 ec70722_5296_1_270) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_5296_1_272 ec70722_5296_1_81 ec70722_5296_1_123 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_5296_1_272 ec70722_5296_1_63 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_5296_1_272 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_5296_1_40 (nat_lit 0) ec70722_5296_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec70722_5296_1_272) (ec70722_5296_1_276 (nat_lit 1) ec70722_5296_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec70722_5296_1_369) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_5296_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec70722_5296_1_40) ec70722_5296_1_201 ec70722_5296_1_69 ec70722_5296_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_5296_1_272 ec70722_5296_1_40 ec70722_5296_1_45 (nat_lit 10000000000) (ec70722_5296_1_273 (nat_lit 1) ec70722_5296_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec70722_5296_1_369)) (ec70722_5296_1_276 ec70722_5296_1_5 ec70722_5296_1_201 ec70722_5296_1_75 ec70722_5296_1_270) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec70722_5296_1_201 ec70722_5296_1_40 Bool.false (nat_lit 10000000000) (nat_lit 0) ec70722_5296_1_160)))

omit str fit A in
private theorem ec70722_5296_1_471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_28 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_5296_1_201 (ec70722_5296_1_28 p) ec70722_5296_1_470 (OAI.NumberTheory.ABC.Effective.Params.s_lo p)

omit str fit A in
private theorem ec70722_5296_1_472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70722_5296_1_201) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_28 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.true ec70722_5296_1_201 (ec70722_5296_1_28 p) (OAI.NumberTheory.ABC.Effective.Params.s_lo p) ec70722_5296_1_470

omit str fit A in
private theorem ec70722_5296_1_473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_28 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec70722_5296_1_471 p) (ec70722_5296_1_126 p)

omit str fit A in
private theorem ec70722_5296_1_474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_28 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.true (ec70722_5296_1_28 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec70722_5296_1_126 p) (ec70722_5296_1_471 p)

omit str fit A in
private theorem ec70722_5296_1_475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p) ec70722_5296_1_34 (ec70722_5296_1_290 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_400 p ec70722_5296_1_34 (ec70722_5296_1_334 p) (ec70722_5296_1_290 p) (ec70722_5296_1_467 p)

omit str fit A in
private theorem ec70722_5296_1_476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p) ec70722_5296_1_24 (ec70722_5296_1_289 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_406 p ec70722_5296_1_24 (ec70722_5296_1_334 p) (ec70722_5296_1_289 p) (ec70722_5296_1_469 p)

omit str fit A in
private theorem ec70722_5296_1_477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) ec70722_5296_1_148 (ec70722_5296_1_420 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_437 p ec70722_5296_1_148 ec70722_5296_1_20 (ec70722_5296_1_420 p) (ec70722_5296_1_466 p)

omit str fit A in
private theorem ec70722_5296_1_478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) ec70722_5296_1_147 (ec70722_5296_1_419 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_429 p ec70722_5296_1_147 ec70722_5296_1_20 (ec70722_5296_1_419 p) (ec70722_5296_1_465 p)

omit str fit A in
private theorem ec70722_5296_1_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p)) (ec70722_5296_1_169 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_78 ec70722_5296_1_7) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_399 p ec70722_5296_1_7 (ec70722_5296_1_169 p) (ec70722_5296_1_197 p) (ec70722_5296_1_476 p)

omit str fit A in
private theorem ec70722_5296_1_480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p) ec70722_5296_1_7 (ec70722_5296_1_197 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_406 p ec70722_5296_1_7 (ec70722_5296_1_169 p) (ec70722_5296_1_197 p) (ec70722_5296_1_476 p)

omit str fit A in
private theorem ec70722_5296_1_481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p) ec70722_5296_1_3 (ec70722_5296_1_203 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_400 p ec70722_5296_1_3 (ec70722_5296_1_169 p) (ec70722_5296_1_203 p) (ec70722_5296_1_475 p)

omit str fit A in
private theorem ec70722_5296_1_482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) ec70722_5296_1_143 (ec70722_5296_1_417 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_429 p ec70722_5296_1_143 ec70722_5296_1_21 (ec70722_5296_1_417 p) (ec70722_5296_1_478 p)

omit str fit A in
private theorem ec70722_5296_1_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) ec70722_5296_1_145 (ec70722_5296_1_416 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_437 p ec70722_5296_1_145 ec70722_5296_1_21 (ec70722_5296_1_416 p) (ec70722_5296_1_477 p)

omit str fit A in
private theorem ec70722_5296_1_484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) ec70722_5296_1_135 (ec70722_5296_1_396 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_437 p ec70722_5296_1_135 ec70722_5296_1_18 (ec70722_5296_1_396 p) (ec70722_5296_1_483 p)

omit str fit A in
private theorem ec70722_5296_1_485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) ec70722_5296_1_138 (ec70722_5296_1_395 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_429 p ec70722_5296_1_138 ec70722_5296_1_18 (ec70722_5296_1_395 p) (ec70722_5296_1_482 p)

omit str fit A in
private theorem ec70722_5296_1_486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) ec70722_5296_1_125 (ec70722_5296_1_389 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_429 p ec70722_5296_1_125 (ec70722_5296_1_47 p) (ec70722_5296_1_389 p) (ec70722_5296_1_485 p)

omit str fit A in
private theorem ec70722_5296_1_487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) ec70722_5296_1_122 (ec70722_5296_1_390 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_437 p ec70722_5296_1_122 (ec70722_5296_1_47 p) (ec70722_5296_1_390 p) (ec70722_5296_1_484 p)

omit str fit A in
private theorem ec70722_5296_1_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) ec70722_5296_1_119 (ec70722_5296_1_384 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_437 p ec70722_5296_1_119 ec70722_5296_1_211 (ec70722_5296_1_384 p) (ec70722_5296_1_487 p)

omit str fit A in
private theorem ec70722_5296_1_489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) ec70722_5296_1_116 (ec70722_5296_1_383 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_429 p ec70722_5296_1_116 ec70722_5296_1_211 (ec70722_5296_1_383 p) (ec70722_5296_1_486 p)

omit str fit A in
private theorem ec70722_5296_1_490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) ec70722_5296_1_104 (ec70722_5296_1_374 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_429 p ec70722_5296_1_104 (ec70722_5296_1_132 p) (ec70722_5296_1_374 p) (ec70722_5296_1_489 p)

omit str fit A in
private theorem ec70722_5296_1_491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) ec70722_5296_1_112 (ec70722_5296_1_373 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_437 p ec70722_5296_1_112 (ec70722_5296_1_134 p) (ec70722_5296_1_373 p) (ec70722_5296_1_488 p)

omit str fit A in
private theorem ec70722_5296_1_492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) ec70722_5296_1_97 (ec70722_5296_1_354 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_429 p ec70722_5296_1_97 (ec70722_5296_1_176 p) (ec70722_5296_1_354 p) (ec70722_5296_1_490 p)

omit str fit A in
private theorem ec70722_5296_1_493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) ec70722_5296_1_98 (ec70722_5296_1_355 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_437 p ec70722_5296_1_98 (ec70722_5296_1_183 p) (ec70722_5296_1_355 p) (ec70722_5296_1_491 p)

omit str fit A in
private theorem ec70722_5296_1_494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p)) (ec70722_5296_1_19 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_159 ec70722_5296_1_76) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_435 p ec70722_5296_1_76 (ec70722_5296_1_19 p) (ec70722_5296_1_348 p) (ec70722_5296_1_493 p)

omit str fit A in
private theorem ec70722_5296_1_495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p)) (ec70722_5296_1_19 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_161 ec70722_5296_1_71) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_436 p ec70722_5296_1_71 (ec70722_5296_1_19 p) (ec70722_5296_1_347 p) (ec70722_5296_1_492 p)

omit str fit A in
private theorem ec70722_5296_1_496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) ec70722_5296_1_76 (ec70722_5296_1_348 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_437 p ec70722_5296_1_76 (ec70722_5296_1_19 p) (ec70722_5296_1_348 p) (ec70722_5296_1_493 p)

omit str fit A in
private theorem ec70722_5296_1_497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) ec70722_5296_1_71 (ec70722_5296_1_347 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_429 p ec70722_5296_1_71 (ec70722_5296_1_19 p) (ec70722_5296_1_347 p) (ec70722_5296_1_492 p)

omit str fit A in
private theorem ec70722_5296_1_498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) ec70722_5296_1_64 (ec70722_5296_1_314 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_429 p ec70722_5296_1_64 (ec70722_5296_1_141 p) (ec70722_5296_1_314 p) (ec70722_5296_1_497 p)

omit str fit A in
private theorem ec70722_5296_1_499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) ec70722_5296_1_65 (ec70722_5296_1_315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_437 p ec70722_5296_1_65 (ec70722_5296_1_141 p) (ec70722_5296_1_315 p) (ec70722_5296_1_496 p)

omit str fit A in
private theorem ec70722_5296_1_500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) ec70722_5296_1_50 (ec70722_5296_1_292 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_429 p ec70722_5296_1_50 (ec70722_5296_1_53 p) (ec70722_5296_1_292 p) (ec70722_5296_1_498 p)

omit str fit A in
private theorem ec70722_5296_1_501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) ec70722_5296_1_56 (ec70722_5296_1_293 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_437 p ec70722_5296_1_56 (ec70722_5296_1_53 p) (ec70722_5296_1_293 p) (ec70722_5296_1_499 p)

omit str fit A in
private theorem ec70722_5296_1_502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) ec70722_5296_1_29 ec70722_5296_1_205 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_429 p ec70722_5296_1_29 (ec70722_5296_1_185 p) ec70722_5296_1_205 (ec70722_5296_1_500 p)

omit str fit A in
private theorem ec70722_5296_1_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) ec70722_5296_1_26 ec70722_5296_1_210 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_437 p ec70722_5296_1_26 (ec70722_5296_1_185 p) ec70722_5296_1_210 (ec70722_5296_1_501 p)

omit str fit A in
private theorem ec70722_5296_1_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) ec70722_5296_1_10 ec70722_5296_1_73 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_429 p ec70722_5296_1_10 ec70722_5296_1_136 ec70722_5296_1_73 (ec70722_5296_1_502 p)

omit str fit A in
private theorem ec70722_5296_1_505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p)) ec70722_5296_1_136 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_159 ec70722_5296_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_435 p ec70722_5296_1_14 ec70722_5296_1_136 ec70722_5296_1_80 (ec70722_5296_1_503 p)

omit str fit A in
private theorem ec70722_5296_1_506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p)) ec70722_5296_1_136 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5296_1_161 ec70722_5296_1_10) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_436 p ec70722_5296_1_10 ec70722_5296_1_136 ec70722_5296_1_73 (ec70722_5296_1_502 p)

omit str fit A in
private theorem ec70722_5296_1_507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_5296_1_136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5296_1_161 ec70722_5296_1_10) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_431 p ec70722_5296_1_10 ec70722_5296_1_136 ec70722_5296_1_73 (ec70722_5296_1_502 p)

omit str fit A in
private theorem ec70722_5296_1_508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) ec70722_5296_1_14 ec70722_5296_1_80 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_437 p ec70722_5296_1_14 ec70722_5296_1_136 ec70722_5296_1_80 (ec70722_5296_1_503 p)

omit str fit A in
private theorem ec70722_5296_1_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_5296_1_136) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5296_1_159 ec70722_5296_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_434 p ec70722_5296_1_14 ec70722_5296_1_136 ec70722_5296_1_80 (ec70722_5296_1_503 p)

omit str fit A in
private theorem ec70722_5296_1_510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_5296_1_136)) (Nat.mul (nat_lit 594) ec70722_5296_1_180) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_454 p ec70722_5296_1_136 ec70722_5296_1_180 (nat_lit 594) (ec70722_5296_1_509 p)

omit str fit A in
private theorem ec70722_5296_1_511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70722_5296_1_136) (Nat.mul (nat_lit 2) ec70722_5296_1_188) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_445 p ec70722_5296_1_136 ec70722_5296_1_188 (nat_lit 2) (ec70722_5296_1_505 p)

omit str fit A in
private theorem ec70722_5296_1_512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70722_5296_1_136) (Nat.mul (nat_lit 1) ec70722_5296_1_181) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_456 p ec70722_5296_1_136 ec70722_5296_1_181 (nat_lit 1) (ec70722_5296_1_506 p)

omit str fit A in
private theorem ec70722_5296_1_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_5296_1_136)) (Nat.mul (nat_lit 594) ec70722_5296_1_182) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_439 p ec70722_5296_1_136 ec70722_5296_1_182 (nat_lit 594) (ec70722_5296_1_507 p)

omit str fit A in
private theorem ec70722_5296_1_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) ec70722_5296_1_21 ec70722_5296_1_252 → @Eq Real ec70722_5296_1_21 ec70722_5296_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_180 ec70722_5296_1_252) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_449 p ec70722_5296_1_136 ec70722_5296_1_21 ec70722_5296_1_180 ec70722_5296_1_252 (ec70722_5296_1_509 p)

omit str fit A in
private theorem ec70722_5296_1_515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) ec70722_5296_1_21 ec70722_5296_1_251 → @Eq Real ec70722_5296_1_21 ec70722_5296_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_182 ec70722_5296_1_251) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_447 p ec70722_5296_1_136 ec70722_5296_1_21 ec70722_5296_1_182 ec70722_5296_1_251 (ec70722_5296_1_507 p)

omit str fit A in
private theorem ec70722_5296_1_516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.mul (Nat.succ (nat_lit 1919)) ec70722_5296_1_324) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_440 p ec70722_5296_1_324 Bool.false (nat_lit 1919) (ec70722_5296_1_447 p ec70722_5296_1_18 ec70722_5296_1_211 ec70722_5296_1_248 ec70722_5296_1_238 (ec70722_5296_1_431 p ec70722_5296_1_138 ec70722_5296_1_18 (ec70722_5296_1_395 p) (ec70722_5296_1_482 p)) (ec70722_5296_1_436 p ec70722_5296_1_116 ec70722_5296_1_211 (ec70722_5296_1_383 p) (ec70722_5296_1_486 p)) ec70722_5296_1_287)

omit str fit A in
private theorem ec70722_5296_1_517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec70722_5296_1_326) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_452 p ec70722_5296_1_326 Bool.false (nat_lit 3199) (ec70722_5296_1_449 p ec70722_5296_1_18 ec70722_5296_1_211 ec70722_5296_1_246 ec70722_5296_1_239 (ec70722_5296_1_434 p ec70722_5296_1_135 ec70722_5296_1_18 (ec70722_5296_1_396 p) (ec70722_5296_1_483 p)) (ec70722_5296_1_435 p ec70722_5296_1_119 ec70722_5296_1_211 (ec70722_5296_1_384 p) (ec70722_5296_1_487 p)) ec70722_5296_1_287)

omit str fit A in
private theorem ec70722_5296_1_518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) ec70722_5296_1_136 ec70722_5296_1_188 → @Eq Real ec70722_5296_1_136 ec70722_5296_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_167 ec70722_5296_1_188) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_449 p ec70722_5296_1_40 ec70722_5296_1_136 ec70722_5296_1_167 ec70722_5296_1_188 (ec70722_5296_1_434 p (nat_lit 1) ec70722_5296_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1176496)) (ec70722_5296_1_508 p))

omit str fit A in
private theorem ec70722_5296_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) ec70722_5296_1_136 ec70722_5296_1_181 → @Eq Real ec70722_5296_1_136 ec70722_5296_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_166 ec70722_5296_1_181) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_447 p ec70722_5296_1_40 ec70722_5296_1_136 ec70722_5296_1_166 ec70722_5296_1_181 (ec70722_5296_1_431 p (nat_lit 1) ec70722_5296_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 848944)) (ec70722_5296_1_504 p))

omit str fit A in
private theorem ec70722_5296_1_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) ec70722_5296_1_44 ec70722_5296_1_269 → @LE.le Real Real.instLE ec70722_5296_1_146 ec70722_5296_1_44 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_195 ec70722_5296_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_442 p ec70722_5296_1_146 ec70722_5296_1_44 ec70722_5296_1_195 ec70722_5296_1_269 (ec70722_5296_1_513 p)

omit str fit A in
private theorem ec70722_5296_1_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) ec70722_5296_1_44 ec70722_5296_1_277 → @LE.le Real Real.instLE ec70722_5296_1_146 ec70722_5296_1_44 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_193 ec70722_5296_1_277) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_450 p ec70722_5296_1_146 ec70722_5296_1_44 ec70722_5296_1_193 ec70722_5296_1_277 (ec70722_5296_1_510 p)

omit str fit A in
private theorem ec70722_5296_1_522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec70722_5296_1_211 (ec70722_5296_1_47 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_237 ec70722_5296_1_244) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_442 p ec70722_5296_1_211 (ec70722_5296_1_47 p) ec70722_5296_1_237 ec70722_5296_1_244 (ec70722_5296_1_431 p ec70722_5296_1_116 ec70722_5296_1_211 (ec70722_5296_1_383 p) (ec70722_5296_1_486 p)) (ec70722_5296_1_436 p ec70722_5296_1_125 (ec70722_5296_1_47 p) (ec70722_5296_1_389 p) (ec70722_5296_1_485 p))

omit str fit A in
private theorem ec70722_5296_1_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec70722_5296_1_211 (ec70722_5296_1_47 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_236 ec70722_5296_1_243) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_450 p ec70722_5296_1_211 (ec70722_5296_1_47 p) ec70722_5296_1_236 ec70722_5296_1_243 (ec70722_5296_1_434 p ec70722_5296_1_119 ec70722_5296_1_211 (ec70722_5296_1_384 p) (ec70722_5296_1_487 p)) (ec70722_5296_1_435 p ec70722_5296_1_122 (ec70722_5296_1_47 p) (ec70722_5296_1_390 p) (ec70722_5296_1_484 p))

omit str fit A in
private theorem ec70722_5296_1_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec70722_5296_1_18 ec70722_5296_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_335 ec70722_5296_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_447 p ec70722_5296_1_74 ec70722_5296_1_18 ec70722_5296_1_335 ec70722_5296_1_247 (ec70722_5296_1_444 p ec70722_5296_1_39 ec70722_5296_1_20 ec70722_5296_1_259 ec70722_5296_1_255 (ec70722_5296_1_439 p ec70722_5296_1_21 ec70722_5296_1_253 (nat_lit 10) (ec70722_5296_1_431 p ec70722_5296_1_143 ec70722_5296_1_21 (ec70722_5296_1_417 p) (ec70722_5296_1_478 p))) (ec70722_5296_1_431 p ec70722_5296_1_147 ec70722_5296_1_20 (ec70722_5296_1_419 p) (ec70722_5296_1_465 p))) (ec70722_5296_1_436 p ec70722_5296_1_138 ec70722_5296_1_18 (ec70722_5296_1_395 p) (ec70722_5296_1_482 p))

omit str fit A in
private theorem ec70722_5296_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec70722_5296_1_18 ec70722_5296_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_336 ec70722_5296_1_249) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_449 p ec70722_5296_1_74 ec70722_5296_1_18 ec70722_5296_1_336 ec70722_5296_1_249 (ec70722_5296_1_455 p ec70722_5296_1_39 ec70722_5296_1_20 ec70722_5296_1_256 ec70722_5296_1_260 (ec70722_5296_1_454 p ec70722_5296_1_21 ec70722_5296_1_254 (nat_lit 10) (ec70722_5296_1_434 p ec70722_5296_1_145 ec70722_5296_1_21 (ec70722_5296_1_416 p) (ec70722_5296_1_477 p))) (ec70722_5296_1_434 p ec70722_5296_1_148 ec70722_5296_1_20 (ec70722_5296_1_420 p) (ec70722_5296_1_466 p))) (ec70722_5296_1_435 p ec70722_5296_1_135 ec70722_5296_1_18 (ec70722_5296_1_396 p) (ec70722_5296_1_483 p))

omit str fit A in
private theorem ec70722_5296_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_335 ec70722_5296_1_247) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_524 p ec70722_5296_1_84

omit str fit A in
private theorem ec70722_5296_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_336 ec70722_5296_1_249) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_525 p ec70722_5296_1_84

omit str fit A in
private theorem ec70722_5296_1_528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_5296_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add (nat_lit 0) ec70722_5296_1_171) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_5296_1_432 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_5296_1_40 (nat_lit 0) ec70722_5296_1_171 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_5296_1_432 p)) (ec70722_5296_1_435 p (nat_lit 1) ec70722_5296_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1176496)) (ec70722_5296_1_508 p))

omit str fit A in
private theorem ec70722_5296_1_529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_5296_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add (nat_lit 0) ec70722_5296_1_172) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_5296_1_438 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_5296_1_40 (nat_lit 0) ec70722_5296_1_172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_5296_1_438 p)) (ec70722_5296_1_436 p (nat_lit 1) ec70722_5296_1_40 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 848944)) (ec70722_5296_1_504 p))

omit str fit A in
private theorem ec70722_5296_1_530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add (nat_lit 0) ec70722_5296_1_172) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_529 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

omit str fit A in
private theorem ec70722_5296_1_531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add (nat_lit 0) ec70722_5296_1_171) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_528 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

omit str fit A in
private theorem ec70722_5296_1_532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) ec70722_5296_1_368 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_331 ec70722_5296_1_368) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_446 p ec70722_5296_1_331 ec70722_5296_1_368 Bool.false Bool.false (ec70722_5296_1_516 p)

omit str fit A in
private theorem ec70722_5296_1_533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) ec70722_5296_1_367 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_332 ec70722_5296_1_367) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_448 p ec70722_5296_1_332 ec70722_5296_1_367 Bool.false Bool.false (ec70722_5296_1_517 p)

omit str fit A in
private theorem ec70722_5296_1_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.mul (Nat.succ (nat_lit 63685)) ec70722_5296_1_184) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_440 p ec70722_5296_1_184 Bool.true (nat_lit 63685) (ec70722_5296_1_530 p)

omit str fit A in
private theorem ec70722_5296_1_535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.mul (Nat.succ (nat_lit 106233)) ec70722_5296_1_186) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_452 p ec70722_5296_1_186 Bool.true (nat_lit 106233) (ec70722_5296_1_531 p)

omit str fit A in
private theorem ec70722_5296_1_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec70722_5296_1_365) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_452 p ec70722_5296_1_365 Bool.false (nat_lit 3199) (ec70722_5296_1_527 p)

omit str fit A in
private theorem ec70722_5296_1_537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.mul (Nat.succ (nat_lit 1919)) ec70722_5296_1_366) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_440 p ec70722_5296_1_366 Bool.false (nat_lit 1919) (ec70722_5296_1_526 p)

omit str fit A in
private theorem ec70722_5296_1_538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) ec70722_5296_1_285 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_204 ec70722_5296_1_285) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_448 p ec70722_5296_1_204 ec70722_5296_1_285 Bool.true Bool.false (ec70722_5296_1_535 p)

omit str fit A in
private theorem ec70722_5296_1_539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) ec70722_5296_1_357 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_200 ec70722_5296_1_357) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_446 p ec70722_5296_1_200 ec70722_5296_1_357 Bool.true Bool.false (ec70722_5296_1_534 p)

omit str fit A in
private theorem ec70722_5296_1_540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_237 ec70722_5296_1_244) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_522 p (ec70722_5296_1_472 p)

omit str fit A in
private theorem ec70722_5296_1_541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_236 ec70722_5296_1_243) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_523 p (ec70722_5296_1_472 p)

omit str fit A in
private theorem ec70722_5296_1_542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec70722_5296_1_146 ec70722_5296_1_44 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_193 ec70722_5296_1_277) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_521 p (ec70722_5296_1_445 p ec70722_5296_1_22 ec70722_5296_1_263 (nat_lit 256) (ec70722_5296_1_435 p ec70722_5296_1_152 ec70722_5296_1_22 (ec70722_5296_1_422 p) (ec70722_5296_1_433 p)))

omit str fit A in
private theorem ec70722_5296_1_543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec70722_5296_1_146 ec70722_5296_1_44 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_195 ec70722_5296_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_520 p (ec70722_5296_1_456 p ec70722_5296_1_22 ec70722_5296_1_265 (nat_lit 256) (ec70722_5296_1_436 p ec70722_5296_1_153 ec70722_5296_1_22 (ec70722_5296_1_421 p) (ec70722_5296_1_430 p)))

omit str fit A in
private theorem ec70722_5296_1_544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_193 ec70722_5296_1_277) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_542 p ec70722_5296_1_90

omit str fit A in
private theorem ec70722_5296_1_545 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_195 ec70722_5296_1_269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_543 p ec70722_5296_1_90

omit str fit A in
private theorem ec70722_5296_1_546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec70722_5296_1_47 p) (ec70722_5296_1_19 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_241 ec70722_5296_1_219) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_442 p (ec70722_5296_1_47 p) (ec70722_5296_1_19 p) ec70722_5296_1_241 ec70722_5296_1_219 (ec70722_5296_1_431 p ec70722_5296_1_125 (ec70722_5296_1_47 p) (ec70722_5296_1_389 p) (ec70722_5296_1_485 p)) (ec70722_5296_1_495 p)

omit str fit A in
private theorem ec70722_5296_1_547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec70722_5296_1_47 p) (ec70722_5296_1_19 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_240 ec70722_5296_1_217) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_450 p (ec70722_5296_1_47 p) (ec70722_5296_1_19 p) ec70722_5296_1_240 ec70722_5296_1_217 (ec70722_5296_1_434 p ec70722_5296_1_122 (ec70722_5296_1_47 p) (ec70722_5296_1_390 p) (ec70722_5296_1_484 p)) (ec70722_5296_1_494 p)

omit str fit A in
private theorem ec70722_5296_1_548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.mul (Nat.succ (nat_lit 1919)) ec70722_5296_1_321) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_440 p ec70722_5296_1_321 Bool.false (nat_lit 1919) (ec70722_5296_1_540 p)

omit str fit A in
private theorem ec70722_5296_1_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec70722_5296_1_320) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_452 p ec70722_5296_1_320 Bool.false (nat_lit 3199) (ec70722_5296_1_541 p)

omit str fit A in
private theorem ec70722_5296_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.mul (Nat.succ (nat_lit 74)) ec70722_5296_1_318) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_440 p ec70722_5296_1_318 Bool.false (nat_lit 74) (ec70722_5296_1_545 p)

omit str fit A in
private theorem ec70722_5296_1_551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.mul (Nat.succ (nat_lit 124)) ec70722_5296_1_319) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_452 p ec70722_5296_1_319 Bool.false (nat_lit 124) (ec70722_5296_1_544 p)

omit str fit A in
private theorem ec70722_5296_1_552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec70722_5296_1_21 ec70722_5296_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_180 ec70722_5296_1_252) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_514 p (ec70722_5296_1_435 p ec70722_5296_1_145 ec70722_5296_1_21 (ec70722_5296_1_416 p) (ec70722_5296_1_477 p))

omit str fit A in
private theorem ec70722_5296_1_553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec70722_5296_1_21 ec70722_5296_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_182 ec70722_5296_1_251) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_515 p (ec70722_5296_1_436 p ec70722_5296_1_143 ec70722_5296_1_21 (ec70722_5296_1_417 p) (ec70722_5296_1_478 p))

omit str fit A in
private theorem ec70722_5296_1_554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_180 ec70722_5296_1_252) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_552 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.true)

omit str fit A in
private theorem ec70722_5296_1_555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_182 ec70722_5296_1_251) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_553 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.true)

omit str fit A in
private theorem ec70722_5296_1_556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) ec70722_5296_1_317 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_327 ec70722_5296_1_317) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_446 p ec70722_5296_1_327 ec70722_5296_1_317 Bool.false Bool.false (ec70722_5296_1_548 p)

omit str fit A in
private theorem ec70722_5296_1_557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) ec70722_5296_1_316 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_328 ec70722_5296_1_316) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_448 p ec70722_5296_1_328 ec70722_5296_1_316 Bool.false Bool.false (ec70722_5296_1_549 p)

omit str fit A in
private theorem ec70722_5296_1_558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.mul (Nat.succ (nat_lit 31999)) ec70722_5296_1_304) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_452 p ec70722_5296_1_304 Bool.false (nat_lit 31999) (ec70722_5296_1_554 p)

omit str fit A in
private theorem ec70722_5296_1_559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.mul (Nat.succ (nat_lit 19199)) ec70722_5296_1_303) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_440 p ec70722_5296_1_303 Bool.false (nat_lit 19199) (ec70722_5296_1_555 p)

omit str fit A in
private theorem ec70722_5296_1_560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_240 ec70722_5296_1_217) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_547 p (ec70722_5296_1_474 p)

omit str fit A in
private theorem ec70722_5296_1_561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_241 ec70722_5296_1_219) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_546 p (ec70722_5296_1_474 p)

omit str fit A in
private theorem ec70722_5296_1_562 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) ec70722_5296_1_379 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_307 ec70722_5296_1_379) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_448 p ec70722_5296_1_307 ec70722_5296_1_379 Bool.false Bool.false (ec70722_5296_1_558 p)

omit str fit A in
private theorem ec70722_5296_1_563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) ec70722_5296_1_378 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_309 ec70722_5296_1_378) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_446 p ec70722_5296_1_309 ec70722_5296_1_378 Bool.false Bool.false (ec70722_5296_1_559 p)

omit str fit A in
private theorem ec70722_5296_1_564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec70722_5296_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 570) (ec70722_5296_1_19 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_234 ec70722_5296_1_231) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_441 p (ec70722_5296_1_132 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 570) (ec70722_5296_1_19 p)) ec70722_5296_1_234 ec70722_5296_1_231 (ec70722_5296_1_431 p ec70722_5296_1_104 (ec70722_5296_1_132 p) (ec70722_5296_1_374 p) (ec70722_5296_1_489 p)) (ec70722_5296_1_456 p (ec70722_5296_1_19 p) ec70722_5296_1_219 (nat_lit 570) (ec70722_5296_1_495 p))

omit str fit A in
private theorem ec70722_5296_1_565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec70722_5296_1_134 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec70722_5296_1_19 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_232 ec70722_5296_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_453 p (ec70722_5296_1_134 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec70722_5296_1_19 p)) ec70722_5296_1_232 ec70722_5296_1_229 (ec70722_5296_1_434 p ec70722_5296_1_112 (ec70722_5296_1_134 p) (ec70722_5296_1_373 p) (ec70722_5296_1_488 p)) (ec70722_5296_1_445 p (ec70722_5296_1_19 p) ec70722_5296_1_217 (nat_lit 200) (ec70722_5296_1_494 p))

omit str fit A in
private theorem ec70722_5296_1_566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_232 ec70722_5296_1_229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_565 p (ec70722_5296_1_92 p).2.1

omit str fit A in
private theorem ec70722_5296_1_567 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_234 ec70722_5296_1_231) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_564 p (ec70722_5296_1_91 p).2.1

omit str fit A in
private theorem ec70722_5296_1_568 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.mul (Nat.succ (nat_lit 1919)) ec70722_5296_1_311) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_440 p ec70722_5296_1_311 Bool.false (nat_lit 1919) (ec70722_5296_1_561 p)

omit str fit A in
private theorem ec70722_5296_1_569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.mul (Nat.succ (nat_lit 3199)) ec70722_5296_1_310) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_452 p ec70722_5296_1_310 Bool.false (nat_lit 3199) (ec70722_5296_1_560 p)

omit str fit A in
private theorem ec70722_5296_1_570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.mul (Nat.succ (nat_lit 7)) ec70722_5296_1_306) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_452 p ec70722_5296_1_306 Bool.false (nat_lit 7) (ec70722_5296_1_566 p)

omit str fit A in
private theorem ec70722_5296_1_571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.mul (Nat.succ (nat_lit 63)) ec70722_5296_1_305) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_440 p ec70722_5296_1_305 Bool.false (nat_lit 63) (ec70722_5296_1_567 p)

omit str fit A in
private theorem ec70722_5296_1_572 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5296_1_53 p) (ec70722_5296_1_132 p)) (Nat.add ec70722_5296_1_209 ec70722_5296_1_235) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_443 p (ec70722_5296_1_53 p) (ec70722_5296_1_132 p) ec70722_5296_1_209 ec70722_5296_1_235 (ec70722_5296_1_436 p ec70722_5296_1_50 (ec70722_5296_1_53 p) (ec70722_5296_1_292 p) (ec70722_5296_1_498 p)) (ec70722_5296_1_436 p ec70722_5296_1_104 (ec70722_5296_1_132 p) (ec70722_5296_1_374 p) (ec70722_5296_1_489 p))

omit str fit A in
private theorem ec70722_5296_1_573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5296_1_53 p) (ec70722_5296_1_134 p)) (Nat.add ec70722_5296_1_206 ec70722_5296_1_233) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_451 p (ec70722_5296_1_53 p) (ec70722_5296_1_134 p) ec70722_5296_1_206 ec70722_5296_1_233 (ec70722_5296_1_435 p ec70722_5296_1_56 (ec70722_5296_1_53 p) (ec70722_5296_1_293 p) (ec70722_5296_1_499 p)) (ec70722_5296_1_435 p ec70722_5296_1_112 (ec70722_5296_1_134 p) (ec70722_5296_1_373 p) (ec70722_5296_1_488 p))

omit str fit A in
private theorem ec70722_5296_1_574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_397 p) (Nat.add ec70722_5296_1_278 ec70722_5296_1_291) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_409 p ec70722_5296_1_278 ec70722_5296_1_291 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec70722_5296_1_397 p) (ec70722_5296_1_334 p) (ec70722_5296_1_329 p) ec70722_5296_1_113 ec70722_5296_1_220 (ec70722_5296_1_398 p ec70722_5296_1_34 (ec70722_5296_1_334 p) (ec70722_5296_1_290 p) (ec70722_5296_1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_5296_1_397 p) (ec70722_5296_1_168 p) (ec70722_5296_1_286 p) ec70722_5296_1_121 ec70722_5296_1_137 (ec70722_5296_1_402 p ec70722_5296_1_54 (ec70722_5296_1_168 p) (ec70722_5296_1_371 p) (ec70722_5296_1_464 p)) (ec70722_5296_1_463 p)) (ec70722_5296_1_330 p)) (ec70722_5296_1_409 p ec70722_5296_1_262 ec70722_5296_1_114 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_5296_1_397 p) (ec70722_5296_1_281 p) (ec70722_5296_1_286 p) ec70722_5296_1_177 ec70722_5296_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec70722_5296_1_397 p) (ec70722_5296_1_173 p) (ec70722_5296_1_168 p) ec70722_5296_1_99 ec70722_5296_1_129 (ec70722_5296_1_398 p (nat_lit 1) (ec70722_5296_1_173 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec70722_5296_1_481 p)) (ec70722_5296_1_398 p ec70722_5296_1_54 (ec70722_5296_1_168 p) (ec70722_5296_1_371 p) (ec70722_5296_1_464 p))) (ec70722_5296_1_463 p) (ec70722_5296_1_280 p)) (ec70722_5296_1_415 p (ec70722_5296_1_169 p) (nat_lit 0) ec70722_5296_1_107 (ec70722_5296_1_412 p) (ec70722_5296_1_402 p ec70722_5296_1_3 (ec70722_5296_1_169 p) (ec70722_5296_1_203 p) (ec70722_5296_1_475 p)) ((ec70722_5296_1_154 p).1 (ec70722_5296_1_16 p) (ec70722_5296_1_1 p ec70722_5296_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 300))).1)))

omit str fit A in
private theorem ec70722_5296_1_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) ec70722_5296_1_388 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_313 ec70722_5296_1_388) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_446 p ec70722_5296_1_313 ec70722_5296_1_388 Bool.false Bool.false (ec70722_5296_1_571 p)

omit str fit A in
private theorem ec70722_5296_1_576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec70722_5296_1_141 p) (ec70722_5296_1_43 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_226 ec70722_5296_1_215) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_449 p (ec70722_5296_1_43 p) (ec70722_5296_1_141 p) ec70722_5296_1_226 ec70722_5296_1_215 (ec70722_5296_1_454 p (ec70722_5296_1_19 p) ec70722_5296_1_218 (nat_lit 600) (ec70722_5296_1_434 p ec70722_5296_1_76 (ec70722_5296_1_19 p) (ec70722_5296_1_348 p) (ec70722_5296_1_493 p))) (ec70722_5296_1_435 p ec70722_5296_1_65 (ec70722_5296_1_141 p) (ec70722_5296_1_315 p) (ec70722_5296_1_496 p))

omit str fit A in
private theorem ec70722_5296_1_577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec70722_5296_1_141 p) (ec70722_5296_1_43 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_228 ec70722_5296_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_447 p (ec70722_5296_1_43 p) (ec70722_5296_1_141 p) ec70722_5296_1_228 ec70722_5296_1_213 (ec70722_5296_1_439 p (ec70722_5296_1_19 p) ec70722_5296_1_222 (nat_lit 600) (ec70722_5296_1_431 p ec70722_5296_1_71 (ec70722_5296_1_19 p) (ec70722_5296_1_347 p) (ec70722_5296_1_492 p))) (ec70722_5296_1_436 p ec70722_5296_1_64 (ec70722_5296_1_141 p) (ec70722_5296_1_314 p) (ec70722_5296_1_497 p))

omit str fit A in
private theorem ec70722_5296_1_578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_228 ec70722_5296_1_213) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_577 p (ec70722_5296_1_102 p)

omit str fit A in
private theorem ec70722_5296_1_579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_226 ec70722_5296_1_215) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_576 p (ec70722_5296_1_102 p)

omit str fit A in
private theorem ec70722_5296_1_580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.mul (Nat.succ (nat_lit 63)) ec70722_5296_1_299) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_440 p ec70722_5296_1_299 Bool.false (nat_lit 63) (ec70722_5296_1_578 p)

omit str fit A in
private theorem ec70722_5296_1_581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.mul (Nat.succ (nat_lit 7)) ec70722_5296_1_300) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_452 p ec70722_5296_1_300 Bool.false (nat_lit 7) (ec70722_5296_1_579 p)

omit str fit A in
private theorem ec70722_5296_1_582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5296_1_53 p) (ec70722_5296_1_141 p))) (Nat.add ec70722_5296_1_207 ec70722_5296_1_212) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_455 p (ec70722_5296_1_53 p) (ec70722_5296_1_141 p) ec70722_5296_1_207 ec70722_5296_1_212 (ec70722_5296_1_434 p ec70722_5296_1_56 (ec70722_5296_1_53 p) (ec70722_5296_1_293 p) (ec70722_5296_1_499 p)) (ec70722_5296_1_434 p ec70722_5296_1_65 (ec70722_5296_1_141 p) (ec70722_5296_1_315 p) (ec70722_5296_1_496 p))

omit str fit A in
private theorem ec70722_5296_1_583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5296_1_53 p) (ec70722_5296_1_141 p))) (Nat.add ec70722_5296_1_208 ec70722_5296_1_214) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_444 p (ec70722_5296_1_53 p) (ec70722_5296_1_141 p) ec70722_5296_1_208 ec70722_5296_1_214 (ec70722_5296_1_431 p ec70722_5296_1_50 (ec70722_5296_1_53 p) (ec70722_5296_1_292 p) (ec70722_5296_1_498 p)) (ec70722_5296_1_431 p ec70722_5296_1_64 (ec70722_5296_1_141 p) (ec70722_5296_1_314 p) (ec70722_5296_1_497 p))

omit str fit A in
private theorem ec70722_5296_1_584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5296_1_176 p) ec70722_5296_1_144) (Nat.add ec70722_5296_1_230 ec70722_5296_1_192) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_443 p (ec70722_5296_1_176 p) ec70722_5296_1_144 ec70722_5296_1_230 ec70722_5296_1_192 (ec70722_5296_1_436 p ec70722_5296_1_97 (ec70722_5296_1_176 p) (ec70722_5296_1_354 p) (ec70722_5296_1_490 p)) (ec70722_5296_1_512 p)

omit str fit A in
private theorem ec70722_5296_1_585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5296_1_183 p) ec70722_5296_1_142) (Nat.add ec70722_5296_1_225 ec70722_5296_1_189) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_451 p (ec70722_5296_1_183 p) ec70722_5296_1_142 ec70722_5296_1_225 ec70722_5296_1_189 (ec70722_5296_1_435 p ec70722_5296_1_98 (ec70722_5296_1_183 p) (ec70722_5296_1_355 p) (ec70722_5296_1_491 p)) (ec70722_5296_1_511 p)

omit str fit A in
private theorem ec70722_5296_1_586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) ec70722_5296_1_312 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_301 ec70722_5296_1_312) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_448 p ec70722_5296_1_301 ec70722_5296_1_312 Bool.false Bool.false (ec70722_5296_1_581 p)

omit str fit A in
private theorem ec70722_5296_1_587 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_438 p) (ec70722_5296_1_185 p) ec70722_5296_1_196 → @Eq Real (ec70722_5296_1_185 p) (ec70722_5296_1_156 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_294 ec70722_5296_1_196) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_447 p (ec70722_5296_1_156 p) (ec70722_5296_1_185 p) ec70722_5296_1_294 ec70722_5296_1_196 (ec70722_5296_1_583 p)

omit str fit A in
private theorem ec70722_5296_1_588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5296_1_432 p) (ec70722_5296_1_185 p) ec70722_5296_1_190 → @Eq Real (ec70722_5296_1_185 p) (ec70722_5296_1_156 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_295 ec70722_5296_1_190) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_449 p (ec70722_5296_1_156 p) (ec70722_5296_1_185 p) ec70722_5296_1_295 ec70722_5296_1_190 (ec70722_5296_1_582 p)

omit str fit A in
private theorem ec70722_5296_1_589 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_346 ec70722_5296_1_323) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_446 p ec70722_5296_1_346 ec70722_5296_1_323 Bool.false Bool.false (ec70722_5296_1_440 p ec70722_5296_1_340 Bool.false (nat_lit 1919) (ec70722_5296_1_447 p ec70722_5296_1_38 ec70722_5296_1_20 ec70722_5296_1_271 ec70722_5296_1_257 (ec70722_5296_1_439 p ec70722_5296_1_22 ec70722_5296_1_264 (nat_lit 10) (ec70722_5296_1_431 p ec70722_5296_1_153 ec70722_5296_1_22 (ec70722_5296_1_421 p) (ec70722_5296_1_430 p))) (ec70722_5296_1_436 p ec70722_5296_1_147 ec70722_5296_1_20 (ec70722_5296_1_419 p) (ec70722_5296_1_465 p)) ec70722_5296_1_59)) (ec70722_5296_1_550 p)

omit str fit A in
private theorem ec70722_5296_1_590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_345 ec70722_5296_1_322) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_448 p ec70722_5296_1_345 ec70722_5296_1_322 Bool.false Bool.false (ec70722_5296_1_452 p ec70722_5296_1_341 Bool.false (nat_lit 3199) (ec70722_5296_1_449 p ec70722_5296_1_38 ec70722_5296_1_20 ec70722_5296_1_275 ec70722_5296_1_261 (ec70722_5296_1_454 p ec70722_5296_1_22 ec70722_5296_1_267 (nat_lit 10) (ec70722_5296_1_434 p ec70722_5296_1_152 ec70722_5296_1_22 (ec70722_5296_1_422 p) (ec70722_5296_1_433 p))) (ec70722_5296_1_435 p ec70722_5296_1_148 ec70722_5296_1_20 (ec70722_5296_1_420 p) (ec70722_5296_1_466 p)) ec70722_5296_1_59)) (ec70722_5296_1_551 p)

omit str fit A in
private theorem ec70722_5296_1_591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_5296_1_185 p)) (ec70722_5296_1_165 ec70722_5296_1_29) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 848944) ec70722_5296_1_161 (Nat.add (Nat.add ec70722_5296_1_457 ec70722_5296_1_460) (Nat.mul (Nat.succ n) (Nat.add (ec70722_5296_1_165 ec70722_5296_1_29) (Nat.add ec70722_5296_1_230 ec70722_5296_1_192))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p)) (Nat.add ec70722_5296_1_457 ec70722_5296_1_460) Bool.true → @LT.lt Real Real.instLT (ec70722_5296_1_266 p) (ec70722_5296_1_185 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p) (Nat.add ec70722_5296_1_457 ec70722_5296_1_460) (ec70722_5296_1_266 p) (ec70722_5296_1_185 p) (Nat.add ec70722_5296_1_230 ec70722_5296_1_192) (ec70722_5296_1_165 ec70722_5296_1_29) (ec70722_5296_1_584 p)

omit str fit A in
private theorem ec70722_5296_1_592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec70722_5296_1_136 ec70722_5296_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_166 ec70722_5296_1_181) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_519 p (ec70722_5296_1_506 p)

omit str fit A in
private theorem ec70722_5296_1_593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec70722_5296_1_136 ec70722_5296_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_167 ec70722_5296_1_188) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_518 p (ec70722_5296_1_505 p)

omit str fit A in
private theorem ec70722_5296_1_594 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_167 ec70722_5296_1_188) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_593 p ec70722_5296_1_174

omit str fit A in
private theorem ec70722_5296_1_595 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_166 ec70722_5296_1_181) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_592 p ec70722_5296_1_174

omit str fit A in
private theorem ec70722_5296_1_596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.mul (Nat.succ (nat_lit 106233)) ec70722_5296_1_283) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_452 p ec70722_5296_1_283 Bool.false (nat_lit 106233) (ec70722_5296_1_594 p)

omit str fit A in
private theorem ec70722_5296_1_597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.mul (Nat.succ (nat_lit 63685)) ec70722_5296_1_282) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_440 p ec70722_5296_1_282 Bool.false (nat_lit 63685) (ec70722_5296_1_595 p)

omit str fit A in
private theorem ec70722_5296_1_598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) ec70722_5296_1_302 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_284 ec70722_5296_1_302) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_446 p ec70722_5296_1_284 ec70722_5296_1_302 Bool.false Bool.false (ec70722_5296_1_597 p)

omit str fit A in
private theorem ec70722_5296_1_599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec70722_5296_1_183 p) (ec70722_5296_1_58 p (ec70722_5296_1_134 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_224 ec70722_5296_1_298) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_453 p (ec70722_5296_1_183 p) (ec70722_5296_1_58 p (ec70722_5296_1_134 p)) ec70722_5296_1_224 ec70722_5296_1_298 (ec70722_5296_1_434 p ec70722_5296_1_98 (ec70722_5296_1_183 p) (ec70722_5296_1_355 p) (ec70722_5296_1_491 p)) (ec70722_5296_1_573 p)

omit str fit A in
private theorem ec70722_5296_1_600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec70722_5296_1_176 p) (ec70722_5296_1_58 p (ec70722_5296_1_132 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_227 ec70722_5296_1_297) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_441 p (ec70722_5296_1_176 p) (ec70722_5296_1_58 p (ec70722_5296_1_132 p)) ec70722_5296_1_227 ec70722_5296_1_297 (ec70722_5296_1_431 p ec70722_5296_1_97 (ec70722_5296_1_176 p) (ec70722_5296_1_354 p) (ec70722_5296_1_490 p)) (ec70722_5296_1_572 p)

omit str fit A in
private theorem ec70722_5296_1_601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_331 ec70722_5296_1_368) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_532 p (ec70722_5296_1_537 p)

omit str fit A in
private theorem ec70722_5296_1_602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_332 ec70722_5296_1_367) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_533 p (ec70722_5296_1_536 p)

omit str fit A in
private theorem ec70722_5296_1_603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec70722_5296_1_185 p) (ec70722_5296_1_156 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_295 ec70722_5296_1_190) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_588 p (ec70722_5296_1_435 p ec70722_5296_1_26 (ec70722_5296_1_185 p) ec70722_5296_1_210 (ec70722_5296_1_501 p))

omit str fit A in
private theorem ec70722_5296_1_604 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec70722_5296_1_185 p) (ec70722_5296_1_156 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_294 ec70722_5296_1_196) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_587 p (ec70722_5296_1_436 p ec70722_5296_1_29 (ec70722_5296_1_185 p) ec70722_5296_1_205 (ec70722_5296_1_500 p))

omit str fit A in
private theorem ec70722_5296_1_605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec70722_5296_1_185 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5296_1_183 p) ec70722_5296_1_142) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_194 ec70722_5296_1_296) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_450 p (ec70722_5296_1_185 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5296_1_183 p) ec70722_5296_1_142) ec70722_5296_1_194 ec70722_5296_1_296 (ec70722_5296_1_434 p ec70722_5296_1_26 (ec70722_5296_1_185 p) ec70722_5296_1_210 (ec70722_5296_1_501 p)) (ec70722_5296_1_585 p)

omit str fit A in
private theorem ec70722_5296_1_606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_328 ec70722_5296_1_316) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_557 p (ec70722_5296_1_569 p)

omit str fit A in
private theorem ec70722_5296_1_607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_327 ec70722_5296_1_317) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_556 p (ec70722_5296_1_568 p)

omit str fit A in
private theorem ec70722_5296_1_608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 848944) ec70722_5296_1_161 (Nat.add (Nat.add ec70722_5296_1_457 ec70722_5296_1_460) (Nat.mul (Nat.succ n) (Nat.add (ec70722_5296_1_165 ec70722_5296_1_29) (Nat.add ec70722_5296_1_230 ec70722_5296_1_192))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p)) (Nat.add ec70722_5296_1_457 ec70722_5296_1_460) Bool.true → @LT.lt Real Real.instLT (ec70722_5296_1_266 p) (ec70722_5296_1_185 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_591 p (ec70722_5296_1_431 p ec70722_5296_1_29 (ec70722_5296_1_185 p) ec70722_5296_1_205 (ec70722_5296_1_500 p))

omit str fit A in
private theorem ec70722_5296_1_609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 848944) ec70722_5296_1_161 (Nat.add (Nat.add ec70722_5296_1_457 ec70722_5296_1_460) (Nat.mul (Nat.succ (nat_lit 63)) (Nat.add (ec70722_5296_1_165 ec70722_5296_1_29) (Nat.add ec70722_5296_1_230 ec70722_5296_1_192))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p)) (Nat.add ec70722_5296_1_457 ec70722_5296_1_460) Bool.true → @LT.lt Real Real.instLT (ec70722_5296_1_266 p) (ec70722_5296_1_185 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_608 p (nat_lit 63)

omit str fit A in
private theorem ec70722_5296_1_610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 848944) ec70722_5296_1_161 (ec70722_5296_1_424 p)) (Nat.add ec70722_5296_1_457 ec70722_5296_1_460) Bool.true → @LT.lt Real Real.instLT (ec70722_5296_1_266 p) (ec70722_5296_1_185 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_609 p ((by decide +kernel))

omit str fit A in
private theorem ec70722_5296_1_611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) ec70722_5296_1_385 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_376 ec70722_5296_1_385) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_448 p ec70722_5296_1_376 ec70722_5296_1_385 Bool.false Bool.false (ec70722_5296_1_606 p)

omit str fit A in
private theorem ec70722_5296_1_612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) ec70722_5296_1_386 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_377 ec70722_5296_1_386) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_446 p ec70722_5296_1_377 ec70722_5296_1_386 Bool.false Bool.false (ec70722_5296_1_607 p)

omit str fit A in
private theorem ec70722_5296_1_613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_301 ec70722_5296_1_312) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_586 p (ec70722_5296_1_570 p)

omit str fit A in
private theorem ec70722_5296_1_614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_204 ec70722_5296_1_285) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_538 p (ec70722_5296_1_596 p)

omit str fit A in
private theorem ec70722_5296_1_615 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) ec70722_5296_1_387 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_370 ec70722_5296_1_387) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_448 p ec70722_5296_1_370 ec70722_5296_1_387 Bool.false Bool.false (ec70722_5296_1_613 p)

omit str fit A in
private theorem ec70722_5296_1_616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_309 ec70722_5296_1_378) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_563 p (ec70722_5296_1_589 p)

omit str fit A in
private theorem ec70722_5296_1_617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_307 ec70722_5296_1_379) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_562 p (ec70722_5296_1_590 p)

omit str fit A in
private theorem ec70722_5296_1_618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) ec70722_5296_1_426 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_393 ec70722_5296_1_426) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_446 p ec70722_5296_1_393 ec70722_5296_1_426 Bool.false Bool.false (ec70722_5296_1_616 p)

omit str fit A in
private theorem ec70722_5296_1_619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) ec70722_5296_1_425 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_394 ec70722_5296_1_425) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_448 p ec70722_5296_1_394 ec70722_5296_1_425 Bool.false Bool.false (ec70722_5296_1_617 p)

omit str fit A in
private theorem ec70722_5296_1_620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_284 ec70722_5296_1_302) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_598 p (ec70722_5296_1_580 p)

omit str fit A in
private theorem ec70722_5296_1_621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_313 ec70722_5296_1_388) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_575 p (ec70722_5296_1_601 p)

omit str fit A in
private theorem ec70722_5296_1_622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_200 ec70722_5296_1_357) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_539 p (ec70722_5296_1_620 p)

omit str fit A in
private theorem ec70722_5296_1_623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) ec70722_5296_1_418 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_375 ec70722_5296_1_418) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_446 p ec70722_5296_1_375 ec70722_5296_1_418 Bool.true Bool.false (ec70722_5296_1_622 p)

omit str fit A in
private theorem ec70722_5296_1_624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_432 p) (Nat.add ec70722_5296_1_370 ec70722_5296_1_387) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_615 p (ec70722_5296_1_602 p)

omit str fit A in
private theorem ec70722_5296_1_625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_375 ec70722_5296_1_418) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_623 p (ec70722_5296_1_621 p)

omit str fit A in
private theorem ec70722_5296_1_626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) ec70722_5296_1_460 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5296_1_438 p) (Nat.add ec70722_5296_1_457 ec70722_5296_1_460) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5296_1_446 p ec70722_5296_1_457 ec70722_5296_1_460 Bool.true Bool.false (ec70722_5296_1_625 p)

omit str fit A in
private theorem ec70722_5296_1_627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec70722_5296_1_334 p) (ec70722_5296_1_169 p)) → @LT.lt Real Real.instLT (ec70722_5296_1_169 p) (ec70722_5296_1_334 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec70722_5296_1_334 p) (ec70722_5296_1_169 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec70722_5296_1_334 p) (ec70722_5296_1_169 p) h

omit str fit A in
private theorem ec70722_5296_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_168 p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_33 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_168 p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec70722_5296_1_33 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70722_5296_1_33 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec70722_5296_1_168 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70722_5296_1_33 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_124 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70722_5296_1_168 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec70722_5296_1_158 p).1 (ec70722_5296_1_1 p ec70722_5296_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 100))).1) h)

omit str fit A in
private theorem ec70722_5296_1_629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_168 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_168 p)) ↦ (ec70722_5296_1_149 p).1 (ec70722_5296_1_628 p h) ((ec70722_5296_1_89 p).1 (ec70722_5296_1_473 p))

omit str fit A in
private theorem ec70722_5296_1_630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_168 p) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec70722_5296_1_33 p) (ec70722_5296_1_131 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5296_1_131 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_168 p)) ↦ (ec70722_5296_1_154 p).2.2.2.2.2.2.1 (ec70722_5296_1_629 p h)

omit str fit A in
private theorem ec70722_5296_1_631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec70722_5296_1_334 p) (ec70722_5296_1_169 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec70722_5296_1_334 p) (ec70722_5296_1_169 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard_q842 (ec70722_5296_1_168 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70722_5296_1_168 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 4) ec70722_5296_1_15 (ec70722_5296_1_199 p) (Nat.add ec70722_5296_1_49 ec70722_5296_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_5296_1_221 p) ec70722_5296_1_49 ec70722_5296_1_55 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_5296_1_221 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_173 p) (nat_lit 0) ec70722_5296_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_5296_1_221 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4) ec70722_5296_1_15 (ec70722_5296_1_199 p) (nat_lit 1) (ec70722_5296_1_173 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec70722_5296_1_216 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec70722_5296_1_52 (ec70722_5296_1_356 p) (Nat.add ec70722_5296_1_101 ec70722_5296_1_245) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_173 p) (nat_lit 0) (ec70722_5296_1_61 (nat_lit 1)) (ec70722_5296_1_363 p) (ec70722_5296_1_362 p (nat_lit 1) (ec70722_5296_1_173 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec70722_5296_1_459 p)) (nat_lit 0) ((by decide +kernel)) (ec70722_5296_1_364 p ec70722_5296_1_101 ec70722_5296_1_245 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_5296_1_358 p) (ec70722_5296_1_168 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_5296_1_77 (nat_lit 0) (ec70722_5296_1_362 p ec70722_5296_1_11 (ec70722_5296_1_168 p) (ec70722_5296_1_202 p) (ec70722_5296_1_428 p)) (ec70722_5296_1_363 p) h_1) (ec70722_5296_1_364 p ec70722_5296_1_108 ec70722_5296_1_191 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_5296_1_358 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_286 p) (nat_lit 0) ec70722_5296_1_93 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_5296_1_358 p)) (ec70722_5296_1_360 p ec70722_5296_1_30 (ec70722_5296_1_286 p) (ec70722_5296_1_288 p) (ec70722_5296_1_361 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 24) ec70722_5296_1_79 (ec70722_5296_1_391 p) (Nat.add ec70722_5296_1_242 ec70722_5296_1_353) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_286 p) (nat_lit 0) (ec70722_5296_1_82 ec70722_5296_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec70722_5296_1_397 p)) (ec70722_5296_1_398 p ec70722_5296_1_62 (ec70722_5296_1_286 p) (ec70722_5296_1_382 p) (ec70722_5296_1_403 p)) (nat_lit 1) ((by decide +kernel)) (ec70722_5296_1_409 p ec70722_5296_1_242 ec70722_5296_1_353 Bool.true Bool.false (ec70722_5296_1_409 p ec70722_5296_1_106 ec70722_5296_1_179 Bool.false Bool.true (ec70722_5296_1_415 p (ec70722_5296_1_173 p) (nat_lit 0) ec70722_5296_1_94 (ec70722_5296_1_412 p) (ec70722_5296_1_402 p (nat_lit 1) (ec70722_5296_1_173 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec70722_5296_1_481 p)) ((ec70722_5296_1_155 p).1 (ec70722_5296_1_16 p) (ec70722_5296_1_70 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_5296_1_397 p) (ec70722_5296_1_169 p) (ec70722_5296_1_334 p) ec70722_5296_1_111 ec70722_5296_1_118 (ec70722_5296_1_398 p ec70722_5296_1_3 (ec70722_5296_1_169 p) (ec70722_5296_1_203 p) (ec70722_5296_1_475 p)) (ec70722_5296_1_402 p ec70722_5296_1_34 (ec70722_5296_1_334 p) (ec70722_5296_1_290 p) (ec70722_5296_1_467 p)) (ec70722_5296_1_627 p h))) (ec70722_5296_1_574 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec70722_5296_1_358 p) (ec70722_5296_1_286 p) (ec70722_5296_1_281 p) ec70722_5296_1_100 ec70722_5296_1_139 (ec70722_5296_1_362 p ec70722_5296_1_30 (ec70722_5296_1_286 p) (ec70722_5296_1_288 p) (ec70722_5296_1_361 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_5296_1_358 p) (ec70722_5296_1_173 p) (ec70722_5296_1_168 p) ec70722_5296_1_67 ec70722_5296_1_72 (ec70722_5296_1_360 p (nat_lit 1) (ec70722_5296_1_173 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec70722_5296_1_459 p)) (ec70722_5296_1_360 p ec70722_5296_1_11 (ec70722_5296_1_168 p) (ec70722_5296_1_202 p) (ec70722_5296_1_428 p))) (ec70722_5296_1_280 p)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_5296_1_221 p) (ec70722_5296_1_173 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_5296_1_35 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4) ec70722_5296_1_15 (ec70722_5296_1_199 p) (nat_lit 1) (ec70722_5296_1_173 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec70722_5296_1_216 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec70722_5296_1_221 p)) ((ec70722_5296_1_157 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_33 p) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_33 p)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_33 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_124 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_168 p)) (ec70722_5296_1_150 p).1 ((ec70722_5296_1_92 p).1 (ec70722_5296_1_473 p))) h_1)) (ec70722_5296_1_70 p)))) ((by decide +kernel))) fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5296_1_168 p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 1176496) ec70722_5296_1_159 (ec70722_5296_1_423 p) (Nat.add ec70722_5296_1_458 ec70722_5296_1_461) (ec70722_5296_1_448 p ec70722_5296_1_458 ec70722_5296_1_461 Bool.true Bool.false (ec70722_5296_1_448 p ec70722_5296_1_380 ec70722_5296_1_427 Bool.true Bool.false (ec70722_5296_1_448 p ec70722_5296_1_344 ec70722_5296_1_333 Bool.false Bool.true (ec70722_5296_1_452 p ec70722_5296_1_339 Bool.false (nat_lit 7) (ec70722_5296_1_605 p (ec70722_5296_1_31 (nat_lit 2) (ec70722_5296_1_169 p) (ec70722_5296_1_168 p) (ec70722_5296_1_629 p h_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 48) ec70722_5296_1_78 (ec70722_5296_1_392 p) (Nat.add ec70722_5296_1_325 ec70722_5296_1_308) (ec70722_5296_1_169 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec70722_5296_1_168 p)) ec70722_5296_1_110 (Nat.mul (nat_lit 4) ec70722_5296_1_128) (ec70722_5296_1_479 p) (ec70722_5296_1_408 p (ec70722_5296_1_168 p) ec70722_5296_1_128 (nat_lit 4) (ec70722_5296_1_401 p ec70722_5296_1_51 (ec70722_5296_1_168 p) (ec70722_5296_1_372 p) (ec70722_5296_1_462 p))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec70722_5296_1_410 p ec70722_5296_1_325 ec70722_5296_1_308 Bool.true Bool.true (ec70722_5296_1_410 p ec70722_5296_1_198 ec70722_5296_1_279 Bool.true Bool.false (ec70722_5296_1_407 p ec70722_5296_1_178 Bool.true (nat_lit 1) (ec70722_5296_1_413 p (ec70722_5296_1_169 p) (ec70722_5296_1_334 p) ec70722_5296_1_105 ec70722_5296_1_117 (ec70722_5296_1_401 p ec70722_5296_1_7 (ec70722_5296_1_169 p) (ec70722_5296_1_197 p) (ec70722_5296_1_476 p)) (ec70722_5296_1_399 p ec70722_5296_1_24 (ec70722_5296_1_334 p) (ec70722_5296_1_289 p) (ec70722_5296_1_469 p)) (ec70722_5296_1_627 p h))) (ec70722_5296_1_407 p ec70722_5296_1_274 Bool.false (nat_lit 1) (ec70722_5296_1_411 p (ec70722_5296_1_334 p) (ec70722_5296_1_329 p) ec70722_5296_1_115 ec70722_5296_1_223 (ec70722_5296_1_401 p ec70722_5296_1_24 (ec70722_5296_1_334 p) (ec70722_5296_1_289 p) (ec70722_5296_1_469 p)) (ec70722_5296_1_414 p (ec70722_5296_1_168 p) (ec70722_5296_1_286 p) ec70722_5296_1_130 ec70722_5296_1_133 (ec70722_5296_1_468 p) (ec70722_5296_1_399 p ec70722_5296_1_68 (ec70722_5296_1_286 p) (ec70722_5296_1_381 p) (ec70722_5296_1_404 p))) (ec70722_5296_1_330 p)))) (ec70722_5296_1_410 p ec70722_5296_1_268 ec70722_5296_1_170 Bool.false Bool.true (ec70722_5296_1_407 p ec70722_5296_1_258 Bool.false (nat_lit 1) (ec70722_5296_1_411 p (ec70722_5296_1_286 p) (ec70722_5296_1_281 p) ec70722_5296_1_140 ec70722_5296_1_175 (ec70722_5296_1_401 p ec70722_5296_1_68 (ec70722_5296_1_286 p) (ec70722_5296_1_381 p) (ec70722_5296_1_404 p)) (ec70722_5296_1_414 p (ec70722_5296_1_173 p) (ec70722_5296_1_168 p) ec70722_5296_1_95 ec70722_5296_1_130 (ec70722_5296_1_399 p (nat_lit 1) (ec70722_5296_1_173 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec70722_5296_1_480 p)) (ec70722_5296_1_468 p)) (ec70722_5296_1_280 p))) (ec70722_5296_1_413 p (ec70722_5296_1_187 p) (ec70722_5296_1_169 p) ec70722_5296_1_109 ec70722_5296_1_110 (ec70722_5296_1_408 p (ec70722_5296_1_173 p) ec70722_5296_1_96 (nat_lit 2) (ec70722_5296_1_401 p (nat_lit 1) (ec70722_5296_1_173 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec70722_5296_1_480 p))) (ec70722_5296_1_479 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec70722_5296_1_169 p) (ec70722_5296_1_187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70722_5296_1_169 p) (ec70722_5296_1_187 p)) (ec70722_5296_1_185 p) (ec70722_5296_1_266 p) (ec70722_5296_1_31 (nat_lit 1) (ec70722_5296_1_169 p) (ec70722_5296_1_173 p) (ec70722_5296_1_629 p h_1)) (ec70722_5296_1_610 p (ec70722_5296_1_626 p (ec70722_5296_1_618 p (ec70722_5296_1_612 p (ec70722_5296_1_446 p ec70722_5296_1_343 ec70722_5296_1_352 Bool.false Bool.false (ec70722_5296_1_440 p ec70722_5296_1_337 Bool.false (nat_lit 63) (ec70722_5296_1_604 p (ec70722_5296_1_630 p h_1))) (ec70722_5296_1_440 p ec70722_5296_1_350 Bool.false (nat_lit 63) (ec70722_5296_1_600 p ((ec70722_5296_1_157 p).2.2.2.2.1 ((ec70722_5296_1_151 p).1 (ec70722_5296_1_628 p h_1) ((ec70722_5296_1_91 p).1 (ec70722_5296_1_473 p)))))))))))))))))))) (ec70722_5296_1_614 p)) (ec70722_5296_1_624 p)) (ec70722_5296_1_619 p (ec70722_5296_1_611 p (ec70722_5296_1_448 p ec70722_5296_1_351 ec70722_5296_1_342 Bool.false Bool.false (ec70722_5296_1_452 p ec70722_5296_1_349 Bool.false (nat_lit 7) (ec70722_5296_1_599 p ((ec70722_5296_1_158 p).2.2.2.2.1 h_1))) (ec70722_5296_1_452 p ec70722_5296_1_338 Bool.false (nat_lit 7) (ec70722_5296_1_603 p (ec70722_5296_1_630 p h_1))))))) ((by decide +kernel))

omit str fit A in
private theorem ec70722_5424_1_13 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)

omit str fit A in
private theorem ec70722_5424_1_27 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec70722_5424_1_23 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec70722_5424_1_23 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec70722_5424_1_23

omit str fit A in
private theorem ec70722_5424_1_44 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_5424_1_18)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_5424_1_18)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_5424_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_5424_1_18) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_5424_1_13 p ec70722_5424_1_18 ((by decide +kernel))).2

omit str fit A in
private theorem ec70722_5424_1_56 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec70722_5424_1_17 p) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @LE.le.trans Real Real.instPreorder (ec70722_5424_1_17 p) (ec70722_5424_1_5 (OAI.NumberTheory.ABC.Effective.Params.k p)) (OAI.NumberTheory.ABC.Effective.Params.X p) (OAI.NumberTheory.ABC.Effective.Params.s_le_k_q842 p) (OAI.NumberTheory.ABC.Effective.Params.k_le_X_q842 p)

omit str fit A in
private theorem ec70722_5424_1_64 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec70722_5424_1_57 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_5424_1_57 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5424_1_57 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec70722_5424_1_57 p))) (And (@LT.lt Real Real.instLT (ec70722_5424_1_57 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec70722_5424_1_57 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_5424_1_57 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec70722_5424_1_57 p))) (@LE.le Real Real.instLE (ec70722_5424_1_57 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec70722_5424_1_57 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.true (ec70722_5424_1_57 p)

omit str fit A in
private theorem ec70722_5424_1_81 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec70722_5424_1_58 ec70722_5424_1_16) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec70722_5424_1_16) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec70722_5424_1_16) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec70722_5424_1_58 ec70722_5424_1_16 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit str fit A in
private theorem ec70722_5424_1_132 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_5424_1_19 ec70722_5424_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_5424_1_19 ec70722_5424_1_126) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5424_1_19 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec70722_5424_1_19 ec70722_5424_1_126

omit str fit A in
private theorem ec70722_5424_1_133 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_5424_1_19 ec70722_5424_1_126 ec70722_5424_1_19 ec70722_5424_1_126 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec70722_5424_1_19 ec70722_5424_1_126

omit str fit A in
private theorem ec70722_5424_1_135 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_5424_1_19 ec70722_5424_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_5424_1_19 ec70722_5424_1_126) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5424_1_19 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec70722_5424_1_19 ec70722_5424_1_126

omit str fit A in
private theorem ec70722_5424_1_175 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_5424_1_19 ec70722_5424_1_126 ec70722_5424_1_2 ec70722_5424_1_36 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec70722_5424_1_19 ec70722_5424_1_126 ec70722_5424_1_2 ec70722_5424_1_100 ec70722_5424_1_36 ec70722_5424_1_133

omit str fit A in
private theorem ec70722_5424_1_185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5424_1_39 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p)

omit str fit A in
private theorem ec70722_5424_1_186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5424_1_39 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p)

omit str fit A in
private theorem ec70722_5424_1_187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p)

omit str fit A in
private theorem ec70722_5424_1_188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p) ec70722_5424_1_39 (ec70722_5424_1_182 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p)

omit str fit A in
private theorem ec70722_5424_1_190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5424_1_189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5424_1_189 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_189 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec70722_5424_1_189 p)

omit str fit A in
private theorem ec70722_5424_1_191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_189 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_189 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_189 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_5424_1_189 p)

omit str fit A in
private theorem ec70722_5424_1_200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245008) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p)

omit str fit A in
private theorem ec70722_5424_1_201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) ec70722_5424_1_78 (ec70722_5424_1_198 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p)

omit str fit A in
private theorem ec70722_5424_1_202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5424_1_78 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p)

omit str fit A in
private theorem ec70722_5424_1_204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 245008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 245008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 245008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5424_1_78 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p)

omit str fit A in
private theorem ec70722_5424_1_205 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5424_1_203 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5424_1_203 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_5424_1_203 p)

omit str fit A in
private theorem ec70722_5424_1_206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_5424_1_203 p)

omit str fit A in
private theorem ec70722_5424_1_207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5424_1_203 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5424_1_203 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_5424_1_203 p)

omit str fit A in
private theorem ec70722_5424_1_208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5424_1_203 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5424_1_203 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_5424_1_203 p)

omit str fit A in
private theorem ec70722_5424_1_209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5424_1_203 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5424_1_203 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_5424_1_203 p)

omit str fit A in
private theorem ec70722_5424_1_210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_5424_1_203 p)

omit str fit A in
private theorem ec70722_5424_1_211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5424_1_203 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5424_1_203 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec70722_5424_1_203 p)

omit str fit A in
private theorem ec70722_5424_1_213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p) ec70722_5424_1_31 (ec70722_5424_1_179 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_187 p ec70722_5424_1_31 (ec70722_5424_1_72 p) (ec70722_5424_1_179 p) (ec70722_5424_1_188 p)

omit str fit A in
private theorem ec70722_5424_1_215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p)) (ec70722_5424_1_99 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5424_1_39 ec70722_5424_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_186 p ec70722_5424_1_30 (ec70722_5424_1_99 p) (ec70722_5424_1_173 p) (ec70722_5424_1_213 p)

omit str fit A in
private theorem ec70722_5424_1_216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p) ec70722_5424_1_30 (ec70722_5424_1_173 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_187 p ec70722_5424_1_30 (ec70722_5424_1_99 p) (ec70722_5424_1_173 p) (ec70722_5424_1_213 p)

omit str fit A in
private theorem ec70722_5424_1_217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) ec70722_5424_1_77 (ec70722_5424_1_197 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_200 p ec70722_5424_1_77 ec70722_5424_1_12 (ec70722_5424_1_197 p) (ec70722_5424_1_201 p)

omit str fit A in
private theorem ec70722_5424_1_218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p) ec70722_5424_1_15 (ec70722_5424_1_169 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_187 p ec70722_5424_1_15 (ec70722_5424_1_71 p) (ec70722_5424_1_169 p) (ec70722_5424_1_216 p)

omit str fit A in
private theorem ec70722_5424_1_219 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_5424_1_100 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec70722_5424_1_19 ec70722_5424_1_126 (Nat.add ec70722_5424_1_42 ec70722_5424_1_59) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_5424_1_100 (nat_lit 0) (ec70722_5424_1_22 ec70722_5424_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec70722_5424_1_134) (ec70722_5424_1_132 ec70722_5424_1_2 ec70722_5424_1_100 ec70722_5424_1_36 ec70722_5424_1_133) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_5424_1_134 ec70722_5424_1_42 ec70722_5424_1_59 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_5424_1_134 ec70722_5424_1_33 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_5424_1_134 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_5424_1_23 (nat_lit 0) ec70722_5424_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec70722_5424_1_134) (ec70722_5424_1_135 (nat_lit 1) ec70722_5424_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec70722_5424_1_175) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_5424_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec70722_5424_1_23) ec70722_5424_1_100 ec70722_5424_1_35 ec70722_5424_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_5424_1_134 ec70722_5424_1_23 ec70722_5424_1_29 (nat_lit 10000000000) (ec70722_5424_1_132 (nat_lit 1) ec70722_5424_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec70722_5424_1_175)) (ec70722_5424_1_135 ec70722_5424_1_2 ec70722_5424_1_100 ec70722_5424_1_36 ec70722_5424_1_133) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec70722_5424_1_100 ec70722_5424_1_23 Bool.false (nat_lit 10000000000) (nat_lit 0) ec70722_5424_1_81)))

omit str fit A in
private theorem ec70722_5424_1_220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5424_1_17 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_5424_1_100 (ec70722_5424_1_17 p) ec70722_5424_1_219 (OAI.NumberTheory.ABC.Effective.Params.s_lo p)

omit str fit A in
private theorem ec70722_5424_1_221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p) ec70722_5424_1_4 (ec70722_5424_1_110 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_187 p ec70722_5424_1_4 (ec70722_5424_1_145 p) (ec70722_5424_1_110 p) (ec70722_5424_1_218 p)

omit str fit A in
private theorem ec70722_5424_1_222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) ec70722_5424_1_74 (ec70722_5424_1_194 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_200 p ec70722_5424_1_74 ec70722_5424_1_11 (ec70722_5424_1_194 p) (ec70722_5424_1_217 p)

omit str fit A in
private theorem ec70722_5424_1_223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) ec70722_5424_1_66 (ec70722_5424_1_193 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_200 p ec70722_5424_1_66 ec70722_5424_1_9 (ec70722_5424_1_193 p) (ec70722_5424_1_222 p)

omit str fit A in
private theorem ec70722_5424_1_224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) ec70722_5424_1_62 (ec70722_5424_1_192 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_200 p ec70722_5424_1_62 ec70722_5424_1_10 (ec70722_5424_1_192 p) (ec70722_5424_1_223 p)

omit str fit A in
private theorem ec70722_5424_1_225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) ec70722_5424_1_54 (ec70722_5424_1_184 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_200 p ec70722_5424_1_54 (ec70722_5424_1_25 p) (ec70722_5424_1_184 p) (ec70722_5424_1_224 p)

omit str fit A in
private theorem ec70722_5424_1_226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) ec70722_5424_1_52 (ec70722_5424_1_177 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_200 p ec70722_5424_1_52 ec70722_5424_1_104 (ec70722_5424_1_177 p) (ec70722_5424_1_225 p)

omit str fit A in
private theorem ec70722_5424_1_227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) ec70722_5424_1_47 (ec70722_5424_1_170 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_200 p ec70722_5424_1_47 (ec70722_5424_1_65 p) (ec70722_5424_1_170 p) (ec70722_5424_1_226 p)

omit str fit A in
private theorem ec70722_5424_1_228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) ec70722_5424_1_37 (ec70722_5424_1_168 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_200 p ec70722_5424_1_37 (ec70722_5424_1_76 p) (ec70722_5424_1_168 p) (ec70722_5424_1_227 p)

omit str fit A in
private theorem ec70722_5424_1_229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) ec70722_5424_1_32 (ec70722_5424_1_160 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_200 p ec70722_5424_1_32 (ec70722_5424_1_8 p) (ec70722_5424_1_160 p) (ec70722_5424_1_228 p)

omit str fit A in
private theorem ec70722_5424_1_230 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p)) (ec70722_5424_1_8 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5424_1_78 ec70722_5424_1_32) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_204 p ec70722_5424_1_32 (ec70722_5424_1_8 p) (ec70722_5424_1_160 p) (ec70722_5424_1_228 p)

omit str fit A in
private theorem ec70722_5424_1_231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) ec70722_5424_1_28 (ec70722_5424_1_139 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_200 p ec70722_5424_1_28 (ec70722_5424_1_69 p) (ec70722_5424_1_139 p) (ec70722_5424_1_229 p)

omit str fit A in
private theorem ec70722_5424_1_232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) ec70722_5424_1_14 ec70722_5424_1_101 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_200 p ec70722_5424_1_14 (ec70722_5424_1_75 p) ec70722_5424_1_101 (ec70722_5424_1_231 p)

omit str fit A in
private theorem ec70722_5424_1_233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) ec70722_5424_1_0 ec70722_5424_1_38 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_200 p ec70722_5424_1_0 ec70722_5424_1_70 ec70722_5424_1_38 (ec70722_5424_1_232 p)

omit str fit A in
private theorem ec70722_5424_1_234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p)) ec70722_5424_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_5424_1_78 ec70722_5424_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_204 p ec70722_5424_1_0 ec70722_5424_1_70 ec70722_5424_1_38 (ec70722_5424_1_232 p)

omit str fit A in
private theorem ec70722_5424_1_235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_5424_1_70) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_5424_1_78 ec70722_5424_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_202 p ec70722_5424_1_0 ec70722_5424_1_70 ec70722_5424_1_38 (ec70722_5424_1_232 p)

omit str fit A in
private theorem ec70722_5424_1_236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) ec70722_5424_1_138 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_94 ec70722_5424_1_138) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_210 p ec70722_5424_1_94 ec70722_5424_1_138 Bool.true Bool.false (ec70722_5424_1_206 p ec70722_5424_1_85 Bool.true (nat_lit 21185) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_5424_1_203 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_5424_1_23 (nat_lit 0) ec70722_5424_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_5424_1_203 p)) (ec70722_5424_1_204 p (nat_lit 1) ec70722_5424_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 245008)) (ec70722_5424_1_233 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

omit str fit A in
private theorem ec70722_5424_1_237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.mul (Nat.succ (nat_lit 639)) ec70722_5424_1_171) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_206 p ec70722_5424_1_171 Bool.false (nat_lit 639) (ec70722_5424_1_207 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_5424_1_21 ec70722_5424_1_11) ec70722_5424_1_10 ec70722_5424_1_163 ec70722_5424_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec70722_5424_1_203 p) ec70722_5424_1_21 ec70722_5424_1_11 ec70722_5424_1_123 ec70722_5424_1_125 (ec70722_5424_1_209 p ec70722_5424_1_9 ec70722_5424_1_121 (nat_lit 10) (ec70722_5424_1_202 p ec70722_5424_1_66 ec70722_5424_1_9 (ec70722_5424_1_193 p) (ec70722_5424_1_222 p))) (ec70722_5424_1_202 p ec70722_5424_1_74 ec70722_5424_1_11 (ec70722_5424_1_194 p) (ec70722_5424_1_217 p))) (ec70722_5424_1_204 p ec70722_5424_1_62 ec70722_5424_1_10 (ec70722_5424_1_192 p) (ec70722_5424_1_223 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))))

omit str fit A in
private theorem ec70722_5424_1_238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_5424_1_70) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_5424_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_91 ec70722_5424_1_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_208 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_5424_1_70) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_5424_1_12) ec70722_5424_1_91 ec70722_5424_1_130 (ec70722_5424_1_209 p ec70722_5424_1_70 ec70722_5424_1_87 (nat_lit 594) (ec70722_5424_1_235 p)) (ec70722_5424_1_205 p ec70722_5424_1_12 ec70722_5424_1_128 (nat_lit 256) (ec70722_5424_1_204 p ec70722_5424_1_77 ec70722_5424_1_12 (ec70722_5424_1_197 p) (ec70722_5424_1_201 p)))

omit str fit A in
private theorem ec70722_5424_1_239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_91 ec70722_5424_1_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_238 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

omit str fit A in
private theorem ec70722_5424_1_240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) ec70722_5424_1_152 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_174 ec70722_5424_1_152) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_210 p ec70722_5424_1_174 ec70722_5424_1_152 Bool.false Bool.false (ec70722_5424_1_237 p)

omit str fit A in
private theorem ec70722_5424_1_241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_114 ec70722_5424_1_117) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_208 p ec70722_5424_1_104 (ec70722_5424_1_25 p) ec70722_5424_1_114 ec70722_5424_1_117 (ec70722_5424_1_202 p ec70722_5424_1_52 ec70722_5424_1_104 (ec70722_5424_1_177 p) (ec70722_5424_1_225 p)) (ec70722_5424_1_204 p ec70722_5424_1_54 (ec70722_5424_1_25 p) (ec70722_5424_1_184 p) (ec70722_5424_1_224 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.true ec70722_5424_1_100 (ec70722_5424_1_17 p) (OAI.NumberTheory.ABC.Effective.Params.s_lo p) ec70722_5424_1_219)

omit str fit A in
private theorem ec70722_5424_1_242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec70722_5424_1_25 p) (ec70722_5424_1_8 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_118 ec70722_5424_1_103) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_208 p (ec70722_5424_1_25 p) (ec70722_5424_1_8 p) ec70722_5424_1_118 ec70722_5424_1_103 (ec70722_5424_1_202 p ec70722_5424_1_54 (ec70722_5424_1_25 p) (ec70722_5424_1_184 p) (ec70722_5424_1_224 p)) (ec70722_5424_1_230 p)

omit str fit A in
private theorem ec70722_5424_1_243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.mul (Nat.succ (nat_lit 24)) ec70722_5424_1_155) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_206 p ec70722_5424_1_155 Bool.false (nat_lit 24) (ec70722_5424_1_239 p)

omit str fit A in
private theorem ec70722_5424_1_244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec70722_5424_1_9 ec70722_5424_1_70 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_87 ec70722_5424_1_122) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_207 p ec70722_5424_1_70 ec70722_5424_1_9 ec70722_5424_1_87 ec70722_5424_1_122 (ec70722_5424_1_235 p) (ec70722_5424_1_204 p ec70722_5424_1_66 ec70722_5424_1_9 (ec70722_5424_1_193 p) (ec70722_5424_1_222 p))

omit str fit A in
private theorem ec70722_5424_1_245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_87 ec70722_5424_1_122) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_244 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.true)

omit str fit A in
private theorem ec70722_5424_1_246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.mul (Nat.succ (nat_lit 639)) ec70722_5424_1_154) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_206 p ec70722_5424_1_154 Bool.false (nat_lit 639) (ec70722_5424_1_241 p)

omit str fit A in
private theorem ec70722_5424_1_247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec70722_5424_1_146) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_206 p ec70722_5424_1_146 Bool.false (nat_lit 6399) (ec70722_5424_1_245 p)

omit str fit A in
private theorem ec70722_5424_1_248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) ec70722_5424_1_161 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_158 ec70722_5424_1_161) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_210 p ec70722_5424_1_158 ec70722_5424_1_161 Bool.false Bool.true (ec70722_5424_1_243 p)

omit str fit A in
private theorem ec70722_5424_1_249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec70722_5424_1_76 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_5424_1_65 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_105 ec70722_5424_1_113) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_211 p (ec70722_5424_1_76 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_5424_1_65 p)) ec70722_5424_1_105 ec70722_5424_1_113 (ec70722_5424_1_202 p ec70722_5424_1_37 (ec70722_5424_1_76 p) (ec70722_5424_1_168 p) (ec70722_5424_1_227 p)) (ec70722_5424_1_202 p ec70722_5424_1_47 (ec70722_5424_1_65 p) (ec70722_5424_1_170 p) (ec70722_5424_1_226 p))

omit str fit A in
private theorem ec70722_5424_1_250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_105 ec70722_5424_1_113) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_249 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.true (ec70722_5424_1_63 p)).1

omit str fit A in
private theorem ec70722_5424_1_251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.mul (Nat.succ (nat_lit 63)) ec70722_5424_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_206 p ec70722_5424_1_147 Bool.false (nat_lit 63) (ec70722_5424_1_250 p)

omit str fit A in
private theorem ec70722_5424_1_252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_118 ec70722_5424_1_103) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_242 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.true (ec70722_5424_1_17 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec70722_5424_1_56 p) (ec70722_5424_1_220 p))

omit str fit A in
private theorem ec70722_5424_1_253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec70722_5424_1_65 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec70722_5424_1_8 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_109 ec70722_5424_1_112) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_207 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec70722_5424_1_8 p)) (ec70722_5424_1_65 p) ec70722_5424_1_109 ec70722_5424_1_112 (ec70722_5424_1_209 p (ec70722_5424_1_8 p) ec70722_5424_1_102 (nat_lit 50) (ec70722_5424_1_202 p ec70722_5424_1_32 (ec70722_5424_1_8 p) (ec70722_5424_1_160 p) (ec70722_5424_1_228 p))) (ec70722_5424_1_204 p ec70722_5424_1_47 (ec70722_5424_1_65 p) (ec70722_5424_1_170 p) (ec70722_5424_1_226 p))

omit str fit A in
private theorem ec70722_5424_1_254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_109 ec70722_5424_1_112) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_253 p (ec70722_5424_1_13 p ec70722_5424_1_20 ((by decide +kernel))).2.2.1

omit str fit A in
private theorem ec70722_5424_1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) ec70722_5424_1_151 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_150 ec70722_5424_1_151) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_210 p ec70722_5424_1_150 ec70722_5424_1_151 Bool.false Bool.false (ec70722_5424_1_251 p)

omit str fit A in
private theorem ec70722_5424_1_256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.mul (Nat.succ (nat_lit 639)) ec70722_5424_1_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_206 p ec70722_5424_1_149 Bool.false (nat_lit 639) (ec70722_5424_1_252 p)

omit str fit A in
private theorem ec70722_5424_1_257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.mul (Nat.succ (nat_lit 63)) ec70722_5424_1_148) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_206 p ec70722_5424_1_148 Bool.false (nat_lit 63) (ec70722_5424_1_254 p)

omit str fit A in
private theorem ec70722_5424_1_258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) ec70722_5424_1_166 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_153 ec70722_5424_1_166) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_210 p ec70722_5424_1_153 ec70722_5424_1_166 Bool.false Bool.false (ec70722_5424_1_256 p)

omit str fit A in
private theorem ec70722_5424_1_259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec70722_5424_1_69 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec70722_5424_1_8 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_97 ec70722_5424_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_211 p (ec70722_5424_1_69 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec70722_5424_1_8 p)) ec70722_5424_1_97 ec70722_5424_1_107 (ec70722_5424_1_202 p ec70722_5424_1_28 (ec70722_5424_1_69 p) (ec70722_5424_1_139 p) (ec70722_5424_1_229 p)) (ec70722_5424_1_205 p (ec70722_5424_1_8 p) ec70722_5424_1_103 (nat_lit 40) (ec70722_5424_1_230 p))

omit str fit A in
private theorem ec70722_5424_1_260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_97 ec70722_5424_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_259 p (ec70722_5424_1_44 p).2.1

omit str fit A in
private theorem ec70722_5424_1_261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_5424_1_203 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5424_1_76 p) ec70722_5424_1_73) (Nat.add ec70722_5424_1_108 ec70722_5424_1_90) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_5424_1_203 p) (ec70722_5424_1_76 p) ec70722_5424_1_73 ec70722_5424_1_108 ec70722_5424_1_90 (ec70722_5424_1_204 p ec70722_5424_1_37 (ec70722_5424_1_76 p) (ec70722_5424_1_168 p) (ec70722_5424_1_227 p)) (ec70722_5424_1_205 p ec70722_5424_1_70 ec70722_5424_1_86 (nat_lit 1) (ec70722_5424_1_234 p))

omit str fit A in
private theorem ec70722_5424_1_262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.mul (Nat.succ (nat_lit 63)) ec70722_5424_1_143) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_206 p ec70722_5424_1_143 Bool.false (nat_lit 63) (ec70722_5424_1_260 p)

omit str fit A in
private theorem ec70722_5424_1_263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec70722_5424_1_75 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_5424_1_69 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_96 ec70722_5424_1_89) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_207 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_5424_1_69 p)) (ec70722_5424_1_75 p) ec70722_5424_1_96 ec70722_5424_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec70722_5424_1_203 p) (ec70722_5424_1_69 p) ec70722_5424_1_96 (ec70722_5424_1_204 p ec70722_5424_1_28 (ec70722_5424_1_69 p) (ec70722_5424_1_139 p) (ec70722_5424_1_229 p))) (ec70722_5424_1_204 p ec70722_5424_1_14 (ec70722_5424_1_75 p) ec70722_5424_1_101 (ec70722_5424_1_231 p))

omit str fit A in
private theorem ec70722_5424_1_264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_96 ec70722_5424_1_89) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_263 p (ec70722_5424_1_64 p).1

omit str fit A in
private theorem ec70722_5424_1_265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.mul (Nat.succ (nat_lit 63)) ec70722_5424_1_140) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_206 p ec70722_5424_1_140 Bool.false (nat_lit 63) (ec70722_5424_1_264 p)

omit str fit A in
private theorem ec70722_5424_1_266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) ec70722_5424_1_144 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_141 ec70722_5424_1_144) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_210 p ec70722_5424_1_141 ec70722_5424_1_144 Bool.false Bool.false (ec70722_5424_1_265 p)

omit str fit A in
private theorem ec70722_5424_1_267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec70722_5424_1_70 ec70722_5424_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_82 ec70722_5424_1_86) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_207 p ec70722_5424_1_23 ec70722_5424_1_70 ec70722_5424_1_82 ec70722_5424_1_86 (ec70722_5424_1_202 p (nat_lit 1) ec70722_5424_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 245008)) (ec70722_5424_1_233 p)) (ec70722_5424_1_234 p)

omit str fit A in
private theorem ec70722_5424_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_82 ec70722_5424_1_86) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_267 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec70722_5424_1_70 ec70722_5424_1_23 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo_q842)

omit str fit A in
private theorem ec70722_5424_1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_167 ec70722_5424_1_157) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_210 p ec70722_5424_1_167 ec70722_5424_1_157 Bool.false Bool.false (ec70722_5424_1_206 p ec70722_5424_1_165 Bool.false (nat_lit 639) (ec70722_5424_1_207 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_5424_1_12) ec70722_5424_1_11 ec70722_5424_1_129 ec70722_5424_1_124 (ec70722_5424_1_209 p ec70722_5424_1_12 ec70722_5424_1_127 (nat_lit 10) (ec70722_5424_1_202 p ec70722_5424_1_77 ec70722_5424_1_12 (ec70722_5424_1_197 p) (ec70722_5424_1_201 p))) (ec70722_5424_1_204 p ec70722_5424_1_74 ec70722_5424_1_11 (ec70722_5424_1_194 p) (ec70722_5424_1_217 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))))) (ec70722_5424_1_246 p)

omit str fit A in
private theorem ec70722_5424_1_270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.mul (Nat.succ (nat_lit 21185)) ec70722_5424_1_137) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_206 p ec70722_5424_1_137 Bool.false (nat_lit 21185) (ec70722_5424_1_268 p)

omit str fit A in
private theorem ec70722_5424_1_271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) ec70722_5424_1_180 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_181 ec70722_5424_1_180) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_210 p ec70722_5424_1_181 ec70722_5424_1_180 Bool.false Bool.false (ec70722_5424_1_269 p)

omit str fit A in
private theorem ec70722_5424_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_174 ec70722_5424_1_152) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_240 p (ec70722_5424_1_247 p)

omit str fit A in
private theorem ec70722_5424_1_273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec70722_5424_1_75 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5424_1_76 p) ec70722_5424_1_73) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_92 ec70722_5424_1_142) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_208 p (ec70722_5424_1_75 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5424_1_76 p) ec70722_5424_1_73) ec70722_5424_1_92 ec70722_5424_1_142 (ec70722_5424_1_202 p ec70722_5424_1_14 (ec70722_5424_1_75 p) ec70722_5424_1_101 (ec70722_5424_1_231 p)) (ec70722_5424_1_261 p)

omit str fit A in
private theorem ec70722_5424_1_274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_150 ec70722_5424_1_151) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_255 p (ec70722_5424_1_257 p)

omit str fit A in
private theorem ec70722_5424_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_94 ec70722_5424_1_138) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_236 p (ec70722_5424_1_270 p)

omit str fit A in
private theorem ec70722_5424_1_276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_141 ec70722_5424_1_144) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_266 p (ec70722_5424_1_262 p)

omit str fit A in
private theorem ec70722_5424_1_277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) ec70722_5424_1_176 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_172 ec70722_5424_1_176) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_210 p ec70722_5424_1_172 ec70722_5424_1_176 Bool.false Bool.false (ec70722_5424_1_276 p)

omit str fit A in
private theorem ec70722_5424_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_159 ec70722_5424_1_183) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_210 p ec70722_5424_1_159 ec70722_5424_1_183 Bool.false Bool.false (ec70722_5424_1_206 p ec70722_5424_1_156 Bool.false (nat_lit 639) (ec70722_5424_1_207 p ec70722_5424_1_10 ec70722_5424_1_104 ec70722_5424_1_119 ec70722_5424_1_115 (ec70722_5424_1_202 p ec70722_5424_1_62 ec70722_5424_1_10 (ec70722_5424_1_192 p) (ec70722_5424_1_223 p)) (ec70722_5424_1_204 p ec70722_5424_1_52 ec70722_5424_1_104 (ec70722_5424_1_177 p) (ec70722_5424_1_225 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.true ec70722_5424_1_100 Bool.false (nat_lit 10000000000) (nat_lit 1) ec70722_5424_1_81))) (ec70722_5424_1_272 p)

omit str fit A in
private theorem ec70722_5424_1_279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) ec70722_5424_1_199 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_196 ec70722_5424_1_199) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_210 p ec70722_5424_1_196 ec70722_5424_1_199 Bool.false Bool.false (ec70722_5424_1_278 p)

omit str fit A in
private theorem ec70722_5424_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_158 ec70722_5424_1_161) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_248 p (ec70722_5424_1_275 p)

omit str fit A in
private theorem ec70722_5424_1_281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) ec70722_5424_1_195 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_178 ec70722_5424_1_195) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_210 p ec70722_5424_1_178 ec70722_5424_1_195 Bool.true Bool.false (ec70722_5424_1_280 p)

omit str fit A in
private theorem ec70722_5424_1_282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_172 ec70722_5424_1_176) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_277 p (ec70722_5424_1_274 p)

omit str fit A in
private theorem ec70722_5424_1_283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_178 ec70722_5424_1_195) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_281 p (ec70722_5424_1_282 p)

omit str fit A in
private theorem ec70722_5424_1_284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) ec70722_5424_1_214 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_5424_1_203 p) (Nat.add ec70722_5424_1_212 ec70722_5424_1_214) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec70722_5424_1_210 p ec70722_5424_1_212 ec70722_5424_1_214 Bool.true Bool.false (ec70722_5424_1_283 p)

omit str fit A in
private theorem ec70722_5424_1_285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec70722_5424_1_145 p) (ec70722_5424_1_95 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec70722_5424_1_145 p) (ec70722_5424_1_95 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 245008) ec70722_5424_1_78 (ec70722_5424_1_198 p) (Nat.add ec70722_5424_1_212 ec70722_5424_1_214) (ec70722_5424_1_284 p (ec70722_5424_1_279 p (ec70722_5424_1_271 p (ec70722_5424_1_258 p (ec70722_5424_1_206 p ec70722_5424_1_164 Bool.false (nat_lit 63) (ec70722_5424_1_273 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec70722_5424_1_71 p) (ec70722_5424_1_72 p) ((ec70722_5424_1_64 p).2.1 ((ec70722_5424_1_44 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_5424_1_17 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec70722_5424_1_220 p) (ec70722_5424_1_56 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 28) ec70722_5424_1_39 (ec70722_5424_1_182 p) (Nat.add ec70722_5424_1_136 ec70722_5424_1_162) (ec70722_5424_1_71 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70722_5424_1_72 p)) (ec70722_5424_1_41 ec70722_5424_1_15) (Nat.mul (nat_lit 2) ec70722_5424_1_67) (ec70722_5424_1_186 p ec70722_5424_1_15 (ec70722_5424_1_71 p) (ec70722_5424_1_169 p) (ec70722_5424_1_216 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_5424_1_189 p) (ec70722_5424_1_72 p) ec70722_5424_1_67 (nat_lit 2) (ec70722_5424_1_185 p ec70722_5424_1_31 (ec70722_5424_1_72 p) (ec70722_5424_1_179 p) (ec70722_5424_1_188 p))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec70722_5424_1_191 p ec70722_5424_1_136 ec70722_5424_1_162 Bool.true Bool.false (ec70722_5424_1_191 p ec70722_5424_1_83 ec70722_5424_1_88 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_5424_1_189 p) (ec70722_5424_1_98 p) (ec70722_5424_1_145 p) ec70722_5424_1_46 ec70722_5424_1_53 (ec70722_5424_1_185 p (nat_lit 1) (ec70722_5424_1_98 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec70722_5424_1_221 p)) (ec70722_5424_1_186 p ec70722_5424_1_4 (ec70722_5424_1_145 p) (ec70722_5424_1_110 p) (ec70722_5424_1_218 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec70722_5424_1_145 p) (ec70722_5424_1_95 p) h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_5424_1_189 p) (ec70722_5424_1_71 p) (ec70722_5424_1_98 p) ec70722_5424_1_55 ec70722_5424_1_45 (ec70722_5424_1_185 p ec70722_5424_1_15 (ec70722_5424_1_71 p) (ec70722_5424_1_169 p) (ec70722_5424_1_216 p)) (ec70722_5424_1_186 p (nat_lit 1) (ec70722_5424_1_98 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec70722_5424_1_221 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec70722_5424_1_98 p) (ec70722_5424_1_71 p) Bool.false (nat_lit 1) (nat_lit 0) (ec70722_5424_1_27 (ec70722_5424_1_71 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)))) (ec70722_5424_1_191 p ec70722_5424_1_131 ec70722_5424_1_116 Bool.false Bool.false (ec70722_5424_1_190 p (ec70722_5424_1_145 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_5424_1_99 p) (ec70722_5424_1_99 p)) ec70722_5424_1_51 ec70722_5424_1_106 (ec70722_5424_1_185 p ec70722_5424_1_4 (ec70722_5424_1_145 p) (ec70722_5424_1_110 p) (ec70722_5424_1_218 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec70722_5424_1_189 p) (ec70722_5424_1_99 p) (ec70722_5424_1_99 p) ec70722_5424_1_60 ec70722_5424_1_60 (ec70722_5424_1_215 p) (ec70722_5424_1_215 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec70722_5424_1_93 p) (ec70722_5424_1_93 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_5424_1_189 p) ec70722_5424_1_111 Bool.false (nat_lit 1) (ec70722_5424_1_190 p (ec70722_5424_1_99 p) (ec70722_5424_1_72 p) ec70722_5424_1_61 ec70722_5424_1_68 (ec70722_5424_1_185 p ec70722_5424_1_30 (ec70722_5424_1_99 p) (ec70722_5424_1_173 p) (ec70722_5424_1_213 p)) (ec70722_5424_1_186 p ec70722_5424_1_31 (ec70722_5424_1_72 p) (ec70722_5424_1_179 p) (ec70722_5424_1_188 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec70722_5424_1_99 p) (ec70722_5424_1_72 p) Bool.false (nat_lit 1) (nat_lit 0) (ec70722_5424_1_27 (ec70722_5424_1_72 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)))))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Insert pad, repair to the canonical representatives at both ends. -/
lemma padded (g : G p.s ℤ) (k : Fin p.s) (t : ℤ) :
    FamilyTrip P Subtype.val
      (fun i (jb : _root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν × b.I) => b.enc i (node g k 0 jb.1 none) jb.2)
      (fun i jb => b.enc i (node g k t jb.1 none) jb.2)
      moveCost(t) totalLeak := by
  let dst (t : ℤ) (i : p.Label) (jb : _root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν × b.I) := b.mask jb.2 * node g k t jb.1 i
  have along : FamilyTrip P Subtype.val (dst 0) (dst t)
      (labelCost (cost m ν t) (p.q * p.X ^ 570)) baseLeak :=
    .batch_right fun v =>
      (raw str fit A g k t).leftTranslate_q842 (fun _ => b.mask v)
  refine FamilyTrip.mono
    (.trans (.batch fun j => b.of_enc (fits_node_q842 A g k 0 j))
      (along.trans (.batch fun j => b.to_enc (fits_node_q842 A g k t j))))
    ?_ ?_
  · rintro (_ | ℓ)
    · simp
    · simp only [Pi.add_apply, labelCost_some]
      exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec70722_5296_1_334 p) (ec70722_5296_1_169 p)) (ec70722_5296_1_631 p))
  · -- Include the leakage from both repairs.
    rw [add_left_comm]
    gcongr
    exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec70722_5424_1_145 p) (ec70722_5424_1_95 p)) (ec70722_5424_1_285 p))

lemma move_q842_oai (k : Fin p.s) (g : G p.s ℤ) (t : ℤ) :
    b.routing.ride
      (fun j : _root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν => g * simple k (j.1.val : ℤ))
      (fun j => g * simple k (t + j.1.val))
      moveCost(t) totalLeak := by
  have hx := p.X_pos_q842
  refine ⟨Ride.mono ⟨⟨_, fit.good P str k g t⟩, ⟨matrix (-t), ?_⟩⟩
    le_rfl (le_add_of_nonneg_right (by positivity)), ?_, ?_⟩
  · simpa only [mul_assoc, ← simple_add_q842, add_neg_cancel_left, Int.cast_neg, abs_neg]
      using fit.good P str k (g * simple k t) (-t)
  · intro u
    unfold encode
    simpa only [node, rep, shift, zero_add, mul_assoc]
      using padded b str fit A (u * g) k t
  · intro u
    unfold encode
    simpa only [node, rep, shift, zero_add, cost, mul_assoc, ← simple_add_q842,
      add_neg_cancel_left, Int.cast_neg, abs_neg]
      using padded b str fit A (u * g * simple k t) k (-t)

end OAI.NumberTheory.ABC.Effective.Fold.Pad
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Pad.move_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Pad.move_q842_oai
