-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.lost_on_collapse_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:11:37.882867+00:00
-- url     : https://prove2.me/submissions/89dc848c-dea6-47cf-a37a-ea2189772c9d

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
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
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_bc.hex_35.Def_OAIQ841OZ024
import Theorems.hex_da.hex_5d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s841
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
import Theorems.hex_7c.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_49.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_s841
import Theorems.hex_36.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_4a.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_50.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s841
import Theorems.hex_12.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s841
import Theorems.hex_d2.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s841
import Theorems.hex_fb.hex_53.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_s841
import Theorems.hex_c1.hex_c2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_s841
import Theorems.hex_5d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_c9.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_7f.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_5b.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_s841
import Theorems.hex_7a.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_95.hex_cd.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_arch_step_s841
import Theorems.hex_35.hex_a7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_bridge_step_s841
import Theorems.hex_b3.hex_b7.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_charge_floor_s841
import Theorems.hex_a5.hex_75.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_close_family_s841
import Theorems.hex_cf.hex_10.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec23643_8471_1_741_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
import Theorems.hex_95.hex_dc.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_family_height_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841
import Theorems.hex_bf.hex_ff.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_prec_nonneg_s841
import Theorems.hex_90.hex_5a.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_terminal_step_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Adelic_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic properties of adèlic embeddings and mean

* `light` calculus: the class of place costs dominated by summable functions of
  the place downstairs.
* `light.hasSum`: the global mean is the sum of local means on that class.
* `mean_mono`: monotonicity on that class.
* `mean_arch` and more generally mean of costs supported at one rational place.
* `mean_comap`: mean of a restriction from a number field.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Emb

variable {K L : Type*} [Field K] [Field L]

/-! ## Domination -/

section

variable {ι : Type*} {f g : Emb K → ℝ}

lemma light.const_mul (hf : light f) (a : ℝ) : light (fun v ↦ a * f v) := by
  obtain ⟨F, hF, hb⟩ := hf
  refine ⟨_, hF.mul_left |a|, fun v ↦ ?_⟩
  rw [abs_mul]
  gcongr
  exact hb v

lemma light.indicator (hf : light f) (s : Set (Emb K)) : light (s.indicator f) := by
  exact hf.mono (fun v ↦ norm_indicator_le_norm_self (s := s) f v)

end

/-! ## Positivity of the mean -/

section

variable [CharZero K] [Algebra.IsAlgebraic ℚ K] {p : Option Nat.Primes}

variable {f g : Emb K → ℝ}

/-! Linearity lemmas in lambda style -/

lemma mean_sub (f g : Emb K → ℝ) :
    mean K (fun v ↦ f v - g v) = mean K f - mean K g := map_sub _ f g

lemma mean_const_mul (c : ℝ) (f : Emb K → ℝ) :
    mean K (fun v ↦ c * f v) = c * mean K f := map_smul (mean K) c f

end

/-! ## Embeddings specified into completed fields -/

end OAI.NumberTheory.Transcendence.Arith.Emb
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Galois
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute Galois groups

`GQ` is the Galois group of the algebraic numbers inside `ℂ`, with its Krull topology.
`GK K` is the subgroup fixing the algebraic numbers in a field `K` inside `ℂ`.

This file provides a few reusable lemmas about the topology and a convenience API for the
interaction between `IntermediateField ℚ ℂ` and `IntermediateField ℚ qbar`.

For the `.instances` diamond between the `Algebra ℚ _` instances on intermediate fields,
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom` may help.
-/

section
noncomputable section

open IntermediateField Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.Transcendence

/-! ### The Krull topology -/

/-! ### Global groups -/

variable (K : IntermediateField ℚ ℂ)

theorem forall_GK_apply_eq_iff {x : qbar} :
    (∀ g ∈ GK K, g x = x) ↔ (x : ℂ) ∈ K := by
  rw [← mem_qPart, ← fixedField_GK]
  exact (mem_fixedField_iff ..).symm

/-! ### Number fields inside `ℂ` -/

section Finite

variable [NumberField K]

theorem isOpen_GK : IsOpen (GK K : Set GQ) := fixingSubgroup_isOpen _

theorem index_GK : (GK K).index = Module.finrank ℚ K :=
  ((equivQPart K).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_eq_fixingSubgroup_index qbar (qPart K))).symm

instance finiteIndex_GK : (GK K).FiniteIndex where
  index_ne_zero := by rw [index_GK]; exact Module.finrank_pos.ne'

variable (L : IntermediateField ℚ ℂ) [NumberField L]

omit [NumberField K] in
theorem GK_le_iff : GK K ≤ GK L ↔ L ≤ K := by
  refine ⟨fun h x hx => ?_, fun h => GK_antitone h⟩
  exact (forall_GK_apply_eq_iff K (x := inclQbar L ⟨x, hx⟩)).mp fun _ hg =>
    (mem_GK_iff_incl L).mp (h hg) _

end Finite

/-- Every identity neighborhood contains some `GK`, even imposing that its field be
Galois and contain a given number field. -/
theorem exists_galois_GK_subset [NumberField K] {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ IsGalois ℚ L ∧ K ≤ L ∧
      (GK L : Set GQ) ⊆ s := by
  obtain ⟨L, hL, hLn, hLs⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ qbar _).mp
    (inter_mem hs ((isOpen_GK K).mem_nhds (GK K).one_mem))
  have hnf : NumberField L := NumberField.of_module_finite ℚ _
  have : IsGalois ℚ L := ⟨⟩
  have hex : (GK (L.map qbar.val) : Set GQ) ⊆ s ∩ (GK K : Set GQ) := by
    rw [GK_map]
    exact hLs
  exact ⟨_, inferInstance, IsGalois.of_algEquiv (L.equivMap qbar.val),
    (GK_le_iff _ _).mp (hex.trans Set.inter_subset_right), hex.trans Set.inter_subset_left⟩

/-- Every open subgroup is some `GK`. -/
theorem exists_GK_eq (U : Subgroup GQ) (h : IsOpen (U : Set GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ GK L = U := by
  let L := fixedField U
  have he : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen h⟩
  have hf : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h)
  have : NumberField L := NumberField.of_module_finite ℚ _
  exact ⟨L.map qbar.val, inferInstance, (GK_map L).trans he⟩

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Often
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Positive proportions of Galois conjugates

`Often δ P` says that a property holds for all members of some clopen set of the
absolute Galois group of Haar mass at least `δ`. This formulation (as opposed to
requiring only an outer measure bound) facilitates product formula arguments with
arbitrary extensions of averaging on cylinders.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith

open MeasureTheory


open scoped Often

namespace Often

variable {δ δ' : ℝ} {P P' : GQ → Prop}

lemma mono (h : Often δ P) (hδ : δ' ≤ δ) (hp : ∀ g, P g → P' g) : Often δ' P' :=
  let ⟨s, hs, hle, h⟩ := h
  ⟨s, hs, hδ.trans hle, fun g hg => hp g (h g hg)⟩

lemma mass_subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    haarGQ.real H = (H.index : ℝ)⁻¹ := by
  have : H.FiniteIndex := by
    obtain ⟨K, _, rfl⟩ := exists_GK_eq H hH
    first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)
  apply eq_inv_of_mul_eq_one_right
  simpa [Measure.real_def] using congrArg ENNReal.toReal
    (MeasureTheory.Subgroup.index_mul_measure H hH.measurableSet haarGQ)

end Often

end OAI.NumberTheory.Transcendence.Arith
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Adelic_Often
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logsAff_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logs_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.mean_arch _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Agreement of adelic embedding means and Haar measure on Galois clopens

In particular, this gives a convenient way to apply the product formula when
an archimedean or local predicate holds `Often`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith
open MeasureTheory

open scoped Often

namespace Emb

lemma _root_.OAI.NumberTheory.Transcendence.exists_galois_stabilizer {s : Set GQ} (hs : IsClopen s) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ IsGalois ℚ K ∧
      ∀ x ∈ s, ∀ y, x⁻¹ * y ∈ GK K → y ∈ s := by
  obtain ⟨V, hV, hmul⟩ := compact_open_separated_mul_right hs.isClosed.isCompact hs.isOpen
    (Set.Subset.refl s)
  obtain ⟨K, hn, hg, -, hK⟩ := exists_galois_GK_subset ⊥ hV
  refine ⟨K, hn, hg, fun x hx y hy => ?_⟩
  simpa only [mul_inv_cancel_left] using hmul (Set.mul_mem_mul hx (hK hy))

lemma mass_finite_preimage {I : Type} [Fintype I] (f : GQ → I)
    (hf : Function.Surjective f) (H : Subgroup GQ) (hH : IsOpen (H : Set GQ))
    (fib : ∀ g g', g⁻¹ * g' ∈ H ↔ f g' = f g) (s : Set I) :
    haarGQ.real (f ⁻¹' s) = ∑ i, s.indicator (fun _ => (H.index : ℝ)⁻¹) i := by
  let F (i : I) := {g | f g = i ∧ i ∈ s}
  have union : f ⁻¹' s = ⋃ i, F i := by ext; simp [F]
  have eq (i : I) : MeasurableSet (F i) ∧
      haarGQ.real (F i) = s.indicator (fun _ => (H.index : ℝ)⁻¹) i := by
    by_cases hi : i ∈ s
    · obtain ⟨g, rfl⟩ := hf i
      have ei : F (f g) = (g⁻¹ * ·) ⁻¹' H := by
        ext g'
        exact (and_iff_left hi).trans (fib g g').symm
      rw [ei, Set.indicator_of_mem hi, Measure.real_def, measure_preimage_mul]
      exact ⟨(hH.preimage (by fun_prop)).measurableSet, Often.mass_subgroup _ hH⟩
    · simp [F, hi]
  rw [union, measureReal_iUnion_fintype _ (fun i => (eq i).1)]
  · exact Finset.sum_congr rfl fun i _ => (eq i).2
  · exact fun i j hij => Set.disjoint_left.mpr
      fun _ h h' => hij (h.1.symm.trans h'.1)

variable (p : Option Nat.Primes) (κ : qbar →+* completedAt p)

lemma cHom_galois (g : GQ) : (galois p κ g).cHom = κ.comp (g : qbar →+* qbar) :=
  congrArg (fun f : qbar →+* completedAt p => f.comp (g : qbar →+* qbar)) (exists_desc p κ).choose_spec

lemma galois_injective : Function.Injective (galois p κ) := by
  intro g g' e
  have eq : (descend p κ).comp (g : qbar →+* qbar) = (descend p κ).comp (g' : qbar →+* qbar) :=
    eq_of_heq (mk.inj e).2
  exact AlgEquiv.ext fun x => (descend p κ).injective (RingHom.congr_fun eq x)

lemma contribution_galois (s : Set GQ) (hs : IsClopen s) (c : ℝ) :
    contribution p ((galois p κ '' s).indicator fun _ => c) = c * haarGQ.real s := by
  obtain ⟨K, hn, -, hK⟩ := exists_galois_stabilizer hs
  let i := (inclQbar K).toRingHom
  let f (g : GQ) : K →+* closureAt p := (galois p κ g).hom.comp i
  have sur : Function.Surjective f := by
    intro τ
    obtain ⟨σ, rfl⟩ := exists_comp_eq i τ
    obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
    exact ⟨g, rfl⟩
  have fib (g g' : GQ) : g⁻¹ * g' ∈ GK K ↔ f g' = f g := by
    rw [mem_GK_iff_incl, RingHom.ext_iff]
    apply forall_congr'
    intro x
    change g.symm (g' (i x)) = i x ↔
      descend p κ (g' (i x)) = descend p κ (g (i x))
    rw [(descend p κ).injective.eq_iff, ← g.injective.eq_iff (a := g.symm _), g.apply_symm_apply]
  have sat : f ⁻¹' (f '' s) = s := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image ..)
    rintro g ⟨g', hg', e⟩
    exact hK g' hg' g ((fib ..).mpr e.symm)
  let T := (f '' s).indicator fun _ => c
  have eq : (fun σ => (galois p κ '' s).indicator (fun _ => c) ⟨p, σ⟩) =
      fun σ => T (σ.comp i) := by
    funext σ
    obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
    change (galois p κ '' s).indicator _ (galois p κ g) = (f '' s).indicator _ (f g)
    have hg : f g ∈ f '' s ↔ g ∈ s := Iff.of_eq (congrArg (g ∈ ·) sat)
    classical
    unfold Set.indicator
    exact if_congr ((galois_injective p κ).mem_set_image.trans hg.symm) rfl rfl
  have ms := mass_finite_preimage f sur _ (isOpen_GK K) fib (f '' s)
  rw [sat, index_GK] at ms
  rw [contribution_apply, eq, localMean_comp i T, Fintype.expect_eq_sum_div_card,
    Finset.sum_div, NumberField.Embeddings.card, ms, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [T, Set.indicator, div_eq_mul_inv]
  split
  · rfl
  · rw [zero_mul, mul_zero]

lemma mean_galois (s : Set GQ) (hs : IsClopen s) (c : ℝ) :
    mean qbar ((galois p κ '' s).indicator fun _ => c) = c * haarGQ.real s := by
  rw [← contribution_galois p κ s hs]
  apply mean_eq_of_hasSum
  apply hasSum_single p
  intro b hb
  rw [contribution_apply, ← map_zero (localMean qbar b)]
  congr 1
  funext σ
  apply Set.indicator_of_notMem
  rintro ⟨g, -, e⟩
  exact hb (congrArg Emb.base e.symm)

lemma light_galois (s : Set GQ) (c : ℝ) :
    light ((galois p κ '' s).indicator fun _ => c) := by
  refine ⟨fun b => if b = p then |c| else 0, (hasSum_single p ?_).summable, fun v => ?_⟩
  · exact fun _ h => ite_eq_right h
  · by_cases h : v ∈ galois p κ '' s
    · rw [Set.indicator_of_mem h]
      obtain ⟨g, -, rfl⟩ := h
      simp
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact ite_nonneg (abs_nonneg _) le_rfl

end Emb

/-- Allocate precision charges supported on a clopen set where a property holds. -/
lemma Often.alloc (p : Option Nat.Primes) (κ : qbar →+* completedAt p)
    {P : GQ → Prop} {δ K : ℝ} (h : Often δ P) (hK : 0 ≤ K) :
    ∃ k : Emb qbar → ℝ, Emb.light k ∧ K * δ ≤ Emb.mean qbar k ∧ (∀ v, 0 ≤ k v) ∧
      ∀ v, 0 < k v → k v = K ∧ ∃ g, P g ∧ v = Emb.galois p κ g := by
  obtain ⟨s, hs, hmass, h⟩ := h
  refine ⟨_, Emb.light_galois p κ s K, ?_, fun _ => Set.indicator_nonneg (fun _ _ => hK) _,
    fun v hv => ?_⟩
  · rw [Emb.mean_galois _ _ _ hs]
    exact mul_le_mul_of_nonneg_left hmass hK
  · by_cases hi : v ∈ Emb.galois p κ '' s
    · refine ⟨Set.indicator_of_mem hi _, ?_⟩
      obtain ⟨g, hg, e⟩ := hi
      exact ⟨g, h g hg, e.symm⟩
    · rw [Set.indicator_of_notMem hi] at hv
      exact False.elim (lt_irrefl _ hv)

end OAI.NumberTheory.Transcendence.Arith
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Pack
open RealTerm

variable {b c : Nat}

section
variable (e : Env)

theorem negM (x : ℝ) (k : Nat) (h : Word e x k) :
    Word e (RealTerm.neg (RealTerm.neg x)) k := by simpa

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

private theorem den_ge (b : Bool) : 69 / 100 < den b := by
  cases b
  · norm_num [den]
  · simpa [den] using lt_trans (by norm_num) Real.log_two_gt_d9

private theorem den_pos (b : Bool) : 0 < den b := lt_trans (by norm_num) (den_ge b)

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

private theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

private theorem L_le (hx : 0 < x) (h : x ≤ y) : L b x ≤ L b y := by
  rw [L_eq, L_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (den_pos b).le

private theorem swell_pos (n : Nat) (x : ℝ) : 0 < swell n x ↔ 0 < x := by
  unfold swell; cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true]; try rfl
  · exact mul_pos_iff_of_pos_left (by positivity)

private theorem L_swell (b neg : Bool) (n : Nat) (x : ℝ) (hx : 0 < sgn neg x) :
    L b (swell n (sgn neg x)) = amount b n x := by
  have e : L b (sgn neg x) = L b x := by cases neg <;> simp [sgn, L_neg]
  unfold amount swell
  cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> try rfl
  · rw [L_mul (by positivity) hx.ne', e]
    push_cast
    simp [L_eq, Real.log_pow, mul_div_assoc, add_comm]

  · exact e
theorem compareLe (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) ≤ swell n (sgn sy y)) :
    amount b m x ≤ amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans_le h))]
  exact L_le h0 h

local infixl:65 " +ₗ " => RealTerm.add
local prefix:75 "-ₗ " => RealTerm.neg
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem add_rule (x y : ℝ) : x + y = x +ₗ y := rfl
theorem neg_rule (x : ℝ) : -x = -ₗ x := rfl

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem inv (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale x⁻¹ 1 s d n := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]
theorem right (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale y 1 s n d) :
    Scale (x * y) x s n d := by rw [mul_comm]; exact left _ _ _ _ _ h

private theorem pos {n d : Nat} (h : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    0 < (n : ℝ) ∧ 0 < (d : ℝ) :=
  ⟨Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1),
   Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).2)⟩

private theorem Lsign (s : Bool) (x : ℝ) : L b (sgn s x) = L b x := by
  cases s <;> simp [sgn, L_neg]

theorem lift (b : Bool) (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n d)
    (p : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    (0 < x → L b z = L b x +ₗ K b n d) ∧
    (x < 0 → L b z = L b x +ₗ K b n d) := by
  unfold Scale at h
  rw [h, Lsign, RealTerm.add, add_comm (L b x)]
  have u := (div_pos (pos p).1 (pos p).2).ne'
  exact ⟨fun hx => L_mul u hx.ne', fun hx => L_mul u hx.ne⟩

theorem K2 (b : Bool) : K b 2 1 = L b 2 := by simp [K]

theorem Kinv (b : Bool) (d : Nat) :
    K b 1 d = -ₗ (K b d 1) := by simp [K, L_eq, RealTerm.neg, neg_div]

private theorem Kpow (b : Bool) (n k : Nat) :
    L b ↑(n ^ k : Nat) = k ⋆ₗ K b n 1 := by
  simp [K, L_eq, Real.log_pow, RealTerm.scale, mul_div_assoc]

theorem Kpower (b : Bool) (n k u : Nat) (e : n.beq (u ^ k) = true) :
    K b n 1 = k ⋆ₗ K b u 1 := by
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Kpow]

end Scale

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
end Natural

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem notLt (a b : ℝ) (h : a < b → False) : b ≤ a := le_of_not_gt h

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

section
/-- Under a hypothetical guard. -/
theorem skipGuard (P A B : Prop) (f : P → A → B) (x : A) (p : P) : B := f p x

section
variable (P : Prop) (a b : ℝ)

theorem revLt (f : P → a < b) (x : b ≤ a) (p : P) : False := (f p).not_ge x
end

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section small

variable [NormedField K]

namespace MatSmall

theorem transpose (h : MatSmall a A) : MatSmall a Aᵀ := fun i j => h j i

end MatSmall
end small

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Machine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instGroup _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instInv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instMul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instOne _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open PolyAction

namespace Layout

variable (e : Layout)

variable {e} {R : Type}

variable (e)

variable {e}

variable [CommRing R]

/-! ### Instantiation and polynomial presentation -/

variable (e)

variable {e}

/-! ### Some basic API -/

namespace Machine

variable (m : e.Machine R)

lemma run_cons (a : e.Inst) (l : List e.Inst) : m.run (a :: l) = m.op a * m.run l := rfl

end Machine

end Layout
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PolyAction_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of polynomial substitutions

Generic composition and evaluation laws, under a closure condition `ClosedOn` checking
support containment in a chosen monomial list. Their affine specializations on the
monomials of degree `≤ d` have no side conditions.

Also weight estimates for supports, including the following flag preservation. Given
weights per variable, if nonzero entries in the affine map entail input weight ≤
output weight (taking input weight zero for translations), then nonzero entries of
its monomial substitution matrix also entail input weight ≤ output weight (for
additive weights on monomials).

`AGL.sym` is the representation of the affine group on monomial values.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}

open MvPolynomial
open scoped Matrix

variable [CommSemiring R] [CommSemiring S]

section subMat

variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)

lemma map_subMat (φ : R →+* S) :
    (subMat out inp f).map φ = subMat out inp (fun i => map φ (f i)) := by
  ext i j
  rw [Matrix.map_apply, subMat_apply, ← coeff_map, map_monoEval, subMat_apply]

end subMat

section affine

variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)

lemma map_affine (φ : R →+* S) (i : τ) :
    map φ (affine M b i) = affine (M.map φ) (φ ∘ b) i := by
  simp [affine]

end affine

section affMat

variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)

lemma map_affMat (φ : R →+* S) :
    (affMat d M b).map φ = affMat d (M.map φ) (φ ∘ b) := by
  simp_rw [affMat, map_subMat, map_affine]

lemma map_affMat_linear (φ : R →+* S) :
    (affMat d M 0).map φ = affMat d (M.map φ) 0 := by
  rw [map_affMat]
  congr
  ext; simp

end affMat

end OAI.NumberTheory.Transcendence.PolyAction

/-!
## Affine group on monomials

The representation on monomial evaluations and its polynomial formula.
In positive characteristic, still uses ordinary monomials (do not identify
it with a symmetrized tensor power via division).
-/
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_aff _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.dress_perm _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_jump _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.perm_snd _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra for mobile sensors

This file provides:
* blocks of matrices with pair indices; composition of matrices
  routed along a permutation on the first index
* the action of our instruction blocks on evaluation vectors
* functoriality of arithmetic programs under change of ring
* the gauge group and its action on programs
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction

variable {R K : Type}

variable {e : Layout} [CommRing R]

/-! ## Change of rings -/

section Map
variable [CommRing K] (φ : R →+* K)

lemma map_routed {S U V : Type} [DecidableEq S] (p) (A : S → Matrix V U R) :
    (routed p A).map φ = routed p (fun s => (A s).map φ) := by
  ext; simp [routed, apply_ite φ]

lemma map_copied {S I U V : Type} [DecidableEq S] (A : Matrix (I × V) (I × U) R) :
    (copied (S := S) A).map φ = copied (A.map φ) := by
  ext; simp [copied, apply_ite φ]

lemma map_shiftMat (b : e.B → R) :
    (shiftMat b).map φ = shiftMat (φ ∘ b) := by
  simp only [shiftMat, map_affMat, Matrix.map_one _ (map_zero φ) (map_one φ)]
  congr 1
  ext (i|i) <;> simp

lemma map_readMat (M : Matrix e.Memory e.B R) (b : e.Memory → R) :
    (readMat M b).map φ = readMat (M.map φ) (φ ∘ b) := by
  simp only [readMat, map_affMat, fromBlocks_map, Matrix.map_one _ (map_zero φ) (map_one φ),
    Matrix.map_zero _ (map_zero φ)]
  congr 1
  ext (i|i) <;> simp

lemma map_writeMat (P : Matrix e.B e.B R) :
    (writeMat P).map φ = writeMat (P.map φ) := by
  simp only [writeMat, map_affMat_linear, fromBlocks_map, fromCols_map,
    Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.map_zero _ (map_zero φ)]

namespace Machine
variable (m : e.Machine R)

lemma map_scanMat (b a s) :
    (m.scanMat b a s).map φ = (m.map φ).scanMat b a s := by
  rw [scanMat, scanMat, map_readMat]
  congr 1
  · ext; simp [scanM, Machine.map, Control.map, apply_ite φ]; rfl
  · ext
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, scanCarry, map_mul, map_sub,
      map_natCast, map_intCast]
    rfl

lemma map_op (a) : (m.op a).map φ = (m.map φ).op a := by
  cases a with
  | step => rw [op, op, map_copied]; rfl
  | scan => simp_rw [op, map_routed, map_scanMat]
  | write => simp_rw [op, map_routed, map_writeMat]; rfl
  | pulse b =>
    simp_rw [op, map_routed, map_shiftMat]
    congr 1; funext s; congr 1
    cases b <;> (ext; simp [Machine.map])

lemma map_run (li) : (m.run li).map φ = (m.map φ).run li := by
  induction li with
  | nil => exact Matrix.map_one _ (map_zero φ) (map_one φ)
  | cons a li ih => rw [run_cons, run_cons, Matrix.map_mul, map_op, ih]

lemma map_full : m.full.map φ = (m.map φ).full :=
  map_run φ m _

end Machine

variable (w : e.WorldData) (z : e.SampleData)

lemma map_family (σ : qbar →+* R) (t : Param w z → R) :
    (family w z σ t).map φ = family w z (φ.comp σ) (φ ∘ t) := by
  unfold family load Machine.map
  congr 1
  · funext i j; exact MvPolynomial.map_eval₂Hom ..
  · funext v a; ext i j; exact MvPolynomial.map_eval₂Hom ..

lemma eval_polyMachine (σ : qbar →+* K) (t : Param w z → K) :
    (polyMachine w z).map (MvPolynomial.eval₂Hom σ t) = family w z σ t := by
  rw [polyMachine, map_family]
  congr 1 <;> ext <;> simp

lemma family_pack (σ : qbar →+* K) (u v ctl) :
    family w z σ (pack w z u v ctl) = load w z σ u v ctl := rfl

end Map

/-! ## Gauge group

Permutations of sectors with affine changes on the mobile register.
-/

/-! ## Remarks

Exact reindexing along a match of handles, optionally with a change of
de Rham gauge. Used also as the first step of approximate comparisons.
-/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_ZariskiCurve
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine Zariski closure and polynomial specialization

Includes a modified port of `OAI/LinearAlgebra/SpectralBooks/ZariskiCurve.lean` from
OpenAI's November release under Apache License 2.0 (see LICENSE). Changes include module mode,
namespace and naming conventions. We also record the definitional equality with Mathlib's
zero locus of the vanishing ideal, and add lemmas to show membership using interpolation.

For affine algebraic sets with complex coordinates and fields of definition inside ℂ, there
is also the separate Groups Preaffine API. Here we need general fields (including p-adics)
but only a few elementary lemmas.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-! ## Port from ZariskiCurve -/

variable {K ι : Type*} [Field K]

/-! ## Additional lemmas -/
open MvPolynomial

theorem zcl_pi (s : ι → Set K) (hs : ∀ i, (s i).Infinite) :
    zcl (Set.univ.pi s) = Set.univ := by
  refine Set.eq_univ_of_forall fun x p hp ↦ ?_
  rw [show p = 0 from funext_set s hs (by simpa using hp), map_zero]

theorem mem_zcl_of_grid {σ : Type*} {S : Set (ι → K)} (P : ι → MvPolynomial σ K)
    (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → (eval x ∘ P) ∈ S) (y : σ → K) :
    (eval y ∘ P) ∈ zcl S := by
  apply mapsTo_zcl_of_polynomial P (S := Set.univ.pi s)
  · exact fun x hx ↦ h x (fun i ↦ hx i (Set.mem_univ i))
  · simp [zcl_pi s hs]

/-- For example `k` may be the algebraic numbers and the grid may consist of all roots of
unity. We interpolate over `K`, using the original grid embedded in `K`. -/
theorem mem_zcl_of_map_grid {k σ : Type*} [Field k] {S : Set (ι → K)} (φ : k →+* K)
    (P : ι → MvPolynomial σ k) (s : σ → Set k) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → k, (∀ i, x i ∈ s i) → (φ ∘ eval x ∘ P) ∈ S) (y : σ → K) :
    (eval₂Hom φ y ∘ P) ∈ zcl S := by
  have he : eval₂Hom φ y ∘ P = eval y ∘ (map φ ∘ P) :=
    funext fun i ↦ (eval_map φ y (P i)).symm
  rw [he]
  refine mem_zcl_of_grid _ (fun i ↦ φ '' s i)
    (fun i ↦ (hs i).image φ.injective.injOn) ?_ _
  rintro z hz
  choose x hx hxz using hz
  rw [← show φ ∘ x = z from funext hxz,
    ← show φ ∘ eval x ∘ P = eval (φ ∘ x) ∘ (map φ ∘ P) from
      funext fun i ↦ map_eval φ x (P i)]
  exact h x hx

variable (K) in
theorem infinite_roots [CharZero K] [IsAlgClosed K] :
    Set.Infinite {x : K | IsOfFinOrder x} := by
  intro hc
  let := hc.fintype
  let S := {x : K | IsOfFinOrder x}
  let f (x : S) : S := ⟨x.val ^ 2, IsOfFinOrder.pow x.property⟩
  have hf : Function.Injective f := by
    apply Finite.injective_iff_surjective.mpr
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (show 0 < 2 by decide)
    exact ⟨⟨x, IsOfFinOrder.of_pow hy (by decide)⟩, rfl⟩
  have hneg : IsOfFinOrder (-1 : K) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩
  have h : f ⟨-1, hneg⟩ = f ⟨1, IsOfFinOrder.one⟩ := by simp [f]
  have hn : (-1 : K) = 1 := congrArg Subtype.val (hf h)
  exact (by norm_num : (-1 : K) ≠ 1) hn

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Sensor_Game
attribute [-instance] _root_.IntermediateField.instIsAlgClosedSubtypeMemAcl _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.finiteIndex_GK _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Single-gate arithmetic sensor interface

Finite, explicit, game-like variant of P1 §S. A game consists of a `defeated`
predicate on gates (of arbitrary finite sizes) satisfying some closure rules.
The sensor principle is the existence of such a predicate capturing cheap cell sums
yet incompatible with approximating a target.

This formulation avoids global recursion and any need to enumerate all branches or
manage angular limits. A game handles data at every place. Transfer can be invoked
on the fly; stop gauges are just another free move.

* The gate coefficients range over characteristic-zero fields.
* `defeated t r M`: think of `t ∈ [0,1]` as transfer budget **already spent**,
  and `r` an absolute rank tolerance. Larger `t, r` make this a stronger proposition.
* `step` is the paid move; to defeat an algebraic gate it suffices to come close
  (at enough embeddings, possibly to different precisions) to gates at those places
  known defeated.
* Heights and precisions use **natural logs**.
* Sizes of raw ports, norms of gauges, number of possible continuations and algebraic degrees
  don't enter the cost.

There is deliberately no rule about individual prices, asymptotic ensembles or powers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

open MatrixApprox Arith Arith.Emb

namespace Game
variable {L cost L' cost' : ℝ} (G : Game L cost) {p q : Ports} {t t' r r' d : ℝ}

variable {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] {M X : Gate p K}

section
variable {G}

theorem defeated.map (h : G.defeated t r M) (φ : K →+* K') :
    G.defeated (p := p) t r (M.map φ) :=
  (G.map_iff φ).mpr h

end

variable {σ : Type}
open MvPolynomial

theorem defeated_eval₂_of_grid (A : Gate p (MvPolynomial σ K)) (s : σ → Set K)
    (hs : ∀ i, (s i).Infinite)
    (h : ∀ x, (∀ i, x i ∈ s i) → G.defeated (p := p) t r (A.map (eval x)))
    (φ : K →+* K') (y : σ → K') :
    G.defeated (p := p) t r (A.map (eval₂Hom φ y)) := by
  apply G.of_mem_zcl
  refine mem_zcl_of_map_grid φ A.asFn s hs ?_ y
  exact fun x hx => ⟨_,(h x hx).map φ,rfl⟩

/-- Transfer a polynomial family at once. For continuations `Near` a defeated gate,
use `defeated.near`. -/
theorem step_poly (A : Gate p (MvPolynomial σ qbar)) (H P : Emb qbar → ℝ)
    (ht₀ : 0 ≤ t) (ht : t ≤ t') (ht₁ : t' ≤ 1)
    (hH : light H) (hP : light P) (hH₀ : ∀ v, 0 ≤ H v) (hP₀ : ∀ v, 0 ≤ P v)
    (hcost : cost * (L + mean qbar H) ≤ (t' - t) * mean qbar P)
    (hheight : ∀ (v : Emb qbar) (x), (∀ i, ‖x i‖ ≤ 1) →
       MatSmall (H v) (A.map (eval₂Hom v.cHom x)))
    (hstep : ∀ (v : Emb qbar), 0 < P v → ∀ x, (∀ i, ‖x i‖ ≤ 1) →
       ∃ N : Gate p _, G.defeated t' r N ∧
         MatSmall (-P v) (A.map (eval₂Hom v.cHom x) - N))
    (φ : qbar →+* K) (y : σ → K) :
    G.defeated (p := p) t r (A.map (eval₂Hom φ y)) := by
  apply G.defeated_eval₂_of_grid A (fun _ => {u | IsOfFinOrder u}) (fun _ => infinite_roots qbar)
  intro x hx
  have he (v : Emb qbar) : (A.map (eval x)).map v.cHom =
      A.map (eval₂Hom v.cHom (v.cHom ∘ x)) :=
    Matrix.ext fun i j => (map_eval v.cHom x (A i j)).trans (eval_map _ _ _)
  have hn (v : Emb qbar) (i : σ) : ‖(v.cHom ∘ x) i‖ ≤ 1 :=
    le_of_eq (v.cHom.toMonoidHom.isOfFinOrder (hx i)).norm_eq_one
  refine G.step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost (fun v => ?_) (fun v hv => ?_)
  · rw [he]; exact hheight v _ (hn v)
  · rw [he]; exact hstep v hv _ (hn v)

end Game

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Shared_PolyAction_Rect
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sum versus product monomial coordinates

Use row selections along the two embeddings to pass between joint and
rectangular degrees.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction.Rect

open Matrix
open scoped Kronecker

variable {I J K R : Type*}

section
variable [Semiring R]

lemma select_apply [DecidableEq J] (f : I → J) (i j) :
    select R f i j = if f i = j then (1 : R) else 0 := by
  unfold select
  simp [Matrix.one_apply]

lemma select_mul_apply [Fintype J] (f : I → J) (A : Matrix J K R) (i k) :
    (select R f * A) i k = A (f i) k := by
  classical
  simp [Matrix.mul_apply, select_apply]

lemma mul_select_apply [Fintype I] (A : Matrix K I R) (f : I ↪ J) (k i) :
    (A * select R f) k (f i) = A k i := by
  classical
  simp [Matrix.mul_apply, select_apply]

lemma mul_select_notMem [Fintype I] (A : Matrix K I R) (f : I → J) (k)
    {j} (hj : j ∉ Set.range f) :
    (A * select R f) k j = 0 := by
  classical
  simp [Matrix.mul_apply, select_apply, show ∀ i, f i ≠ j from fun i h => hj ⟨i,h⟩]

lemma map_select {S : Type*} [Semiring S] (φ : R →+* S) (f : I → J) :
    (select R f).map φ = select S f := by
  classical
  ext
  simp [select_apply, apply_ite φ]

lemma select_prod {L : Type*} (f : I → J) (g : K → L) :
    select R (Prod.map f g) = select R f ⊗ₖ select R g := by
  classical
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [select_apply, ← ite_and, and_comm]

lemma select_id [DecidableEq I] :
    select R (id : I → I) = 1 := by
  ext
  simp [select_apply, Matrix.one_apply]

end

end OAI.NumberTheory.Transcendence.PolyAction.Rect
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Endpoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr.act_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr.id_act
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint to rectangular endpoint degrees

This is the only change of gate format in the mobile obstruction.
We switch to separated degrees because the compiler strategy allows
independent port actions (and not general actions involving the memory).
Our gauge actions descend, in the appropriate direction, to the separated
degrees.

We use the convenience predicate `Down` on *joint* matrices. It senses
the Strategy applied to the formatted gate (passing to rectangular
degrees, transposing, and placing the memory).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction Rect
open Real (exp)
open MumfordTate.L (layout)
open Compiler MatrixApprox Tensor.Sensor

variable (e : Layout)

variable (R : Type) [CommRing R]

lemma entry_select : e.entry R = select R e.beginIdx := by
  change _ = select R (Prod.map id _)
  rw [select_prod, select_id]
  rfl

lemma exit_select : e.exit R = select R e.endIdx := by
  change _ = select R (Prod.map id _)
  rw [select_prod, select_id]
  rfl

variable {e R}

lemma map_formatted {R' : Type} [CommRing R'] (φ : R →+* R') (A : e.FullMat R) :
    (formatted A).map φ = formatted (A.map φ) := by
  have : (rectified A).map φ = rectified (A.map φ) := by
    simp only [rectified, entry_select, exit_select, Matrix.map_mul, map_select]
  unfold formatted
  rw [← this]
  rfl

lemma formatted_sub (A B : e.FullMat R) :
    formatted (A-B) = formatted A - formatted B := by
  unfold formatted rectified
  rw [Matrix.mul_sub, Matrix.sub_mul]
  rfl

variable {K : Type} {r a : ℝ}

lemma formatted_small [NormedField K] {A : e.FullMat K}
    (h : MatSmall a A) : MatSmall a (formatted A) := by
  suffices MatSmall a (rectified A) from this.transpose.submatrix _ _
  intro i j
  rw [rectified, entry_select, exit_select]
  by_cases hj : j ∈ Set.range e.beginIdx
  · obtain ⟨j, rfl⟩ := hj
    rw [mul_select_apply, select_mul_apply]
    exact h _ _
  · rw [mul_select_notMem _ _ _ hj]
    simpa using (Real.exp_pos a).le

/-! ## Endpoint transformations -/

/-! ## Defeat predicate -/

variable [NormedField K] [CharZero K] {G : Strategy e.setup} {t p : ℝ} {A B : e.FullMat K}

lemma CloseDown.surface (h : CloseDown G t r p A) :
    ∃ X : Gate e.ports K, G.toGame.lost t r X ∧ MatSmall (-p) (formatted A - X) := by
  obtain ⟨_,hc,ha⟩ := h
  exact ⟨_, hc, by rw [← formatted_sub]; exact formatted_small ha⟩

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout) [Big e]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma ell_pos : 0 < e.ℓ := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0))) Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (@And.right (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@And.right (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0)) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) h)))) ((by decide +kernel))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma quota_pos : 0 < e.quota := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0)) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))).1 (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0).2.1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0).2.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) h))))))) ((by decide +kernel))))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_place _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logsAff_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.logs_zero _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Local.abv_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_resK _root_.OAI.NumberTheory.Transcendence.Arith.Local.coe_toLocal _root_.OAI.NumberTheory.Transcendence.Arith.Local.emb_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.localGal_bot _root_.OAI.NumberTheory.Transcendence.Arith.Local.resPrime_finPlace _root_.OAI.NumberTheory.Transcendence.Arith.Local.resQ_apply _root_.OAI.NumberTheory.Transcendence.Arith.Local.val_pPlace _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_P _root_.OAI.NumberTheory.Transcendence.Groups.gl1_hTate_T _root_.OAI.NumberTheory.Transcendence.MixedTate.TMatrix.toSys_P _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height, transfer, and paying for all collapse steps

Charge the unit specializations by a single normalized weight: 1 at
archimedean places, plus the height charges of moves and samples
divided by their respective bounds. Places of very high weight
can be thrown out. This is useful because in estimating a trail's
total precision we charge only for the instruction sizes in the
*first* machine.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith Emb

/-- Markov thinning. -/
private lemma thin {P : Emb qbar → Prop} {δ c M : ℝ}
    {k : Emb qbar → ℝ}
    (lk : light k) (mk : c * δ ≤ mean qbar k) (nk : ∀ v, 0 ≤ k v)
    (hk : ∀ v, 0 < k v → k v = c ∧ P v)
    {d : Emb qbar → ℝ} (ld : light d) (nd : ∀ v, 0 ≤ d v)
    (md : mean qbar d ≤ M * δ / 2) (hc : 0 ≤ c) (hm : 0 < M) :
    ∃ j : Emb qbar → ℝ, light j ∧ c * δ / 2 ≤ mean qbar j ∧ (∀ v, 0 ≤ j v) ∧
      ∀ v, 0 < j v → d v ≤ M ∧ j v = c ∧ P v := by
  let j := {v | d v ≤ M}.indicator k
  have lj : light j := lk.indicator _
  have nj (v) : 0 ≤ j v := Set.indicator_nonneg (fun v _ => nk v) _
  refine ⟨j, lj, ?_, nj, ?_⟩
  · have aux (v) : M * (k v - j v) ≤ c * d v := by
      by_cases h : d v ≤ M
      · simpa [j,h] using mul_nonneg hc (nd v)
      · have hk' : k v ≤ c :=
          (le_or_gt (k v) 0).elim (fun h => h.trans hc) (fun h => (hk v h).1.le)
        rw [mul_comm c]
        exact mul_le_mul_of_nonneg_left (show _ ≤ c by linarith [nj v]) hm.le |>.trans
          (mul_le_mul_of_nonneg_right (not_le.mp h).le hc)
    have := mean_mono ((lk.sub lj).const_mul M) (ld.const_mul c) aux
    rw [mean_const_mul, mean_sub, mean_const_mul] at this
    apply le_of_mul_le_mul_left _ hm
    linarith [mul_le_mul_of_nonneg_left md hc, mul_le_mul_of_nonneg_left mk hm.le]
  · intro v hv
    by_cases h : d v ≤ M
    · have e : j v = k v := by simp [j,h]
      rw [e] at hv ⊢
      exact ⟨h, hk v hv⟩
    · simp [j,h] at hv

variable {e : Layout} {w : e.WorldData} {z : e.SampleData} {G : Strategy e.setup}
  {t r : ℝ}

variable [Big e]

lemma apt_weights (hw : w.Valid) (hz : z.Valid) :
    ∃ d : Emb qbar → ℝ, light d ∧ mean qbar d ≤ 3 ∧ (∀ v, v.arch 1 ≤ d v) ∧
      ∀ v, Apt w z v.cHom (d v) := by
  obtain ⟨h,lh,nh,mh,hh⟩ := hw.height
  obtain ⟨k,lk,nk,mk,hk⟩ := hz
  have hpos : 0 < w.H := e.quota_pos.trans_le (charge_floor_s841 hw)
  have epos := e.ell_pos
  let d (v : Emb qbar) := v.arch 1 + w.H⁻¹ * h v + e.ℓ⁻¹ * k v
  have bounds (v) : v.arch 1 ≤ d v ∧ h v ≤ w.H * d v ∧ k v ≤ e.ℓ * d v := by
    have hp := mul_nonneg (inv_nonneg.mpr hpos.le) (nh v)
    have kp := mul_nonneg (inv_nonneg.mpr epos.le) (nk v)
    have ap := v.arch_nonneg zero_le_one
    rw [← inv_mul_le_iff₀ hpos, ← inv_mul_le_iff₀ epos]
    unfold d
    constructor
    · linarith only [hp, kp]
    constructor <;> linarith only [ap, hp, kp]
  refine ⟨d, ((light_arch _).add (lh.const_mul _)).add (lk.const_mul _), ?_,
    fun v => (bounds v).1, ?_⟩
  · have bh : w.H⁻¹ * mean qbar h ≤ 1 := by rwa [inv_mul_le_iff₀ hpos, mul_one]
    have bk : e.ℓ⁻¹ * mean qbar k ≤ 1 := by rwa [inv_mul_le_iff₀ epos, mul_one]
    unfold d
    rw [mean_add, mean_add, mean_arch, mean_const_mul, mean_const_mul]
    linarith only [bh, bk]
  · intro v x hx
    obtain ⟨_,bh,bk⟩ := bounds v
    have hb := Real.one_le_exp ((nk v).trans bk)
    exact {
      eta i := VecSmall.mono (hk v (fun i => x (.sample i)) (fun _ => hx _) i) bk
      ctl := ⟨fun v i j => (hx (.speed v i j)).trans hb, fun i j => (hx (.pen i j)).trans hb⟩
      move p a := (hh v (fun i => x (.move i)) (fun _ => hx _) p a).mono bh
    }

omit [Big e] in
lemma tick_nonneg (e : Layout) : 0 ≤ e.tick := Real.exp_nonneg _

private theorem ec23643_7481_1_18 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large_s841 e ec_h0

private theorem ec23643_7481_1_40 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec23643_7481_1_73 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LE.le Real Real.instLE (ec23643_7481_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec23643_7481_1_49 e)

private theorem ec23643_7481_1_80 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec23643_7481_1_72 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec23643_7481_1_72 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec23643_7481_1_72

private theorem ec23643_7481_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_26)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_26)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_7481_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LE.le Real Real.instLE (ec23643_7481_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_26) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_73 e ec23643_7481_1_26 ((by decide +kernel))

private theorem ec23643_7481_1_149 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_26)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_7481_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LE.le Real Real.instLE (ec23643_7481_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_26) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_145 e).2

private theorem ec23643_7481_1_150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_36)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_7481_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LE.le Real Real.instLE (ec23643_7481_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_36) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_73 e ec23643_7481_1_36 ((by decide +kernel))).2

private theorem ec23643_7481_1_151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_25)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_7481_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_49 e) → @LE.le Real Real.instLE (ec23643_7481_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_25) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_73 e ec23643_7481_1_25 ((by decide +kernel))).2

private theorem ec23643_7481_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_36)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_7481_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_49 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_150 e).2.1

private theorem ec23643_7481_1_161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_7481_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_49 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_151 e).2.1

private theorem ec23643_7481_1_182 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_7481_1_177)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec23643_7481_1_177)) ec23643_7481_1_177) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec23643_7481_1_177

private theorem ec23643_7481_1_184 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_7481_1_177) :=
  ec23643_7481_1_182.1

private theorem ec23643_7481_1_185 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec23643_7481_1_177)) ec23643_7481_1_177 :=
  ec23643_7481_1_182.2

private theorem ec23643_7481_1_220 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_7481_1_213 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_7481_1_213 e))) (ec23643_7481_1_213 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec23643_7481_1_213 e)

private theorem ec23643_7481_1_222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_7481_1_213 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_220 e).1

private theorem ec23643_7481_1_245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_7481_1_235 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_7481_1_235 e))) (ec23643_7481_1_235 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec23643_7481_1_235 e)

private theorem ec23643_7481_1_246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_7481_1_237 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_7481_1_237 e))) (ec23643_7481_1_237 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec23643_7481_1_237 e)

private theorem ec23643_7481_1_249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec23643_7481_1_213 e)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec23643_7481_1_213 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec23643_7481_1_213 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_40 (nat_lit 2) (ec23643_7481_1_213 e)

private theorem ec23643_7481_1_258 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec23643_7481_1_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec23643_7481_1_50)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec23643_7481_1_177 ec23643_7481_1_50 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))

private theorem ec23643_7481_1_263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_206 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_206 e) ec23643_7481_1_25)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_206 e) ec23643_7481_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_7481_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_206 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_206 e) → @LE.le Real Real.instLE (ec23643_7481_1_206 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_206 e) ec23643_7481_1_25) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec23643_7481_1_206 e) ec23643_7481_1_25 ((by decide +kernel))).2

private theorem ec23643_7481_1_281 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268 ec23643_7481_1_32 ec23643_7481_1_268 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268

private theorem ec23643_7481_1_282 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268

private theorem ec23643_7481_1_283 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_32 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268

private theorem ec23643_7481_1_285 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_7481_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_7481_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec23643_7481_1_280

private theorem ec23643_7481_1_287 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_7481_1_280 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_7481_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec23643_7481_1_280

private theorem ec23643_7481_1_301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_274 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_274 e) ec23643_7481_1_31)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_274 e) ec23643_7481_1_31)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_7481_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_274 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_274 e) → @LE.le Real Real.instLE (ec23643_7481_1_274 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_274 e) ec23643_7481_1_31) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec23643_7481_1_274 e) ec23643_7481_1_31 ((by decide +kernel))).2

private theorem ec23643_7481_1_308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_49 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_7481_1_183 (ec23643_7481_1_49 e) ec23643_7481_1_184 (ec23643_7481_1_18 e ec_h0)

private theorem ec23643_7481_1_309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_7481_1_183) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_49 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec23643_7481_1_183 (ec23643_7481_1_49 e) (ec23643_7481_1_18 e ec_h0) ec23643_7481_1_184

private theorem ec23643_7481_1_336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec23643_7481_1_50 (ec23643_7481_1_299 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_7481_1_50 (ec23643_7481_1_299 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec23643_7481_1_50 (ec23643_7481_1_299 e)

private theorem ec23643_7481_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_65 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e)

private theorem ec23643_7481_1_357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e)

private theorem ec23643_7481_1_358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_65 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e)

private theorem ec23643_7481_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e) ec23643_7481_1_65 (ec23643_7481_1_333 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e)

private theorem ec23643_7481_1_360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_7481_1_353 e)

private theorem ec23643_7481_1_364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_7481_1_49 e) ec23643_7481_1_25) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec23643_7481_1_151 e).1 (ec23643_7481_1_308 e ec_h0)

private theorem ec23643_7481_1_374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_219 e) ec23643_7481_1_197) (ec23643_7481_1_219 e) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec23643_7481_1_219 e) ec23643_7481_1_197 Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec23643_7481_1_171 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 4)))

private theorem ec23643_7481_1_384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_314 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_239 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_314 e) → @LT.lt Real Real.instLT (ec23643_7481_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_7481_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_239 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_7481_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec23643_7481_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_314 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_239 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_314 e) → @LE.le Real Real.instLE (ec23643_7481_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_7481_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_239 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_7481_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec23643_7481_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_314 e) → @LE.le Real Real.instLE (ec23643_7481_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_239 e) → @LE.le Real Real.instLE (ec23643_7481_1_239 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_314 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_239 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_314 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_239 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)

private theorem ec23643_7481_1_404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_33 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e)

private theorem ec23643_7481_1_405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_33 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e)

private theorem ec23643_7481_1_407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e) ec23643_7481_1_33 (ec23643_7481_1_388 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e)

private theorem ec23643_7481_1_418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) ec23643_7481_1_27 (ec23643_7481_1_400 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e)

private theorem ec23643_7481_1_420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_27 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e)

private theorem ec23643_7481_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_27 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e)

private theorem ec23643_7481_1_426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_97 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e)

private theorem ec23643_7481_1_427 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) ec23643_7481_1_97 (ec23643_7481_1_397 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e)

private theorem ec23643_7481_1_428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_97 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e)

private theorem ec23643_7481_1_429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 10640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 10640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e)

private theorem ec23643_7481_1_431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_424 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_424 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_424 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_7481_1_424 e)

private theorem ec23643_7481_1_432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_424 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_424 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_7481_1_424 e)

private theorem ec23643_7481_1_433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_424 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_424 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_7481_1_424 e)

private theorem ec23643_7481_1_434 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_424 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_424 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_424 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_7481_1_424 e)

private theorem ec23643_7481_1_435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_424 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_424 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_424 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_7481_1_424 e)

private theorem ec23643_7481_1_436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_424 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_424 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_7481_1_424 e)

private theorem ec23643_7481_1_454 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_338 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_348 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_338 e) → @LT.lt Real Real.instLT (ec23643_7481_1_348 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_7481_1_338 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_348 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_7481_1_338 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec23643_7481_1_348 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_338 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_348 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_338 e) → @LE.le Real Real.instLE (ec23643_7481_1_348 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_7481_1_338 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_348 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_7481_1_338 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec23643_7481_1_348 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_338 e) → @LE.le Real Real.instLE (ec23643_7481_1_338 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_348 e) → @LE.le Real Real.instLE (ec23643_7481_1_348 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_338 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_348 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_338 e) (ec23643_7481_1_348 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_338 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_348 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec23643_7481_1_338 e) (ec23643_7481_1_348 e)

private theorem ec23643_7481_1_456 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268 ec23643_7481_1_16 ec23643_7481_1_117 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268 ec23643_7481_1_16 ec23643_7481_1_188 ec23643_7481_1_117 ec23643_7481_1_281

private theorem ec23643_7481_1_457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec23643_7481_1_299 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 3) (ec23643_7481_1_208 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec23643_7481_1_299 e) (ec23643_7481_1_208 e) Bool.false (nat_lit 3) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec23643_7481_1_208 e) ec23643_7481_1_176 Bool.false (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 3)))

private theorem ec23643_7481_1_468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_398 e) ec23643_7481_1_198) (ec23643_7481_1_398 e) Bool.false (nat_lit 1) (nat_lit 2) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec23643_7481_1_398 e) ec23643_7481_1_198 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec23643_7481_1_179 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2)))

private theorem ec23643_7481_1_469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e)

private theorem ec23643_7481_1_470 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_54 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e)

private theorem ec23643_7481_1_471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_54 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e)

private theorem ec23643_7481_1_472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_247 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_447 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_247 e) → @LT.lt Real Real.instLT (ec23643_7481_1_447 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_7481_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_447 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec23643_7481_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec23643_7481_1_447 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_247 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_447 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_247 e) → @LE.le Real Real.instLE (ec23643_7481_1_447 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_7481_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_447 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec23643_7481_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec23643_7481_1_447 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_247 e) → @LE.le Real Real.instLE (ec23643_7481_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_7481_1_447 e) → @LE.le Real Real.instLE (ec23643_7481_1_447 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_447 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_7481_1_447 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)

private theorem ec23643_7481_1_473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e) ec23643_7481_1_54 (ec23643_7481_1_463 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e)

private theorem ec23643_7481_1_475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_474 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_7481_1_474 e)

private theorem ec23643_7481_1_476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_474 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_474 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_474 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_7481_1_474 e)

private theorem ec23643_7481_1_502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e) ec23643_7481_1_38 (ec23643_7481_1_218 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_357 e ec23643_7481_1_38 (ec23643_7481_1_227 e) (ec23643_7481_1_218 e) (ec23643_7481_1_359 e)

private theorem ec23643_7481_1_524 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_138 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e)

private theorem ec23643_7481_1_525 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 166000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 166000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 166000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e)

private theorem ec23643_7481_1_528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) ec23643_7481_1_139 (ec23643_7481_1_508 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e)

private theorem ec23643_7481_1_529 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_138 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e)

private theorem ec23643_7481_1_530 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e)

private theorem ec23643_7481_1_531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 166000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 166000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 166000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_139 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e)

private theorem ec23643_7481_1_532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) ec23643_7481_1_138 (ec23643_7481_1_506 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e)

private theorem ec23643_7481_1_533 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 166000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 166000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 166000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_139 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e)

private theorem ec23643_7481_1_534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_527 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_527 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_7481_1_527 e)

private theorem ec23643_7481_1_535 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_527 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_527 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_7481_1_527 e)

private theorem ec23643_7481_1_536 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_7481_1_526 e)

private theorem ec23643_7481_1_537 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_7481_1_526 e)

private theorem ec23643_7481_1_538 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_7481_1_526 e)

private theorem ec23643_7481_1_539 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_7481_1_526 e)

private theorem ec23643_7481_1_540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_7481_1_526 e)

private theorem ec23643_7481_1_541 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_527 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_527 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_7481_1_527 e)

private theorem ec23643_7481_1_542 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_527 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_527 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_7481_1_527 e)

private theorem ec23643_7481_1_543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_526 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_7481_1_526 e)

private theorem ec23643_7481_1_544 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_7481_1_526 e)

private theorem ec23643_7481_1_545 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_7481_1_527 e)

private theorem ec23643_7481_1_546 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_7481_1_527 e)

private theorem ec23643_7481_1_552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_29 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e)

private theorem ec23643_7481_1_553 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_29 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e)

private theorem ec23643_7481_1_554 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e) ec23643_7481_1_29 (ec23643_7481_1_548 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e)

private theorem ec23643_7481_1_561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e) ec23643_7481_1_6 (ec23643_7481_1_248 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e) ec23643_7481_1_6 (ec23643_7481_1_299 e) (ec23643_7481_1_248 e) (ec23643_7481_1_407 e)

private theorem ec23643_7481_1_562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e) ec23643_7481_1_4 ec23643_7481_1_111 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_357 e ec23643_7481_1_4 (ec23643_7481_1_70 e) ec23643_7481_1_111 (ec23643_7481_1_502 e)

private theorem ec23643_7481_1_563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) ec23643_7481_1_12 (ec23643_7481_1_256 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) ec23643_7481_1_12 (ec23643_7481_1_320 e) (ec23643_7481_1_256 e) (ec23643_7481_1_418 e)

private theorem ec23643_7481_1_564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) ec23643_7481_1_64 ec23643_7481_1_316 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_429 e ec23643_7481_1_64 (ec23643_7481_1_227 e) ec23643_7481_1_316 (ec23643_7481_1_427 e)

private theorem ec23643_7481_1_576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e) ec23643_7481_1_29 (ec23643_7481_1_378 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_469 e ec23643_7481_1_29 (ec23643_7481_1_299 e) (ec23643_7481_1_378 e) (ec23643_7481_1_473 e)

private theorem ec23643_7481_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) ec23643_7481_1_39 ec23643_7481_1_221 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_429 e ec23643_7481_1_39 ec23643_7481_1_188 ec23643_7481_1_221 (ec23643_7481_1_564 e)

private theorem ec23643_7481_1_583 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) ec23643_7481_1_2 ec23643_7481_1_106 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_429 e ec23643_7481_1_2 ec23643_7481_1_78 ec23643_7481_1_106 (ec23643_7481_1_577 e)

private theorem ec23643_7481_1_586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) ec23643_7481_1_132 (ec23643_7481_1_486 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_525 e ec23643_7481_1_132 (ec23643_7481_1_223 e) (ec23643_7481_1_486 e) (ec23643_7481_1_528 e)

private theorem ec23643_7481_1_587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) ec23643_7481_1_127 (ec23643_7481_1_487 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_530 e ec23643_7481_1_127 (ec23643_7481_1_231 e) (ec23643_7481_1_487 e) (ec23643_7481_1_532 e)

private theorem ec23643_7481_1_589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e) ec23643_7481_1_15 (ec23643_7481_1_361 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_469 e ec23643_7481_1_15 ec23643_7481_1_50 (ec23643_7481_1_361 e) (ec23643_7481_1_576 e)

private theorem ec23643_7481_1_590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e) ec23643_7481_1_15 (ec23643_7481_1_409 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e) ec23643_7481_1_15 (ec23643_7481_1_448 e) (ec23643_7481_1_409 e) (ec23643_7481_1_554 e)

private theorem ec23643_7481_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e)) ec23643_7481_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_97 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_426 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640)) (ec23643_7481_1_583 e)

private theorem ec23643_7481_1_600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) ec23643_7481_1_108 (ec23643_7481_1_446 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_530 e ec23643_7481_1_108 (ec23643_7481_1_223 e) (ec23643_7481_1_446 e) (ec23643_7481_1_587 e)

private theorem ec23643_7481_1_601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) ec23643_7481_1_103 (ec23643_7481_1_451 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_525 e ec23643_7481_1_103 ec23643_7481_1_177 (ec23643_7481_1_451 e) (ec23643_7481_1_586 e)

private theorem ec23643_7481_1_608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) ec23643_7481_1_89 (ec23643_7481_1_390 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_530 e ec23643_7481_1_89 ec23643_7481_1_177 (ec23643_7481_1_390 e) (ec23643_7481_1_600 e)

private theorem ec23643_7481_1_609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) ec23643_7481_1_88 (ec23643_7481_1_392 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_525 e ec23643_7481_1_88 (ec23643_7481_1_227 e) (ec23643_7481_1_392 e) (ec23643_7481_1_601 e)

private theorem ec23643_7481_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) ec23643_7481_1_56 (ec23643_7481_1_315 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_530 e ec23643_7481_1_56 ec23643_7481_1_199 (ec23643_7481_1_315 e) (ec23643_7481_1_608 e)

private theorem ec23643_7481_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) ec23643_7481_1_57 (ec23643_7481_1_317 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_525 e ec23643_7481_1_57 ec23643_7481_1_199 (ec23643_7481_1_317 e) (ec23643_7481_1_609 e)

private theorem ec23643_7481_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_306 (ec23643_7481_1_621 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)

private theorem ec23643_7481_1_624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 239934955492332774293504200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 239934955492332774293504200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)

private theorem ec23643_7481_1_625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 239934955492332774293504200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 239934955492332774293504200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)

private theorem ec23643_7481_1_626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 239934955492332774293504200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 239934955492332774293504200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 239934955492332774293504200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)

private theorem ec23643_7481_1_627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_630 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_632 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec23643_7481_1_623 e)

private theorem ec23643_7481_1_637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) ec23643_7481_1_34 ec23643_7481_1_272 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_530 e ec23643_7481_1_34 (ec23643_7481_1_70 e) ec23643_7481_1_272 (ec23643_7481_1_616 e)

private theorem ec23643_7481_1_638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e)) (ec23643_7481_1_70 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_138 ec23643_7481_1_34) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_524 e ec23643_7481_1_34 (ec23643_7481_1_70 e) ec23643_7481_1_272 (ec23643_7481_1_616 e)

private theorem ec23643_7481_1_639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e)) (ec23643_7481_1_70 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_139 ec23643_7481_1_28) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_533 e ec23643_7481_1_28 (ec23643_7481_1_70 e) ec23643_7481_1_270 (ec23643_7481_1_617 e)

private theorem ec23643_7481_1_640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) ec23643_7481_1_28 ec23643_7481_1_270 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_525 e ec23643_7481_1_28 (ec23643_7481_1_70 e) ec23643_7481_1_270 (ec23643_7481_1_617 e)

private theorem ec23643_7481_1_642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) ec23643_7481_1_50 ec23643_7481_1_319 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_7481_1_50) (Nat.mul n ec23643_7481_1_319) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_631 e ec23643_7481_1_50 ec23643_7481_1_319

private theorem ec23643_7481_1_643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) ec23643_7481_1_7 ec23643_7481_1_115 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_530 e ec23643_7481_1_7 ec23643_7481_1_188 ec23643_7481_1_115 (ec23643_7481_1_637 e)

private theorem ec23643_7481_1_644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) ec23643_7481_1_20 ec23643_7481_1_109 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_525 e ec23643_7481_1_20 ec23643_7481_1_188 ec23643_7481_1_109 (ec23643_7481_1_640 e)

private theorem ec23643_7481_1_645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e)) ec23643_7481_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_138 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_524 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 145600)) (ec23643_7481_1_643 e)

private theorem ec23643_7481_1_646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e)) ec23643_7481_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_139 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_533 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 166000)) (ec23643_7481_1_644 e)

private theorem ec23643_7481_1_647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_314 e) (ec23643_7481_1_239 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_384 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 20) ec23643_7481_1_27 (ec23643_7481_1_400 e) (Nat.add ec23643_7481_1_85 ec23643_7481_1_170) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_320 e) (nat_lit 0) (ec23643_7481_1_45 ec23643_7481_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_7481_1_417 e)) (ec23643_7481_1_421 e ec23643_7481_1_12 (ec23643_7481_1_320 e) (ec23643_7481_1_256 e) (ec23643_7481_1_418 e)) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_7481_1_417 e) ec23643_7481_1_85 ec23643_7481_1_170 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_7481_1_417 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_219 e) (nat_lit 0) ec23643_7481_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_7481_1_417 e)) (ec23643_7481_1_420 e (nat_lit 1) (ec23643_7481_1_219 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec23643_7481_1_563 e)) (ec23643_7481_1_222 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_7481_1_417 e) (ec23643_7481_1_219 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_320 e)) ec23643_7481_1_51 ec23643_7481_1_102 (ec23643_7481_1_421 e (nat_lit 1) (ec23643_7481_1_219 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec23643_7481_1_563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_7481_1_417 e) (ec23643_7481_1_320 e) ec23643_7481_1_86 (nat_lit 4) (ec23643_7481_1_420 e ec23643_7481_1_12 (ec23643_7481_1_320 e) (ec23643_7481_1_256 e) (ec23643_7481_1_418 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec23643_7481_1_320 e) (ec23643_7481_1_219 e) Bool.false (nat_lit 1) (nat_lit 3) (ec23643_7481_1_374 e))))) (ec23643_7481_1_245 e).1

private theorem ec23643_7481_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_298 (ec23643_7481_1_620 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_298 ec23643_7481_1_21 (ec23643_7481_1_620 e) (ec23643_7481_1_622 e)

private theorem ec23643_7481_1_650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_348 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec23643_7481_1_54 (ec23643_7481_1_463 e) (Nat.add ec23643_7481_1_135 ec23643_7481_1_302) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_348 e) (nat_lit 0) (ec23643_7481_1_71 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_7481_1_474 e)) (ec23643_7481_1_471 e (nat_lit 1) (ec23643_7481_1_348 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_7481_1_589 e)) (nat_lit 0) ((by decide +kernel)) (ec23643_7481_1_476 e ec23643_7481_1_135 ec23643_7481_1_302 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_7481_1_474 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_7481_1_50 (nat_lit 0) ec23643_7481_1_116 (ec23643_7481_1_475 e) (ec23643_7481_1_470 e ec23643_7481_1_15 ec23643_7481_1_50 (ec23643_7481_1_361 e) (ec23643_7481_1_576 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841) (ec23643_7481_1_476 e ec23643_7481_1_136 ec23643_7481_1_267 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_7481_1_474 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_299 e) (nat_lit 0) ec23643_7481_1_128 (ec23643_7481_1_475 e) (ec23643_7481_1_470 e ec23643_7481_1_29 (ec23643_7481_1_299 e) (ec23643_7481_1_378 e) (ec23643_7481_1_473 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 16) ec23643_7481_1_33 (ec23643_7481_1_388 e) (Nat.add ec23643_7481_1_122 ec23643_7481_1_169) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_299 e) (nat_lit 0) (ec23643_7481_1_47 ec23643_7481_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_7481_1_403 e)) (ec23643_7481_1_404 e ec23643_7481_1_6 (ec23643_7481_1_299 e) (ec23643_7481_1_248 e) (ec23643_7481_1_407 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_7481_1_403 e) ec23643_7481_1_122 ec23643_7481_1_169 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_7481_1_403 e) ec23643_7481_1_92 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_7481_1_403 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_208 e) (nat_lit 0) ec23643_7481_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_7481_1_403 e)) (ec23643_7481_1_405 e (nat_lit 1) (ec23643_7481_1_208 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec23643_7481_1_561 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec23643_7481_1_49 e) ec23643_7481_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 1))).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_7481_1_403 e) (ec23643_7481_1_225 e) (ec23643_7481_1_299 e) ec23643_7481_1_95 ec23643_7481_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec23643_7481_1_403 e) (ec23643_7481_1_208 e) ec23643_7481_1_52 (nat_lit 3) (ec23643_7481_1_404 e (nat_lit 1) (ec23643_7481_1_208 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec23643_7481_1_561 e))) (ec23643_7481_1_405 e ec23643_7481_1_6 (ec23643_7481_1_299 e) (ec23643_7481_1_248 e) (ec23643_7481_1_407 e)) (ec23643_7481_1_457 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_7481_1_474 e) (ec23643_7481_1_335 e) (ec23643_7481_1_348 e) ec23643_7481_1_229 ec23643_7481_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec23643_7481_1_474 e) ec23643_7481_1_50 (ec23643_7481_1_299 e) ec23643_7481_1_107 ec23643_7481_1_123 (ec23643_7481_1_471 e ec23643_7481_1_15 ec23643_7481_1_50 (ec23643_7481_1_361 e) (ec23643_7481_1_576 e)) (ec23643_7481_1_471 e ec23643_7481_1_29 (ec23643_7481_1_299 e) (ec23643_7481_1_378 e) (ec23643_7481_1_473 e))) (ec23643_7481_1_470 e (nat_lit 1) (ec23643_7481_1_348 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_7481_1_589 e)) (ec23643_7481_1_336 e))))

private theorem ec23643_7481_1_651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_7481_1_247 e) (ec23643_7481_1_447 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_7481_1_472 e).1 (ec23643_7481_1_246 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec23643_7481_1_29 (ec23643_7481_1_548 e) (Nat.add ec23643_7481_1_83 ec23643_7481_1_181) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_448 e) (nat_lit 0) (ec23643_7481_1_42 ec23643_7481_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_7481_1_551 e)) (ec23643_7481_1_553 e ec23643_7481_1_15 (ec23643_7481_1_448 e) (ec23643_7481_1_409 e) (ec23643_7481_1_554 e)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_7481_1_551 e) ec23643_7481_1_83 ec23643_7481_1_181 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec23643_7481_1_551 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_398 e) (nat_lit 0) ec23643_7481_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_7481_1_551 e)) (ec23643_7481_1_552 e (nat_lit 1) (ec23643_7481_1_398 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_7481_1_590 e)) (ec23643_7481_1_647 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_7481_1_551 e) (ec23643_7481_1_398 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_7481_1_448 e)) ec23643_7481_1_59 ec23643_7481_1_118 (ec23643_7481_1_553 e (nat_lit 1) (ec23643_7481_1_398 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_7481_1_590 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_7481_1_551 e) (ec23643_7481_1_448 e) ec23643_7481_1_91 (nat_lit 2) (ec23643_7481_1_552 e ec23643_7481_1_15 (ec23643_7481_1_448 e) (ec23643_7481_1_409 e) (ec23643_7481_1_554 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec23643_7481_1_448 e) (ec23643_7481_1_398 e) Bool.false (nat_lit 1) (nat_lit 1) (ec23643_7481_1_468 e)))))

private theorem ec23643_7481_1_652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_290) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_290 (ec23643_7481_1_213 e) (ec23643_7481_1_619 e) (ec23643_7481_1_649 e)

private theorem ec23643_7481_1_653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_290 (ec23643_7481_1_619 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_290 (ec23643_7481_1_213 e) (ec23643_7481_1_619 e) (ec23643_7481_1_649 e)

private theorem ec23643_7481_1_654 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_236 e) ec23643_7481_1_422 → @Eq Real (ec23643_7481_1_236 e) (ec23643_7481_1_213 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_438 ec23643_7481_1_422) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (ec23643_7481_1_213 e) (ec23643_7481_1_236 e) ec23643_7481_1_438 ec23643_7481_1_422 (ec23643_7481_1_626 e ec23643_7481_1_290 (ec23643_7481_1_213 e) (ec23643_7481_1_619 e) (ec23643_7481_1_649 e))

private theorem ec23643_7481_1_655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_7481_1_261 (ec23643_7481_1_227 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 10640) ec23643_7481_1_97 (ec23643_7481_1_397 e) (Nat.add ec23643_7481_1_318 ec23643_7481_1_303) ec23643_7481_1_261 (ec23643_7481_1_227 e) (Nat.add ec23643_7481_1_133 ec23643_7481_1_157) (ec23643_7481_1_100 ec23643_7481_1_64) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_7481_1_424 e) ec23643_7481_1_78 ec23643_7481_1_217 ec23643_7481_1_133 ec23643_7481_1_157 (ec23643_7481_1_426 e ec23643_7481_1_2 ec23643_7481_1_78 ec23643_7481_1_106 (ec23643_7481_1_577 e)) (ec23643_7481_1_433 e ec23643_7481_1_188 ec23643_7481_1_142 (nat_lit 64) (ec23643_7481_1_426 e ec23643_7481_1_39 ec23643_7481_1_188 ec23643_7481_1_221 (ec23643_7481_1_564 e)))) (ec23643_7481_1_428 e ec23643_7481_1_64 (ec23643_7481_1_227 e) ec23643_7481_1_316 (ec23643_7481_1_427 e)) (nat_lit 9) ((by decide +kernel)) (ec23643_7481_1_431 e ec23643_7481_1_318 ec23643_7481_1_303 Bool.true Bool.true (ec23643_7481_1_431 e ec23643_7481_1_162 ec23643_7481_1_264 Bool.false Bool.true (ec23643_7481_1_432 e ec23643_7481_1_140 Bool.false (nat_lit 9) (ec23643_7481_1_434 e ec23643_7481_1_78 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_7481_1_124 (nat_lit 0) (ec23643_7481_1_428 e ec23643_7481_1_2 ec23643_7481_1_78 ec23643_7481_1_106 (ec23643_7481_1_577 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec23643_7481_1_424 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec23643_7481_1_78 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec23643_7481_1_432 e ec23643_7481_1_257 Bool.true (nat_lit 63) (ec23643_7481_1_435 e ec23643_7481_1_203 ec23643_7481_1_74 ec23643_7481_1_152 ec23643_7481_1_134 (ec23643_7481_1_436 e ec23643_7481_1_188 ec23643_7481_1_141 (nat_lit 10) (ec23643_7481_1_428 e ec23643_7481_1_39 ec23643_7481_1_188 ec23643_7481_1_221 (ec23643_7481_1_564 e))) (ec23643_7481_1_433 e ec23643_7481_1_50 ec23643_7481_1_119 (nat_lit 7) (ec23643_7481_1_591 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec23643_7481_1_32 ec23643_7481_1_268 (Nat.add ec23643_7481_1_104 ec23643_7481_1_87) ec23643_7481_1_203 ec23643_7481_1_74 (Nat.mul (nat_lit 10) ec23643_7481_1_93) (Nat.mul (nat_lit 7) ec23643_7481_1_63) (ec23643_7481_1_287 ec23643_7481_1_188 ec23643_7481_1_93 (nat_lit 10) (ec23643_7481_1_282 ec23643_7481_1_16 ec23643_7481_1_188 ec23643_7481_1_117 ec23643_7481_1_281)) (ec23643_7481_1_285 ec23643_7481_1_50 ec23643_7481_1_63 (nat_lit 7) (ec23643_7481_1_283 (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec23643_7481_1_456)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec23643_7481_1_280 ec23643_7481_1_215 ec23643_7481_1_67 ec23643_7481_1_104 ec23643_7481_1_87 (ec23643_7481_1_285 ec23643_7481_1_188 ec23643_7481_1_96 (nat_lit 100) (ec23643_7481_1_283 ec23643_7481_1_16 ec23643_7481_1_188 ec23643_7481_1_117 ec23643_7481_1_281)) (ec23643_7481_1_287 ec23643_7481_1_50 ec23643_7481_1_61 (nat_lit 70) (ec23643_7481_1_282 (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec23643_7481_1_456)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))))) (ec23643_7481_1_431 e ec23643_7481_1_265 ec23643_7481_1_144 Bool.false Bool.true (ec23643_7481_1_432 e ec23643_7481_1_259 Bool.false (nat_lit 9) (ec23643_7481_1_434 e ec23643_7481_1_69 (ec23643_7481_1_227 e) ec23643_7481_1_131 ec23643_7481_1_154 (ec23643_7481_1_436 e ec23643_7481_1_50 ec23643_7481_1_105 (nat_lit 200) (ec23643_7481_1_428 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10640)) (ec23643_7481_1_583 e))) (ec23643_7481_1_426 e ec23643_7481_1_64 (ec23643_7481_1_227 e) ec23643_7481_1_316 (ec23643_7481_1_427 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 812) ec23643_7481_1_65 (ec23643_7481_1_333 e) (Nat.add ec23643_7481_1_234 ec23643_7481_1_238) ec23643_7481_1_69 (ec23643_7481_1_227 e) (Nat.mul (nat_lit 200) ec23643_7481_1_84) (ec23643_7481_1_68 ec23643_7481_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec23643_7481_1_353 e) ec23643_7481_1_50 ec23643_7481_1_84 (nat_lit 200) (ec23643_7481_1_358 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec23643_7481_1_562 e))) (ec23643_7481_1_355 e ec23643_7481_1_38 (ec23643_7481_1_227 e) (ec23643_7481_1_218 e) (ec23643_7481_1_359 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec23643_7481_1_353 e) ec23643_7481_1_234 ec23643_7481_1_238 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec23643_7481_1_353 e) ec23643_7481_1_205 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_7481_1_353 e) ec23643_7481_1_72 (ec23643_7481_1_70 e) ec23643_7481_1_114 ec23643_7481_1_113 (ec23643_7481_1_360 e ec23643_7481_1_50 ec23643_7481_1_90 (nat_lit 100) (ec23643_7481_1_355 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec23643_7481_1_562 e))) (ec23643_7481_1_358 e ec23643_7481_1_4 (ec23643_7481_1_70 e) ec23643_7481_1_111 (ec23643_7481_1_502 e)) (ec23643_7481_1_80 ec23643_7481_1_199 (ec23643_7481_1_70 e) (ec23643_7481_1_80 ec23643_7481_1_177 ec23643_7481_1_199 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec23643_7481_1_177 ec23643_7481_1_72 ec23643_7481_1_258) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec23643_7481_1_199 ec23643_7481_1_177 ec23643_7481_1_185)) (ec23643_7481_1_309 e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec23643_7481_1_353 e) (ec23643_7481_1_99 e) (ec23643_7481_1_227 e) ec23643_7481_1_130 ec23643_7481_1_126 (ec23643_7481_1_360 e (ec23643_7481_1_70 e) ec23643_7481_1_110 (nat_lit 2) (ec23643_7481_1_355 e ec23643_7481_1_4 (ec23643_7481_1_70 e) ec23643_7481_1_111 (ec23643_7481_1_502 e))) (ec23643_7481_1_358 e ec23643_7481_1_38 (ec23643_7481_1_227 e) (ec23643_7481_1_218 e) (ec23643_7481_1_359 e)) (ec23643_7481_1_160 e)))))) (ec23643_7481_1_432 e ec23643_7481_1_125 Bool.true (nat_lit 1551) (ec23643_7481_1_435 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_7481_1_50 (nat_lit 0) ec23643_7481_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_7481_1_424 e)) (ec23643_7481_1_591 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec23643_7481_1_656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_7481_1_208 e) ec23643_7481_1_75 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_7481_1_208 e) ec23643_7481_1_75) (ec23643_7481_1_227 e) ec23643_7481_1_261 (ec23643_7481_1_40 (nat_lit 64) (ec23643_7481_1_208 e) ec23643_7481_1_50 ((ec23643_7481_1_150 e).1 (ec23643_7481_1_308 e ec_h0))) (ec23643_7481_1_655 e ec_h0)

private theorem ec23643_7481_1_657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_7481_1_75 (ec23643_7481_1_208 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec23643_7481_1_208 e) ec23643_7481_1_75 (ec23643_7481_1_656 e ec_h0)

private theorem ec23643_7481_1_658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) ec23643_7481_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_286) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_286 ec23643_7481_1_22 (ec23643_7481_1_618 e) (ec23643_7481_1_653 e)

private theorem ec23643_7481_1_659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_286) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_286 ec23643_7481_1_22 (ec23643_7481_1_618 e) (ec23643_7481_1_653 e)

private theorem ec23643_7481_1_660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_286 (ec23643_7481_1_618 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_286 ec23643_7481_1_22 (ec23643_7481_1_618 e) (ec23643_7481_1_653 e)

private theorem ec23643_7481_1_661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) (Nat.add ec23643_7481_1_294 ec23643_7481_1_352) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_546 e ec23643_7481_1_294 ec23643_7481_1_352 Bool.false Bool.true (ec23643_7481_1_545 e ec23643_7481_1_284 Bool.false (nat_lit 399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec23643_7481_1_527 e) ec23643_7481_1_199 (ec23643_7481_1_70 e) ec23643_7481_1_210 ec23643_7481_1_194 (ec23643_7481_1_531 e ec23643_7481_1_57 ec23643_7481_1_199 (ec23643_7481_1_317 e) (ec23643_7481_1_609 e)) (ec23643_7481_1_639 e) (ec23643_7481_1_309 e ec_h0))) (ec23643_7481_1_546 e ec23643_7481_1_196 ec23643_7481_1_276 Bool.true Bool.true (ec23643_7481_1_545 e ec23643_7481_1_172 Bool.true (nat_lit 39929) (ec23643_7481_1_541 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_7481_1_50 (nat_lit 0) ec23643_7481_1_153 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_7481_1_527 e)) (ec23643_7481_1_646 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec23643_7481_1_541 e ec23643_7481_1_215 ec23643_7481_1_67 ec23643_7481_1_186 ec23643_7481_1_168 (ec23643_7481_1_535 e ec23643_7481_1_188 ec23643_7481_1_166 (nat_lit 100) (ec23643_7481_1_531 e ec23643_7481_1_20 ec23643_7481_1_188 ec23643_7481_1_109 (ec23643_7481_1_640 e))) (ec23643_7481_1_534 e ec23643_7481_1_50 ec23643_7481_1_153 (nat_lit 70) (ec23643_7481_1_646 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))

private theorem ec23643_7481_1_662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) ec23643_7481_1_550 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) (Nat.add ec23643_7481_1_445 ec23643_7481_1_550) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_546 e ec23643_7481_1_445 ec23643_7481_1_550 Bool.true Bool.false (ec23643_7481_1_661 e ec_h0)

private theorem ec23643_7481_1_663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) (Nat.add ec23643_7481_1_442 ec23643_7481_1_443) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_546 e ec23643_7481_1_442 ec23643_7481_1_443 Bool.false Bool.false (ec23643_7481_1_546 e ec23643_7481_1_325 ec23643_7481_1_300 Bool.false Bool.false (ec23643_7481_1_545 e ec23643_7481_1_305 Bool.false (nat_lit 399) (ec23643_7481_1_542 e ec23643_7481_1_177 ec23643_7481_1_199 ec23643_7481_1_240 ec23643_7481_1_209 (ec23643_7481_1_531 e ec23643_7481_1_103 ec23643_7481_1_177 (ec23643_7481_1_451 e) (ec23643_7481_1_586 e)) (ec23643_7481_1_533 e ec23643_7481_1_57 ec23643_7481_1_199 (ec23643_7481_1_317 e) (ec23643_7481_1_609 e)) ec23643_7481_1_185)) (ec23643_7481_1_545 e ec23643_7481_1_291 Bool.false (nat_lit 399) (ec23643_7481_1_542 e ec23643_7481_1_72 ec23643_7481_1_177 ec23643_7481_1_164 ec23643_7481_1_242 (ec23643_7481_1_535 e ec23643_7481_1_50 ec23643_7481_1_156 (nat_lit 100) (ec23643_7481_1_531 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 166000)) (ec23643_7481_1_644 e))) (ec23643_7481_1_533 e ec23643_7481_1_103 ec23643_7481_1_177 (ec23643_7481_1_451 e) (ec23643_7481_1_586 e)) ec23643_7481_1_258))) (ec23643_7481_1_546 e ec23643_7481_1_311 ec23643_7481_1_337 Bool.false Bool.false (ec23643_7481_1_545 e ec23643_7481_1_295 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_7481_1_527 e) (ec23643_7481_1_227 e) (ec23643_7481_1_99 e) ec23643_7481_1_230 ec23643_7481_1_207 (ec23643_7481_1_531 e ec23643_7481_1_88 (ec23643_7481_1_227 e) (ec23643_7481_1_392 e) (ec23643_7481_1_601 e)) (ec23643_7481_1_534 e (ec23643_7481_1_70 e) ec23643_7481_1_194 (nat_lit 2) (ec23643_7481_1_639 e)) (ec23643_7481_1_160 e))) (ec23643_7481_1_545 e ec23643_7481_1_321 Bool.false (nat_lit 49) (ec23643_7481_1_542 e (ec23643_7481_1_101 e) (ec23643_7481_1_223 e) ec23643_7481_1_216 ec23643_7481_1_250 (ec23643_7481_1_535 e (ec23643_7481_1_70 e) ec23643_7481_1_192 (nat_lit 10) (ec23643_7481_1_531 e ec23643_7481_1_28 (ec23643_7481_1_70 e) ec23643_7481_1_270 (ec23643_7481_1_617 e))) (ec23643_7481_1_533 e ec23643_7481_1_132 (ec23643_7481_1_223 e) (ec23643_7481_1_486 e) (ec23643_7481_1_528 e)) (ec23643_7481_1_161 e))))

private theorem ec23643_7481_1_664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_206 e))) (Nat.mul (nat_lit 4) ec23643_7481_1_383) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (Nat.add (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec23643_7481_1_383) ec23643_7481_1_437)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) s → @LE.le Real Real.instLE (ec23643_7481_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_206 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) (ec23643_7481_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_206 e)) ec23643_7481_1_437 (Nat.mul (nat_lit 4) ec23643_7481_1_383) (ec23643_7481_1_652 e)

private theorem ec23643_7481_1_665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_279) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_279 (ec23643_7481_1_236 e) (ec23643_7481_1_615 e) (ec23643_7481_1_660 e)

private theorem ec23643_7481_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_279 (ec23643_7481_1_615 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_279 (ec23643_7481_1_236 e) (ec23643_7481_1_615 e) (ec23643_7481_1_660 e)

private theorem ec23643_7481_1_667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_236 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_279) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_279 (ec23643_7481_1_236 e) (ec23643_7481_1_615 e) (ec23643_7481_1_660 e)

private theorem ec23643_7481_1_668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) (Nat.add ec23643_7481_1_370 ec23643_7481_1_419) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_536 e ec23643_7481_1_370 ec23643_7481_1_419 Bool.true Bool.true (ec23643_7481_1_536 e ec23643_7481_1_293 ec23643_7481_1_200 Bool.false Bool.true (ec23643_7481_1_544 e ec23643_7481_1_289 Bool.false (nat_lit 349) (ec23643_7481_1_539 e ec23643_7481_1_199 (ec23643_7481_1_70 e) ec23643_7481_1_212 ec23643_7481_1_191 (ec23643_7481_1_529 e ec23643_7481_1_56 ec23643_7481_1_199 (ec23643_7481_1_315 e) (ec23643_7481_1_608 e)) (ec23643_7481_1_638 e) (ec23643_7481_1_309 e ec_h0))) (ec23643_7481_1_544 e ec23643_7481_1_173 Bool.true (nat_lit 34929) (ec23643_7481_1_543 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_7481_1_50 (nat_lit 0) ec23643_7481_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_7481_1_526 e)) (ec23643_7481_1_645 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec23643_7481_1_536 e ec23643_7481_1_277 ec23643_7481_1_310 Bool.true Bool.false (ec23643_7481_1_543 e ec23643_7481_1_215 ec23643_7481_1_67 ec23643_7481_1_195 ec23643_7481_1_165 (ec23643_7481_1_540 e ec23643_7481_1_188 ec23643_7481_1_167 (nat_lit 100) (ec23643_7481_1_529 e ec23643_7481_1_7 ec23643_7481_1_188 ec23643_7481_1_115 (ec23643_7481_1_637 e))) (ec23643_7481_1_537 e ec23643_7481_1_50 ec23643_7481_1_155 (nat_lit 70) (ec23643_7481_1_645 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2) (ec23643_7481_1_544 e ec23643_7481_1_297 Bool.false (nat_lit 349) (ec23643_7481_1_538 e ec23643_7481_1_177 ec23643_7481_1_199 ec23643_7481_1_224 ec23643_7481_1_202 (ec23643_7481_1_529 e ec23643_7481_1_89 ec23643_7481_1_177 (ec23643_7481_1_390 e) (ec23643_7481_1_600 e)) (ec23643_7481_1_524 e ec23643_7481_1_56 ec23643_7481_1_199 (ec23643_7481_1_315 e) (ec23643_7481_1_608 e)) ec23643_7481_1_185)))

private theorem ec23643_7481_1_669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) ec23643_7481_1_558 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_526 e) (Nat.add ec23643_7481_1_492 ec23643_7481_1_558) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_536 e ec23643_7481_1_492 ec23643_7481_1_558 Bool.true Bool.false (ec23643_7481_1_668 e ec_h0)

private theorem ec23643_7481_1_670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_22) ec23643_7481_1_430 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_236 e) ec23643_7481_1_22)) (Nat.add ec23643_7481_1_423 ec23643_7481_1_430) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_636 e (ec23643_7481_1_236 e) ec23643_7481_1_22 ec23643_7481_1_423 ec23643_7481_1_430 (ec23643_7481_1_667 e)

private theorem ec23643_7481_1_671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_275 (ec23643_7481_1_614 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_275 (ec23643_7481_1_235 e) (ec23643_7481_1_614 e) (ec23643_7481_1_666 e)

private theorem ec23643_7481_1_672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_235 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_275) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_275 (ec23643_7481_1_235 e) (ec23643_7481_1_614 e) (ec23643_7481_1_666 e)

private theorem ec23643_7481_1_673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_235 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_275) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_275 (ec23643_7481_1_235 e) (ec23643_7481_1_614 e) (ec23643_7481_1_666 e)

private theorem ec23643_7481_1_674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_255 e) ec23643_7481_1_399 → @Eq Real (ec23643_7481_1_255 e) (ec23643_7481_1_235 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_413 ec23643_7481_1_399) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (ec23643_7481_1_235 e) (ec23643_7481_1_255 e) ec23643_7481_1_413 ec23643_7481_1_399 (ec23643_7481_1_672 e)

private theorem ec23643_7481_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec23643_7481_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_439 ec23643_7481_1_425) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_21) ec23643_7481_1_22 ec23643_7481_1_439 ec23643_7481_1_425 (ec23643_7481_1_627 e ec23643_7481_1_21 ec23643_7481_1_439 (ec23643_7481_1_625 e ec23643_7481_1_298 ec23643_7481_1_21 (ec23643_7481_1_620 e) (ec23643_7481_1_622 e))) (ec23643_7481_1_658 e)

private theorem ec23643_7481_1_676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_439 ec23643_7481_1_425) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_675 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 4))

private theorem ec23643_7481_1_677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_208 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_273) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_273 (ec23643_7481_1_208 e) (ec23643_7481_1_613 e) (ec23643_7481_1_671 e)

private theorem ec23643_7481_1_678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_208 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_273) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_273 (ec23643_7481_1_208 e) (ec23643_7481_1_613 e) (ec23643_7481_1_671 e)

private theorem ec23643_7481_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_273 (ec23643_7481_1_613 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_273 (ec23643_7481_1_208 e) (ec23643_7481_1_613 e) (ec23643_7481_1_671 e)

private theorem ec23643_7481_1_680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_519) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_519 Bool.false (nat_lit 1638399) (ec23643_7481_1_676 e)

private theorem ec23643_7481_1_681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_208 e))) ec23643_7481_1_412 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_627 e (ec23643_7481_1_208 e) ec23643_7481_1_412 (ec23643_7481_1_677 e)

private theorem ec23643_7481_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_208 e))) (Nat.mul (nat_lit 4) ec23643_7481_1_411) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_630 e (ec23643_7481_1_208 e) ec23643_7481_1_411 (nat_lit 4) (ec23643_7481_1_678 e)

private theorem ec23643_7481_1_683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec23643_7481_1_208 e)) (Nat.mul (nat_lit 3) ec23643_7481_1_412) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_631 e (ec23643_7481_1_208 e) ec23643_7481_1_412 (nat_lit 3) (ec23643_7481_1_677 e)

private theorem ec23643_7481_1_684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_271 (ec23643_7481_1_612 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_271 ec23643_7481_1_23 (ec23643_7481_1_612 e) (ec23643_7481_1_679 e)

private theorem ec23643_7481_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) ec23643_7481_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_271) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_271 ec23643_7481_1_23 (ec23643_7481_1_612 e) (ec23643_7481_1_679 e)

private theorem ec23643_7481_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_271) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_271 ec23643_7481_1_23 (ec23643_7481_1_612 e) (ec23643_7481_1_679 e)

private theorem ec23643_7481_1_687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_235 e) ec23643_7481_1_415 → @Eq Real (ec23643_7481_1_235 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_208 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_412 ec23643_7481_1_415) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_208 e)) (ec23643_7481_1_235 e) ec23643_7481_1_412 ec23643_7481_1_415 (ec23643_7481_1_681 e)

private theorem ec23643_7481_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_213 e) ec23643_7481_1_437 → @LT.lt Real Real.instLT (ec23643_7481_1_228 e) (ec23643_7481_1_213 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_416 ec23643_7481_1_437) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_629 e (ec23643_7481_1_228 e) (ec23643_7481_1_213 e) ec23643_7481_1_416 ec23643_7481_1_437 (ec23643_7481_1_682 e)

private theorem ec23643_7481_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_236 e) (ec23643_7481_1_213 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_438 ec23643_7481_1_422) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_654 e (ec23643_7481_1_665 e)

private theorem ec23643_7481_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_438 ec23643_7481_1_422) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_689 e (ec23643_7481_1_220 e).2

private theorem ec23643_7481_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_23)) ec23643_7481_1_406 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_627 e ec23643_7481_1_23 ec23643_7481_1_406 (ec23643_7481_1_685 e)

private theorem ec23643_7481_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec23643_7481_1_23) (Nat.mul (nat_lit 2) ec23643_7481_1_406) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_631 e ec23643_7481_1_23 ec23643_7481_1_406 (nat_lit 2) (ec23643_7481_1_685 e)

private theorem ec23643_7481_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) ec23643_7481_1_188 ec23643_7481_1_330 → @Eq Real ec23643_7481_1_23 ec23643_7481_1_188 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_408 ec23643_7481_1_330) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_634 e ec23643_7481_1_23 ec23643_7481_1_188 ec23643_7481_1_408 ec23643_7481_1_330 (ec23643_7481_1_686 e)

private theorem ec23643_7481_1_694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_527 e) (Nat.add ec23643_7481_1_445 ec23643_7481_1_550) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_662 e ec_h0 (ec23643_7481_1_663 e)

private theorem ec23643_7481_1_695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_266) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_266 (ec23643_7481_1_255 e) (ec23643_7481_1_607 e) (ec23643_7481_1_684 e)

private theorem ec23643_7481_1_696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_255 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_266) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_266 (ec23643_7481_1_255 e) (ec23643_7481_1_607 e) (ec23643_7481_1_684 e)

private theorem ec23643_7481_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_266 (ec23643_7481_1_607 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_266 (ec23643_7481_1_255 e) (ec23643_7481_1_607 e) (ec23643_7481_1_684 e)

private theorem ec23643_7481_1_698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_514) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_514 Bool.false (nat_lit 1638399) (ec23643_7481_1_690 e)

private theorem ec23643_7481_1_699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) ec23643_7481_1_24 ec23643_7481_1_373 → @Eq Real ec23643_7481_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_406 ec23643_7481_1_373) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_23) ec23643_7481_1_24 ec23643_7481_1_406 ec23643_7481_1_373 (ec23643_7481_1_691 e)

private theorem ec23643_7481_1_700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_236 e) ec23643_7481_1_22)) (Nat.add ec23643_7481_1_423 ec23643_7481_1_430) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_670 e (ec23643_7481_1_659 e)

private theorem ec23643_7481_1_701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_574 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_518 ec23643_7481_1_574) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_518 ec23643_7481_1_574 Bool.false Bool.false (ec23643_7481_1_698 e)

private theorem ec23643_7481_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_262 (ec23643_7481_1_606 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_262 (ec23643_7481_1_326 e) (ec23643_7481_1_606 e) (ec23643_7481_1_697 e)

private theorem ec23643_7481_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_326 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_262) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_262 (ec23643_7481_1_326 e) (ec23643_7481_1_606 e) (ec23643_7481_1_697 e)

private theorem ec23643_7481_1_704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_326 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_262) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_262 (ec23643_7481_1_326 e) (ec23643_7481_1_606 e) (ec23643_7481_1_697 e)

private theorem ec23643_7481_1_705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_326 e) ec23643_7481_1_393 → @Eq Real (ec23643_7481_1_326 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_236 e) ec23643_7481_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_509 ec23643_7481_1_393) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_236 e) ec23643_7481_1_22) (ec23643_7481_1_326 e) ec23643_7481_1_509 ec23643_7481_1_393 (ec23643_7481_1_700 e)

private theorem ec23643_7481_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_255 e)) ec23643_7481_1_401 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_326 e) (ec23643_7481_1_255 e))) (Nat.add ec23643_7481_1_394 ec23643_7481_1_401) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_636 e (ec23643_7481_1_326 e) (ec23643_7481_1_255 e) ec23643_7481_1_394 ec23643_7481_1_401 (ec23643_7481_1_703 e)

private theorem ec23643_7481_1_707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec23643_7481_1_296 e) (ec23643_7481_1_223 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 166000) ec23643_7481_1_139 (ec23643_7481_1_508 e) (Nat.add ec23643_7481_1_445 ec23643_7481_1_550) (ec23643_7481_1_296 e) (ec23643_7481_1_223 e) (Nat.add ec23643_7481_1_232 ec23643_7481_1_189) (ec23643_7481_1_146 ec23643_7481_1_132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_7481_1_527 e) (ec23643_7481_1_227 e) ec23643_7481_1_214 ec23643_7481_1_232 ec23643_7481_1_189 (ec23643_7481_1_533 e ec23643_7481_1_88 (ec23643_7481_1_227 e) (ec23643_7481_1_392 e) (ec23643_7481_1_601 e)) (ec23643_7481_1_534 e ec23643_7481_1_188 ec23643_7481_1_178 (nat_lit 2) (ec23643_7481_1_533 e ec23643_7481_1_20 ec23643_7481_1_188 ec23643_7481_1_109 (ec23643_7481_1_640 e)))) (ec23643_7481_1_531 e ec23643_7481_1_132 (ec23643_7481_1_223 e) (ec23643_7481_1_486 e) (ec23643_7481_1_528 e)) (nat_lit 49) ((by decide +kernel)) (ec23643_7481_1_694 e ec_h0)

private theorem ec23643_7481_1_708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_7481_1_213 e) (ec23643_7481_1_228 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_7481_1_213 e) (ec23643_7481_1_228 e)) (ec23643_7481_1_223 e) (ec23643_7481_1_296 e) (ec23643_7481_1_249 e (ec23643_7481_1_208 e) (ec23643_7481_1_364 e ec_h0)) (ec23643_7481_1_707 e ec_h0)

private theorem ec23643_7481_1_709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec23643_7481_1_228 e) (ec23643_7481_1_213 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec23643_7481_1_213 e) (ec23643_7481_1_228 e) (ec23643_7481_1_708 e ec_h0)

private theorem ec23643_7481_1_710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_231 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_260) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_260 (ec23643_7481_1_231 e) (ec23643_7481_1_605 e) (ec23643_7481_1_702 e)

private theorem ec23643_7481_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_260 (ec23643_7481_1_605 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_260 (ec23643_7481_1_231 e) (ec23643_7481_1_605 e) (ec23643_7481_1_702 e)

private theorem ec23643_7481_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_231 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_260) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_260 (ec23643_7481_1_231 e) (ec23643_7481_1_605 e) (ec23643_7481_1_702 e)

private theorem ec23643_7481_1_713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec23643_7481_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec23643_7481_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_440 ec23643_7481_1_410) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_634 e ec23643_7481_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec23643_7481_1_23) ec23643_7481_1_440 ec23643_7481_1_410 (ec23643_7481_1_626 e ec23643_7481_1_298 ec23643_7481_1_21 (ec23643_7481_1_620 e) (ec23643_7481_1_622 e)) (ec23643_7481_1_692 e)

private theorem ec23643_7481_1_714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_440 ec23643_7481_1_410) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_713 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel)))

private theorem ec23643_7481_1_715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec23643_7481_1_228 e) (ec23643_7481_1_213 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_416 ec23643_7481_1_437) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_688 e (ec23643_7481_1_652 e)

private theorem ec23643_7481_1_716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec23643_7481_1_231 e)) (Nat.mul (nat_lit 10) ec23643_7481_1_391) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_631 e (ec23643_7481_1_231 e) ec23643_7481_1_391 (nat_lit 10) (ec23643_7481_1_712 e)

private theorem ec23643_7481_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_7481_1_231 e))) (Nat.mul (nat_lit 65536) ec23643_7481_1_389) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_630 e (ec23643_7481_1_231 e) ec23643_7481_1_389 (nat_lit 65536) (ec23643_7481_1_710 e)

private theorem ec23643_7481_1_718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_511) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_511 Bool.false (nat_lit 1638399) (ec23643_7481_1_714 e)

private theorem ec23643_7481_1_719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_206 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_254 (ec23643_7481_1_206 e) (ec23643_7481_1_604 e) (ec23643_7481_1_711 e)

private theorem ec23643_7481_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_254 (ec23643_7481_1_604 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_254 (ec23643_7481_1_206 e) (ec23643_7481_1_604 e) (ec23643_7481_1_711 e)

private theorem ec23643_7481_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_206 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_254) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_254 (ec23643_7481_1_206 e) (ec23643_7481_1_604 e) (ec23643_7481_1_711 e)

private theorem ec23643_7481_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_206 e) ec23643_7481_1_66) ec23643_7481_1_466 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_7481_1_231 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_206 e) ec23643_7481_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_396 ec23643_7481_1_466) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_629 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_7481_1_231 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_206 e) ec23643_7481_1_66) ec23643_7481_1_396 ec23643_7481_1_466 (ec23643_7481_1_717 e)

private theorem ec23643_7481_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_582 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_515 ec23643_7481_1_582) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_515 ec23643_7481_1_582 Bool.false Bool.false (ec23643_7481_1_718 e)

private theorem ec23643_7481_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_206 e))) ec23643_7481_1_385 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_627 e (ec23643_7481_1_206 e) ec23643_7481_1_385 (ec23643_7481_1_719 e)

private theorem ec23643_7481_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_206 e))) (Nat.mul (nat_lit 4) ec23643_7481_1_383) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_630 e (ec23643_7481_1_206 e) ec23643_7481_1_383 (nat_lit 4) (ec23643_7481_1_721 e)

private theorem ec23643_7481_1_726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) ec23643_7481_1_66 ec23643_7481_1_329 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_206 e) ec23643_7481_1_66) (Nat.add ec23643_7481_1_385 ec23643_7481_1_329) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_628 e (ec23643_7481_1_206 e) ec23643_7481_1_66 ec23643_7481_1_385 ec23643_7481_1_329 (ec23643_7481_1_719 e)

private theorem ec23643_7481_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_299 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_243) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_243 (ec23643_7481_1_299 e) (ec23643_7481_1_602 e) (ec23643_7481_1_720 e)

private theorem ec23643_7481_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_243 (ec23643_7481_1_602 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_243 (ec23643_7481_1_299 e) (ec23643_7481_1_602 e) (ec23643_7481_1_720 e)

private theorem ec23643_7481_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_299 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_243) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_243 (ec23643_7481_1_299 e) (ec23643_7481_1_602 e) (ec23643_7481_1_720 e)

private theorem ec23643_7481_1_730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_237 e) ec23643_7481_1_368 → @Eq Real (ec23643_7481_1_237 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_206 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_385 ec23643_7481_1_368) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_206 e)) (ec23643_7481_1_237 e) ec23643_7481_1_385 ec23643_7481_1_368 (ec23643_7481_1_724 e)

private theorem ec23643_7481_1_731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_225 e) ec23643_7481_1_414 → @Eq Real (ec23643_7481_1_299 e) (ec23643_7481_1_225 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_380 ec23643_7481_1_414) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_634 e (ec23643_7481_1_299 e) (ec23643_7481_1_225 e) ec23643_7481_1_380 ec23643_7481_1_414 (ec23643_7481_1_729 e)

private theorem ec23643_7481_1_732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_226 (ec23643_7481_1_599 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_226 (ec23643_7481_1_278 e) (ec23643_7481_1_599 e) (ec23643_7481_1_728 e)

private theorem ec23643_7481_1_733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_226) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_226 (ec23643_7481_1_278 e) (ec23643_7481_1_599 e) (ec23643_7481_1_728 e)

private theorem ec23643_7481_1_734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_226) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_226 (ec23643_7481_1_278 e) (ec23643_7481_1_599 e) (ec23643_7481_1_728 e)

private theorem ec23643_7481_1_735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec23643_7481_1_278 e)) (Nat.mul (nat_lit 100) ec23643_7481_1_377) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_631 e (ec23643_7481_1_278 e) ec23643_7481_1_377 (nat_lit 100) (ec23643_7481_1_734 e)

private theorem ec23643_7481_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_235 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_208 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_412 ec23643_7481_1_415) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_687 e (ec23643_7481_1_673 e)

private theorem ec23643_7481_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_412 ec23643_7481_1_415) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_736 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec23643_7481_1_208 e))

private theorem ec23643_7481_1_738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec23643_7481_1_231 e)) ec23643_7481_1_395 → @Eq Real (ec23643_7481_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec23643_7481_1_231 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_376 ec23643_7481_1_395) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_634 e (ec23643_7481_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec23643_7481_1_231 e)) ec23643_7481_1_376 ec23643_7481_1_395 (ec23643_7481_1_733 e)

private theorem ec23643_7481_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_211) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_211 ec23643_7481_1_24 (ec23643_7481_1_598 e) (ec23643_7481_1_732 e)

private theorem ec23643_7481_1_740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) ec23643_7481_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_211) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_211 ec23643_7481_1_24 (ec23643_7481_1_598 e) (ec23643_7481_1_732 e)

private theorem ec23643_7481_1_741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_211 (ec23643_7481_1_598 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_211 ec23643_7481_1_24 (ec23643_7481_1_598 e) (ec23643_7481_1_732 e)

private theorem ec23643_7481_1_742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_504) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_504 Bool.false (nat_lit 1638399) (ec23643_7481_1_737 e)

private theorem ec23643_7481_1_743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_193 (ec23643_7481_1_596 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_193 (ec23643_7481_1_402 e) (ec23643_7481_1_596 e) (ec23643_7481_1_741 e)

private theorem ec23643_7481_1_744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_402 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_193) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_193 (ec23643_7481_1_402 e) (ec23643_7481_1_596 e) (ec23643_7481_1_741 e)

private theorem ec23643_7481_1_745 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_402 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_193) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_193 (ec23643_7481_1_402 e) (ec23643_7481_1_596 e) (ec23643_7481_1_741 e)

private theorem ec23643_7481_1_746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_521 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_505 ec23643_7481_1_521) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_505 ec23643_7481_1_521 Bool.false Bool.false (ec23643_7481_1_742 e)

private theorem ec23643_7481_1_747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_255 e) (ec23643_7481_1_235 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_413 ec23643_7481_1_399) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_674 e (ec23643_7481_1_696 e)

private theorem ec23643_7481_1_748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_413 ec23643_7481_1_399) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_747 e (ec23643_7481_1_245 e).2

private theorem ec23643_7481_1_749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_24) ec23643_7481_1_375 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_402 e) ec23643_7481_1_24)) (Nat.add ec23643_7481_1_371 ec23643_7481_1_375) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_636 e (ec23643_7481_1_402 e) ec23643_7481_1_24 ec23643_7481_1_371 ec23643_7481_1_375 (ec23643_7481_1_744 e)

private theorem ec23643_7481_1_750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_237 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_180) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_180 (ec23643_7481_1_237 e) (ec23643_7481_1_595 e) (ec23643_7481_1_743 e)

private theorem ec23643_7481_1_751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_237 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_180) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_180 (ec23643_7481_1_237 e) (ec23643_7481_1_595 e) (ec23643_7481_1_743 e)

private theorem ec23643_7481_1_752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_180 (ec23643_7481_1_595 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_180 (ec23643_7481_1_237 e) (ec23643_7481_1_595 e) (ec23643_7481_1_743 e)

private theorem ec23643_7481_1_753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_500) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_500 Bool.false (nat_lit 1638399) (ec23643_7481_1_748 e)

private theorem ec23643_7481_1_754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_252 e) ec23643_7481_1_343 → @Eq Real (ec23643_7481_1_252 e) (ec23643_7481_1_237 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_369 ec23643_7481_1_343) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (ec23643_7481_1_237 e) (ec23643_7481_1_252 e) ec23643_7481_1_369 ec23643_7481_1_343 (ec23643_7481_1_750 e)

private theorem ec23643_7481_1_755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_159 (ec23643_7481_1_592 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_159 (ec23643_7481_1_351 e) (ec23643_7481_1_592 e) (ec23643_7481_1_752 e)

private theorem ec23643_7481_1_756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_351 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_159) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_159 (ec23643_7481_1_351 e) (ec23643_7481_1_592 e) (ec23643_7481_1_752 e)

private theorem ec23643_7481_1_757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_351 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_159) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_159 (ec23643_7481_1_351 e) (ec23643_7481_1_592 e) (ec23643_7481_1_752 e)

private theorem ec23643_7481_1_758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_481 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_503 ec23643_7481_1_481) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_503 ec23643_7481_1_481 Bool.false Bool.false (ec23643_7481_1_753 e)

private theorem ec23643_7481_1_759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (Nat.add (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec23643_7481_1_383) ec23643_7481_1_437)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) s → @LE.le Real Real.instLE (ec23643_7481_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_206 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_664 e (ec23643_7481_1_725 e)

private theorem ec23643_7481_1_760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (Nat.add (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) (Nat.mul (Nat.succ (nat_lit 415849)) (Nat.add (Nat.mul (nat_lit 4) ec23643_7481_1_383) ec23643_7481_1_437)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) s → @LE.le Real Real.instLE (ec23643_7481_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_206 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_759 e (nat_lit 415849)

private theorem ec23643_7481_1_761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) s → @LE.le Real Real.instLE (ec23643_7481_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_206 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_760 e ((by decide +kernel))

private theorem ec23643_7481_1_762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) Bool.true → @LE.le Real Real.instLE (ec23643_7481_1_213 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec23643_7481_1_206 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_761 e Bool.true

private theorem ec23643_7481_1_763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_7481_1_351 e))) (Nat.mul (nat_lit 65536) ec23643_7481_1_366) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_630 e (ec23643_7481_1_351 e) ec23643_7481_1_366 (nat_lit 65536) (ec23643_7481_1_757 e)

private theorem ec23643_7481_1_764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_137 (ec23643_7481_1_584 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_137 (ec23643_7481_1_344 e) (ec23643_7481_1_584 e) (ec23643_7481_1_755 e)

private theorem ec23643_7481_1_765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_344 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_137) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_137 (ec23643_7481_1_344 e) (ec23643_7481_1_584 e) (ec23643_7481_1_755 e)

private theorem ec23643_7481_1_766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_344 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_137) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_137 (ec23643_7481_1_344 e) (ec23643_7481_1_584 e) (ec23643_7481_1_755 e)

private theorem ec23643_7481_1_767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_348 e) ec23643_7481_1_66) ec23643_7481_1_452 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_7481_1_351 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_348 e) ec23643_7481_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_367 ec23643_7481_1_452) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_629 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_7481_1_351 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_348 e) ec23643_7481_1_66) ec23643_7481_1_367 ec23643_7481_1_452 (ec23643_7481_1_763 e)

private theorem ec23643_7481_1_768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec23643_7481_1_278 e)) ec23643_7481_1_382 → @Eq Real (ec23643_7481_1_344 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec23643_7481_1_278 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_363 ec23643_7481_1_382) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_634 e (ec23643_7481_1_344 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec23643_7481_1_278 e)) ec23643_7481_1_363 ec23643_7481_1_382 (ec23643_7481_1_765 e)

private theorem ec23643_7481_1_769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_351 e) ec23643_7481_1_365 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_344 e) (ec23643_7481_1_351 e)) (Nat.add ec23643_7481_1_362 ec23643_7481_1_365) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_628 e (ec23643_7481_1_344 e) (ec23643_7481_1_351 e) ec23643_7481_1_362 ec23643_7481_1_365 (ec23643_7481_1_766 e)

private theorem ec23643_7481_1_770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_460 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_129) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_129 (ec23643_7481_1_460 e) (ec23643_7481_1_578 e) (ec23643_7481_1_764 e)

private theorem ec23643_7481_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_129 (ec23643_7481_1_578 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_129 (ec23643_7481_1_460 e) (ec23643_7481_1_578 e) (ec23643_7481_1_764 e)

private theorem ec23643_7481_1_772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_460 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_129) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_129 (ec23643_7481_1_460 e) (ec23643_7481_1_578 e) (ec23643_7481_1_764 e)

private theorem ec23643_7481_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_348 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_112) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_112 (ec23643_7481_1_348 e) (ec23643_7481_1_572 e) (ec23643_7481_1_771 e)

private theorem ec23643_7481_1_774 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_348 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_112) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_112 (ec23643_7481_1_348 e) (ec23643_7481_1_572 e) (ec23643_7481_1_771 e)

private theorem ec23643_7481_1_775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_112 (ec23643_7481_1_572 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_112 (ec23643_7481_1_348 e) (ec23643_7481_1_572 e) (ec23643_7481_1_771 e)

private theorem ec23643_7481_1_776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_344 e) (ec23643_7481_1_351 e)) ec23643_7481_1_465 → @Eq Real (ec23643_7481_1_460 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_344 e) (ec23643_7481_1_351 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_356 ec23643_7481_1_465) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_634 e (ec23643_7481_1_460 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_344 e) (ec23643_7481_1_351 e)) ec23643_7481_1_356 ec23643_7481_1_465 (ec23643_7481_1_770 e)

private theorem ec23643_7481_1_777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_326 e) (ec23643_7481_1_255 e))) (Nat.add ec23643_7481_1_394 ec23643_7481_1_401) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_706 e (ec23643_7481_1_695 e)

private theorem ec23643_7481_1_778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) ec23643_7481_1_66 ec23643_7481_1_329 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_348 e) ec23643_7481_1_66) (Nat.add ec23643_7481_1_350 ec23643_7481_1_329) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_628 e (ec23643_7481_1_348 e) ec23643_7481_1_66 ec23643_7481_1_350 ec23643_7481_1_329 (ec23643_7481_1_774 e)

private theorem ec23643_7481_1_779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_335 e) ec23643_7481_1_462 → @Eq Real (ec23643_7481_1_348 e) (ec23643_7481_1_335 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_349 ec23643_7481_1_462) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_634 e (ec23643_7481_1_348 e) (ec23643_7481_1_335 e) ec23643_7481_1_349 ec23643_7481_1_462 (ec23643_7481_1_773 e)

private theorem ec23643_7481_1_780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_450 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_82 (ec23643_7481_1_450 e) (ec23643_7481_1_557 e) (ec23643_7481_1_775 e)

private theorem ec23643_7481_1_781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_82 (ec23643_7481_1_450 e) (ec23643_7481_1_557 e) (ec23643_7481_1_775 e)

private theorem ec23643_7481_1_782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_82 (ec23643_7481_1_557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_82 (ec23643_7481_1_450 e) (ec23643_7481_1_557 e) (ec23643_7481_1_775 e)

private theorem ec23643_7481_1_783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_326 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_236 e) ec23643_7481_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_509 ec23643_7481_1_393) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_705 e (ec23643_7481_1_704 e)

private theorem ec23643_7481_1_784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_509 ec23643_7481_1_393) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_783 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec23643_7481_1_320 e) (ec23643_7481_1_219 e) Bool.false (nat_lit 1) (nat_lit 4) (ec23643_7481_1_374 e) ((by decide +kernel))).1 (ec23643_7481_1_222 e))

private theorem ec23643_7481_1_785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_402 e) ec23643_7481_1_372 → @Eq Real (ec23643_7481_1_402 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_326 e) (ec23643_7481_1_255 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_495 ec23643_7481_1_372) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_326 e) (ec23643_7481_1_255 e)) (ec23643_7481_1_402 e) ec23643_7481_1_495 ec23643_7481_1_372 (ec23643_7481_1_777 e)

private theorem ec23643_7481_1_786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_60 (ec23643_7481_1_513 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_60 (ec23643_7481_1_252 e) (ec23643_7481_1_513 e) (ec23643_7481_1_782 e)

private theorem ec23643_7481_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_252 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_60 (ec23643_7481_1_252 e) (ec23643_7481_1_513 e) (ec23643_7481_1_782 e)

private theorem ec23643_7481_1_788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_252 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_60 (ec23643_7481_1_252 e) (ec23643_7481_1_513 e) (ec23643_7481_1_782 e)

private theorem ec23643_7481_1_789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_565) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_565 Bool.false (nat_lit 1638399) (ec23643_7481_1_784 e)

private theorem ec23643_7481_1_790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_299 e) (ec23643_7481_1_225 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_380 ec23643_7481_1_414) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_731 e (ec23643_7481_1_683 e)

private theorem ec23643_7481_1_791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_380 ec23643_7481_1_414) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_790 e (ec23643_7481_1_457 e)

private theorem ec23643_7481_1_792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_485 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_30 (ec23643_7481_1_485 e) ec23643_7481_1_269 (ec23643_7481_1_786 e)

private theorem ec23643_7481_1_793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_30 ec23643_7481_1_269 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_30 (ec23643_7481_1_485 e) ec23643_7481_1_269 (ec23643_7481_1_786 e)

private theorem ec23643_7481_1_794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (ec23643_7481_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_30) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_30 (ec23643_7481_1_485 e) ec23643_7481_1_269 (ec23643_7481_1_786 e)

private theorem ec23643_7481_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_450 e)) ec23643_7481_1_347 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_252 e) (ec23643_7481_1_450 e))) (Nat.add ec23643_7481_1_345 ec23643_7481_1_347) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_636 e (ec23643_7481_1_252 e) (ec23643_7481_1_450 e) ec23643_7481_1_345 ec23643_7481_1_347 (ec23643_7481_1_787 e)

private theorem ec23643_7481_1_796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_560 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_566 ec23643_7481_1_560) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_566 ec23643_7481_1_560 Bool.false Bool.false (ec23643_7481_1_789 e)

private theorem ec23643_7481_1_797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 24)) ec23643_7481_1_496) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_496 Bool.false (nat_lit 24) (ec23643_7481_1_791 e)

private theorem ec23643_7481_1_798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e) ec23643_7481_1_3 ec23643_7481_1_120 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_624 e ec23643_7481_1_3 ec23643_7481_1_188 ec23643_7481_1_120 (ec23643_7481_1_793 e)

private theorem ec23643_7481_1_799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_188) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 ec23643_7481_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e ec23643_7481_1_3 ec23643_7481_1_188 ec23643_7481_1_120 (ec23643_7481_1_793 e)

private theorem ec23643_7481_1_800 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) ec23643_7481_1_188 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 ec23643_7481_1_3) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e ec23643_7481_1_3 ec23643_7481_1_188 ec23643_7481_1_120 (ec23643_7481_1_793 e)

private theorem ec23643_7481_1_801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_416 ec23643_7481_1_437) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_715 e (ec23643_7481_1_709 e ec_h0)

private theorem ec23643_7481_1_802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_460 e) ec23643_7481_1_354 → @LT.lt Real Real.instLT (ec23643_7481_1_485 e) (ec23643_7481_1_460 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_339 ec23643_7481_1_354) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_629 e (ec23643_7481_1_485 e) (ec23643_7481_1_460 e) ec23643_7481_1_339 ec23643_7481_1_354 (ec23643_7481_1_792 e)

private theorem ec23643_7481_1_803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_7481_1_306 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_626 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 239934955492332774293504200)) (ec23643_7481_1_798 e)

private theorem ec23643_7481_1_804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 239934955492332774293504200) ec23643_7481_1_306 (ec23643_7481_1_621 e)) ec23643_7481_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_7481_1_306 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_625 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 239934955492332774293504200)) (ec23643_7481_1_798 e)

private theorem ec23643_7481_1_805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec23643_7481_1_188)) (Nat.mul (nat_lit 100) ec23643_7481_1_327) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_630 e ec23643_7481_1_188 ec23643_7481_1_327 (nat_lit 100) (ec23643_7481_1_799 e)

private theorem ec23643_7481_1_806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_567 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_498 ec23643_7481_1_567) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_498 ec23643_7481_1_567 Bool.false Bool.false (ec23643_7481_1_797 e)

private theorem ec23643_7481_1_807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1222549)) ec23643_7481_1_510) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_635 e ec23643_7481_1_510 Bool.true (nat_lit 1222549) (ec23643_7481_1_801 e ec_h0)

private theorem ec23643_7481_1_808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec23643_7481_1_50) (Nat.mul (nat_lit 70) ec23643_7481_1_319) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_642 e (nat_lit 70) (ec23643_7481_1_804 e)

private theorem ec23643_7481_1_809 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec23643_7481_1_50)) (Nat.mul (nat_lit 18446744073709551616) ec23643_7481_1_323) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_630 e ec23643_7481_1_50 ec23643_7481_1_323 (nat_lit 18446744073709551616) (ec23643_7481_1_803 e)

private theorem ec23643_7481_1_810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec23643_7481_1_50) (Nat.mul (nat_lit 1048576) ec23643_7481_1_319) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_642 e (nat_lit 1048576) (ec23643_7481_1_804 e)

private theorem ec23643_7481_1_811 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_299 e) ec23643_7481_1_379 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_7481_1_50 (ec23643_7481_1_299 e)) (Nat.add ec23643_7481_1_319 ec23643_7481_1_379) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_628 e ec23643_7481_1_50 (ec23643_7481_1_299 e) ec23643_7481_1_319 ec23643_7481_1_379 (ec23643_7481_1_804 e)

private theorem ec23643_7481_1_812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) ec23643_7481_1_67 ec23643_7481_1_331 → @LT.lt Real Real.instLT ec23643_7481_1_215 ec23643_7481_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_340 ec23643_7481_1_331) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_629 e ec23643_7481_1_215 ec23643_7481_1_67 ec23643_7481_1_340 ec23643_7481_1_331 (ec23643_7481_1_805 e)

private theorem ec23643_7481_1_813 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_505 ec23643_7481_1_521) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_746 e (ec23643_7481_1_680 e)

private theorem ec23643_7481_1_814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_7481_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add (nat_lit 0) ec23643_7481_1_319) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_629 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_7481_1_50 (nat_lit 0) ec23643_7481_1_319 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec23643_7481_1_623 e)) (ec23643_7481_1_804 e)

private theorem ec23643_7481_1_815 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add (nat_lit 0) ec23643_7481_1_319) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_814 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec23643_7481_1_816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_208 e) ec23643_7481_1_412 → @LT.lt Real Real.instLT ec23643_7481_1_75 (ec23643_7481_1_208 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_328 ec23643_7481_1_412) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_629 e ec23643_7481_1_75 (ec23643_7481_1_208 e) ec23643_7481_1_328 ec23643_7481_1_412 (ec23643_7481_1_809 e)

private theorem ec23643_7481_1_817 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec23643_7481_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec23643_7481_1_23) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_406 ec23643_7481_1_373) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_699 e (ec23643_7481_1_740 e)

private theorem ec23643_7481_1_818 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_406 ec23643_7481_1_373) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_817 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2))

private theorem ec23643_7481_1_819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 59983738873083165484482534)) ec23643_7481_1_332) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_332 Bool.true (nat_lit 59983738873083165484482534) (ec23643_7481_1_815 e)

private theorem ec23643_7481_1_820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_491) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_491 Bool.false (nat_lit 1638399) (ec23643_7481_1_818 e)

private theorem ec23643_7481_1_821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_449 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_342 ec23643_7481_1_449) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_342 ec23643_7481_1_449 Bool.true Bool.true (ec23643_7481_1_819 e)

private theorem ec23643_7481_1_822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_493 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_494 ec23643_7481_1_493) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_494 ec23643_7481_1_493 Bool.false Bool.false (ec23643_7481_1_820 e)

private theorem ec23643_7481_1_823 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_278 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec23643_7481_1_231 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_376 ec23643_7481_1_395) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_738 e (ec23643_7481_1_716 e)

private theorem ec23643_7481_1_824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_376 ec23643_7481_1_395) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_823 e (ec23643_7481_1_263 e).2.1

private theorem ec23643_7481_1_825 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 163839999)) ec23643_7481_1_490) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_490 Bool.false (nat_lit 163839999) (ec23643_7481_1_824 e)

private theorem ec23643_7481_1_826 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_237 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_7481_1_206 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_385 ec23643_7481_1_368) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_730 e (ec23643_7481_1_751 e)

private theorem ec23643_7481_1_827 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_385 ec23643_7481_1_368) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_826 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec23643_7481_1_206 e))

private theorem ec23643_7481_1_828 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_488) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_488 Bool.false (nat_lit 1638399) (ec23643_7481_1_827 e)

private theorem ec23643_7481_1_829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec23643_7481_1_23 ec23643_7481_1_188 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_408 ec23643_7481_1_330) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_693 e (ec23643_7481_1_800 e)

private theorem ec23643_7481_1_830 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_408 ec23643_7481_1_330) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_829 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec23643_7481_1_831 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_402 e) ec23643_7481_1_24)) (Nat.add ec23643_7481_1_371 ec23643_7481_1_375) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_749 e (ec23643_7481_1_739 e)

private theorem ec23643_7481_1_832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec23643_7481_1_75 (ec23643_7481_1_208 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_328 ec23643_7481_1_412) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_816 e (ec23643_7481_1_677 e)

private theorem ec23643_7481_1_833 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_569 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_489 ec23643_7481_1_569) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_489 ec23643_7481_1_569 Bool.false Bool.false (ec23643_7481_1_828 e)

private theorem ec23643_7481_1_834 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 4915199)) ec23643_7481_1_477) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_477 Bool.false (nat_lit 4915199) (ec23643_7481_1_830 e)

private theorem ec23643_7481_1_835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_450 e) ec23643_7481_1_346 → @Eq Real (ec23643_7481_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_402 e) ec23643_7481_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_482 ec23643_7481_1_346) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_402 e) ec23643_7481_1_24) (ec23643_7481_1_450 e) ec23643_7481_1_482 ec23643_7481_1_346 (ec23643_7481_1_831 e)

private theorem ec23643_7481_1_836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_344 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec23643_7481_1_278 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_363 ec23643_7481_1_382) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_768 e (ec23643_7481_1_735 e)

private theorem ec23643_7481_1_837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_363 ec23643_7481_1_382) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_836 e (ec23643_7481_1_301 e).2.1

private theorem ec23643_7481_1_838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_518 ec23643_7481_1_574) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_701 e (ec23643_7481_1_813 e)

private theorem ec23643_7481_1_839 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_479) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_479 Bool.false (nat_lit 1638399) (ec23643_7481_1_837 e)

private theorem ec23643_7481_1_840 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_594 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_585 ec23643_7481_1_594) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_585 ec23643_7481_1_594 Bool.false Bool.false (ec23643_7481_1_838 e)

private theorem ec23643_7481_1_841 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_520 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_483 ec23643_7481_1_520) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_483 ec23643_7481_1_520 Bool.false Bool.false (ec23643_7481_1_839 e)

private theorem ec23643_7481_1_842 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_328 ec23643_7481_1_412) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_832 e (ec23643_7481_1_657 e ec_h0)

private theorem ec23643_7481_1_843 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 3251724)) ec23643_7481_1_478) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_635 e ec23643_7481_1_478 Bool.true (nat_lit 3251724) (ec23643_7481_1_842 e ec_h0)

private theorem ec23643_7481_1_844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_344 e) (ec23643_7481_1_351 e)) (Nat.add ec23643_7481_1_362 ec23643_7481_1_365) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_769 e (ec23643_7481_1_756 e)

private theorem ec23643_7481_1_845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_206 e) ec23643_7481_1_66) (Nat.add ec23643_7481_1_385 ec23643_7481_1_329) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_726 e (ec23643_7481_1_810 e)

private theorem ec23643_7481_1_846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_516 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_484 ec23643_7481_1_516) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_633 e ec23643_7481_1_484 ec23643_7481_1_516 Bool.true Bool.true (ec23643_7481_1_843 e ec_h0)

private theorem ec23643_7481_1_847 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_7481_1_50 (ec23643_7481_1_299 e)) (Nat.add ec23643_7481_1_319 ec23643_7481_1_379) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_811 e (ec23643_7481_1_727 e)

private theorem ec23643_7481_1_848 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_402 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_326 e) (ec23643_7481_1_255 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_495 ec23643_7481_1_372) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_785 e (ec23643_7481_1_745 e)

private theorem ec23643_7481_1_849 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_495 ec23643_7481_1_372) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_848 e ((ec23643_7481_1_384 e).2.2.2.2.2.2.2.2.2.2.1 (ec23643_7481_1_647 e))

private theorem ec23643_7481_1_850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_559) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_559 Bool.false (nat_lit 1638399) (ec23643_7481_1_849 e)

private theorem ec23643_7481_1_851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_252 e) (ec23643_7481_1_237 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_369 ec23643_7481_1_343) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_754 e (ec23643_7481_1_788 e)

private theorem ec23643_7481_1_852 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_369 ec23643_7481_1_343) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_851 e (ec23643_7481_1_246 e).2

private theorem ec23643_7481_1_853 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_461) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_461 Bool.false (nat_lit 1638399) (ec23643_7481_1_852 e)

private theorem ec23643_7481_1_854 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_571 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_464 ec23643_7481_1_571) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_464 ec23643_7481_1_571 Bool.false Bool.false (ec23643_7481_1_853 e)

private theorem ec23643_7481_1_855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec23643_7481_1_485 e) (ec23643_7481_1_460 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_339 ec23643_7481_1_354) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_802 e (ec23643_7481_1_772 e)

private theorem ec23643_7481_1_856 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_252 e) (ec23643_7481_1_450 e))) (Nat.add ec23643_7481_1_345 ec23643_7481_1_347) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_795 e (ec23643_7481_1_780 e)

private theorem ec23643_7481_1_857 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (ec23643_7481_1_485 e) ec23643_7481_1_341 → @Eq Real (ec23643_7481_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_252 e) (ec23643_7481_1_450 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_453 ec23643_7481_1_341) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_632 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_252 e) (ec23643_7481_1_450 e)) (ec23643_7481_1_485 e) ec23643_7481_1_453 ec23643_7481_1_341 (ec23643_7481_1_856 e)

private theorem ec23643_7481_1_858 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_7481_1_623 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_348 e) ec23643_7481_1_66) (Nat.add ec23643_7481_1_350 ec23643_7481_1_329) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_778 e (ec23643_7481_1_810 e)

private theorem ec23643_7481_1_859 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec23643_7481_1_215 ec23643_7481_1_67 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_340 ec23643_7481_1_331) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_812 e (ec23643_7481_1_808 e)

private theorem ec23643_7481_1_860 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_340 ec23643_7481_1_331) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_859 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec23643_7481_1_861 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 49151)) ec23643_7481_1_444) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_444 Bool.true (nat_lit 49151) (ec23643_7481_1_860 e)

private theorem ec23643_7481_1_862 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_7481_1_231 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_206 e) ec23643_7481_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_396 ec23643_7481_1_466) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_722 e (ec23643_7481_1_845 e)

private theorem ec23643_7481_1_863 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_396 ec23643_7481_1_466) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_862 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec23643_7481_1_206 e)).2.1 ((ec23643_7481_1_145 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec23643_7481_1_1 e)).1))

private theorem ec23643_7481_1_864 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_503 ec23643_7481_1_481) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_758 e (ec23643_7481_1_834 e)

private theorem ec23643_7481_1_865 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 24999)) ec23643_7481_1_555) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_555 Bool.true (nat_lit 24999) (ec23643_7481_1_863 e)

private theorem ec23643_7481_1_866 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_575 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_556 ec23643_7481_1_575) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_556 ec23643_7481_1_575 Bool.true Bool.false (ec23643_7481_1_865 e)

private theorem ec23643_7481_1_867 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_402 e) ec23643_7481_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_482 ec23643_7481_1_346) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_835 e (ec23643_7481_1_781 e)

private theorem ec23643_7481_1_868 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_494 ec23643_7481_1_493) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_822 e (ec23643_7481_1_825 e)

private theorem ec23643_7481_1_869 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_482 ec23643_7481_1_346) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_867 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec23643_7481_1_448 e) (ec23643_7481_1_398 e) Bool.false (nat_lit 1) (nat_lit 2) (ec23643_7481_1_468 e) ((by decide +kernel))).1 (ec23643_7481_1_647 e))

private theorem ec23643_7481_1_870 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_547) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_547 Bool.false (nat_lit 1638399) (ec23643_7481_1_869 e)

private theorem ec23643_7481_1_871 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_501 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_549 ec23643_7481_1_501) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_549 ec23643_7481_1_501 Bool.false Bool.false (ec23643_7481_1_870 e)

private theorem ec23643_7481_1_872 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_460 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_344 e) (ec23643_7481_1_351 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_356 ec23643_7481_1_465) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_776 e (ec23643_7481_1_844 e)

private theorem ec23643_7481_1_873 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_348 e) (ec23643_7481_1_335 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_349 ec23643_7481_1_462) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_779 e (ec23643_7481_1_847 e)

private theorem ec23643_7481_1_874 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_349 ec23643_7481_1_462) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_873 e (ec23643_7481_1_336 e)

private theorem ec23643_7481_1_875 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 24)) ec23643_7481_1_517) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_517 Bool.false (nat_lit 24) (ec23643_7481_1_874 e)

private theorem ec23643_7481_1_876 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_356 ec23643_7481_1_465) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_872 e ((ec23643_7481_1_454 e).2.2.2.2.2.2.2.2.2.2.1 ((ec23643_7481_1_454 e).1 ((ec23643_7481_1_301 e).1 ((ec23643_7481_1_263 e).1 ((ec23643_7481_1_149 e).1 (ec23643_7481_1_308 e ec_h0)))) (ec23643_7481_1_650 e)))

private theorem ec23643_7481_1_877 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_484 ec23643_7481_1_516) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_846 e ec_h0 (ec23643_7481_1_807 e ec_h0)

private theorem ec23643_7481_1_878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_522) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_7481_1_635 e ec23643_7481_1_522 Bool.false (nat_lit 1638399) (ec23643_7481_1_876 e ec_h0)

private theorem ec23643_7481_1_879 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_566 ec23643_7481_1_560) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_796 e (ec23643_7481_1_850 e)

private theorem ec23643_7481_1_880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_7481_1_351 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_348 e) ec23643_7481_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_367 ec23643_7481_1_452) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_767 e (ec23643_7481_1_858 e)

private theorem ec23643_7481_1_881 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_7481_1_485 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_252 e) (ec23643_7481_1_450 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_453 ec23643_7481_1_341) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_857 e (ec23643_7481_1_794 e)

private theorem ec23643_7481_1_882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_367 ec23643_7481_1_452) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_880 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec23643_7481_1_348 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_7481_1_348 e) (ec23643_7481_1_650 e)))

private theorem ec23643_7481_1_883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 24)) ec23643_7481_1_507) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_507 Bool.true (nat_lit 24) (ec23643_7481_1_882 e)

private theorem ec23643_7481_1_884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_497 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_512 ec23643_7481_1_497) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_512 ec23643_7481_1_497 Bool.true Bool.true (ec23643_7481_1_883 e)

private theorem ec23643_7481_1_885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_453 ec23643_7481_1_341) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_881 e ((ec23643_7481_1_472 e).2.2.2.2.2.2.2.2.2.2.1 (ec23643_7481_1_651 e))

private theorem ec23643_7481_1_886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.mul (Nat.succ (nat_lit 1638399)) ec23643_7481_1_499) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_635 e ec23643_7481_1_499 Bool.false (nat_lit 1638399) (ec23643_7481_1_885 e)

private theorem ec23643_7481_1_887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_498 ec23643_7481_1_567) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_806 e (ec23643_7481_1_864 e)

private theorem ec23643_7481_1_888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_342 ec23643_7481_1_449) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_821 e (ec23643_7481_1_861 e)

private theorem ec23643_7481_1_889 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_515 ec23643_7481_1_582) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_723 e (ec23643_7481_1_879 e)

private theorem ec23643_7481_1_890 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_489 ec23643_7481_1_569) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_833 e (ec23643_7481_1_868 e)

private theorem ec23643_7481_1_891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_581 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_580 ec23643_7481_1_581) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_580 ec23643_7481_1_581 Bool.false Bool.false (ec23643_7481_1_890 e)

private theorem ec23643_7481_1_892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_483 ec23643_7481_1_520) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_841 e (ec23643_7481_1_875 e)

private theorem ec23643_7481_1_893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_585 ec23643_7481_1_594) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_840 e (ec23643_7481_1_889 e)

private theorem ec23643_7481_1_894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_610 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_611 ec23643_7481_1_610) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_611 ec23643_7481_1_610 Bool.false Bool.true (ec23643_7481_1_893 e)

private theorem ec23643_7481_1_895 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_549 ec23643_7481_1_501) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_871 e (ec23643_7481_1_886 e)

private theorem ec23643_7481_1_896 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_464 ec23643_7481_1_571) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_854 e (ec23643_7481_1_892 e)

private theorem ec23643_7481_1_897 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_512 ec23643_7481_1_497) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_884 e (ec23643_7481_1_888 e)

private theorem ec23643_7481_1_898 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_579 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_573 ec23643_7481_1_579) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_573 ec23643_7481_1_579 Bool.true Bool.false (ec23643_7481_1_897 e)

private theorem ec23643_7481_1_899 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_580 ec23643_7481_1_581) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_891 e (ec23643_7481_1_887 e)

private theorem ec23643_7481_1_900 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_556 ec23643_7481_1_575) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_866 e (ec23643_7481_1_895 e)

private theorem ec23643_7481_1_901 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_593 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_588 ec23643_7481_1_593) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_588 ec23643_7481_1_593 Bool.true Bool.true (ec23643_7481_1_900 e)

private theorem ec23643_7481_1_902 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_573 ec23643_7481_1_579) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_898 e (ec23643_7481_1_896 e)

private theorem ec23643_7481_1_903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_603 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_597 ec23643_7481_1_603) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_597 ec23643_7481_1_603 Bool.true Bool.false (ec23643_7481_1_902 e)

private theorem ec23643_7481_1_904 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_597 ec23643_7481_1_603) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_903 e (ec23643_7481_1_899 e)

private theorem ec23643_7481_1_905 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) ec23643_7481_1_648 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_7481_1_623 e) (Nat.add ec23643_7481_1_641 ec23643_7481_1_648) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_7481_1_633 e ec23643_7481_1_641 ec23643_7481_1_648 Bool.true Bool.true (ec23643_7481_1_904 e)

private theorem ec23643_7481_1_906 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec23643_7481_1_459 e) (ec23643_7481_1_480 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec23643_7481_1_459 e) (ec23643_7481_1_480 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 145600) ec23643_7481_1_138 (ec23643_7481_1_506 e) (Nat.add ec23643_7481_1_492 ec23643_7481_1_558) (ec23643_7481_1_669 e ec_h0 (ec23643_7481_1_536 e ec23643_7481_1_441 ec23643_7481_1_467 Bool.false Bool.false (ec23643_7481_1_536 e ec23643_7481_1_292 ec23643_7481_1_334 Bool.false Bool.false (ec23643_7481_1_544 e ec23643_7481_1_288 Bool.false (nat_lit 349) (ec23643_7481_1_538 e ec23643_7481_1_72 ec23643_7481_1_177 ec23643_7481_1_175 ec23643_7481_1_233 (ec23643_7481_1_540 e ec23643_7481_1_50 ec23643_7481_1_158 (nat_lit 100) (ec23643_7481_1_529 e (nat_lit 1) ec23643_7481_1_50 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 145600)) (ec23643_7481_1_643 e))) (ec23643_7481_1_524 e ec23643_7481_1_89 ec23643_7481_1_177 (ec23643_7481_1_390 e) (ec23643_7481_1_600 e)) ec23643_7481_1_258)) (ec23643_7481_1_544 e ec23643_7481_1_322 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec23643_7481_1_526 e) (ec23643_7481_1_231 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec23643_7481_1_70 e)) ec23643_7481_1_253 ec23643_7481_1_201 (ec23643_7481_1_529 e ec23643_7481_1_127 (ec23643_7481_1_231 e) (ec23643_7481_1_487 e) (ec23643_7481_1_532 e)) (ec23643_7481_1_537 e (ec23643_7481_1_70 e) ec23643_7481_1_191 (nat_lit 3) (ec23643_7481_1_638 e)) (ec23643_7481_1_149 e).2.1))) (ec23643_7481_1_536 e ec23643_7481_1_324 ec23643_7481_1_386 Bool.false Bool.false (ec23643_7481_1_544 e ec23643_7481_1_307 Bool.false (nat_lit 49) (ec23643_7481_1_538 e (ec23643_7481_1_101 e) (ec23643_7481_1_223 e) ec23643_7481_1_204 ec23643_7481_1_244 (ec23643_7481_1_540 e (ec23643_7481_1_70 e) ec23643_7481_1_187 (nat_lit 10) (ec23643_7481_1_529 e ec23643_7481_1_34 (ec23643_7481_1_70 e) ec23643_7481_1_272 (ec23643_7481_1_616 e))) (ec23643_7481_1_524 e ec23643_7481_1_108 (ec23643_7481_1_223 e) (ec23643_7481_1_446 e) (ec23643_7481_1_587 e)) (ec23643_7481_1_161 e))) (ec23643_7481_1_544 e ec23643_7481_1_381 Bool.false (nat_lit 49) (ec23643_7481_1_539 e (ec23643_7481_1_223 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_7481_1_231 e) ec23643_7481_1_214) ec23643_7481_1_241 ec23643_7481_1_304 (ec23643_7481_1_529 e ec23643_7481_1_108 (ec23643_7481_1_223 e) (ec23643_7481_1_446 e) (ec23643_7481_1_587 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec23643_7481_1_526 e) (ec23643_7481_1_231 e) ec23643_7481_1_214 ec23643_7481_1_251 ec23643_7481_1_190 (ec23643_7481_1_524 e ec23643_7481_1_127 (ec23643_7481_1_231 e) (ec23643_7481_1_487 e) (ec23643_7481_1_532 e)) (ec23643_7481_1_537 e ec23643_7481_1_188 ec23643_7481_1_174 (nat_lit 2) (ec23643_7481_1_524 e ec23643_7481_1_7 ec23643_7481_1_188 ec23643_7481_1_115 (ec23643_7481_1_637 e)))) (ec23643_7481_1_249 e (ec23643_7481_1_206 e) (ec23643_7481_1_364 e ec_h0) (ec23643_7481_1_762 e (ec23643_7481_1_905 e (ec23643_7481_1_894 e (ec23643_7481_1_901 e (ec23643_7481_1_633 e ec23643_7481_1_568 ec23643_7481_1_570 Bool.true Bool.true (ec23643_7481_1_633 e ec23643_7481_1_458 ec23643_7481_1_523 Bool.true Bool.false (ec23643_7481_1_635 e ec23643_7481_1_455 Bool.true (nat_lit 1638399) (ec23643_7481_1_855 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec23643_7481_1_480 e) (ec23643_7481_1_459 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec23643_7481_1_459 e) (ec23643_7481_1_480 e) h) (ec23643_7481_1_651 e)))) (ec23643_7481_1_878 e ec_h0)) (ec23643_7481_1_877 e ec_h0)))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma pay (hw : w.Valid) {a b : ℝ} (ha : a ≤ 3)
    (hb : (e.stepPrec w.H/4) * e.mass / 2 ≤ b) :
    e.setup.cost * (e.setup.L + (e.s:ℝ)^2*w.H*a) ≤ e.tick * b := by
  change (((e.s:ℝ)^3)^10)^100 * (e.quota + _) ≤ _
  have hpos := e.quota_pos.le.trans (charge_floor_s841 hw)
  apply le_trans (b := (((e.s:ℝ)^3)^10)^100 * (w.H + (e.s:ℝ)^2*w.H*3))
  · gcongr
    exact charge_floor_s841 hw
  apply le_trans _ (mul_le_mul_of_nonneg_left hb e.tick_nonneg)
  unfold Config.stepPrec
  have base :
      (((e.s:ℝ)^3)^10)^100 * (1 + (e.s:ℝ)^2*3) ≤
        e.tick * (exp ((e.s:ℝ)^10) / 4 * e.mass / 2) := by
    exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec23643_7481_1_459 e) (ec23643_7481_1_480 e)) (ec23643_7481_1_906 e ec_h0)))
  first | (convert mul_le_mul_of_nonneg_right base hpos using 1 <;> first | (with_reducible_and_instances rfl) | ring) | exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right base hpos).trans (le_of_eq (by ring)))

omit [Big e] in
private lemma eval_family {K : Type} [Field K] (σ : qbar →+* K) (x : Param w z → K) :
    (formatted (polyMachine w z).full).map (MvPolynomial.eval₂Hom σ x) =
      formatted (family w z σ x).full := by
  rw [map_formatted, Machine.map_full, eval_polyMachine]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma paid (hw : w.Valid) (hz : z.Valid) (ht : 0 ≤ t) (ht' : t + e.tick ≤ 1)
    (p : Option Nat.Primes) (κ : qbar →+* completedAt p)
    (h : Often e.mass fun a =>
      LocalStep G w z (t + e.tick) (r + 4*e.chip) (κ.comp a.toRingHom)) :
    LostAll G w z t r := by
  obtain ⟨d,ld,md,bd,hd⟩ := apt_weights hw hz
  have nd (v : Emb qbar) := (v.arch_nonneg zero_le_one).trans (bd v)
  have hp : 0 ≤ e.stepPrec w.H/4 := by linarith only [prec_nonneg_s841 hw]
  obtain ⟨k,lk,mk,nk,hk⟩ := h.alloc p κ hp
  have bm : mean qbar d ≤ exp ((e.s:ℝ)^3) * e.mass / 2 :=
    md.trans (by 
                   exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) ec23643_8471_1_276 (ec23643_8471_1_530 e)) (ec23643_8471_1_741_s841 e ec_h0))))
  obtain ⟨j,lj,mj,nj,hj⟩ := thin lk mk nk hk ld nd bm hp (Real.exp_pos _)
  intro K _ _ σ u y ctl
  rw [Down, ← family_pack, ← eval_family]
  refine G.toGame.step_poly _ _ j ht (le_add_of_nonneg_right e.tick_nonneg) ht'
    (ld.const_mul ((e.s:ℝ)^2 * w.H)) lj ?_ nj ?_ ?_ ?_ σ _
  · exact fun v => mul_nonneg (mul_nonneg (sq_nonneg _)
      (e.quota_pos.le.trans (charge_floor_s841 hw))) (nd v)
  · rw [mean_const_mul, add_sub_cancel_left]
    exact pay hw md mj
  · intro v x hx
    rw [eval_family]
    exact formatted_small (family_height_s841 hw (bd v) (hd v) hx)
  · intro v hv x hx
    obtain ⟨hb,he,a,ha,hv⟩ := hj v hv
    have hs : LocalStep G w z (t+e.tick) (r+4*e.chip) v.cHom := by
      subst v
      rw [cHom_galois]
      exact ha
    rw [he,eval_family]
    exact (close_family_s841 hw hb (hd v) hs hx).surface

lemma lost_on_collapse_s841_oai (G : Strategy e.setup)
    {d : ℕ} (h : Collapse w z d)
    (ht : 0 ≤ t)
    (htick : t + (d+1)*e.tick ≤ 1)
    (hchip : r + (d+1)*(4*e.chip) ≤ e.setup.budget) :
    w.Valid ∧ LostAll G w z t r := by
  induction d generalizing w z t r with
  | zero =>
      simp only [Nat.cast_zero, zero_add, one_mul] at htick hchip
      rw [Collapse] at h
      obtain ⟨hw,hz,hl,ho⟩ := h
      refine ⟨hw, paid hw hz ht htick none refHom (ho.mono le_rfl ?_)⟩
      rintro _ ⟨_,hr,he⟩
      exact terminal_step_s841 hw hl hr he htick hchip
  | succ d ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((_+1)*_), ← add_assoc] at htick hchip
      have ht' : t + e.tick ≤ 1 := le_trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) e.tick_nonneg)) htick
      have go {w' z'} (h' : Collapse w' z' d) :
          LostAll G w' z' (t+e.tick) (r+4*e.chip) :=
        (ih h' (add_nonneg ht e.tick_nonneg) htick hchip).2
      rw [Collapse] at h
      obtain ⟨hw,hz,h⟩ := h
      refine ⟨hw, ?_⟩
      rcases h with ⟨hl,ho⟩ | ⟨p,hp,σ,ho⟩
      · refine paid hw hz ht ht' none refHom (ho.mono le_rfl ?_)
        rintro _ ⟨_,_,hr,he,hc⟩
        exact arch_step_s841 hw hl hr he (go hc)
      · refine paid hw hz ht ht' (some ⟨p,hp.out⟩) σ (ho.mono le_rfl ?_)
        rintro _ ⟨_,_,hb,hc⟩
        exact bridge_step_s841 hw hb (go hc)

/-! ## The mobile obstruction -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.lost_on_collapse_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.lost_on_collapse_s841_oai
