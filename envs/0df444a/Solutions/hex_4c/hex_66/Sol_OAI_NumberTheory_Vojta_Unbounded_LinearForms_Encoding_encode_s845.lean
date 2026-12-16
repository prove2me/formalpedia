-- Prove2me | solution 1 for OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.encode_s845
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T07:48:24.43255+00:00
-- url     : https://prove2.me/submissions/6f5b6e54-dcae-4b43-b057-c9e415f73b58

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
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
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Unramified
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
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_fd.hex_64.Def_VojtaUnbounded
import Definitions.hex_c1.hex_fc.Def_OAIQ845VU021
import Theorems.hex_70.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe_s845
import Theorems.hex_49.hex_33.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt_s845
import Theorems.hex_c3.hex_90.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natNLe_s845
import Theorems.hex_9d.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s845
import Theorems.hex_d2.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist_s845
import Theorems.hex_f9.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join_s845
import Theorems.hex_c0.hex_ec.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left_s845
import Theorems.hex_8d.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge_s845
import Theorems.hex_8e.hex_b2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right_s845
import Theorems.hex_ae.hex_94.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_scale_s845
import Theorems.hex_40.hex_3f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single_s845
import Theorems.hex_d2.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL_s845
import Theorems.hex_26.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR_s845
import Theorems.hex_df.hex_4a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s845
import Theorems.hex_56.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s845
import Theorems.hex_55.hex_93.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s845
import Theorems.hex_4a.hex_b1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s845
import Theorems.hex_af.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s845
import Theorems.hex_e3.hex_4e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s845
import Theorems.hex_04.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_s845
import Theorems.hex_b9.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s845
import Theorems.hex_a6.hex_fa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s845
import Theorems.hex_63.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s845
import Theorems.hex_c7.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_s845
import Theorems.hex_2f.hex_df.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s845
import Theorems.hex_e6.hex_37.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s845
import Theorems.hex_96.hex_8a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s845
import Theorems.hex_2e.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s845
import Theorems.hex_b5.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s845
import Theorems.hex_9f.hex_a4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s845
import Theorems.hex_67.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s845
import Theorems.hex_a0.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s845
import Theorems.hex_6f.hex_37.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Project_posLe_s845
import Theorems.hex_54.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s845
import Theorems.hex_4a.hex_27.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_s845
import Theorems.hex_d3.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_s845
import Theorems.hex_63.hex_59.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_s845
import Theorems.hex_15.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_s845
import Theorems.hex_be.hex_d7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_s845
import Theorems.hex_b9.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_s845
import Theorems.hex_f7.hex_4c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_s845
import Theorems.hex_df.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_s845
import Theorems.hex_7a.hex_58.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_s845
import Theorems.hex_db.hex_76.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s845
import Theorems.hex_02.hex_4a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_logTwo_s845
import Theorems.hex_c7.hex_a1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s845
import Theorems.hex_22.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear_s845
import Theorems.hex_3a.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_s845
import Theorems.hex_b7.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_s845
import Theorems.hex_2f.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_s845
import Theorems.hex_81.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt_s845
import Theorems.hex_d8.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s845
import Theorems.hex_a5.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s845
import Theorems.hex_58.hex_1f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s845
import Theorems.hex_3e.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s845
import Theorems.hex_71.hex_fc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_max_rules_s845
import Theorems.hex_29.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s845
import Theorems.hex_f6.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_add_s845
import Theorems.hex_9e.hex_48.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_ceil_s845
import Theorems.hex_e3.hex_86.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul_s845
import Theorems.hex_f6.hex_4f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_s845
import Theorems.hex_67.hex_fc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s845
import Theorems.hex_7f.hex_40.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s845
import Theorems.hex_b4.hex_89.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_pow_rules_s845
import Theorems.hex_a6.hex_14.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_rpow_rules_s845
import Theorems.hex_10.hex_09.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_growth_s845
import Theorems.hex_92.hex_3d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_mul_rules_s845
import Theorems.hex_fb.hex_71.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s845
import Theorems.hex_06.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_s845
import Theorems.hex_bb.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s845
import Theorems.hex_ad.hex_40.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s845
import Theorems.hex_d6.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s845
import Theorems.hex_e7.hex_a3.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s845
import Theorems.hex_f2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Exponential_RR_K_SpanCost_log_rootDiscr_s845
import Theorems.hex_a6.hex_e9.Thm_OAI_NumberTheory_Transcendence_Exponential_RR_K_SpanCost_root_one_le_s845
import Theorems.hex_44.hex_15.Thm_OAI_NumberTheory_Vojta_Unbounded_LinearForms_Encoding_of_params_s845
import Theorems.hex_2b.hex_5d.Thm_ec65329_3861_1_102_s845
import Theorems.hex_26.hex_ac.Thm_ec65329_3861_1_220_s845
import Theorems.hex_d1.hex_c7.Thm_ec65329_3861_1_248_s845
import Theorems.hex_8f.hex_f1.Thm_ec65329_3861_1_258_s845
import Theorems.hex_9a.hex_4d.Thm_ec65329_3861_1_261_s845
import Theorems.hex_47.hex_57.Thm_ec65329_3861_1_264_s845
import Theorems.hex_aa.hex_19.Thm_ec65329_3861_1_274_s845
import Theorems.hex_0c.hex_85.Thm_ec65329_3861_1_276_s845
import Theorems.hex_6a.hex_aa.Thm_ec65329_3861_1_277_s845
import Theorems.hex_05.hex_30.Thm_ec65329_3861_1_278_s845
import Theorems.hex_f6.hex_36.Thm_ec65329_3861_1_279_s845
import Theorems.hex_46.hex_38.Thm_ec65329_3861_1_280_s845
import Theorems.hex_5f.hex_cb.Thm_ec65329_3861_1_281_s845
import Theorems.hex_18.hex_53.Thm_ec65329_3861_1_282_s845
import Theorems.hex_63.hex_7d.Thm_ec65329_3861_1_283_s845
import Theorems.hex_f0.hex_d4.Thm_ec65329_3861_1_284_s845
import Theorems.hex_70.hex_87.Thm_ec65329_3861_1_285_s845
import Theorems.hex_c8.hex_dd.Thm_ec65329_3861_1_83_s845
import Theorems.hex_ae.hex_14.Thm_ec65329_3861_1_86_s845
import Theorems.hex_7f.hex_cb.Thm_ec65329_3962_1_1034_s845
import Theorems.hex_2e.hex_77.Thm_ec65329_3962_1_1049_s845
import Theorems.hex_9f.hex_27.Thm_ec65329_3962_1_1097_s845
import Theorems.hex_5b.hex_3d.Thm_ec65329_3962_1_144_s845
import Theorems.hex_99.hex_83.Thm_ec65329_3962_1_158_s845
import Theorems.hex_0e.hex_1e.Thm_ec65329_3962_1_202_s845
import Theorems.hex_01.hex_93.Thm_ec65329_3962_1_215_s845
import Theorems.hex_40.hex_e1.Thm_ec65329_3962_1_255_s845
import Theorems.hex_a5.hex_07.Thm_ec65329_3962_1_258_s845
import Theorems.hex_64.hex_d4.Thm_ec65329_3962_1_394_s845
import Theorems.hex_79.hex_3c.Thm_ec65329_3962_1_483_s845
import Theorems.hex_f4.hex_4d.Thm_ec65329_3962_1_580_s845
import Theorems.hex_22.hex_c6.Thm_ec65329_3962_1_593_s845
import Theorems.hex_ef.hex_6f.Thm_ec65329_3962_1_597_s845
import Theorems.hex_c3.hex_bf.Thm_ec65329_3962_1_606_s845
import Theorems.hex_9b.hex_63.Thm_ec65329_3962_1_607_s845
import Theorems.hex_ba.hex_5b.Thm_ec65329_3962_1_686_s845
import Theorems.hex_17.hex_14.Thm_ec65329_3962_1_77_s845
import Theorems.hex_b8.hex_9a.Thm_ec65329_3962_1_807_s845
import Theorems.hex_b7.hex_f2.Thm_ec65329_3962_1_887_s845
import Theorems.hex_e3.hex_58.Thm_ec65329_3962_1_899_s845
import Theorems.hex_a3.hex_6e.Thm_ec65329_3962_1_900_s845
import Theorems.hex_76.hex_cc.Thm_ec65329_3962_1_901_s845
import Theorems.hex_6c.hex_35.Thm_ec65329_3962_1_909_s845
import Theorems.hex_06.hex_e6.Thm_ec65329_3962_1_984_s845
import Theorems.hex_bc.hex_dc.Thm_ec65329_3962_1_987_s845
import Theorems.hex_8c.hex_ca.Thm_ec65329_3962_1_998_s845
import Theorems.hex_a8.hex_c3.Thm_ec65329_3962_1_999_s845
import Theorems.hex_8d.hex_09.Thm_ec65329_4070_1_123_s845
import Theorems.hex_07.hex_76.Thm_ec65329_4070_1_126_s845
import Theorems.hex_55.hex_94.Thm_ec65329_4070_1_184_s845
import Theorems.hex_80.hex_02.Thm_ec65329_4070_1_192_s845
import Theorems.hex_ff.hex_a4.Thm_ec65329_4070_1_204_s845
import Theorems.hex_9b.hex_1c.Thm_ec65329_4070_1_205_s845
import Theorems.hex_4c.hex_87.Thm_ec65329_4070_1_319_s845
import Theorems.hex_f6.hex_68.Thm_ec65329_4070_1_394_s845
import Theorems.hex_84.hex_d2.Thm_ec65329_4070_1_45_s845
import Theorems.hex_ba.hex_61.Thm_ec65329_4070_1_526_s845
import Theorems.hex_e1.hex_62.Thm_ec65329_4070_1_541_s845
import Theorems.hex_90.hex_84.Thm_ec65329_4070_1_550_s845
import Theorems.hex_b6.hex_de.Thm_ec65329_4070_1_551_s845
import Theorems.hex_50.hex_52.Thm_ec65329_4070_1_552_s845
import Theorems.hex_bf.hex_af.Thm_ec65329_4070_1_642_s845
import Theorems.hex_22.hex_b7.Thm_ec65329_4070_1_714_s845
import Theorems.hex_71.hex_80.Thm_ec65329_4070_1_791_s845
import Theorems.hex_aa.hex_38.Thm_ec65329_4070_1_796_s845
import Theorems.hex_bb.hex_f8.Thm_ec65329_4070_1_797_s845
import Theorems.hex_e7.hex_1a.Thm_ec65329_4070_1_799_s845
import Theorems.hex_1c.hex_82.Thm_ec65329_4070_1_804_s845
import Theorems.hex_c4.hex_4e.Thm_ec65329_4070_1_851_s845
import Theorems.hex_54.hex_9f.Thm_ec65329_4070_1_858_s845
import Theorems.hex_c2.hex_66.Thm_ec65329_4070_1_859_s845
import Theorems.hex_2f.hex_4c.Thm_ec65329_4070_1_860_s845
import Theorems.hex_09.hex_06.Thm_ec65329_4070_1_874_s845
import Theorems.hex_c1.hex_51.Thm_ec65329_4070_1_879_s845
import Theorems.hex_e9.hex_c7.Thm_ec65329_4298_1_160_s845
import Theorems.hex_ae.hex_fd.Thm_ec65329_4298_1_44_s845
import Theorems.hex_c7.hex_d5.Thm_ec65329_4298_1_70_s845
import Theorems.hex_6b.hex_8b.Thm_ec65329_4298_1_72_s845

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

theorem powEven (k : ℕ) : Even (k + k) := ⟨_, rfl⟩

theorem powEvenRules (x : ℝ) (n : ℕ) (hn : Even n) :
    0 ≤ x ^ n ∧ (x < 0 → 0 < x ^ n) :=
  ⟨hn.pow_nonneg x, fun h => lt_of_le_of_ne (hn.pow_nonneg x) (pow_ne_zero n h.ne).symm⟩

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

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem weaken (a b : ℝ) (h : a < b) : a ≤ b := le_of_lt h

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
-- module Solutions.OAIQ845VU.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

theorem revEq (f : P → a = b) (x : b < a) (p : P) : False := x.ne' (f p)
end

theorem splitGuard (a b : ℝ) (h : a ≤ b → False) (g : b < a → False) : False :=
  (le_or_gt a b).elim h g

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ845VU.Transcendence_Shared_PolyAction_Coords
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinates and monomial evaluation

Basic conversions between polynomials of total degree ≤ d and coordinate vectors
indexed by `Mon σ d`; evaluation on these vectors is dot product with `evalVec d x`.

We include the option-variable description useful for homogenization and for the
monomial count.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {d : ℕ}

theorem Mon.card [Fintype σ] :
    Fintype.card (Mon σ d) = (d + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  rw [Fintype.card_congr (Mon.homogEquiv.trans (Sym.equivNatSum (Option σ) d).symm),
      Sym.card_sym_eq_choose, Fintype.card_option,
      show Fintype.card σ + 1 + d - 1 = d + Fintype.card σ by omega, Nat.choose_symm_add]

open MvPolynomial

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_Existence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proof of the encoding lemma

Choosing the degrees and estimating the costs.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open NumberField Real OAI.NumberTheory.Transcendence.PolyAction

lemma mon_count (ℓ n : ℕ) :
    n ^ ℓ ≤ Fintype.card (Mon (Fin ℓ) (ℓ * n)) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos ℓ)
  rw [Mon.card, Fintype.card_fin, ← Nat.descFactorial_eq_factorial_mul_choose]
  refine (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)).trans ?_
  rw [← mul_pow]
  exact le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_sub_le_descFactorial _ _)

variable {ℓ s : ℕ}

open OAI.NumberTheory.Transcendence.Exponential.RR.K.SpanCost

theorem _root_.ec65329_3529_1_99 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_3529_1_17 ec65329_3529_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec65329_3529_1_17 ec65329_3529_1_82) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3529_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 404) ec65329_3529_1_17 ec65329_3529_1_82

theorem _root_.ec65329_3529_1_100 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_3529_1_17 ec65329_3529_1_82 ec65329_3529_1_17 ec65329_3529_1_82 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 404) ec65329_3529_1_17 ec65329_3529_1_82

theorem _root_.ec65329_3529_1_101 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_3529_1_17 ec65329_3529_1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec65329_3529_1_17 ec65329_3529_1_82) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3529_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 404) ec65329_3529_1_17 ec65329_3529_1_82

theorem _root_.ec65329_3529_1_152 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_3529_1_17 ec65329_3529_1_82 ec65329_3529_1_0 ec65329_3529_1_48 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 404) ec65329_3529_1_17 ec65329_3529_1_82 ec65329_3529_1_0 ec65329_3529_1_65 ec65329_3529_1_48 ec65329_3529_1_100

theorem _root_.ec65329_3861_1_63 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2212) ec65329_3861_1_38) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2212) ec65329_3861_1_38 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2212) ec65329_3861_1_38 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3861_1_38 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 2212) ec65329_3861_1_38

theorem _root_.ec65329_3861_1_80 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2212) ec65329_3861_1_38), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2212) ec65329_3861_1_38 s ec65329_3861_1_38 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 2212) ec65329_3861_1_38

theorem _root_.ec65329_3861_1_84 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2212) ec65329_3861_1_38) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2212) ec65329_3861_1_38 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2212) ec65329_3861_1_38 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 2212) ec65329_3861_1_38

theorem _root_.ec65329_3861_1_109 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) ec65329_3861_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec65329_3861_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1892) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec65329_3861_1_69 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 1892) ec65329_3861_1_69

theorem _root_.ec65329_3861_1_111 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) ec65329_3861_1_69), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec65329_3861_1_69 s ec65329_3861_1_69 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 1892) ec65329_3861_1_69

theorem _root_.ec65329_3861_1_119 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) ec65329_3861_1_69) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec65329_3861_1_69 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1892) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1892) ec65329_3861_1_69 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3861_1_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 1892) ec65329_3861_1_69

theorem _root_.ec65329_3861_1_130 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3861_1_61 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec65329_3861_1_61 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.true)

theorem _root_.ec65329_3861_1_221 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3912) ec65329_3861_1_36 ec65329_3861_1_211 ec65329_3861_1_36 ec65329_3861_1_211 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 3912) ec65329_3861_1_36 ec65329_3861_1_211

theorem _root_.ec65329_3861_1_222 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3912) ec65329_3861_1_36 ec65329_3861_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3912) ec65329_3861_1_36 ec65329_3861_1_211) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3861_1_36 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 3912) ec65329_3861_1_36 ec65329_3861_1_211

theorem _root_.ec65329_3861_1_225 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_224 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_224 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec65329_3861_1_224

theorem _root_.ec65329_3861_1_226 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_224 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_224 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_3861_1_224

theorem _root_.ec65329_3861_1_227 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3861_1_224 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3861_1_224 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_3861_1_224

theorem _root_.ec65329_3861_1_246 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec65329_3861_1_78 ec65329_3861_1_233 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec65329_3861_1_78 ec65329_3861_1_233) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3861_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 2724) ec65329_3861_1_78 ec65329_3861_1_233

theorem _root_.ec65329_3861_1_247 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec65329_3861_1_78 ec65329_3861_1_233 ec65329_3861_1_78 ec65329_3861_1_233 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 2724) ec65329_3861_1_78 ec65329_3861_1_233

theorem _root_.ec65329_3861_1_249 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_244 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_244 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3861_1_244 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 ec65329_3861_1_244

theorem _root_.ec65329_3861_1_250 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3861_1_244 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3861_1_244 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_3861_1_244

theorem _root_.ec65329_3861_1_251 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_244 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_244 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_3861_1_244

theorem _root_.ec65329_3861_1_252 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_244 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_244 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec65329_3861_1_244

theorem _root_.ec65329_3861_1_254 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3861_1_244 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3861_1_244 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3861_1_244 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_3861_1_244

theorem _root_.ec65329_3861_1_255 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec65329_3861_1_43 ec65329_3861_1_238 ec65329_3861_1_43 ec65329_3861_1_238 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 5776) ec65329_3861_1_43 ec65329_3861_1_238

theorem _root_.ec65329_3861_1_260 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2212) ec65329_3861_1_38 ec65329_3861_1_237 ec65329_3861_1_38 ec65329_3861_1_237 :=
  ec65329_3861_1_80 ec65329_3861_1_237

theorem _root_.ec65329_3861_1_262 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec65329_3861_1_43 ec65329_3861_1_238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec65329_3861_1_43 ec65329_3861_1_238) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3861_1_43 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 5776) ec65329_3861_1_43 ec65329_3861_1_238

theorem _root_.ec65329_3861_1_265 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_263 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_263 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec65329_3861_1_263

theorem _root_.ec65329_3861_1_266 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_256 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_256 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec65329_3861_1_256

theorem _root_.ec65329_3861_1_267 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_256 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_256 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_3861_1_256

theorem _root_.ec65329_3861_1_268 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_256 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_256 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3861_1_256 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 ec65329_3861_1_256

theorem _root_.ec65329_3861_1_269 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_263 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3861_1_263 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_3861_1_263

theorem _root_.ec65329_3861_1_270 :
    @LE.le Real Real.instLE ec65329_3861_1_29 ec65329_3861_1_187 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec65329_3861_1_187 ec65329_3861_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec65329_3861_1_187 ec65329_3861_1_29 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo_s845)

theorem _root_.ec65329_3962_1_51 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_s845 Bool.false Bool.false Bool.false (nat_lit 0)

theorem _root_.ec65329_3962_1_133 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 64) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_s845 Bool.false (nat_lit 64) (nat_lit 6) (nat_lit 2) ((by decide +kernel))

theorem _root_.ec65329_3962_1_136 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_s845 Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel))

theorem _root_.ec65329_3962_1_139 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_73 → @LE.le Real Real.instLE ec65329_3962_1_73 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_73

theorem _root_.ec65329_3962_1_153 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) ec65329_3962_1_107), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6740) ec65329_3962_1_107 s ec65329_3962_1_107 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 6740) ec65329_3962_1_107

theorem _root_.ec65329_3962_1_160 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) ec65329_3962_1_107) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6740) ec65329_3962_1_107 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6740) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6740) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6740) ec65329_3962_1_107 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 6740) ec65329_3962_1_107

theorem _root_.ec65329_3962_1_183 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) ec65329_3962_1_107) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6740) ec65329_3962_1_107 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6740) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6740) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6740) ec65329_3962_1_107 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_107 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 6740) ec65329_3962_1_107

theorem _root_.ec65329_3962_1_191 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_129 → @LE.le Real Real.instLE ec65329_3962_1_129 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_129

theorem _root_.ec65329_3962_1_200 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) ec65329_3962_1_181), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5460) ec65329_3962_1_181 s ec65329_3962_1_181 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 5460) ec65329_3962_1_181

theorem _root_.ec65329_3962_1_210 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) ec65329_3962_1_181) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5460) ec65329_3962_1_181 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5460) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5460) ec65329_3962_1_181 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_181 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 5460) ec65329_3962_1_181

theorem _root_.ec65329_3962_1_239 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) ec65329_3962_1_181) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5460) ec65329_3962_1_181 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5460) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5460) ec65329_3962_1_181 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 5460) ec65329_3962_1_181

theorem _root_.ec65329_3962_1_252 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_129 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec65329_3962_1_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false)

theorem _root_.ec65329_3962_1_325 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec65329_3962_1_33 ec65329_3962_1_236 ec65329_3962_1_33 ec65329_3962_1_236 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 4) ec65329_3962_1_33 ec65329_3962_1_236

theorem _root_.ec65329_3962_1_337 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_324 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 ec65329_3962_1_324

theorem _root_.ec65329_3962_1_485 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec65329_3962_1_99 ec65329_3962_1_419 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 317544) ec65329_3962_1_99 ec65329_3962_1_419) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_99 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 317544) ec65329_3962_1_99 ec65329_3962_1_419

theorem _root_.ec65329_3962_1_486 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec65329_3962_1_99 ec65329_3962_1_419 ec65329_3962_1_99 ec65329_3962_1_419 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 317544) ec65329_3962_1_99 ec65329_3962_1_419

theorem _root_.ec65329_3962_1_487 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3962_1_484 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3962_1_484 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_3962_1_484

theorem _root_.ec65329_3962_1_490 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_484 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec65329_3962_1_484

theorem _root_.ec65329_3962_1_493 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_484 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_3962_1_484

theorem _root_.ec65329_3962_1_499 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_3962_1_49 ec65329_3962_1_449 ec65329_3962_1_49 ec65329_3962_1_449 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 404) ec65329_3962_1_49 ec65329_3962_1_449

theorem _root_.ec65329_3962_1_501 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_3962_1_49 ec65329_3962_1_449 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec65329_3962_1_49 ec65329_3962_1_449) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 404) ec65329_3962_1_49 ec65329_3962_1_449

theorem _root_.ec65329_3962_1_503 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_3962_1_49 ec65329_3962_1_449 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec65329_3962_1_49 ec65329_3962_1_449) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_49 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 404) ec65329_3962_1_49 ec65329_3962_1_449

theorem _root_.ec65329_3962_1_573 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21970000) ec65329_3962_1_184 ec65329_3962_1_513 ec65329_3962_1_184 ec65329_3962_1_513 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 21970000) ec65329_3962_1_184 ec65329_3962_1_513

theorem _root_.ec65329_3962_1_582 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21970000) ec65329_3962_1_184 ec65329_3962_1_513 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21970000) ec65329_3962_1_184 ec65329_3962_1_513) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_184 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 21970000) ec65329_3962_1_184 ec65329_3962_1_513

theorem _root_.ec65329_3962_1_583 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3962_1_572 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3962_1_572 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_3962_1_572

theorem _root_.ec65329_3962_1_584 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3962_1_572 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3962_1_572 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3962_1_572 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_3962_1_572

theorem _root_.ec65329_3962_1_585 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_572 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_572 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec65329_3962_1_572

theorem _root_.ec65329_3962_1_587 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_572 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_572 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3962_1_572 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec65329_3962_1_572

theorem _root_.ec65329_3962_1_588 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_572 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_572 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_3962_1_572

theorem _root_.ec65329_3962_1_595 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec65329_3962_1_111 ec65329_3962_1_534 ec65329_3962_1_111 ec65329_3962_1_534 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 503944) ec65329_3962_1_111 ec65329_3962_1_534

theorem _root_.ec65329_3962_1_600 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec65329_3962_1_113 ec65329_3962_1_535 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec65329_3962_1_113 ec65329_3962_1_535) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 1076) ec65329_3962_1_113 ec65329_3962_1_535

theorem _root_.ec65329_3962_1_603 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec65329_3962_1_113 ec65329_3962_1_535 ec65329_3962_1_113 ec65329_3962_1_535 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 1076) ec65329_3962_1_113 ec65329_3962_1_535

theorem _root_.ec65329_3962_1_604 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec65329_3962_1_111 ec65329_3962_1_534 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec65329_3962_1_111 ec65329_3962_1_534) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_3962_1_111 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 503944) ec65329_3962_1_111 ec65329_3962_1_534

theorem _root_.ec65329_3962_1_609 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6740) ec65329_3962_1_107 ec65329_3962_1_537 ec65329_3962_1_107 ec65329_3962_1_537 :=
  ec65329_3962_1_153 ec65329_3962_1_537

theorem _root_.ec65329_3962_1_610 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_596 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_596 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec65329_3962_1_596

theorem _root_.ec65329_3962_1_611 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_599 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_599 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec65329_3962_1_599

theorem _root_.ec65329_3962_1_612 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_589 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec65329_3962_1_589

theorem _root_.ec65329_3962_1_613 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_3962_1_589

theorem _root_.ec65329_3962_1_614 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_599 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_599 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_3962_1_599

theorem _root_.ec65329_3962_1_615 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3962_1_596 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_3962_1_596 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_3962_1_596

theorem _root_.ec65329_3962_1_616 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_596 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_3962_1_596 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_3962_1_596

theorem _root_.ec65329_3962_1_831 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_3962_1_49 ec65329_3962_1_449 ec65329_3962_1_6 ec65329_3962_1_207 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 404) ec65329_3962_1_49 ec65329_3962_1_449 ec65329_3962_1_6 ec65329_3962_1_350 ec65329_3962_1_207 ec65329_3962_1_499

theorem _root_.ec65329_4070_1_87 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_s845 Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel))

theorem _root_.ec65329_4070_1_108 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4070_1_63 → @LE.le Real Real.instLE ec65329_4070_1_63 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4070_1_63

theorem _root_.ec65329_4070_1_125 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) ec65329_4070_1_78) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6740) ec65329_4070_1_78 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6740) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6740) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6740) ec65329_4070_1_78 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 6740) ec65329_4070_1_78

theorem _root_.ec65329_4070_1_131 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) ec65329_4070_1_78), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6740) ec65329_4070_1_78 s ec65329_4070_1_78 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 6740) ec65329_4070_1_78

theorem _root_.ec65329_4070_1_139 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) ec65329_4070_1_78) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6740) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6740) ec65329_4070_1_78 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6740) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6740) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6740) ec65329_4070_1_78 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4070_1_78 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 6740) ec65329_4070_1_78

theorem _root_.ec65329_4070_1_146 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4070_1_86 → @LE.le Real Real.instLE ec65329_4070_1_86 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4070_1_86

theorem _root_.ec65329_4070_1_163 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) ec65329_4070_1_127) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5460) ec65329_4070_1_127 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5460) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5460) ec65329_4070_1_127 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 5460) ec65329_4070_1_127

theorem _root_.ec65329_4070_1_171 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) ec65329_4070_1_127), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5460) ec65329_4070_1_127 s ec65329_4070_1_127 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 5460) ec65329_4070_1_127

theorem _root_.ec65329_4070_1_199 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) ec65329_4070_1_127) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5460) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5460) ec65329_4070_1_127 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5460) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5460) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5460) ec65329_4070_1_127 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4070_1_127 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 5460) ec65329_4070_1_127

theorem _root_.ec65329_4070_1_203 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4070_1_86 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec65329_4070_1_86 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false)

theorem _root_.ec65329_4070_1_393 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec65329_4070_1_81 ec65329_4070_1_347 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 317544) ec65329_4070_1_81 ec65329_4070_1_347) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4070_1_81 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 317544) ec65329_4070_1_81 ec65329_4070_1_347

theorem _root_.ec65329_4070_1_397 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec65329_4070_1_81 ec65329_4070_1_347 ec65329_4070_1_81 ec65329_4070_1_347 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 317544) ec65329_4070_1_81 ec65329_4070_1_347

theorem _root_.ec65329_4070_1_399 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_4070_1_391

theorem _root_.ec65329_4070_1_400 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_4070_1_391 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_4070_1_391 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_4070_1_391

theorem _root_.ec65329_4070_1_402 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_391 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_391 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec65329_4070_1_391

theorem _root_.ec65329_4070_1_408 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_4070_1_36 ec65329_4070_1_364 ec65329_4070_1_36 ec65329_4070_1_364 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 404) ec65329_4070_1_36 ec65329_4070_1_364

theorem _root_.ec65329_4070_1_409 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_4070_1_36 ec65329_4070_1_364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec65329_4070_1_36 ec65329_4070_1_364) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4070_1_36 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 404) ec65329_4070_1_36 ec65329_4070_1_364

theorem _root_.ec65329_4070_1_411 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_4070_1_36 ec65329_4070_1_364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec65329_4070_1_36 ec65329_4070_1_364) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4070_1_36 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 404) ec65329_4070_1_36 ec65329_4070_1_364

theorem _root_.ec65329_4070_1_423 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec65329_4070_1_48 ec65329_4070_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec65329_4070_1_48 ec65329_4070_1_377) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4070_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 680) ec65329_4070_1_48 ec65329_4070_1_377

theorem _root_.ec65329_4070_1_425 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec65329_4070_1_48 ec65329_4070_1_377 ec65329_4070_1_48 ec65329_4070_1_377 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 680) ec65329_4070_1_48 ec65329_4070_1_377

theorem _root_.ec65329_4070_1_426 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec65329_4070_1_48 ec65329_4070_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec65329_4070_1_48 ec65329_4070_1_377) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4070_1_48 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 680) ec65329_4070_1_48 ec65329_4070_1_377

theorem _root_.ec65329_4070_1_438 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_424 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec65329_4070_1_424

theorem _root_.ec65329_4070_1_439 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_4070_1_424

theorem _root_.ec65329_4070_1_522 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21970000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21970000) ec65329_4070_1_141 ec65329_4070_1_428 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21970000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21970000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21970000) ec65329_4070_1_141 ec65329_4070_1_428) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4070_1_141 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 21970000) ec65329_4070_1_141 ec65329_4070_1_428

theorem _root_.ec65329_4070_1_524 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21970000) ec65329_4070_1_141 ec65329_4070_1_428 ec65329_4070_1_141 ec65329_4070_1_428 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 21970000) ec65329_4070_1_141 ec65329_4070_1_428

theorem _root_.ec65329_4070_1_531 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_4070_1_530

theorem _root_.ec65329_4070_1_532 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_4070_1_530 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_4070_1_530 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_4070_1_530

theorem _root_.ec65329_4070_1_533 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_530 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_4070_1_530 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec65329_4070_1_530

theorem _root_.ec65329_4070_1_535 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_530 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_530 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec65329_4070_1_530

theorem _root_.ec65329_4070_1_536 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_4070_1_530 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_4070_1_530 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_4070_1_530 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_4070_1_530

theorem _root_.ec65329_4070_1_537 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec65329_4070_1_75 ec65329_4070_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec65329_4070_1_75 ec65329_4070_1_466) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4070_1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 1076) ec65329_4070_1_75 ec65329_4070_1_466

theorem _root_.ec65329_4070_1_543 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6740) ec65329_4070_1_78 ec65329_4070_1_468 ec65329_4070_1_78 ec65329_4070_1_468 :=
  ec65329_4070_1_131 ec65329_4070_1_468

theorem _root_.ec65329_4070_1_544 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec65329_4070_1_75 ec65329_4070_1_466 ec65329_4070_1_75 ec65329_4070_1_466 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 1076) ec65329_4070_1_75 ec65329_4070_1_466

theorem _root_.ec65329_4070_1_547 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec65329_4070_1_66 ec65329_4070_1_467 ec65329_4070_1_66 ec65329_4070_1_467 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 503944) ec65329_4070_1_66 ec65329_4070_1_467

theorem _root_.ec65329_4070_1_560 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec65329_4070_1_66 ec65329_4070_1_467 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec65329_4070_1_66 ec65329_4070_1_467) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4070_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 503944) ec65329_4070_1_66 ec65329_4070_1_467

theorem _root_.ec65329_4070_1_562 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_545 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_545 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_4070_1_545

theorem _root_.ec65329_4070_1_563 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_545 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_545 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec65329_4070_1_545

theorem _root_.ec65329_4070_1_564 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_538 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_538 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec65329_4070_1_538

theorem _root_.ec65329_4070_1_565 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_539 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_539 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 ec65329_4070_1_539

theorem _root_.ec65329_4070_1_566 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_538 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_538 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_4070_1_538

theorem _root_.ec65329_4070_1_567 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_4070_1_539 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec65329_4070_1_539 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_4070_1_539

theorem _root_.ec65329_4070_1_568 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_539 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec65329_4070_1_539 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_4070_1_539

theorem _root_.ec65329_4070_1_736 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_4070_1_36 ec65329_4070_1_364 ec65329_4070_1_4 ec65329_4070_1_161 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 404) ec65329_4070_1_36 ec65329_4070_1_364 ec65329_4070_1_4 ec65329_4070_1_283 ec65329_4070_1_161 ec65329_4070_1_408

theorem _root_.ec65329_4070_1_746 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec65329_4070_1_48 ec65329_4070_1_377 ec65329_4070_1_26 ec65329_4070_1_166 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 680) ec65329_4070_1_48 ec65329_4070_1_377 ec65329_4070_1_26 ec65329_4070_1_288 ec65329_4070_1_166 ec65329_4070_1_425

theorem _root_.ec65329_4298_1_34 :
    ∀ (b : Nat), @LE.le Nat instLENat ec65329_4298_1_32 b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec65329_4298_1_32) (@Nat.cast Real Real.instNatCast b) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe_s845 ec65329_4298_1_32

theorem _root_.ec65329_4298_1_51 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4100) ec65329_4298_1_31) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4100) ec65329_4298_1_31 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4100) ec65329_4298_1_31 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 4100) ec65329_4298_1_31

theorem _root_.ec65329_4298_1_53 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4100) ec65329_4298_1_31) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4100) ec65329_4298_1_31 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4100) ec65329_4298_1_31 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4298_1_31 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 4100) ec65329_4298_1_31

theorem _root_.ec65329_4298_1_57 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4100) ec65329_4298_1_31), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4100) ec65329_4298_1_31 s ec65329_4298_1_31 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 4100) ec65329_4298_1_31

theorem _root_.ec65329_4298_1_62 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4298_1_38 → @LE.le Real Real.instLE ec65329_4298_1_38 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4298_1_38

theorem _root_.ec65329_4298_1_68 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec65329_4298_1_47) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec65329_4298_1_47 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec65329_4298_1_47 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 12) ec65329_4298_1_47

theorem _root_.ec65329_4298_1_73 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec65329_4298_1_47) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec65329_4298_1_47 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec65329_4298_1_47 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4298_1_47 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 12) ec65329_4298_1_47

theorem _root_.ec65329_4298_1_81 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec65329_4298_1_47), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec65329_4298_1_47 s ec65329_4298_1_47 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 12) ec65329_4298_1_47

theorem _root_.ec65329_4298_1_83 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4298_1_58 → @LE.le Real Real.instLE ec65329_4298_1_58 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4298_1_58

theorem _root_.ec65329_4298_1_146 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_4298_1_24 ec65329_4298_1_142 ec65329_4298_1_24 ec65329_4298_1_142 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 404) ec65329_4298_1_24 ec65329_4298_1_142

theorem _root_.ec65329_4298_1_148 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_4298_1_24 ec65329_4298_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec65329_4298_1_24 ec65329_4298_1_142) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec65329_4298_1_24 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 404) ec65329_4298_1_24 ec65329_4298_1_142

theorem _root_.ec65329_4298_1_149 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_4298_1_24 ec65329_4298_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec65329_4298_1_24 ec65329_4298_1_142) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_4298_1_24 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 404) ec65329_4298_1_24 ec65329_4298_1_142

theorem _root_.ec65329_4298_1_222 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec65329_4298_1_24 ec65329_4298_1_142 ec65329_4298_1_2 ec65329_4298_1_90 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 404) ec65329_4298_1_24 ec65329_4298_1_142 ec65329_4298_1_2 ec65329_4298_1_116 ec65329_4298_1_90 ec65329_4298_1_146

set_option maxRecDepth 4000000 in
/-- Given `3 / ℓ ≤ u`, we can encode in `ℓ + 1` variables. -/
lemma encode_s845_oai (hs : 0 < s) (hℓ : 0 < ℓ) (u : ℝ) (hu : 3 / ℓ ≤ u)
    (k : ℝ) (hk : 100 ≤ k) (hℓk : ℓ ≤ k) (hsk : s ≤ k)
    (hjk : Fintype.card (Mon (Fin ℓ) (s - 1)) ≤ k)
    (L : Type) [Field L] [NumberField L] (y : 𝓞 L) (J : ℝ)
    (hJ : 0 ≤ J) (hy : ∀ v : InfinitePlace L, v (y : L) ≤ exp J) :
    Encoded s (ℓ + 1) y J (k ^ 100 * cost u L) := by
  let d := Module.finrank ℚ L
  let j := Fintype.card (Mon (Fin ℓ) (s - 1))
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast Module.finrank_pos
  have hj : 1 ≤ j := Fintype.card_pos
  change j ≤ k at hjk
  have he : log (rootDiscr L) = normalizedLogDiscriminant L := by
    simp [normalizedLogDiscriminant, log_rootDiscr_s845]
  have hr := root_one_le_s845 L
  have hδ : 0 ≤ normalizedLogDiscriminant L := he ▸ Real.log_nonneg hr

  let X := (d : ℝ) ^ (ℓ : ℝ)⁻¹
  have hX : 1 ≤ X := one_le_rpow hd (by positivity)
  have heq : X ^ ℓ = (d : ℝ) := rpow_inv_natCast_pow (by positivity) hℓ.ne'
  have hcub : X ^ 3 ≤ (d : ℝ) ^ u := by
    unfold X
    rw [← rpow_mul_natCast (by positivity : (0 : ℝ) ≤ d)]
    refine rpow_le_rpow_of_exponent_le hd ?_
    simpa [div_eq_mul_inv, mul_comm] using hu

  let m := ℓ * ⌈X⌉₊
  have hm : 1 ≤ m ∧ m ≤ k ^ 2 * X := by exact (by rename_i ec_h0 ec_h1; exact (let cse_0 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules_s845 X ec65329_3529_1_22;
let cse_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true X;
let cse_2 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true k;
let cse_3 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec65329_3529_1_5 ℓ);
let cse_4 := @Max.max Real Real.instMax X ec65329_3529_1_22;
let cse_5 := OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3529_1_23 X OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 hX;
let cse_6 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_4;
let cse_7 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s845 Bool.true k ec65329_3529_1_13 ((by decide +kernel))).2;
let cse_8 := @Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) X;
let cse_9 := ec65329_3529_1_5 cse_8;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul_s845 ℓ cse_8;
let cse_11 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_9;
let cse_12 := @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) k ec65329_3529_1_13;
let cse_13 := ec65329_3529_1_29 (ec65329_3529_1_5 ℓ) cse_9;
let cse_14 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true (ec65329_3529_1_5 ℓ) cse_9;
let cse_15 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec65329_3529_1_4 cse_9 ec65329_3529_1_51;
let cse_16 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_12;
let cse_17 := ec65329_3529_1_29 cse_12 X;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_13;
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true cse_12 X;
let cse_20 := @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ℓ cse_8;
let cse_21 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_17;
let cse_22 := ec65329_3529_1_5 cse_20;
let cse_23 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) cse_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4));
let cse_24 := OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3529_1_38 (ec65329_3529_1_5 ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec65329_3529_1_38 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_s845 ec65329_3529_1_38 ec65329_3529_1_23 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 ec65329_3529_1_12))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_s845 ec65329_3529_1_12 ℓ hℓ).1;
let cse_25 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_22;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec65329_3529_1_7 cse_23;
let cse_27 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec65329_3529_1_20 cse_21 ec65329_3529_1_88;
let cse_28 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 4) ec65329_3529_1_7 cse_23;
let cse_29 := OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero X cse_9 cse_5 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_ceil_s845 X).1;
let cse_30 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec65329_3529_1_2 cse_22 ec65329_3529_1_53;
let cse_31 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec65329_3529_1_16 cse_4 cse_15;
let cse_32 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec65329_3529_1_30 cse_31;
let cse_33 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 16) ec65329_3529_1_30 cse_31;
let cse_34 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 16) ec65329_3529_1_30 cse_31;
let cse_35 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 16) ec65329_3529_1_30 cse_31;
let cse_36 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 16) ec65329_3529_1_30 cse_31;
let cse_37 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec65329_3529_1_15 ec65329_3529_1_36 cse_30;
let cse_38 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 12) ec65329_3529_1_28 cse_37;
let cse_39 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec65329_3529_1_28 cse_37;
let cse_40 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 12) ec65329_3529_1_28 cse_37;
let cse_41 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 12) ec65329_3529_1_28 cse_37;
let cse_42 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 12) ec65329_3529_1_28 cse_37;
let cse_43 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_39;
let cse_44 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec65329_3529_1_26 cse_16 cse_27;
let cse_45 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec65329_3529_1_44 cse_1 cse_44;
let cse_46 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec65329_3529_1_54 cse_2 cse_45;
let cse_47 := cse_19.1 (cse_7.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec65329_3529_1_5 ℓ) k cse_24 hℓk)) cse_5;
let cse_48 := cse_14.1 cse_24 cse_29;
let cse_49 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec65329_3529_1_56 cse_18 cse_46;
let cse_50 := cse_33 ec65329_3529_1_16 cse_4 cse_15 cse_36;
let cse_51 := cse_35 ec65329_3529_1_16 cse_4 cse_15 cse_36;
let cse_52 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec65329_3529_1_61 cse_3 cse_49;
let cse_53 := cse_38 ec65329_3529_1_15 ec65329_3529_1_36 cse_30 cse_42;
let cse_54 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec65329_3529_1_62 cse_11 cse_52;
let cse_55 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec65329_3529_1_64 ec65329_3529_1_69 cse_54;
let cse_56 := cse_33 ec65329_3529_1_4 cse_9 ec65329_3529_1_51 cse_50;
let cse_57 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec65329_3529_1_67 cse_25 cse_55;
let cse_58 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec65329_3529_1_73 cse_6 cse_57;
let cse_59 := cse_38 ec65329_3529_1_2 cse_22 ec65329_3529_1_53 cse_53;
let cse_60 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec65329_3529_1_75 ec65329_3529_1_11 cse_58;
let cse_61 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec65329_3529_1_76 ec65329_3529_1_10 cse_60;
let cse_62 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec65329_3529_1_77 ec65329_3529_1_8 cse_61;
let cse_63 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec65329_3529_1_78 ec65329_3529_1_9 cse_62;
let cse_64 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 14992) ec65329_3529_1_79 cse_63;
let cse_65 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 14992) ec65329_3529_1_79 cse_63;
let cse_66 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14992) ec65329_3529_1_79 cse_63;
let cse_67 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 14992) ec65329_3529_1_79 cse_63;
let cse_68 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 14992) ec65329_3529_1_79 cse_63;
let cse_69 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_66;
let cse_70 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_66;
let cse_71 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_66;
let cse_72 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_66;
let cse_73 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_66;
let cse_74 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_66;
let cse_75 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_66;
let cse_76 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_66;
let cse_77 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_66;
let cse_78 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_66;
let cse_79 := cse_68 ec65329_3529_1_78 ec65329_3529_1_9 cse_62 cse_67;
let cse_80 := cse_68 ec65329_3529_1_77 ec65329_3529_1_8 cse_61 cse_79;
let cse_81 := cse_68 ec65329_3529_1_76 ec65329_3529_1_10 cse_60 cse_80;
let cse_82 := cse_68 ec65329_3529_1_75 ec65329_3529_1_11 cse_58 cse_81;
let cse_83 := cse_68 ec65329_3529_1_73 cse_6 cse_57 cse_82;
let cse_84 := cse_68 ec65329_3529_1_67 cse_25 cse_55 cse_83;
let cse_85 := cse_68 ec65329_3529_1_64 ec65329_3529_1_69 cse_54 cse_84;
let cse_86 := cse_68 ec65329_3529_1_62 cse_11 cse_52 cse_85;
let cse_87 := cse_68 ec65329_3529_1_61 cse_3 cse_49 cse_86;
let cse_88 := cse_68 ec65329_3529_1_56 cse_18 cse_46 cse_87;
let cse_89 := cse_64 ec65329_3529_1_54 cse_2 cse_45 cse_88;
let cse_90 := cse_68 ec65329_3529_1_54 cse_2 cse_45 cse_88;
let cse_91 := cse_68 ec65329_3529_1_44 cse_1 cse_44 cse_90;
let cse_92 := cse_68 ec65329_3529_1_26 cse_16 cse_27 cse_91;
let cse_93 := cse_68 ec65329_3529_1_20 cse_21 ec65329_3529_1_88 cse_92;
let cse_94 := cse_65 ec65329_3529_1_3 ec65329_3529_1_66 ec65329_3529_1_49 cse_93;
let cse_95 := cse_68 ec65329_3529_1_3 ec65329_3529_1_66 ec65329_3529_1_49 cse_93;
let cse_96 := cse_64 ec65329_3529_1_3 ec65329_3529_1_66 ec65329_3529_1_49 cse_93;
@And.intro (@LE.le Nat instLENat ec65329_3529_1_18 cse_20) (@LE.le Real Real.instLE cse_22 cse_17) (@Classical.byContradiction (@LE.le Nat instLENat ec65329_3529_1_18 cse_20) fun (h : Not (@LE.le Nat instLENat ec65329_3529_1_18 cse_20)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 4) ec65329_3529_1_7 cse_23 (Nat.add ec65329_3529_1_31 ec65329_3529_1_32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_26 ec65329_3529_1_31 ec65329_3529_1_32 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_26 cse_13 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3529_1_14 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 4) ec65329_3529_1_7 cse_23 (nat_lit 1) cse_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) cse_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_26) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 cse_13 cse_22 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 cse_22 cse_13 cse_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 12) ec65329_3529_1_28 cse_37 (Nat.add ec65329_3529_1_71 ec65329_3529_1_85) cse_22 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec65329_3529_1_37 ec65329_3529_1_2) (nat_lit 0) (cse_40 ec65329_3529_1_2 cse_22 ec65329_3529_1_53 cse_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_39) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_39 ec65329_3529_1_71 ec65329_3529_1_85 Bool.false Bool.false (cse_43 ec65329_3529_1_36 ec65329_3529_1_23 ec65329_3529_1_57 ec65329_3529_1_42 (cse_41 ec65329_3529_1_15 ec65329_3529_1_36 cse_30 cse_42) (cse_40 (nat_lit 1) ec65329_3529_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_59) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s845 ec65329_3529_1_36 ec65329_3529_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec65329_3529_1_36 ec65329_3529_1_23 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 ec65329_3529_1_18)))) (cse_43 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_22 ec65329_3529_1_23) ec65329_3529_1_36 ec65329_3529_1_68 ec65329_3529_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_39 cse_22 ec65329_3529_1_23 ec65329_3529_1_52 ec65329_3529_1_41 (cse_41 ec65329_3529_1_2 cse_22 ec65329_3529_1_53 cse_53) (cse_41 (nat_lit 1) ec65329_3529_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_59)) (cse_40 ec65329_3529_1_15 ec65329_3529_1_36 cse_30 cse_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe_s845 ec65329_3529_1_18 cse_20 h).2))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_26 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_13 (nat_lit 0) ec65329_3529_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 4) ec65329_3529_1_7 cse_23 (nat_lit 1) cse_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) cse_28) cse_48)) ((by decide +kernel))) (@Classical.byContradiction (@LE.le Real Real.instLE cse_22 cse_17) fun (h : Not (@LE.le Real Real.instLE cse_22 cse_17)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 14992) ec65329_3529_1_79 cse_63 (Nat.add ec65329_3529_1_176 ec65329_3529_1_177) (cse_72 ec65329_3529_1_176 ec65329_3529_1_177 Bool.true Bool.true (cse_72 ec65329_3529_1_172 ec65329_3529_1_174 Bool.true Bool.false (cse_72 ec65329_3529_1_158 ec65329_3529_1_163 Bool.true Bool.false (cse_72 ec65329_3529_1_147 ec65329_3529_1_95 Bool.false Bool.true (cse_73 ec65329_3529_1_143 Bool.false (nat_lit 127) (cse_76 cse_6 cse_1 ec65329_3529_1_118 ec65329_3529_1_102 (cse_65 ec65329_3529_1_73 cse_6 cse_57 cse_82) (cse_64 ec65329_3529_1_44 cse_1 cse_44 cse_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_s845 Bool.true cse_4 X (cse_0.2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero X cse_5))))) (cse_73 ec65329_3529_1_89 Bool.true (nat_lit 721) (cse_78 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3529_1_23 (nat_lit 0) ec65329_3529_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_66) (cse_64 (nat_lit 1) ec65329_3529_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14992)) cse_95) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))) (cse_72 ec65329_3529_1_131 ec65329_3529_1_148 Bool.false Bool.false (cse_73 ec65329_3529_1_130 Bool.false (nat_lit 721) (cse_71 ec65329_3529_1_23 ec65329_3529_1_66 ec65329_3529_1_84 ec65329_3529_1_90 (cse_65 (nat_lit 1) ec65329_3529_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14992)) cse_95) cse_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec65329_3529_1_66 ec65329_3529_1_23 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo_s845))) (cse_73 ec65329_3529_1_146 Bool.false (nat_lit 127) (cse_76 cse_25 cse_18 ec65329_3529_1_115 ec65329_3529_1_107 (cse_65 ec65329_3529_1_67 cse_25 cse_55 cse_83) (cse_64 ec65329_3529_1_56 cse_18 cse_46 cse_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_s845 Bool.true cse_22 cse_13 cse_10))))) (cse_72 ec65329_3529_1_167 ec65329_3529_1_171 Bool.false Bool.false (cse_72 ec65329_3529_1_134 ec65329_3529_1_151 Bool.false Bool.false (cse_73 ec65329_3529_1_133 Bool.false (nat_lit 127) (cse_71 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) cse_2) cse_16 ec65329_3529_1_108 ec65329_3529_1_96 (cse_77 cse_2 ec65329_3529_1_104 (nat_lit 2) (cse_65 ec65329_3529_1_54 cse_2 cse_45 cse_88)) (cse_64 ec65329_3529_1_26 cse_16 cse_27 cse_91) cse_7.2.1)) (cse_73 ec65329_3529_1_150 Bool.false (nat_lit 127) (cse_71 ec65329_3529_1_11 ec65329_3529_1_69 ec65329_3529_1_120 ec65329_3529_1_113 (cse_65 ec65329_3529_1_75 ec65329_3529_1_11 cse_58 cse_81) (cse_64 ec65329_3529_1_64 ec65329_3529_1_69 cse_54 cse_84) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_s845 Bool.true ec65329_3529_1_65 Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 100)))))) (cse_72 ec65329_3529_1_165 ec65329_3529_1_144 Bool.false Bool.false (cse_73 ec65329_3529_1_164 Bool.false (nat_lit 127) (cse_71 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec65329_3529_1_21 ec65329_3529_1_8) ec65329_3529_1_11 ec65329_3529_1_154 ec65329_3529_1_119 (cse_74 ec65329_3529_1_21 ec65329_3529_1_8 ec65329_3529_1_124 ec65329_3529_1_123 (cse_77 ec65329_3529_1_10 ec65329_3529_1_122 (nat_lit 2) (cse_65 ec65329_3529_1_76 ec65329_3529_1_10 cse_60 cse_80)) (cse_65 ec65329_3529_1_77 ec65329_3529_1_8 cse_61 cse_79)) (cse_64 ec65329_3529_1_75 ec65329_3529_1_11 cse_58 cse_81) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_s845 Bool.true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel))))) (cse_73 ec65329_3529_1_141 Bool.false (nat_lit 255) (cse_71 ec65329_3529_1_66 ec65329_3529_1_10 ec65329_3529_1_87 ec65329_3529_1_121 cse_94 (cse_64 ec65329_3529_1_76 ec65329_3529_1_10 cse_60 cse_80) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.true)))))) (cse_72 ec65329_3529_1_173 ec65329_3529_1_175 Bool.false Bool.true (cse_72 ec65329_3529_1_168 ec65329_3529_1_166 Bool.false Bool.false (cse_72 ec65329_3529_1_157 ec65329_3529_1_149 Bool.false Bool.false (cse_73 ec65329_3529_1_156 Bool.false (nat_lit 127) (cse_71 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec65329_3529_1_9) ec65329_3529_1_8 ec65329_3529_1_129 ec65329_3529_1_125 (cse_77 ec65329_3529_1_9 ec65329_3529_1_126 (nat_lit 2) (cse_65 ec65329_3529_1_78 ec65329_3529_1_9 cse_62 cse_67)) (cse_64 ec65329_3529_1_77 ec65329_3529_1_8 cse_61 cse_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_s845 Bool.true (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel))))) (cse_70 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec65329_3529_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec65329_3529_1_9) ec65329_3529_1_92 ec65329_3529_1_128 (cse_77 ec65329_3529_1_66 ec65329_3529_1_87 (nat_lit 594) cse_94) (cse_69 ec65329_3529_1_9 ec65329_3529_1_127 (nat_lit 256) (cse_64 ec65329_3529_1_78 ec65329_3529_1_9 cse_62 cse_67)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_s845 Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)) (cse_72 ec65329_3529_1_145 ec65329_3529_1_138 Bool.false Bool.false (cse_73 ec65329_3529_1_140 Bool.false (nat_lit 127) (cse_70 ec65329_3529_1_69 cse_2 ec65329_3529_1_114 ec65329_3529_1_105 (cse_65 ec65329_3529_1_64 ec65329_3529_1_69 cse_54 cse_84) cse_89 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true ec65329_3529_1_65 k hk (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 404) ec65329_3529_1_17 ec65329_3529_1_82 (Nat.add ec65329_3529_1_55 ec65329_3529_1_63) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3529_1_65 (nat_lit 0) (ec65329_3529_1_25 ec65329_3529_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 ec65329_3529_1_98) (ec65329_3529_1_101 ec65329_3529_1_0 ec65329_3529_1_65 ec65329_3529_1_48 ec65329_3529_1_100) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_3529_1_98 ec65329_3529_1_55 ec65329_3529_1_63 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_3529_1_98 ec65329_3529_1_47 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec65329_3529_1_98 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3529_1_23 (nat_lit 0) ec65329_3529_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 ec65329_3529_1_98) (ec65329_3529_1_99 (nat_lit 1) ec65329_3529_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec65329_3529_1_152) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec65329_3529_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec65329_3529_1_23) ec65329_3529_1_65 ec65329_3529_1_45 ec65329_3529_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_3529_1_98 ec65329_3529_1_23 ec65329_3529_1_33 (nat_lit 100) (ec65329_3529_1_101 (nat_lit 1) ec65329_3529_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec65329_3529_1_152)) (ec65329_3529_1_99 ec65329_3529_1_0 ec65329_3529_1_65 ec65329_3529_1_48 ec65329_3529_1_100) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec65329_3529_1_65 ec65329_3529_1_23 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 100))))))))) (cse_73 ec65329_3529_1_136 Bool.false (nat_lit 127) (cse_70 cse_3 cse_2 ec65329_3529_1_109 ec65329_3529_1_105 (cse_65 ec65329_3529_1_61 cse_3 cse_49 cse_86) cse_89 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true (ec65329_3529_1_5 ℓ) k hℓk cse_24))))) (cse_72 ec65329_3529_1_169 ec65329_3529_1_170 Bool.true Bool.true (cse_72 ec65329_3529_1_162 ec65329_3529_1_139 Bool.false Bool.true (cse_73 ec65329_3529_1_159 Bool.false (nat_lit 127) (cse_76 cse_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_3 cse_11) ec65329_3529_1_106 ec65329_3529_1_142 (cse_65 ec65329_3529_1_56 cse_18 cse_46 cse_87) (cse_75 cse_3 cse_11 ec65329_3529_1_110 ec65329_3529_1_111 (cse_64 ec65329_3529_1_61 cse_3 cse_49 cse_86) (cse_64 ec65329_3529_1_62 cse_11 cse_52 cse_85)) (cse_14.2.2.2.2.2.2.2.2.2.2.1 cse_48))) (cse_73 ec65329_3529_1_135 Bool.true (nat_lit 127) (cse_78 cse_21 cse_25 ec65329_3529_1_94 ec65329_3529_1_116 (cse_65 ec65329_3529_1_20 cse_21 ec65329_3529_1_88 cse_92) (cse_64 ec65329_3529_1_67 cse_25 cse_55 cse_83) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s845 Bool.true cse_17 cse_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s845 cse_22 cse_17 h) cse_47)))) (cse_72 ec65329_3529_1_155 ec65329_3529_1_161 Bool.false Bool.true (cse_73 ec65329_3529_1_153 Bool.false (nat_lit 127) (cse_71 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_16 cse_1) cse_21 ec65329_3529_1_132 ec65329_3529_1_91 (cse_74 cse_16 cse_1 ec65329_3529_1_97 ec65329_3529_1_103 (cse_65 ec65329_3529_1_26 cse_16 cse_27 cse_91) (cse_65 ec65329_3529_1_44 cse_1 cse_44 cse_90)) (cse_64 ec65329_3529_1_20 cse_21 ec65329_3529_1_88 cse_92) (cse_19.2.2.2.2.2.2.2.2.2.2.1 cse_47))) (cse_73 ec65329_3529_1_160 Bool.true (nat_lit 127) (cse_78 cse_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_6 ec65329_3529_1_70) ec65329_3529_1_112 ec65329_3529_1_137 (cse_65 ec65329_3529_1_62 cse_11 cse_52 cse_85) (cse_75 cse_6 ec65329_3529_1_70 ec65329_3529_1_117 ec65329_3529_1_93 (cse_64 ec65329_3529_1_73 cse_6 cse_57 cse_82) (cse_69 ec65329_3529_1_66 ec65329_3529_1_90 (nat_lit 1) cse_96)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt_s845 Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) cse_9 cse_4 cse_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 16) ec65329_3529_1_30 cse_31 (Nat.add ec65329_3529_1_83 ec65329_3529_1_72) cse_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) cse_4) (ec65329_3529_1_34 ec65329_3529_1_4) (Nat.mul (nat_lit 2) ec65329_3529_1_60) (cse_35 ec65329_3529_1_4 cse_9 ec65329_3529_1_51 cse_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_32 cse_4 ec65329_3529_1_60 (nat_lit 2) (cse_34 ec65329_3529_1_16 cse_4 cse_15 cse_36)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_32 ec65329_3529_1_83 ec65329_3529_1_72 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_32 cse_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_4 ec65329_3529_1_23) ec65329_3529_1_50 ec65329_3529_1_74 (cse_34 ec65329_3529_1_4 cse_9 ec65329_3529_1_51 cse_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_32 cse_4 ec65329_3529_1_23 ec65329_3529_1_59 ec65329_3529_1_43 cse_51 (cse_35 (nat_lit 1) ec65329_3529_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) cse_56)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_ceil_s845 X).2.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_32 ec65329_3529_1_23 cse_4 ec65329_3529_1_40 ec65329_3529_1_59 (cse_34 (nat_lit 1) ec65329_3529_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) cse_56) cse_51 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 ec65329_3529_1_23 X cse_4 hX cse_0.1))))))))))) ((by decide +kernel)))))
  let U := k ^ 4 * X * (1 + normalizedLogDiscriminant L)

  apply of_params_s845 y J hJ hy hs m U
  · refine le_trans ?_ (mon_count ℓ _)
    exact_mod_cast show (d : ℝ) ≤ (⌈X⌉₊ : ℝ) ^ ℓ by
      rw [← heq]
      exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  · exact (by rename_i ec_h0 ec_h1; exact (let cse_0 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true X;
let cse_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true k;
let cse_2 := @OAI.NumberTheory.Vojta.normalizedLogDiscriminant L ec_h0 ec_h1;
let cse_3 := ec65329_3861_1_27 cse_1 ec65329_3861_1_113;
let cse_4 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) cse_1;
let cse_5 := ec65329_3861_1_8 cse_0 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1892));
let cse_6 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8080) ec65329_3861_1_7 cse_1 ec65329_3861_1_126;
let cse_7 := ec65329_3861_1_46 ec65329_3861_1_186 cse_3;
let cse_8 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s845 Bool.true k ec65329_3861_1_22 ((by decide +kernel))).2;
let cse_9 := ec65329_3861_1_84 cse_7;
let cse_10 := ec65329_3861_1_63 cse_7;
let cse_11 := ec65329_3861_1_86_s845 cse_7;
let cse_12 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec65329_3861_1_3 cse_2 ec65329_3861_1_114;
let cse_13 := ec65329_3861_1_80 cse_7;
let cse_14 := ec65329_3861_1_25 ec65329_3861_1_29 cse_5;
let cse_15 := ec65329_3861_1_68 cse_7;
let cse_16 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_15;
let cse_17 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_15;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_15;
let cse_19 := @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec65329_3861_1_29 cse_2;
let cse_20 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_19;
let cse_21 := @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) k ec65329_3861_1_22;
let cse_22 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) cse_20;
let cse_23 := ec65329_3861_1_39 cse_21 X;
let cse_24 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_21;
let cse_25 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true cse_21 X;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_23;
let cse_27 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) cse_24;
let cse_28 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) ec65329_3861_1_18 cse_20 ec65329_3861_1_189;
let cse_29 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) cse_26;
let cse_30 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 1828) ec65329_3861_1_37 cse_28;
let cse_31 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 1828) ec65329_3861_1_37 cse_28;
let cse_32 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 1828) ec65329_3861_1_37 cse_28;
let cse_33 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec65329_3861_1_37 cse_28;
let cse_34 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1892) ec65329_3861_1_23 cse_26;
let cse_35 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 1828) ec65329_3861_1_37 cse_28;
let cse_36 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_33;
let cse_37 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_33;
let cse_38 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_33;
let cse_39 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_33;
let cse_40 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_33;
let cse_41 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_33;
let cse_42 := cse_9 ec65329_3861_1_21 ec65329_3861_1_186 cse_3 cse_13;
let cse_43 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec65329_3861_1_17 cse_19 cse_12;
let cse_44 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8080) ec65329_3861_1_26 cse_24 cse_6;
let cse_45 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 12) ec65329_3861_1_45 cse_43;
let cse_46 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 12) ec65329_3861_1_45 cse_43;
let cse_47 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec65329_3861_1_45 cse_43;
let cse_48 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 12) ec65329_3861_1_45 cse_43;
let cse_49 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 12) ec65329_3861_1_45 cse_43;
let cse_50 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_47;
let cse_51 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_47;
let cse_52 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 8080) ec65329_3861_1_40 cse_44;
let cse_53 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 8080) ec65329_3861_1_40 cse_44;
let cse_54 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 8080) ec65329_3861_1_40 cse_44;
let cse_55 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8080) ec65329_3861_1_40 cse_44;
let cse_56 := ec65329_3861_1_39 cse_23 cse_19;
let cse_57 := cse_34 cse_14;
let cse_58 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 8080) ec65329_3861_1_40 cse_44;
let cse_59 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_55;
let cse_60 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true cse_23 cse_19;
let cse_61 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_55;
let cse_62 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_55;
let cse_63 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_56;
let cse_64 := ec65329_3861_1_25 cse_63 ec65329_3861_1_108;
let cse_65 := cse_9 ec65329_3861_1_4 cse_1 ec65329_3861_1_113 cse_42;
let cse_66 := cse_25.1 (cse_8.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3861_1_180 k ec65329_3861_1_285_s845 hk)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3861_1_29 X OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 hX);
let cse_67 := ec65329_3861_1_87 cse_24 cse_57;
let cse_68 := ec65329_3861_1_99 cse_67;
let cse_69 := ec65329_3861_1_102_s845 cse_67;
let cse_70 := ec65329_3861_1_111 cse_67;
let cse_71 := ec65329_3861_1_109 cse_67;
let cse_72 := ec65329_3861_1_119 cse_67;
let cse_73 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_68;
let cse_74 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_68;
let cse_75 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_68;
let cse_76 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_68;
let cse_77 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_68;
let cse_78 := cse_34 cse_64;
let cse_79 := cse_31 ec65329_3861_1_18 cse_20 ec65329_3861_1_189 cse_35;
let cse_80 := ec65329_3861_1_87 cse_20 cse_78;
let cse_81 := ec65329_3861_1_102_s845 cse_80;
let cse_82 := ec65329_3861_1_111 cse_80;
let cse_83 := ec65329_3861_1_109 cse_80;
let cse_84 := ec65329_3861_1_119 cse_80;
let cse_85 := ec65329_3861_1_99 cse_80;
let cse_86 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_85;
let cse_87 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_85;
let cse_88 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_85;
let cse_89 := cse_45 ec65329_3861_1_17 cse_19 cse_12 cse_48;
let cse_90 := cse_46 ec65329_3861_1_17 cse_19 cse_12 cse_48;
let cse_91 := cse_31 ec65329_3861_1_2 ec65329_3861_1_61 ec65329_3861_1_98 cse_79;
let cse_92 := cse_52 ec65329_3861_1_26 cse_24 cse_6 cse_54;
let cse_93 := cse_46 ec65329_3861_1_3 cse_2 ec65329_3861_1_114 cse_90;
let cse_94 := cse_52 ec65329_3861_1_7 cse_1 ec65329_3861_1_126 cse_92;
let cse_95 := cse_49 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_93;
let cse_96 := cse_71 ec65329_3861_1_41 cse_24 cse_57 cse_70;
let cse_97 := cse_83 ec65329_3861_1_41 cse_20 cse_78 cse_82;
let cse_98 := cse_71 ec65329_3861_1_23 cse_26 cse_14 cse_96;
let cse_99 := cse_71 ec65329_3861_1_11 ec65329_3861_1_29 cse_5 cse_98;
let cse_100 := cse_83 ec65329_3861_1_23 cse_26 cse_64 cse_97;
let cse_101 := cse_83 ec65329_3861_1_11 cse_63 ec65329_3861_1_108 cse_100;
let cse_102 := cse_50 ec65329_3861_1_154 ec65329_3861_1_217 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_47 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_2 (nat_lit 0) ec65329_3861_1_125 cse_51 (cse_49 ec65329_3861_1_3 cse_2 ec65329_3861_1_114 cse_90) hδ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_47 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec65329_3861_1_29 cse_2) cse_19 ec65329_3861_1_185 ec65329_3861_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_47 ec65329_3861_1_29 cse_2 ec65329_3861_1_76 ec65329_3861_1_96 (cse_45 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_93) (cse_45 ec65329_3861_1_3 cse_2 ec65329_3861_1_114 cse_90)) (cse_49 ec65329_3861_1_17 cse_19 cse_12 cse_48) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_s845 ec65329_3861_1_29 cse_2));
let cse_103 := cse_60.1 cse_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 12) ec65329_3861_1_45 cse_43 (Nat.add ec65329_3861_1_104 ec65329_3861_1_240) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_19 (nat_lit 0) ec65329_3861_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_47) cse_89 (nat_lit 0) ((by decide +kernel)) (cse_50 ec65329_3861_1_104 ec65329_3861_1_240 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_47 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3861_1_29 (nat_lit 0) ec65329_3861_1_70 cse_51 cse_95 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845) cse_102));
@Classical.byContradiction (@LE.le Real Real.instLE ec65329_3861_1_29 cse_56) fun (h : Not (@LE.le Real Real.instLE ec65329_3861_1_29 cse_56)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 1828) ec65329_3861_1_37 cse_28 (Nat.add ec65329_3861_1_234 ec65329_3861_1_232) (cse_36 ec65329_3861_1_234 ec65329_3861_1_232 Bool.true Bool.true (cse_36 ec65329_3861_1_198 ec65329_3861_1_169 Bool.true Bool.false (cse_41 cse_22 ec65329_3861_1_85 ec65329_3861_1_168 ec65329_3861_1_116 (cse_40 cse_20 ec65329_3861_1_140 (nat_lit 16) (cse_32 ec65329_3861_1_18 cse_20 ec65329_3861_1_189 cse_35)) (cse_40 ec65329_3861_1_29 ec65329_3861_1_71 (nat_lit 425) (cse_32 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1828)) cse_91)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 1892) ec65329_3861_1_69 cse_80 (Nat.add ec65329_3861_1_210 ec65329_3861_1_272) cse_22 ec65329_3861_1_85 ec65329_3861_1_179 ec65329_3861_1_138 (cse_88 cse_20 ec65329_3861_1_174 (nat_lit 16) (cse_84 ec65329_3861_1_41 cse_20 cse_78 cse_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_85 ec65329_3861_1_59 ec65329_3861_1_138 (cse_88 ec65329_3861_1_29 ec65329_3861_1_128 (nat_lit 425) (cse_84 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1892)) cse_101))) (nat_lit 0) ((by decide +kernel)) (cse_87 ec65329_3861_1_210 ec65329_3861_1_272 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_85 ec65329_3861_1_59 cse_29 ec65329_3861_1_152 ec65329_3861_1_172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_85 ec65329_3861_1_29 ec65329_3861_1_110 (nat_lit 425) (cse_81 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1892)) cse_101)) (cse_88 cse_26 ec65329_3861_1_162 (nat_lit 16) (cse_84 ec65329_3861_1_23 cse_26 cse_64 cse_97)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 1892) ec65329_3861_1_69 cse_67 (Nat.add ec65329_3861_1_216 ec65329_3861_1_271) ec65329_3861_1_59 cse_29 (Nat.mul (nat_lit 425) ec65329_3861_1_147) (Nat.mul (nat_lit 16) ec65329_3861_1_165) (cse_73 ec65329_3861_1_29 ec65329_3861_1_147 (nat_lit 425) (cse_72 ec65329_3861_1_11 ec65329_3861_1_29 cse_5 cse_98)) (cse_76 cse_26 ec65329_3861_1_165 (nat_lit 16) (cse_69 ec65329_3861_1_23 cse_26 cse_14 cse_96)) (nat_lit 0) ((by decide +kernel)) Bool.false (cse_75 ec65329_3861_1_216 ec65329_3861_1_271 Bool.false Bool.false (cse_77 ec65329_3861_1_59 cse_27 ec65329_3861_1_167 ec65329_3861_1_179 (cse_76 ec65329_3861_1_29 ec65329_3861_1_139 (nat_lit 425) (cse_69 ec65329_3861_1_11 ec65329_3861_1_29 cse_5 cse_98)) (cse_73 cse_24 ec65329_3861_1_174 (nat_lit 16) (cse_72 ec65329_3861_1_41 cse_24 cse_57 cse_70)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 8080) ec65329_3861_1_40 cse_44 (Nat.add ec65329_3861_1_201 ec65329_3861_1_208) ec65329_3861_1_59 cse_27 (Nat.mul (nat_lit 425) ec65329_3861_1_82) (Nat.mul (nat_lit 16) ec65329_3861_1_153) (cse_59 ec65329_3861_1_29 ec65329_3861_1_82 (nat_lit 425) (cse_58 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8080)) cse_94)) (cse_61 cse_24 ec65329_3861_1_153 (nat_lit 16) (cse_53 ec65329_3861_1_26 cse_24 cse_6 cse_54)) (nat_lit 3) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_55 ec65329_3861_1_201 ec65329_3861_1_208 Bool.false Bool.false (cse_62 ec65329_3861_1_191 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_55 ec65329_3861_1_59 cse_4 ec65329_3861_1_122 ec65329_3861_1_151 (cse_61 ec65329_3861_1_29 ec65329_3861_1_73 (nat_lit 425) (cse_53 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8080)) cse_94)) (cse_59 cse_1 ec65329_3861_1_94 (nat_lit 64) (cse_58 ec65329_3861_1_7 cse_1 ec65329_3861_1_126 cse_92)) (ec65329_3861_1_83_s845 cse_7 ec65329_3861_1_253 ec65329_3861_1_59 cse_4 ec65329_3861_1_115 ec65329_3861_1_143 (cse_18 ec65329_3861_1_29 ec65329_3861_1_79 (nat_lit 425) (cse_10 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2212)) cse_65)) (cse_17 cse_1 ec65329_3861_1_112 (nat_lit 64) (cse_11 ec65329_3861_1_4 cse_1 ec65329_3861_1_113 cse_42)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_15 ec65329_3861_1_196 ec65329_3861_1_200 Bool.false Bool.false (cse_16 ec65329_3861_1_59 ec65329_3861_1_188 ec65329_3861_1_127 ec65329_3861_1_161 (cse_17 ec65329_3861_1_29 ec65329_3861_1_67 (nat_lit 425) (cse_11 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2212)) cse_65)) (cse_18 ec65329_3861_1_186 ec65329_3861_1_148 (nat_lit 64) (cse_10 ec65329_3861_1_21 ec65329_3861_1_186 cse_3 cse_13)) (ec65329_3861_1_83_s845 ec65329_3861_1_237 ec65329_3861_1_253 ec65329_3861_1_59 ec65329_3861_1_188 ec65329_3861_1_115 ec65329_3861_1_143 (ec65329_3861_1_265 ec65329_3861_1_29 ec65329_3861_1_79 (nat_lit 425) (ec65329_3861_1_258_s845 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2212)) ec65329_3861_1_281_s845)) (ec65329_3861_1_269 ec65329_3861_1_186 ec65329_3861_1_112 (nat_lit 64) (ec65329_3861_1_261_s845 ec65329_3861_1_4 ec65329_3861_1_186 ec65329_3861_1_113 ec65329_3861_1_278_s845)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_3861_1_263 ec65329_3861_1_196 ec65329_3861_1_200 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 ec65329_3861_1_263 ec65329_3861_1_59 ec65329_3861_1_35 ec65329_3861_1_127 ec65329_3861_1_161 (ec65329_3861_1_269 ec65329_3861_1_29 ec65329_3861_1_67 (nat_lit 425) (ec65329_3861_1_261_s845 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2212)) ec65329_3861_1_281_s845)) (ec65329_3861_1_265 ec65329_3861_1_14 ec65329_3861_1_148 (nat_lit 64) (ec65329_3861_1_258_s845 ec65329_3861_1_21 ec65329_3861_1_14 ec65329_3861_1_219 ec65329_3861_1_260)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 2724) ec65329_3861_1_78 ec65329_3861_1_233 (Nat.add ec65329_3861_1_206 ec65329_3861_1_273) ec65329_3861_1_59 ec65329_3861_1_35 (Nat.mul (nat_lit 425) ec65329_3861_1_93) (Nat.mul (nat_lit 64) ec65329_3861_1_133) (ec65329_3861_1_252 ec65329_3861_1_29 ec65329_3861_1_93 (nat_lit 425) (ec65329_3861_1_246 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec65329_3861_1_283_s845)) (ec65329_3861_1_251 ec65329_3861_1_14 ec65329_3861_1_133 (nat_lit 64) (ec65329_3861_1_248_s845 ec65329_3861_1_9 ec65329_3861_1_14 ec65329_3861_1_100 ec65329_3861_1_280_s845)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec65329_3861_1_254 ec65329_3861_1_206 ec65329_3861_1_273 Bool.false Bool.false (ec65329_3861_1_250 ec65329_3861_1_194 Bool.false (nat_lit 127) (ec65329_3861_1_249 ec65329_3861_1_29 ec65329_3861_1_15 ec65329_3861_1_121 ec65329_3861_1_158 ec65329_3861_1_284_s845 (ec65329_3861_1_246 ec65329_3861_1_19 ec65329_3861_1_15 ec65329_3861_1_182 ec65329_3861_1_276_s845) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 ec65329_3861_1_29 ec65329_3861_1_187 ec65329_3861_1_15 ec65329_3861_1_270 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec65329_3861_1_15 ec65329_3861_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.true))))) (ec65329_3861_1_254 ec65329_3861_1_213 ec65329_3861_1_243 Bool.false Bool.false (ec65329_3861_1_249 ec65329_3861_1_60 ec65329_3861_1_30 ec65329_3861_1_145 ec65329_3861_1_178 (ec65329_3861_1_251 ec65329_3861_1_29 ec65329_3861_1_121 (nat_lit 297) ec65329_3861_1_284_s845) (ec65329_3861_1_252 ec65329_3861_1_13 ec65329_3861_1_171 (nat_lit 64) (ec65329_3861_1_246 ec65329_3861_1_47 ec65329_3861_1_13 ec65329_3861_1_209 ec65329_3861_1_247)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 3912) ec65329_3861_1_36 ec65329_3861_1_211 (Nat.add ec65329_3861_1_207 ec65329_3861_1_205) ec65329_3861_1_60 ec65329_3861_1_30 (Nat.mul (nat_lit 297) ec65329_3861_1_65) (Nat.mul (nat_lit 64) ec65329_3861_1_95) (ec65329_3861_1_225 ec65329_3861_1_29 ec65329_3861_1_65 (nat_lit 297) (ec65329_3861_1_222 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3912)) ec65329_3861_1_279_s845)) (ec65329_3861_1_226 ec65329_3861_1_13 ec65329_3861_1_95 (nat_lit 64) (ec65329_3861_1_220_s845 ec65329_3861_1_10 ec65329_3861_1_13 ec65329_3861_1_101 ec65329_3861_1_274_s845)) (nat_lit 1) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_3861_1_224 ec65329_3861_1_207 ec65329_3861_1_205 Bool.false Bool.false (ec65329_3861_1_227 ec65329_3861_1_197 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 ec65329_3861_1_224 ec65329_3861_1_60 ec65329_3861_1_31 ec65329_3861_1_106 ec65329_3861_1_160 (ec65329_3861_1_226 ec65329_3861_1_29 ec65329_3861_1_74 (nat_lit 297) (ec65329_3861_1_220_s845 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3912)) ec65329_3861_1_279_s845)) (ec65329_3861_1_225 ec65329_3861_1_16 ec65329_3861_1_156 (nat_lit 128) (ec65329_3861_1_222 ec65329_3861_1_28 ec65329_3861_1_16 ec65329_3861_1_183 ec65329_3861_1_221)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 5776) ec65329_3861_1_43 ec65329_3861_1_238 (Nat.add ec65329_3861_1_190 ec65329_3861_1_204) ec65329_3861_1_60 ec65329_3861_1_31 (Nat.mul (nat_lit 297) ec65329_3861_1_81) (Nat.mul (nat_lit 128) ec65329_3861_1_144) (ec65329_3861_1_266 ec65329_3861_1_29 ec65329_3861_1_81 (nat_lit 297) (ec65329_3861_1_262 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec65329_3861_1_282_s845)) (ec65329_3861_1_267 ec65329_3861_1_16 ec65329_3861_1_144 (nat_lit 128) (ec65329_3861_1_264_s845 ec65329_3861_1_24 ec65329_3861_1_16 ec65329_3861_1_218 ec65329_3861_1_255)) (nat_lit 1) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_3861_1_256 ec65329_3861_1_190 ec65329_3861_1_204 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_3861_1_256 ec65329_3861_1_184 Bool.false (nat_lit 593) (ec65329_3861_1_268 ec65329_3861_1_29 ec65329_3861_1_187 ec65329_3861_1_77 ec65329_3861_1_118 (ec65329_3861_1_264_s845 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec65329_3861_1_282_s845) (ec65329_3861_1_262 ec65329_3861_1_12 ec65329_3861_1_187 ec65329_3861_1_97 ec65329_3861_1_277_s845) ec65329_3861_1_270)) (ec65329_3861_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec65329_3861_1_187) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec65329_3861_1_16) ec65329_3861_1_149 ec65329_3861_1_163 (ec65329_3861_1_267 ec65329_3861_1_187 ec65329_3861_1_124 (nat_lit 594) (ec65329_3861_1_264_s845 ec65329_3861_1_12 ec65329_3861_1_187 ec65329_3861_1_97 ec65329_3861_1_277_s845)) (ec65329_3861_1_266 ec65329_3861_1_16 ec65329_3861_1_142 (nat_lit 256) (ec65329_3861_1_262 ec65329_3861_1_24 ec65329_3861_1_16 ec65329_3861_1_218 ec65329_3861_1_255)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_s845 Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1))))) (ec65329_3861_1_227 ec65329_3861_1_195 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec65329_3861_1_224 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec65329_3861_1_16) ec65329_3861_1_13 ec65329_3861_1_166 ec65329_3861_1_92 (ec65329_3861_1_226 ec65329_3861_1_16 ec65329_3861_1_134 (nat_lit 2) (ec65329_3861_1_220_s845 ec65329_3861_1_28 ec65329_3861_1_16 ec65329_3861_1_183 ec65329_3861_1_221)) (ec65329_3861_1_222 ec65329_3861_1_10 ec65329_3861_1_13 ec65329_3861_1_101 ec65329_3861_1_274_s845) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_s845 Bool.true (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel)))))))) (ec65329_3861_1_250 ec65329_3861_1_241 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec65329_3861_1_244 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec65329_3861_1_32 ec65329_3861_1_13) ec65329_3861_1_14 ec65329_3861_1_215 ec65329_3861_1_136 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 ec65329_3861_1_244 ec65329_3861_1_32 ec65329_3861_1_13 ec65329_3861_1_175 ec65329_3861_1_176 (ec65329_3861_1_251 ec65329_3861_1_15 ec65329_3861_1_164 (nat_lit 2) (ec65329_3861_1_248_s845 ec65329_3861_1_19 ec65329_3861_1_15 ec65329_3861_1_182 ec65329_3861_1_276_s845)) (ec65329_3861_1_248_s845 ec65329_3861_1_47 ec65329_3861_1_13 ec65329_3861_1_209 ec65329_3861_1_247)) (ec65329_3861_1_246 ec65329_3861_1_9 ec65329_3861_1_14 ec65329_3861_1_100 ec65329_3861_1_280_s845) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_s845 Bool.true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_3861_1_263 ec65329_3861_1_192 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec65329_3861_1_263 ec65329_3861_1_14 ec65329_3861_1_186 ec65329_3861_1_141 ec65329_3861_1_123 (ec65329_3861_1_261_s845 ec65329_3861_1_21 ec65329_3861_1_14 ec65329_3861_1_219 ec65329_3861_1_260) (ec65329_3861_1_258_s845 ec65329_3861_1_4 ec65329_3861_1_186 ec65329_3861_1_113 ec65329_3861_1_278_s845) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_s845 Bool.true ec65329_3861_1_180 Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 100)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_15 ec65329_3861_1_192 Bool.false (nat_lit 63) (cse_16 ec65329_3861_1_186 cse_1 ec65329_3861_1_141 ec65329_3861_1_123 (cse_11 ec65329_3861_1_21 ec65329_3861_1_186 cse_3 cse_13) (cse_10 ec65329_3861_1_4 cse_1 ec65329_3861_1_113 cse_42) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true ec65329_3861_1_180 k hk ec65329_3861_1_285_s845))))))) (cse_62 ec65329_3861_1_199 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_55 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_1) cse_24 ec65329_3861_1_135 ec65329_3861_1_150 (cse_61 cse_1 ec65329_3861_1_117 (nat_lit 4) (cse_53 ec65329_3861_1_7 cse_1 ec65329_3861_1_126 cse_92)) (cse_58 ec65329_3861_1_26 cse_24 cse_6 cse_54) cse_8.2.1))))) (cse_75 ec65329_3861_1_170 ec65329_3861_1_239 Bool.false Bool.false (cse_74 ec65329_3861_1_132 Bool.false (nat_lit 15) (cse_77 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_0 (nat_lit 0) ec65329_3861_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_68) (cse_72 (nat_lit 1) cse_0 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1892)) cse_99) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3861_1_61 cse_0 ec65329_3861_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true ec65329_3861_1_29 X hX OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)))) (cse_74 ec65329_3861_1_235 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_68 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_24 cse_0) cse_26 ec65329_3861_1_203 ec65329_3861_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_68 cse_24 cse_0 ec65329_3861_1_173 ec65329_3861_1_110 (cse_69 ec65329_3861_1_41 cse_24 cse_57 cse_70) (cse_69 (nat_lit 1) cse_0 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1892)) cse_99)) (cse_72 ec65329_3861_1_23 cse_26 cse_14 cse_96) (cse_25.2.2.2.2.2.2.2.2.2.2.1 cse_66))))))) (cse_87 ec65329_3861_1_177 ec65329_3861_1_242 Bool.true Bool.false (cse_86 ec65329_3861_1_159 Bool.true (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_85 cse_63 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3861_1_139 (nat_lit 0) (cse_81 ec65329_3861_1_11 cse_63 ec65329_3861_1_108 cse_100) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_85) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 cse_63 ec65329_3861_1_61 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s845 Bool.true cse_56 ec65329_3861_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s845 ec65329_3861_1_29 cse_56 h) cse_103) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s845 ec65329_3861_1_61 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.true))))) (cse_86 ec65329_3861_1_236 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_85 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_26 cse_20) cse_63 ec65329_3861_1_212 ec65329_3861_1_147 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_85 cse_26 cse_20 ec65329_3861_1_165 ec65329_3861_1_173 (cse_81 ec65329_3861_1_23 cse_26 cse_64 cse_97) (cse_81 ec65329_3861_1_41 cse_20 cse_78 cse_82)) (cse_84 ec65329_3861_1_11 cse_63 ec65329_3861_1_108 cse_100) (cse_60.2.2.2.2.2.2.2.2.2.2.1 cse_103))))))) (cse_38 ec65329_3861_1_131 Bool.false (nat_lit 15) (cse_39 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3861_1_61 (nat_lit 0) ec65329_3861_1_103 cse_37 (cse_30 ec65329_3861_1_2 ec65329_3861_1_61 ec65329_3861_1_98 cse_79) ec65329_3861_1_130))) (cse_36 ec65329_3861_1_157 ec65329_3861_1_202 Bool.true Bool.false (cse_38 ec65329_3861_1_107 Bool.true (nat_lit 424) (cse_41 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3861_1_29 (nat_lit 0) ec65329_3861_1_72 cse_37 (cse_30 (nat_lit 1) ec65329_3861_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1828)) cse_91) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)) (cse_38 ec65329_3861_1_193 Bool.false (nat_lit 15) (cse_39 ec65329_3861_1_61 cse_20 ec65329_3861_1_105 ec65329_3861_1_146 (cse_32 ec65329_3861_1_2 ec65329_3861_1_61 ec65329_3861_1_98 cse_79) (cse_30 ec65329_3861_1_18 cse_20 ec65329_3861_1_189 cse_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_s845 Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 0) ec65329_3861_1_29 cse_19 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 12) ec65329_3861_1_45 cse_43 ec65329_3861_1_240 ec65329_3861_1_29 cse_19 ec65329_3861_1_70 ec65329_3861_1_155 cse_95 cse_89 (nat_lit 0) ((by decide +kernel)) Bool.false cse_102)))))) ((by decide +kernel))))
  · change d * (64 * rootDiscr L * (d * (m : ℝ))) ≤ exp U
    exact (by rename_i ec_h0 ec_h1; exact (let cse_0 := ec65329_3962_1_253 k ec65329_3962_1_42;
let cse_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false X;
let cse_2 := ec65329_3962_1_105 (ec65329_3962_1_14 d);
let cse_3 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k;
let cse_4 := ec65329_3962_1_253 X ℓ;
let cse_5 := ec65329_3962_1_253 k ec65329_3962_1_58;
let cse_6 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s845 Bool.false k;
let cse_7 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_1;
let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec65329_3962_1_14 ℓ);
let cse_9 := ec65329_3962_1_139 X OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 hX;
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec65329_3962_1_14 m);
let cse_11 := @OAI.NumberTheory.Vojta.normalizedLogDiscriminant L ec_h0 ec_h1;
let cse_12 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false (ec65329_3962_1_14 d);
let cse_13 := @NumberField.rootDiscr L ec_h0 ec_h1;
let cse_14 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec65329_3962_1_14 d);
let cse_15 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_0;
let cse_16 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_3;
let cse_17 := ec65329_3962_1_105 cse_5 X;
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) cse_3;
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_14;
let cse_20 := ec65329_3962_1_67 cse_3 ec65329_3962_1_251;
let cse_21 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_1;
let cse_22 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) cse_3;
let cse_23 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_5;
let cse_24 := cse_2 (ec65329_3962_1_14 m);
let cse_25 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_4;
let cse_26 := ec65329_3962_1_105 cse_0 X;
let cse_27 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules_s845 Bool.false X ℓ).2.2.1;
let cse_28 := ec65329_3962_1_105 (ec65329_3962_1_14 ℓ) cse_1;
let cse_29 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_11;
let cse_30 := ec65329_3962_1_105 ec65329_3962_1_344 cse_13;
let cse_31 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_11;
let cse_32 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_13;
let cse_33 := OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.false ec65329_3962_1_73 X hX OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845;
let cse_34 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false cse_5 X;
let cse_35 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_24;
let cse_36 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_26;
let cse_37 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23888) ec65329_3962_1_29 cse_3 ec65329_3962_1_213;
let cse_38 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) cse_23;
let cse_39 := ec65329_3962_1_94 ec65329_3962_1_365 cse_20;
let cse_40 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_17;
let cse_41 := ec65329_3962_1_139 cse_13 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 hr;
let cse_42 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 528068) ec65329_3962_1_44 cse_3 ec65329_3962_1_383;
let cse_43 := (cse_6 ec65329_3962_1_58 ((by decide +kernel))).2;
let cse_44 := ec65329_3962_1_153 cse_39;
let cse_45 := cse_34.2.2.2.2;
let cse_46 := ec65329_3962_1_160 cse_39;
let cse_47 := ec65329_3962_1_183 cse_39;
let cse_48 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_28;
let cse_49 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_32 ec65329_3962_1_38;
let cse_50 := ec65329_3962_1_150 cse_39;
let cse_51 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_30;
let cse_52 := ec65329_3962_1_158_s845 cse_39;
let cse_53 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) cse_28;
let cse_54 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_s845 Bool.false cse_4 (ec65329_3962_1_14 d) heq;
let cse_55 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1679308) ec65329_3962_1_1 cse_8 ec65329_3962_1_194;
let cse_56 := (cse_6 ec65329_3962_1_42 ((by decide +kernel))).2.2.1;
let cse_57 := cse_43.2.1;
let cse_58 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_50;
let cse_59 := ec65329_3962_1_64 cse_40 ec65329_3962_1_231;
let cse_60 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) cse_40;
let cse_61 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) (nat_lit 1) cse_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260));
let cse_62 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_23 cse_1;
let cse_63 := cse_19 cse_10;
let cse_64 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false (ec65329_3962_1_14 ℓ) cse_1).2.2.2.2;
let cse_65 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_15 cse_1;
let cse_66 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) cse_11 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20));
let cse_67 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_50;
let cse_68 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 320) cse_48;
let cse_69 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_88 cse_32 ec65329_3962_1_561;
let cse_70 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_8 cse_21;
let cse_71 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_108 cse_32 ec65329_3962_1_560;
let cse_72 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_48 ec65329_3962_1_376;
let cse_73 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 528068) ec65329_3962_1_91 ec65329_3962_1_362 cse_42;
let cse_74 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_s845 ec65329_3962_1_344 cse_13 Bool.false (nat_lit 64) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 64));
let cse_75 := ec65329_3962_1_191 cse_1 ec65329_3962_1_252 cse_33;
let cse_76 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22052) ec65329_3962_1_19 cse_48 ec65329_3962_1_230;
let cse_77 := ec65329_3962_1_105 cse_30 cse_24;
let cse_78 := @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec65329_3962_1_73 cse_11;
let cse_79 := ec65329_3962_1_89 cse_1 cse_59;
let cse_80 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_78;
let cse_81 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_77;
let cse_82 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 22052) ec65329_3962_1_47 cse_76;
let cse_83 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 22052) ec65329_3962_1_47 cse_76;
let cse_84 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23888) ec65329_3962_1_41 cse_23 cse_37;
let cse_85 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22052) ec65329_3962_1_47 cse_76;
let cse_86 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 22052) ec65329_3962_1_47 cse_76;
let cse_87 := cse_2 cse_77;
let cse_88 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false cse_30 cse_24).2.2.2.2.2;
let cse_89 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_85;
let cse_90 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1679308) ec65329_3962_1_56 cse_21 cse_55;
let cse_91 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_51 cse_35;
let cse_92 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec65329_3962_1_16 cse_78 ec65329_3962_1_241;
let cse_93 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_87;
let cse_94 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_143 cse_11 cse_69;
let cse_95 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_145 cse_11 cse_71;
let cse_96 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 23888) ec65329_3962_1_90 cse_84;
let cse_97 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 23888) ec65329_3962_1_90 cse_84;
let cse_98 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23888) ec65329_3962_1_90 cse_84;
let cse_99 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 23888) ec65329_3962_1_90 cse_84;
let cse_100 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) ec65329_3962_1_0 cse_30 cse_61;
let cse_101 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 23888) ec65329_3962_1_90 cse_84;
let cse_102 := ec65329_3962_1_105 cse_17 cse_78;
let cse_103 := (cse_12 cse_77).2.2.2.2.2;
let cse_104 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 cse_102;
let cse_105 := Real.exp cse_102;
let cse_106 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_98;
let cse_107 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false cse_17 cse_78;
let cse_108 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_102;
let cse_109 := cse_19 cse_81;
let cse_110 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_98;
let cse_111 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_98;
let cse_112 := ec65329_3962_1_169 cse_23 cse_79;
let cse_113 := OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_120 (ec65329_3962_1_14 ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec65329_3962_1_120 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_s845 ec65329_3962_1_120 ec65329_3962_1_73 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 ec65329_3962_1_45))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_s845 ec65329_3962_1_45 ℓ hℓ).1;
let cse_114 := cse_104.1;
let cse_115 := cse_104.2;
let cse_116 := ec65329_3962_1_202_s845 cse_112;
let cse_117 := ec65329_3962_1_200 cse_112;
let cse_118 := ec65329_3962_1_239 cse_112;
let cse_119 := ec65329_3962_1_245 cse_112;
let cse_120 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1679308) ec65329_3962_1_93 ec65329_3962_1_129 cse_90;
let cse_121 := ec65329_3962_1_210 cse_112;
let cse_122 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_102;
let cse_123 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_119;
let cse_124 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 260) ec65329_3962_1_53 cse_100;
let cse_125 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_119;
let cse_126 := cse_107.2.2.2.2;
let cse_127 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_119;
let cse_128 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 260) ec65329_3962_1_53 cse_100;
let cse_129 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec65329_3962_1_53 cse_100;
let cse_130 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_119;
let cse_131 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_105;
let cse_132 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 260) ec65329_3962_1_53 cse_100;
let cse_133 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) cse_122;
let cse_134 := ec65329_3962_1_64 cse_122 ec65329_3962_1_231;
let cse_135 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_40 cse_80;
let cse_136 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec65329_3962_1_52 cse_11 cse_92;
let cse_137 := cse_46 ec65329_3962_1_43 ec65329_3962_1_365 cse_20 cse_44;
let cse_138 := OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_141 (ec65329_3962_1_14 m) (ec65329_3962_1_139 ec65329_3962_1_141 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec65329_3962_1_141 ec65329_3962_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec65329_3962_1_141 ec65329_3962_1_73 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 ec65329_3962_1_65)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe_s845 ec65329_3962_1_65 m hm.1);
let cse_139 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) ec65329_3962_1_97 cse_122 ec65329_3962_1_563;
let cse_140 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59720) ec65329_3962_1_63 cse_122 ec65329_3962_1_464;
let cse_141 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_218 cse_25 cse_94;
let cse_142 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_216 cse_25 cse_95;
let cse_143 := OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.false (ec65329_3962_1_14 ℓ) k hℓk cse_113;
let cse_144 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 12) ec65329_3962_1_96 cse_136;
let cse_145 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 12) ec65329_3962_1_96 cse_136;
let cse_146 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 12) ec65329_3962_1_96 cse_136;
let cse_147 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1679308) ec65329_3962_1_162 cse_3 cse_120;
let cse_148 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 12) ec65329_3962_1_96 cse_136;
let cse_149 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec65329_3962_1_96 cse_136;
let cse_150 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 12) ec65329_3962_1_96 cse_136;
let cse_151 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 118600) ec65329_3962_1_176 cse_139;
let cse_152 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_149;
let cse_153 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 118600) ec65329_3962_1_176 cse_139;
let cse_154 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118600) ec65329_3962_1_176 cse_139;
let cse_155 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 118600) ec65329_3962_1_176 cse_139;
let cse_156 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 118600) ec65329_3962_1_176 cse_139;
let cse_157 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_149;
let cse_158 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_149;
let cse_159 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_149;
let cse_160 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_154;
let cse_161 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_154;
let cse_162 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_154;
let cse_163 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_154;
let cse_164 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_154;
let cse_165 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules_s845 Bool.false (ec65329_3962_1_14 ℓ) cse_1).2 ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 ℓ).2 cse_113);
let cse_166 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1679308) ec65329_3962_1_203 ec65329_3962_1_362 cse_147;
let cse_167 := ec65329_3962_1_89 cse_40 cse_134;
let cse_168 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec65329_3962_1_31 cse_102 cse_66;
let cse_169 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec65329_3962_1_61 cse_168;
let cse_170 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 20) ec65329_3962_1_61 cse_168;
let cse_171 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 20) ec65329_3962_1_61 cse_168;
let cse_172 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 20) ec65329_3962_1_61 cse_168;
let cse_173 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_297 cse_28 cse_141;
let cse_174 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_292 cse_28 cse_142;
let cse_175 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 528068) ec65329_3962_1_182 cse_122 cse_73;
let cse_176 := OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.false (ec65329_3962_1_14 m) cse_26 hm.2 cse_138;
let cse_177 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 59720) ec65329_3962_1_95 cse_48 cse_140;
let cse_178 := cse_46 ec65329_3962_1_24 cse_3 ec65329_3962_1_251 cse_137;
let cse_179 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_s845 Bool.false cse_30 cse_13 Bool.false (nat_lit 64) (nat_lit 1) cse_74 ((by decide +kernel))).1 cse_41;
let cse_180 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 59720) ec65329_3962_1_167 cse_177;
let cse_181 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 59720) ec65329_3962_1_167 cse_177;
let cse_182 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 59720) ec65329_3962_1_167 cse_177;
let cse_183 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 59720) ec65329_3962_1_167 cse_177;
let cse_184 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 59720) ec65329_3962_1_167 cse_177;
let cse_185 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_184;
let cse_186 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_184;
let cse_187 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_184;
let cse_188 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_184;
let cse_189 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_184;
let cse_190 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 22052) ec65329_3962_1_47 cse_76 ec65329_3962_1_19 cse_48 ec65329_3962_1_230 cse_82;
let cse_191 := cse_188 ec65329_3962_1_73 ec65329_3962_1_243;
let cse_192 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_302 cse_36 cse_174;
let cse_193 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 528068) ec65329_3962_1_206 cse_40 cse_175;
let cse_194 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_301 cse_36 cse_173;
let cse_195 := cse_34.1 (cse_43.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec65329_3962_1_14 ℓ) k cse_113 hℓk)) cse_9;
let cse_196 := ec65329_3962_1_169 cse_80 cse_167;
let cse_197 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false cse_0 X).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec65329_3962_1_14 m) cse_26 cse_138 hm.2);
let cse_198 := ec65329_3962_1_200 cse_196;
let cse_199 := ec65329_3962_1_202_s845 cse_196;
let cse_200 := ec65329_3962_1_245 cse_196;
let cse_201 := ec65329_3962_1_239 cse_196;
let cse_202 := ec65329_3962_1_210 cse_196;
let cse_203 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_200;
let cse_204 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_200;
let cse_205 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_200;
let cse_206 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_200;
let cse_207 := cse_97 ec65329_3962_1_41 cse_23 cse_37 cse_101;
let cse_208 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_340 cse_15 cse_192;
let cse_209 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_336 cse_15 cse_194;
let cse_210 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1679308) ec65329_3962_1_262 cse_122 cse_166;
let cse_211 := cse_45.2.2.2.2.2.2.1 cse_195;
let cse_212 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 260) ec65329_3962_1_53 cse_100 ec65329_3962_1_0 cse_30 cse_61 cse_132;
let cse_213 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_348 cse_1 cse_209;
let cse_214 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_346 cse_1 cse_208;
let cse_215 := cse_118 ec65329_3962_1_104 cse_23 cse_79 cse_117;
let cse_216 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 528068) ec65329_3962_1_261 cse_80 cse_193;
let cse_217 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1679308) ec65329_3962_1_311 cse_40 cse_210;
let cse_218 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 528068) ec65329_3962_1_322 cse_23 cse_216;
let cse_219 := cse_97 ec65329_3962_1_29 cse_3 ec65329_3962_1_213 cse_207;
let cse_220 := cse_148 ec65329_3962_1_52 cse_11 cse_92 cse_150;
let cse_221 := cse_145 ec65329_3962_1_52 cse_11 cse_92 cse_150;
let cse_222 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 528068) ec65329_3962_1_333 ec65329_3962_1_39 cse_218;
let cse_223 := cse_153 ec65329_3962_1_97 cse_122 ec65329_3962_1_563 cse_151;
let cse_224 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1679308) ec65329_3962_1_331 cse_80 cse_217;
let cse_225 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 528068) ec65329_3962_1_353 cse_29 cse_222;
let cse_226 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_363 cse_131 cse_214;
let cse_227 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_361 cse_131 cse_213;
let cse_228 := OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.false ec65329_3962_1_350 k hk (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 404) ec65329_3962_1_49 ec65329_3962_1_449 (Nat.add ec65329_3962_1_256 ec65329_3962_1_349) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_350 (nat_lit 0) (ec65329_3962_1_74 ec65329_3962_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 ec65329_3962_1_502) (ec65329_3962_1_503 ec65329_3962_1_6 ec65329_3962_1_350 ec65329_3962_1_207 ec65329_3962_1_499) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_3962_1_502 ec65329_3962_1_256 ec65329_3962_1_349 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_3962_1_502 ec65329_3962_1_149 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec65329_3962_1_502 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_73 (nat_lit 0) ec65329_3962_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 ec65329_3962_1_502) (ec65329_3962_1_501 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec65329_3962_1_831) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec65329_3962_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec65329_3962_1_73) ec65329_3962_1_350 ec65329_3962_1_154 ec65329_3962_1_171 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_3962_1_502 ec65329_3962_1_73 ec65329_3962_1_112 (nat_lit 100) (ec65329_3962_1_503 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec65329_3962_1_831)) (ec65329_3962_1_501 ec65329_3962_1_6 ec65329_3962_1_350 ec65329_3962_1_207 ec65329_3962_1_499) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec65329_3962_1_350 ec65329_3962_1_73 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 100))))));
let cse_229 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 528068) ec65329_3962_1_366 ec65329_3962_1_365 cse_225;
let cse_230 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1679308) ec65329_3962_1_356 cse_23 cse_224;
let cse_231 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 528068) ec65329_3962_1_372 cse_1 cse_229;
let cse_232 := cse_118 ec65329_3962_1_54 cse_1 cse_59 cse_215;
let cse_233 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1679308) ec65329_3962_1_367 ec65329_3962_1_39 cse_230;
let cse_234 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 20) ec65329_3962_1_61 cse_168 ec65329_3962_1_31 cse_102 cse_66 cse_172;
let cse_235 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 528068) ec65329_3962_1_391 ec65329_3962_1_37 cse_231;
let cse_236 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1679308) ec65329_3962_1_374 ec65329_3962_1_365 cse_233;
let cse_237 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 528068) ec65329_3962_1_395 ec65329_3962_1_36 cse_235;
let cse_238 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1679308) ec65329_3962_1_392 cse_1 cse_236;
let cse_239 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_375 cse_102 cse_227;
let cse_240 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_379 cse_102 cse_226;
let cse_241 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 528068) ec65329_3962_1_412 ec65329_3962_1_40 cse_237;
let cse_242 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1679308) ec65329_3962_1_402 ec65329_3962_1_37 cse_238;
let cse_243 := cse_153 ec65329_3962_1_55 ec65329_3962_1_362 ec65329_3962_1_384 cse_223;
let cse_244 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 528068) ec65329_3962_1_421 cse_241;
let cse_245 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 528068) ec65329_3962_1_421 cse_241;
let cse_246 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 528068) ec65329_3962_1_421 cse_241;
let cse_247 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 528068) ec65329_3962_1_421 cse_241;
let cse_248 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 528068) ec65329_3962_1_421 cse_241;
let cse_249 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_247;
let cse_250 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_247;
let cse_251 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_247;
let cse_252 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_247;
let cse_253 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_247;
let cse_254 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_247;
let cse_255 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_247;
let cse_256 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_247;
let cse_257 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_247;
let cse_258 := cse_182 ec65329_3962_1_95 cse_48 cse_140 cse_183;
let cse_259 := cse_250 ec65329_3962_1_362 ec65329_3962_1_471;
let cse_260 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1679308) ec65329_3962_1_410 ec65329_3962_1_36 cse_242;
let cse_261 := cse_145 ec65329_3962_1_16 cse_78 ec65329_3962_1_241 cse_221;
let cse_262 := cse_146 ec65329_3962_1_16 cse_78 ec65329_3962_1_241 cse_221;
let cse_263 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1679308) ec65329_3962_1_422 ec65329_3962_1_40 cse_260;
let cse_264 := cse_118 ec65329_3962_1_2 cse_40 ec65329_3962_1_231 cse_232;
let cse_265 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_389 cse_93 cse_240;
let cse_266 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_387 cse_93 cse_239;
let cse_267 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1679308) ec65329_3962_1_442 cse_48 cse_263;
let cse_268 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 1679308) ec65329_3962_1_453 cse_267;
let cse_269 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 1679308) ec65329_3962_1_453 cse_267;
let cse_270 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 1679308) ec65329_3962_1_453 cse_267;
let cse_271 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1679308) ec65329_3962_1_453 cse_267;
let cse_272 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 1679308) ec65329_3962_1_453 cse_267;
let cse_273 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_271;
let cse_274 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_271;
let cse_275 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_271;
let cse_276 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_271;
let cse_277 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_271;
let cse_278 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_271;
let cse_279 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_271;
let cse_280 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_271;
let cse_281 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_271;
let cse_282 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_271;
let cse_283 := cse_278 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero;
let cse_284 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_398 cse_14 cse_265;
let cse_285 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_399 cse_14 cse_266;
let cse_286 := cse_282 ec65329_3962_1_362 ec65329_3962_1_529;
let cse_287 := cse_153 ec65329_3962_1_3 ec65329_3962_1_129 ec65329_3962_1_214 cse_243;
let cse_288 := cse_201 ec65329_3962_1_104 cse_80 cse_167 cse_198;
let cse_289 := cse_148 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_261;
let cse_290 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_407 cse_81 cse_284;
let cse_291 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_408 cse_81 cse_285;
let cse_292 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_420 cse_3 cse_291;
let cse_293 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_423 cse_48 cse_290;
let cse_294 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_433 cse_8 cse_293;
let cse_295 := cse_156 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118600)) cse_287;
let cse_296 := cse_182 ec65329_3962_1_63 cse_122 ec65329_3962_1_464 cse_258;
let cse_297 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_448 cse_21 cse_294;
let cse_298 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_439 cse_122 cse_292;
let cse_299 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_459 cse_3 cse_297;
let cse_300 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_451 cse_40 cse_298;
let cse_301 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_480 cse_122 cse_299;
let cse_302 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_462 cse_80 cse_300;
let cse_303 := cse_182 ec65329_3962_1_7 ec65329_3962_1_362 ec65329_3962_1_249 cse_296;
let cse_304 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_495 cse_40 cse_301;
let cse_305 := cse_201 ec65329_3962_1_54 cse_40 cse_134 cse_288;
let cse_306 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_472 cse_51 cse_302;
let cse_307 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_496 cse_35 cse_306;
let cse_308 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_507 cse_80 cse_304;
let cse_309 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_508 cse_23 cse_307;
let cse_310 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_517 cse_10 cse_309;
let cse_311 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_516 cse_51 cse_308;
let cse_312 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_526 ec65329_3962_1_38 cse_310;
let cse_313 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_548 ec65329_3962_1_39 cse_312;
let cse_314 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_525 cse_35 cse_311;
let cse_315 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_558 ec65329_3962_1_365 cse_313;
let cse_316 := cse_180 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 59720)) cse_303;
let cse_317 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_565 ec65329_3962_1_37 cse_315;
let cse_318 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_546 cse_23 cse_314;
let cse_319 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_574 ec65329_3962_1_36 cse_317;
let cse_320 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 219895996778496) ec65329_3962_1_594 ec65329_3962_1_40 cse_319;
let cse_321 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_557 cse_10 cse_318;
let cse_322 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 219895996778496) ec65329_3962_1_622 cse_320;
let cse_323 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 219895996778496) ec65329_3962_1_622 cse_320;
let cse_324 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 219895996778496) ec65329_3962_1_622 cse_320;
let cse_325 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 219895996778496) ec65329_3962_1_622 cse_320;
let cse_326 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 219895996778496) ec65329_3962_1_622 cse_320;
let cse_327 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_324;
let cse_328 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_324;
let cse_329 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_324;
let cse_330 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_324;
let cse_331 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_324;
let cse_332 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_324;
let cse_333 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_324;
let cse_334 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_324;
let cse_335 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_324;
let cse_336 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_324;
let cse_337 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_324;
let cse_338 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_567 ec65329_3962_1_38 cse_321;
let cse_339 := cse_333 ec65329_3962_1_73 ec65329_3962_1_627;
let cse_340 := cse_329 cse_14;
let cse_341 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_581 ec65329_3962_1_39 cse_338;
let cse_342 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_591 ec65329_3962_1_365 cse_341;
let cse_343 := cse_201 ec65329_3962_1_2 cse_122 ec65329_3962_1_231 cse_305;
let cse_344 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_621 ec65329_3962_1_37 cse_342;
let cse_345 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_626 ec65329_3962_1_36 cse_344;
let cse_346 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28147109278208000) ec65329_3962_1_633 ec65329_3962_1_40 cse_345;
let cse_347 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28147109278208000) ec65329_3962_1_648 cse_346;
let cse_348 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 28147109278208000) ec65329_3962_1_648 cse_346;
let cse_349 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 28147109278208000) ec65329_3962_1_648 cse_346;
let cse_350 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 28147109278208000) ec65329_3962_1_648 cse_346;
let cse_351 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 28147109278208000) ec65329_3962_1_648 cse_346;
let cse_352 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_347;
let cse_353 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_347;
let cse_354 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_347;
let cse_355 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_347;
let cse_356 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_347;
let cse_357 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_347;
let cse_358 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_347;
let cse_359 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_347;
let cse_360 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_347;
let cse_361 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_347;
let cse_362 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_347;
let cse_363 := cse_354 ec65329_3962_1_73 ec65329_3962_1_658;
let cse_364 := cse_357 ec65329_3962_1_362 ec65329_3962_1_678;
let cse_365 := cse_362 cse_14;
let cse_366 := cse_245 ec65329_3962_1_412 ec65329_3962_1_40 cse_237 cse_244;
let cse_367 := cse_270 ec65329_3962_1_442 cse_48 cse_263 cse_269;
let cse_368 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_149 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec65329_3962_1_73 cse_11) cse_78 ec65329_3962_1_369 ec65329_3962_1_217 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_149 ec65329_3962_1_73 cse_11 ec65329_3962_1_172 ec65329_3962_1_286 (cse_146 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_261) (cse_146 ec65329_3962_1_52 cse_11 cse_92 cse_150)) (cse_148 ec65329_3962_1_16 cse_78 ec65329_3962_1_241 cse_221) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_s845 ec65329_3962_1_73 cse_11);
let cse_369 := cse_245 ec65329_3962_1_395 ec65329_3962_1_36 cse_235 cse_366;
let cse_370 := cse_157 ec65329_3962_1_303 ec65329_3962_1_452 Bool.false Bool.false (cse_152 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_11 (nat_lit 0) ec65329_3962_1_271 cse_159 cse_220 hδ) cse_368;
let cse_371 := cse_270 ec65329_3962_1_422 ec65329_3962_1_40 cse_260 cse_367;
let cse_372 := cse_245 ec65329_3962_1_391 ec65329_3962_1_37 cse_231 cse_369;
let cse_373 := cse_326 ec65329_3962_1_594 ec65329_3962_1_40 cse_319 cse_325;
let cse_374 := cse_270 ec65329_3962_1_410 ec65329_3962_1_36 cse_242 cse_371;
let cse_375 := cse_349 ec65329_3962_1_633 ec65329_3962_1_40 cse_345 cse_350;
let cse_376 := ec65329_3962_1_77_s845 ec65329_3962_1_73 cse_78 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 (cse_144 ec65329_3962_1_555 ec65329_3962_1_73 cse_78 ec65329_3962_1_173 ec65329_3962_1_233 cse_289 cse_262 (nat_lit 0) ((by decide +kernel)) Bool.false cse_370);
let cse_377 := cse_245 ec65329_3962_1_372 cse_1 cse_229 cse_372;
let cse_378 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 12) ec65329_3962_1_96 cse_136 (Nat.add ec65329_3962_1_240 ec65329_3962_1_555) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_78 (nat_lit 0) ec65329_3962_1_233 cse_158 cse_262 (nat_lit 0) ((by decide +kernel)) (cse_157 ec65329_3962_1_240 ec65329_3962_1_555 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_149 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_73 (nat_lit 0) ec65329_3962_1_173 cse_159 cse_289 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845) cse_370);
let cse_379 := cse_107.1 cse_195 cse_378;
let cse_380 := cse_270 ec65329_3962_1_402 ec65329_3962_1_37 cse_238 cse_374;
let cse_381 := cse_126.2.2.2.2.2.2.1 cse_379;
let cse_382 := cse_245 ec65329_3962_1_366 ec65329_3962_1_365 cse_225 cse_377;
let cse_383 := cse_245 ec65329_3962_1_353 cse_29 cse_222 cse_382;
let cse_384 := cse_268 ec65329_3962_1_392 cse_1 cse_236 cse_380;
let cse_385 := cse_270 ec65329_3962_1_392 cse_1 cse_236 cse_380;
let cse_386 := cse_326 ec65329_3962_1_574 ec65329_3962_1_36 cse_317 cse_373;
let cse_387 := cse_349 ec65329_3962_1_626 ec65329_3962_1_36 cse_344 cse_375;
let cse_388 := cse_245 ec65329_3962_1_333 ec65329_3962_1_39 cse_218 cse_383;
let cse_389 := cse_270 ec65329_3962_1_374 ec65329_3962_1_365 cse_233 cse_385;
let cse_390 := cse_245 ec65329_3962_1_322 cse_23 cse_216 cse_388;
let cse_391 := cse_270 ec65329_3962_1_367 ec65329_3962_1_39 cse_230 cse_389;
let cse_392 := cse_245 ec65329_3962_1_261 cse_80 cse_193 cse_390;
let cse_393 := cse_326 ec65329_3962_1_565 ec65329_3962_1_37 cse_315 cse_386;
let cse_394 := cse_245 ec65329_3962_1_206 cse_40 cse_175 cse_392;
let cse_395 := cse_270 ec65329_3962_1_356 cse_23 cse_224 cse_391;
let cse_396 := cse_349 ec65329_3962_1_621 ec65329_3962_1_37 cse_342 cse_387;
let cse_397 := cse_245 ec65329_3962_1_182 cse_122 cse_73 cse_394;
let cse_398 := cse_270 ec65329_3962_1_331 cse_80 cse_217 cse_395;
let cse_399 := cse_248 ec65329_3962_1_91 ec65329_3962_1_362 cse_42 cse_397;
let cse_400 := cse_246 ec65329_3962_1_91 ec65329_3962_1_362 cse_42 cse_397;
let cse_401 := cse_245 ec65329_3962_1_91 ec65329_3962_1_362 cse_42 cse_397;
let cse_402 := cse_245 ec65329_3962_1_44 cse_3 ec65329_3962_1_383 cse_401;
let cse_403 := cse_326 ec65329_3962_1_558 ec65329_3962_1_365 cse_313 cse_393;
let cse_404 := cse_270 ec65329_3962_1_311 cse_40 cse_210 cse_398;
let cse_405 := cse_245 ec65329_3962_1_21 ec65329_3962_1_129 ec65329_3962_1_246 cse_402;
let cse_406 := cse_270 ec65329_3962_1_262 cse_122 cse_166 cse_404;
let cse_407 := cse_349 ec65329_3962_1_591 ec65329_3962_1_365 cse_341 cse_396;
let cse_408 := cse_272 ec65329_3962_1_203 ec65329_3962_1_362 cse_147 cse_406;
let cse_409 := cse_268 ec65329_3962_1_203 ec65329_3962_1_362 cse_147 cse_406;
let cse_410 := cse_270 ec65329_3962_1_203 ec65329_3962_1_362 cse_147 cse_406;
let cse_411 := cse_268 ec65329_3962_1_162 cse_3 cse_120 cse_410;
let cse_412 := cse_270 ec65329_3962_1_162 cse_3 cse_120 cse_410;
let cse_413 := cse_326 ec65329_3962_1_548 ec65329_3962_1_39 cse_312 cse_403;
let cse_414 := cse_323 ec65329_3962_1_548 ec65329_3962_1_39 cse_312 cse_403;
let cse_415 := cse_270 ec65329_3962_1_93 ec65329_3962_1_129 cse_90 cse_412;
let cse_416 := cse_270 ec65329_3962_1_56 cse_21 cse_55 cse_415;
let cse_417 := cse_349 ec65329_3962_1_581 ec65329_3962_1_39 cse_338 cse_407;
let cse_418 := cse_348 ec65329_3962_1_581 ec65329_3962_1_39 cse_338 cse_407;
let cse_419 := cse_270 ec65329_3962_1_1 cse_8 ec65329_3962_1_194 cse_416;
let cse_420 := cse_326 ec65329_3962_1_526 ec65329_3962_1_38 cse_310 cse_413;
let cse_421 := cse_268 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1679308)) cse_419;
let cse_422 := cse_349 ec65329_3962_1_567 ec65329_3962_1_38 cse_321 cse_417;
let cse_423 := cse_326 ec65329_3962_1_517 cse_10 cse_309 cse_420;
let cse_424 := cse_349 ec65329_3962_1_557 cse_10 cse_318 cse_422;
let cse_425 := cse_326 ec65329_3962_1_508 cse_23 cse_307 cse_423;
let cse_426 := cse_349 ec65329_3962_1_546 cse_23 cse_314 cse_424;
let cse_427 := cse_326 ec65329_3962_1_496 cse_35 cse_306 cse_425;
let cse_428 := cse_326 ec65329_3962_1_472 cse_51 cse_302 cse_427;
let cse_429 := cse_349 ec65329_3962_1_525 cse_35 cse_311 cse_426;
let cse_430 := cse_326 ec65329_3962_1_462 cse_80 cse_300 cse_428;
let cse_431 := cse_349 ec65329_3962_1_516 cse_51 cse_308 cse_429;
let cse_432 := cse_326 ec65329_3962_1_451 cse_40 cse_298 cse_430;
let cse_433 := cse_349 ec65329_3962_1_507 cse_80 cse_304 cse_431;
let cse_434 := cse_326 ec65329_3962_1_439 cse_122 cse_292 cse_432;
let cse_435 := cse_349 ec65329_3962_1_495 cse_40 cse_301 cse_433;
let cse_436 := cse_326 ec65329_3962_1_420 cse_3 cse_291 cse_434;
let cse_437 := cse_322 ec65329_3962_1_420 cse_3 cse_291 cse_434;
let cse_438 := cse_349 ec65329_3962_1_480 cse_122 cse_299 cse_435;
let cse_439 := cse_326 ec65329_3962_1_408 cse_81 cse_285 cse_436;
let cse_440 := ec65329_3962_1_215_s845 cse_196 (Nat.add ec65329_3962_1_424 ec65329_3962_1_689) ec65329_3962_1_116 cse_133 ec65329_3962_1_270 ec65329_3962_1_313 (cse_203 ec65329_3962_1_73 ec65329_3962_1_198 (nat_lit 1173) (cse_202 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5460)) cse_343)) (cse_204 cse_122 ec65329_3962_1_273 (nat_lit 64) (cse_199 ec65329_3962_1_2 cse_122 ec65329_3962_1_231 cse_305)) (nat_lit 0) ((by decide +kernel)) (cse_205 ec65329_3962_1_424 ec65329_3962_1_689 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_200 ec65329_3962_1_116 cse_60 ec65329_3962_1_278 ec65329_3962_1_327 (cse_204 ec65329_3962_1_73 ec65329_3962_1_195 (nat_lit 1173) (cse_199 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5460)) cse_343)) (cse_203 cse_40 ec65329_3962_1_314 (nat_lit 64) (cse_202 ec65329_3962_1_54 cse_40 cse_134 cse_288)) (ec65329_3962_1_215_s845 cse_112 (Nat.add ec65329_3962_1_435 ec65329_3962_1_677) ec65329_3962_1_116 cse_60 ec65329_3962_1_270 ec65329_3962_1_313 (cse_123 ec65329_3962_1_73 ec65329_3962_1_198 (nat_lit 1173) (cse_121 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5460)) cse_264)) (cse_127 cse_40 ec65329_3962_1_273 (nat_lit 64) (cse_116 ec65329_3962_1_2 cse_40 ec65329_3962_1_231 cse_232)) (nat_lit 0) ((by decide +kernel)) (cse_125 ec65329_3962_1_435 ec65329_3962_1_677 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_119 ec65329_3962_1_116 cse_38 ec65329_3962_1_278 ec65329_3962_1_355 (cse_127 ec65329_3962_1_73 ec65329_3962_1_195 (nat_lit 1173) (cse_116 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5460)) cse_264)) (cse_123 cse_23 ec65329_3962_1_326 (nat_lit 64) (cse_121 ec65329_3962_1_104 cse_23 cse_79 cse_117)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 23888) ec65329_3962_1_90 cse_84 (Nat.add ec65329_3962_1_404 ec65329_3962_1_414) ec65329_3962_1_116 cse_38 (Nat.mul (nat_lit 1173) ec65329_3962_1_157) (Nat.mul (nat_lit 64) ec65329_3962_1_291) (cse_111 ec65329_3962_1_73 ec65329_3962_1_157 (nat_lit 1173) (cse_96 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23888)) cse_219)) (cse_106 cse_23 ec65329_3962_1_291 (nat_lit 64) (cse_99 ec65329_3962_1_41 cse_23 cse_37 cse_101)) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_98 ec65329_3962_1_404 ec65329_3962_1_414 Bool.true Bool.false (cse_110 ec65329_3962_1_390 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_98 ec65329_3962_1_116 cse_22 ec65329_3962_1_212 ec65329_3962_1_284 (cse_106 ec65329_3962_1_73 ec65329_3962_1_180 (nat_lit 1173) (cse_99 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23888)) cse_219)) (cse_111 cse_3 ec65329_3962_1_220 (nat_lit 256) (cse_96 ec65329_3962_1_29 cse_3 ec65329_3962_1_213 cse_207)) (ec65329_3962_1_144_s845 cse_39 ec65329_3962_1_586 ec65329_3962_1_116 cse_22 ec65329_3962_1_234 ec65329_3962_1_269 (cse_67 ec65329_3962_1_73 ec65329_3962_1_166 (nat_lit 1173) (cse_47 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6740)) cse_178)) (cse_58 cse_3 ec65329_3962_1_224 (nat_lit 256) (cse_52 ec65329_3962_1_24 cse_3 ec65329_3962_1_251 cse_137)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_50 ec65329_3962_1_400 ec65329_3962_1_403 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_50 ec65329_3962_1_116 ec65329_3962_1_380 ec65329_3962_1_244 ec65329_3962_1_308 (cse_58 ec65329_3962_1_73 ec65329_3962_1_164 (nat_lit 1173) (cse_52 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6740)) cse_178)) (cse_67 ec65329_3962_1_365 ec65329_3962_1_277 (nat_lit 256) (cse_47 ec65329_3962_1_43 ec65329_3962_1_365 cse_20 cse_44)) (ec65329_3962_1_144_s845 ec65329_3962_1_537 ec65329_3962_1_586 ec65329_3962_1_116 ec65329_3962_1_380 ec65329_3962_1_234 ec65329_3962_1_269 (ec65329_3962_1_611 ec65329_3962_1_73 ec65329_3962_1_166 (nat_lit 1173) (ec65329_3962_1_606_s845 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6740)) ec65329_3962_1_999_s845)) (ec65329_3962_1_614 ec65329_3962_1_365 ec65329_3962_1_224 (nat_lit 256) (ec65329_3962_1_593_s845 ec65329_3962_1_24 ec65329_3962_1_365 ec65329_3962_1_251 ec65329_3962_1_900_s845)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_3962_1_599 ec65329_3962_1_400 ec65329_3962_1_403 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec65329_3962_1_599 ec65329_3962_1_116 ec65329_3962_1_76 ec65329_3962_1_244 ec65329_3962_1_308 (ec65329_3962_1_614 ec65329_3962_1_73 ec65329_3962_1_164 (nat_lit 1173) (ec65329_3962_1_593_s845 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6740)) ec65329_3962_1_999_s845)) (ec65329_3962_1_611 ec65329_3962_1_37 ec65329_3962_1_277 (nat_lit 256) (ec65329_3962_1_606_s845 ec65329_3962_1_43 ec65329_3962_1_37 ec65329_3962_1_468 ec65329_3962_1_609)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 21970000) ec65329_3962_1_184 ec65329_3962_1_513 (Nat.add ec65329_3962_1_430 ec65329_3962_1_737) ec65329_3962_1_116 ec65329_3962_1_76 (Nat.mul (nat_lit 1173) ec65329_3962_1_222) (Nat.mul (nat_lit 256) ec65329_3962_1_309) (ec65329_3962_1_585 ec65329_3962_1_73 ec65329_3962_1_222 (nat_lit 1173) (ec65329_3962_1_582 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21970000)) ec65329_3962_1_1034_s845)) (ec65329_3962_1_588 ec65329_3962_1_37 ec65329_3962_1_309 (nat_lit 256) (ec65329_3962_1_580_s845 ec65329_3962_1_50 ec65329_3962_1_37 ec65329_3962_1_360 ec65329_3962_1_887_s845)) (nat_lit 2499) ((by decide +kernel)) (ec65329_3962_1_584 ec65329_3962_1_430 ec65329_3962_1_737 Bool.true Bool.true (ec65329_3962_1_583 ec65329_3962_1_411 Bool.true (nat_lit 12799) (ec65329_3962_1_587 ec65329_3962_1_135 ec65329_3962_1_83 ec65329_3962_1_272 ec65329_3962_1_310 (ec65329_3962_1_686_s845 (nat_lit 69) ec65329_3962_1_1049_s845) (ec65329_3962_1_585 ec65329_3962_1_39 ec65329_3962_1_285 (nat_lit 100) (ec65329_3962_1_582 ec65329_3962_1_35 ec65329_3962_1_39 ec65329_3962_1_226 ec65329_3962_1_987_s845)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 1076) ec65329_3962_1_113 ec65329_3962_1_535 (Nat.add ec65329_3962_1_406 ec65329_3962_1_393) ec65329_3962_1_135 ec65329_3962_1_83 (Nat.mul (nat_lit 69) ec65329_3962_1_229) (Nat.mul (nat_lit 100) ec65329_3962_1_148) (ec65329_3962_1_612 ec65329_3962_1_73 ec65329_3962_1_229 (nat_lit 69) (ec65329_3962_1_600 ec65329_3962_1_25 ec65329_3962_1_73 ec65329_3962_1_179 ec65329_3962_1_899_s845)) (ec65329_3962_1_613 ec65329_3962_1_39 ec65329_3962_1_148 (nat_lit 100) (ec65329_3962_1_607_s845 (nat_lit 1) ec65329_3962_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec65329_3962_1_984_s845)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_3962_1_589 ec65329_3962_1_406 ec65329_3962_1_393 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec65329_3962_1_589 ec65329_3962_1_135 ec65329_3962_1_371 ec65329_3962_1_281 ec65329_3962_1_307 (ec65329_3962_1_613 ec65329_3962_1_73 ec65329_3962_1_197 (nat_lit 69) (ec65329_3962_1_607_s845 ec65329_3962_1_25 ec65329_3962_1_73 ec65329_3962_1_179 ec65329_3962_1_899_s845)) (ec65329_3962_1_612 ec65329_3962_1_362 ec65329_3962_1_290 (nat_lit 100) (ec65329_3962_1_600 ec65329_3962_1_62 ec65329_3962_1_362 ec65329_3962_1_358 ec65329_3962_1_603)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_3962_1_589 ec65329_3962_1_378 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec65329_3962_1_589 ec65329_3962_1_362 ec65329_3962_1_39 ec65329_3962_1_276 ec65329_3962_1_161 (ec65329_3962_1_607_s845 ec65329_3962_1_62 ec65329_3962_1_362 ec65329_3962_1_358 ec65329_3962_1_603) (ec65329_3962_1_600 (nat_lit 1) ec65329_3962_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec65329_3962_1_984_s845) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.false))))))) (ec65329_3962_1_584 ec65329_3962_1_458 ec65329_3962_1_562 Bool.true Bool.false (ec65329_3962_1_583 ec65329_3962_1_436 Bool.true (nat_lit 99) (ec65329_3962_1_587 ec65329_3962_1_138 ec65329_3962_1_70 ec65329_3962_1_283 ec65329_3962_1_345 (ec65329_3962_1_686_s845 (nat_lit 20493) ec65329_3962_1_1049_s845) (ec65329_3962_1_585 ec65329_3962_1_36 ec65329_3962_1_339 (nat_lit 6400) (ec65329_3962_1_582 ec65329_3962_1_109 ec65329_3962_1_36 ec65329_3962_1_418 ec65329_3962_1_573)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 317544) ec65329_3962_1_99 ec65329_3962_1_419 (Nat.add ec65329_3962_1_415 ec65329_3962_1_416) ec65329_3962_1_138 ec65329_3962_1_70 (Nat.mul (nat_lit 20493) ec65329_3962_1_177) (Nat.mul (nat_lit 6400) ec65329_3962_1_204) (ec65329_3962_1_490 ec65329_3962_1_73 ec65329_3962_1_177 (nat_lit 20493) (ec65329_3962_1_485 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544)) ec65329_3962_1_909_s845)) (ec65329_3962_1_493 ec65329_3962_1_36 ec65329_3962_1_204 (nat_lit 6400) (ec65329_3962_1_483_s845 ec65329_3962_1_9 ec65329_3962_1_36 ec65329_3962_1_225 ec65329_3962_1_807_s845)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_3962_1_484 ec65329_3962_1_415 ec65329_3962_1_416 Bool.true Bool.false (ec65329_3962_1_487 ec65329_3962_1_397 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec65329_3962_1_484 ec65329_3962_1_138 ec65329_3962_1_79 ec65329_3962_1_223 ec65329_3962_1_306 (ec65329_3962_1_493 ec65329_3962_1_73 ec65329_3962_1_175 (nat_lit 20493) (ec65329_3962_1_483_s845 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544)) ec65329_3962_1_909_s845)) (ec65329_3962_1_490 ec65329_3962_1_40 ec65329_3962_1_296 (nat_lit 12800) (ec65329_3962_1_485 ec65329_3962_1_60 ec65329_3962_1_40 ec65329_3962_1_359 ec65329_3962_1_486)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 503944) ec65329_3962_1_111 ec65329_3962_1_534 (Nat.add ec65329_3962_1_405 ec65329_3962_1_431) ec65329_3962_1_138 ec65329_3962_1_79 (Nat.mul (nat_lit 20493) ec65329_3962_1_170) (Nat.mul (nat_lit 12800) ec65329_3962_1_288) (ec65329_3962_1_610 ec65329_3962_1_73 ec65329_3962_1_170 (nat_lit 20493) (ec65329_3962_1_604 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec65329_3962_1_998_s845)) (ec65329_3962_1_616 ec65329_3962_1_40 ec65329_3962_1_288 (nat_lit 12800) (ec65329_3962_1_597_s845 ec65329_3962_1_59 ec65329_3962_1_40 ec65329_3962_1_466 ec65329_3962_1_595)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_3962_1_596 ec65329_3962_1_405 ec65329_3962_1_431 Bool.true Bool.false (ec65329_3962_1_615 ec65329_3962_1_388 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec65329_3962_1_596 ec65329_3962_1_135 ec65329_3962_1_371 ec65329_3962_1_238 ec65329_3962_1_259 (ec65329_3962_1_616 ec65329_3962_1_73 ec65329_3962_1_151 (nat_lit 69) (ec65329_3962_1_597_s845 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec65329_3962_1_998_s845)) (ec65329_3962_1_610 ec65329_3962_1_362 ec65329_3962_1_242 (nat_lit 100) (ec65329_3962_1_604 ec65329_3962_1_15 ec65329_3962_1_362 ec65329_3962_1_205 ec65329_3962_1_901_s845)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.1)) (ec65329_3962_1_615 ec65329_3962_1_413 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 ec65329_3962_1_596 ec65329_3962_1_381 ec65329_3962_1_82 ec65329_3962_1_265 ec65329_3962_1_316 (ec65329_3962_1_616 ec65329_3962_1_362 ec65329_3962_1_219 (nat_lit 594) (ec65329_3962_1_597_s845 ec65329_3962_1_15 ec65329_3962_1_362 ec65329_3962_1_205 ec65329_3962_1_901_s845)) (ec65329_3962_1_610 ec65329_3962_1_40 ec65329_3962_1_294 (nat_lit 256) (ec65329_3962_1_604 ec65329_3962_1_59 ec65329_3962_1_40 ec65329_3962_1_466 ec65329_3962_1_595)) ec65329_3962_1_258_s845)))))) (ec65329_3962_1_487 ec65329_3962_1_401 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec65329_3962_1_484 ec65329_3962_1_68 ec65329_3962_1_36 ec65329_3962_1_315 ec65329_3962_1_208 (ec65329_3962_1_493 ec65329_3962_1_40 ec65329_3962_1_279 (nat_lit 2) (ec65329_3962_1_483_s845 ec65329_3962_1_60 ec65329_3962_1_40 ec65329_3962_1_359 ec65329_3962_1_486)) (ec65329_3962_1_485 ec65329_3962_1_9 ec65329_3962_1_36 ec65329_3962_1_225 ec65329_3962_1_807_s845) ec65329_3962_1_136)))))) (ec65329_3962_1_583 ec65329_3962_1_539 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec65329_3962_1_572 ec65329_3962_1_237 ec65329_3962_1_37 ec65329_3962_1_443 ec65329_3962_1_299 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 ec65329_3962_1_572 ec65329_3962_1_87 ec65329_3962_1_36 ec65329_3962_1_321 ec65329_3962_1_341 (ec65329_3962_1_588 ec65329_3962_1_39 ec65329_3962_1_280 (nat_lit 2) (ec65329_3962_1_580_s845 ec65329_3962_1_35 ec65329_3962_1_39 ec65329_3962_1_226 ec65329_3962_1_987_s845)) (ec65329_3962_1_580_s845 ec65329_3962_1_109 ec65329_3962_1_36 ec65329_3962_1_418 ec65329_3962_1_573)) (ec65329_3962_1_582 ec65329_3962_1_50 ec65329_3962_1_37 ec65329_3962_1_360 ec65329_3962_1_887_s845) ec65329_3962_1_255_s845)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_3962_1_599 ec65329_3962_1_386 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec65329_3962_1_599 ec65329_3962_1_37 ec65329_3962_1_365 ec65329_3962_1_264 ec65329_3962_1_248 (ec65329_3962_1_593_s845 ec65329_3962_1_43 ec65329_3962_1_37 ec65329_3962_1_468 ec65329_3962_1_609) (ec65329_3962_1_606_s845 ec65329_3962_1_24 ec65329_3962_1_365 ec65329_3962_1_251 ec65329_3962_1_900_s845) ec65329_3962_1_394_s845))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_50 ec65329_3962_1_386 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_50 ec65329_3962_1_365 cse_3 ec65329_3962_1_264 ec65329_3962_1_248 (cse_52 ec65329_3962_1_43 ec65329_3962_1_365 cse_20 cse_44) (cse_47 ec65329_3962_1_24 cse_3 ec65329_3962_1_251 cse_137) cse_228)))))) (cse_110 ec65329_3962_1_396 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_98 cse_16 cse_23 ec65329_3962_1_268 ec65329_3962_1_282 (cse_106 cse_3 ec65329_3962_1_227 (nat_lit 4) (cse_99 ec65329_3962_1_29 cse_3 ec65329_3962_1_213 cse_207)) (cse_96 ec65329_3962_1_41 cse_23 cse_37 cse_101) cse_57))))) (cse_125 ec65329_3962_1_357 ec65329_3962_1_550 Bool.false Bool.false (cse_130 ec65329_3962_1_329 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_119 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_1 (nat_lit 0) ec65329_3962_1_314 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_119) (cse_121 ec65329_3962_1_54 cse_1 cse_59 cse_215) cse_75)) (cse_130 ec65329_3962_1_531 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_119 cse_62 cse_40 ec65329_3962_1_437 ec65329_3962_1_274 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_119 cse_23 cse_1 ec65329_3962_1_332 ec65329_3962_1_300 (cse_116 ec65329_3962_1_104 cse_23 cse_79 cse_117) (cse_116 ec65329_3962_1_54 cse_1 cse_59 cse_215)) (cse_121 ec65329_3962_1_2 cse_40 ec65329_3962_1_231 cse_232) cse_211)))))) (cse_205 ec65329_3962_1_368 ec65329_3962_1_549 Bool.false Bool.false (cse_206 ec65329_3962_1_354 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_200 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_80 (nat_lit 0) ec65329_3962_1_326 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_200) (cse_202 ec65329_3962_1_104 cse_80 cse_167 cse_198) (ec65329_3962_1_191 cse_80 ec65329_3962_1_252 cse_376))) (cse_206 ec65329_3962_1_530 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_200 cse_135 cse_122 ec65329_3962_1_434 ec65329_3962_1_274 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_200 cse_40 cse_80 ec65329_3962_1_300 ec65329_3962_1_332 (cse_199 ec65329_3962_1_54 cse_40 cse_134 cse_288) (cse_199 ec65329_3962_1_104 cse_80 cse_167 cse_198)) (cse_202 ec65329_3962_1_2 cse_122 ec65329_3962_1_231 cse_305) cse_381))));
let cse_441 := cse_349 ec65329_3962_1_459 cse_3 cse_297 cse_438;
let cse_442 := cse_351 ec65329_3962_1_459 cse_3 cse_297 cse_438;
let cse_443 := cse_322 ec65329_3962_1_399 cse_14 cse_266 cse_439;
let cse_444 := cse_326 ec65329_3962_1_399 cse_14 cse_266 cse_439;
let cse_445 := cse_326 ec65329_3962_1_387 cse_93 cse_239 cse_444;
let cse_446 := cse_349 ec65329_3962_1_448 cse_21 cse_294 cse_441;
let cse_447 := cse_322 ec65329_3962_1_375 cse_102 cse_227 cse_445;
let cse_448 := cse_326 ec65329_3962_1_375 cse_102 cse_227 cse_445;
let cse_449 := cse_349 ec65329_3962_1_433 cse_8 cse_293 cse_446;
let cse_450 := cse_326 ec65329_3962_1_361 cse_131 cse_213 cse_448;
let cse_451 := cse_349 ec65329_3962_1_423 cse_48 cse_290 cse_449;
let cse_452 := cse_326 ec65329_3962_1_348 cse_1 cse_209 cse_450;
let cse_453 := cse_326 ec65329_3962_1_336 cse_15 cse_194 cse_452;
let cse_454 := cse_349 ec65329_3962_1_407 cse_81 cse_284 cse_451;
let cse_455 := cse_326 ec65329_3962_1_301 cse_36 cse_173 cse_453;
let cse_456 := cse_349 ec65329_3962_1_398 cse_14 cse_265 cse_454;
let cse_457 := cse_351 ec65329_3962_1_398 cse_14 cse_265 cse_454;
let cse_458 := cse_326 ec65329_3962_1_297 cse_28 cse_141 cse_455;
let cse_459 := cse_349 ec65329_3962_1_389 cse_93 cse_240 cse_456;
let cse_460 := cse_326 ec65329_3962_1_218 cse_25 cse_94 cse_458;
let cse_461 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s845 cse_102 ec65329_3962_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s845 (cse_108 ec65329_3962_1_118) cse_122 ec65329_3962_1_426 (ec65329_3962_1_51 (nat_lit 26) cse_102 ec65329_3962_1_73 cse_379) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 118600) ec65329_3962_1_176 cse_139 (Nat.add ec65329_3962_1_570 ec65329_3962_1_568) ec65329_3962_1_426 cse_122 (Nat.add ec65329_3962_1_275 ec65329_3962_1_335) (ec65329_3962_1_192 ec65329_3962_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_154 ec65329_3962_1_129 ec65329_3962_1_373 ec65329_3962_1_275 ec65329_3962_1_335 (cse_156 ec65329_3962_1_3 ec65329_3962_1_129 ec65329_3962_1_214 cse_243) (cse_162 ec65329_3962_1_362 ec65329_3962_1_304 (nat_lit 26) (cse_156 ec65329_3962_1_55 ec65329_3962_1_362 ec65329_3962_1_384 cse_223))) (cse_155 ec65329_3962_1_97 cse_122 ec65329_3962_1_563 cse_151) (nat_lit 639) ((by decide +kernel)) (cse_164 ec65329_3962_1_570 ec65329_3962_1_568 Bool.true Bool.true (cse_164 ec65329_3962_1_343 ec65329_3962_1_444 Bool.false Bool.true (cse_163 ec65329_3962_1_319 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_154 ec65329_3962_1_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_260 (nat_lit 0) (cse_155 ec65329_3962_1_3 ec65329_3962_1_129 ec65329_3962_1_214 cse_243) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_154) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s845 ec65329_3962_1_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false)))) (cse_163 ec65329_3962_1_417 Bool.true (nat_lit 1663) (cse_161 ec65329_3962_1_377 ec65329_3962_1_131 ec65329_3962_1_330 ec65329_3962_1_267 (cse_160 ec65329_3962_1_362 ec65329_3962_1_318 (nat_lit 10) (cse_155 ec65329_3962_1_55 ec65329_3962_1_362 ec65329_3962_1_384 cse_223)) (cse_162 ec65329_3962_1_73 ec65329_3962_1_201 (nat_lit 7) cse_295) ec65329_3962_1_1097_s845))) (cse_164 ec65329_3962_1_456 ec65329_3962_1_323 Bool.true Bool.true (cse_163 ec65329_3962_1_440 Bool.true (nat_lit 9) (cse_161 ec65329_3962_1_116 cse_133 ec65329_3962_1_266 ec65329_3962_1_351 (cse_160 ec65329_3962_1_73 ec65329_3962_1_247 (nat_lit 1173) (cse_155 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118600)) cse_287)) (cse_162 cse_122 ec65329_3962_1_342 (nat_lit 64) (cse_156 ec65329_3962_1_97 cse_122 ec65329_3962_1_563 cse_151)) cse_440)) (cse_163 ec65329_3962_1_293 Bool.true (nat_lit 81) (cse_161 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_73 (nat_lit 0) ec65329_3962_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_154) cse_295 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))))));
let cse_462 := cse_326 ec65329_3962_1_143 cse_11 cse_69 cse_460;
let cse_463 := cse_349 ec65329_3962_1_379 cse_102 cse_226 cse_459;
let cse_464 := cse_351 ec65329_3962_1_379 cse_102 cse_226 cse_459;
let cse_465 := cse_326 ec65329_3962_1_88 cse_32 ec65329_3962_1_561 cse_462;
let cse_466 := cse_349 ec65329_3962_1_363 cse_131 cse_214 cse_463;
let cse_467 := cse_322 ec65329_3962_1_48 ec65329_3962_1_362 ec65329_3962_1_382 cse_465;
let cse_468 := cse_326 ec65329_3962_1_48 ec65329_3962_1_362 ec65329_3962_1_382 cse_465;
let cse_469 := cse_351 ec65329_3962_1_346 cse_1 cse_208 cse_466;
let cse_470 := cse_349 ec65329_3962_1_346 cse_1 cse_208 cse_466;
let cse_471 := cse_326 ec65329_3962_1_11 ec65329_3962_1_129 ec65329_3962_1_250 cse_468;
let cse_472 := cse_322 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 219895996778496)) cse_471;
let cse_473 := cse_323 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 219895996778496)) cse_471;
let cse_474 := cse_349 ec65329_3962_1_340 cse_15 cse_192 cse_470;
let cse_475 := cse_349 ec65329_3962_1_302 cse_36 cse_174 cse_474;
let cse_476 := cse_349 ec65329_3962_1_292 cse_28 cse_142 cse_475;
let cse_477 := cse_349 ec65329_3962_1_216 cse_25 cse_95 cse_476;
let cse_478 := cse_349 ec65329_3962_1_145 cse_11 cse_71 cse_477;
let cse_479 := cse_349 ec65329_3962_1_108 cse_32 ec65329_3962_1_560 cse_478;
let cse_480 := cse_351 ec65329_3962_1_57 ec65329_3962_1_362 ec65329_3962_1_385 cse_479;
let cse_481 := cse_348 ec65329_3962_1_57 ec65329_3962_1_362 ec65329_3962_1_385 cse_479;
let cse_482 := cse_349 ec65329_3962_1_57 ec65329_3962_1_362 ec65329_3962_1_385 cse_479;
let cse_483 := cse_349 ec65329_3962_1_10 ec65329_3962_1_129 ec65329_3962_1_199 cse_482;
let cse_484 := cse_351 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28147109278208000)) cse_483;
@Classical.byContradiction (@LE.le Real Real.instLE cse_87 cse_105) fun (h : Not (@LE.le Real Real.instLE cse_87 cse_105)) ↦
  let cse_0 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s845 cse_87 cse_105 h;
  let cse_1_1 := OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s845 Bool.false cse_105 cse_87 cse_0 cse_114;
  let cse_2 := OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_105 cse_87 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_105 cse_114) cse_0;
  let cse_3_1 := cse_103.2.2.2.2.2.1 cse_2;
  let cse_4 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s845 cse_77 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_77 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_87 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (cse_103.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 d).1) cse_2);
  let cse_5 := cse_88.2.2.2.2.2.1 cse_4;
  let cse_6 := (cse_12 (ec65329_3962_1_14 m)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s845 cse_24 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_24 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_77 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (cse_88.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 260) ec65329_3962_1_53 cse_100 (Nat.add ec65329_3962_1_254 ec65329_3962_1_352) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_30 (nat_lit 0) (ec65329_3962_1_86 ec65329_3962_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_129) (cse_124 ec65329_3962_1_0 cse_30 cse_61 cse_132) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_129 ec65329_3962_1_254 ec65329_3962_1_352 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_129 ec65329_3962_1_165 Bool.true (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_129 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_13 (nat_lit 0) ec65329_3962_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_129) (cse_128 (nat_lit 1) cse_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) cse_212) cse_41)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_129 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) cse_13) cse_30 ec65329_3962_1_155 ec65329_3962_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_129 cse_13 ec65329_3962_1_92 (nat_lit 64) (cse_124 (nat_lit 1) cse_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) cse_212)) (cse_128 ec65329_3962_1_0 cse_30 cse_61 cse_132) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 cse_30 cse_13 Bool.false (nat_lit 64) (nat_lit 0) cse_74)))))) cse_4));
  OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard cse_102 cse_31 (fun (h : cse_108 cse_31) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 528068) ec65329_3962_1_421 cse_241 (Nat.add ec65329_3962_1_1076 ec65329_3962_1_1096) (cse_255 ec65329_3962_1_1076 ec65329_3962_1_1096 Bool.true Bool.false (cse_255 ec65329_3962_1_926 ec65329_3962_1_1052 Bool.true Bool.true (cse_255 ec65329_3962_1_756 ec65329_3962_1_705 Bool.false Bool.true (cse_257 ec65329_3962_1_744 Bool.false (nat_lit 1599) (cse_249 ec65329_3962_1_129 cse_1 ec65329_3962_1_454 ec65329_3962_1_577 (cse_246 ec65329_3962_1_21 ec65329_3962_1_129 ec65329_3962_1_246 cse_402) (cse_248 ec65329_3962_1_372 cse_1 cse_229 cse_372) cse_33)) (cse_255 ec65329_3962_1_470 ec65329_3962_1_482 Bool.true Bool.false (cse_257 ec65329_3962_1_450 Bool.true (nat_lit 27116) (cse_254 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_73 (nat_lit 0) ec65329_3962_1_441 cse_252 (cse_248 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 528068)) cse_405) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)) (cse_257 ec65329_3962_1_461 Bool.false (nat_lit 1599) (cse_251 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_129 (nat_lit 0) ec65329_3962_1_446 cse_252 (cse_248 ec65329_3962_1_21 ec65329_3962_1_129 ec65329_3962_1_246 cse_402) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false))))) (cse_255 ec65329_3962_1_920 ec65329_3962_1_967 Bool.true Bool.false (cse_255 ec65329_3962_1_709 ec65329_3962_1_740 Bool.true Bool.false (cse_257 ec65329_3962_1_700 Bool.true (nat_lit 392) (cse_254 ec65329_3962_1_135 ec65329_3962_1_371 ec65329_3962_1_447 ec65329_3962_1_492 (cse_253 ec65329_3962_1_73 ec65329_3962_1_432 (nat_lit 69) (cse_246 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 528068)) cse_405)) (cse_259 (nat_lit 100) cse_399) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.1)) (cse_257 ec65329_3962_1_729 Bool.false (nat_lit 1599) (cse_251 cse_16 cse_23 ec65329_3962_1_476 ec65329_3962_1_532 (cse_253 cse_3 ec65329_3962_1_463 (nat_lit 4) (cse_246 ec65329_3962_1_44 cse_3 ec65329_3962_1_383 cse_401)) (cse_248 ec65329_3962_1_322 cse_23 cse_216 cse_388) cse_57))) (cse_255 ec65329_3962_1_748 ec65329_3962_1_823 Bool.false Bool.false (cse_257 ec65329_3962_1_738 Bool.false (nat_lit 12799) (cse_251 ec65329_3962_1_362 ec65329_3962_1_39 ec65329_3962_1_474 ec65329_3962_1_541 cse_400 (cse_248 ec65329_3962_1_333 ec65329_3962_1_39 cse_218 cse_383) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.false))) (cse_257 ec65329_3962_1_814 Bool.false (nat_lit 6399) (cse_251 ec65329_3962_1_37 ec65329_3962_1_365 ec65329_3962_1_590 ec65329_3962_1_569 (cse_246 ec65329_3962_1_391 ec65329_3962_1_37 cse_231 cse_369) (cse_248 ec65329_3962_1_366 ec65329_3962_1_365 cse_225 cse_377) ec65329_3962_1_394_s845))))) (cse_255 ec65329_3962_1_1069 ec65329_3962_1_1072 Bool.false Bool.false (cse_255 ec65329_3962_1_1028 ec65329_3962_1_961 Bool.false Bool.false (cse_255 ec65329_3962_1_922 ec65329_3962_1_853 Bool.false Bool.false (cse_257 ec65329_3962_1_915 Bool.false (nat_lit 6399) (cse_251 ec65329_3962_1_237 ec65329_3962_1_37 ec65329_3962_1_816 ec65329_3962_1_602 (cse_256 ec65329_3962_1_87 ec65329_3962_1_36 ec65329_3962_1_554 ec65329_3962_1_623 (cse_253 ec65329_3962_1_39 ec65329_3962_1_545 (nat_lit 2) (cse_246 ec65329_3962_1_333 ec65329_3962_1_39 cse_218 cse_383)) (cse_246 ec65329_3962_1_395 ec65329_3962_1_36 cse_235 cse_366)) (cse_248 ec65329_3962_1_391 ec65329_3962_1_37 cse_231 cse_369) ec65329_3962_1_255_s845)) (cse_257 ec65329_3962_1_845 Bool.false (nat_lit 6399) (cse_251 ec65329_3962_1_68 ec65329_3962_1_36 ec65329_3962_1_643 ec65329_3962_1_618 (cse_253 ec65329_3962_1_40 ec65329_3962_1_629 (nat_lit 2) (cse_246 ec65329_3962_1_412 ec65329_3962_1_40 cse_237 cse_244)) (cse_248 ec65329_3962_1_395 ec65329_3962_1_36 cse_235 cse_366) ec65329_3962_1_136))) (cse_255 ec65329_3962_1_803 ec65329_3962_1_757 Bool.false Bool.false (cse_257 ec65329_3962_1_795 Bool.false (nat_lit 49) (cse_249 ec65329_3962_1_381 ec65329_3962_1_82 ec65329_3962_1_498 ec65329_3962_1_642 (cse_253 ec65329_3962_1_362 ec65329_3962_1_474 (nat_lit 594) cse_400) (cse_250 ec65329_3962_1_40 ec65329_3962_1_631 (nat_lit 256) (cse_248 ec65329_3962_1_412 ec65329_3962_1_40 cse_237 cse_244)) ec65329_3962_1_258_s845)) (cse_257 ec65329_3962_1_746 Bool.false (nat_lit 6399) (cse_249 ec65329_3962_1_365 cse_3 ec65329_3962_1_566 ec65329_3962_1_460 (cse_246 ec65329_3962_1_366 ec65329_3962_1_365 cse_225 cse_377) (cse_248 ec65329_3962_1_44 cse_3 ec65329_3962_1_383 cse_401) cse_228)))) (cse_255 ec65329_3962_1_1019 ec65329_3962_1_989 Bool.false Bool.false (cse_255 ec65329_3962_1_883 ec65329_3962_1_863 Bool.false Bool.false (cse_257 ec65329_3962_1_877 Bool.false (nat_lit 1599) (cse_251 cse_62 cse_40 ec65329_3962_1_782 ec65329_3962_1_510 (cse_256 cse_23 cse_1 ec65329_3962_1_528 ec65329_3962_1_575 (cse_246 ec65329_3962_1_322 cse_23 cse_216 cse_388) (cse_246 ec65329_3962_1_372 cse_1 cse_229 cse_372)) (cse_248 ec65329_3962_1_206 cse_40 cse_175 cse_392) cse_211)) (cse_257 ec65329_3962_1_859 Bool.false (nat_lit 1599) (cse_251 cse_135 cse_122 ec65329_3962_1_734 ec65329_3962_1_494 (cse_256 cse_40 cse_80 ec65329_3962_1_504 ec65329_3962_1_521 (cse_246 ec65329_3962_1_206 cse_40 cse_175 cse_392) (cse_246 ec65329_3962_1_261 cse_80 cse_193 cse_390)) (cse_248 ec65329_3962_1_182 cse_122 cse_73 cse_394) cse_381))) (cse_255 ec65329_3962_1_871 ec65329_3962_1_774 Bool.false Bool.false (cse_257 ec65329_3962_1_866 Bool.false (nat_lit 1599) (cse_249 cse_122 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_29 ec65329_3962_1_370) ec65329_3962_1_497 ec65329_3962_1_751 (cse_246 ec65329_3962_1_182 cse_122 cse_73 cse_394) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_247 cse_29 ec65329_3962_1_370 ec65329_3962_1_552 ec65329_3962_1_489 (cse_248 ec65329_3962_1_353 cse_29 cse_222 cse_382) (cse_259 (nat_lit 2) cse_399)) (ec65329_3962_1_51 (nat_lit 2) cse_102 cse_11 cse_379 h))) (cse_257 ec65329_3962_1_768 Bool.false (nat_lit 1599) (cse_249 cse_29 cse_80 ec65329_3962_1_551 ec65329_3962_1_522 (cse_246 ec65329_3962_1_353 cse_29 cse_222 cse_382) (cse_248 ec65329_3962_1_261 cse_80 cse_193 cse_390) (ec65329_3962_1_77_s845 cse_11 cse_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 20) ec65329_3962_1_61 cse_168 (Nat.add ec65329_3962_1_196 ec65329_3962_1_347) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_11 (nat_lit 0) (ec65329_3962_1_85 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_169) (cse_171 (nat_lit 1) cse_11 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) cse_234) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_169 ec65329_3962_1_196 ec65329_3962_1_347 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_169 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_102 (nat_lit 0) ec65329_3962_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_169) (cse_170 ec65329_3962_1_31 cse_102 cse_66 cse_172) cse_379) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_169 cse_102 cse_31 ec65329_3962_1_159 ec65329_3962_1_178 (cse_171 ec65329_3962_1_31 cse_102 cse_66 cse_172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_169 cse_11 ec65329_3962_1_106 (nat_lit 4) (cse_170 (nat_lit 1) cse_11 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) cse_234)) h))) (cse_144 (Nat.add ec65329_3962_1_452 ec65329_3962_1_232) cse_11 cse_78 ec65329_3962_1_271 ec65329_3962_1_233 cse_220 cse_262 (nat_lit 0) ((by decide +kernel)) Bool.false (cse_157 ec65329_3962_1_452 ec65329_3962_1_232 Bool.false Bool.false cse_368 (cse_152 ec65329_3962_1_114 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_173 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM cse_149 ec65329_3962_1_73 ec65329_3962_1_173 cse_289) cse_158 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 4) ec65329_3962_1_33 ec65329_3962_1_236 (Nat.add (nat_lit 0) ec65329_3962_1_46) ec65329_3962_1_114 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec65329_3962_1_33 (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 4) ec65329_3962_1_33 ec65329_3962_1_236 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) ec65329_3962_1_325) ec65329_3962_1_337 (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec65329_3962_1_324 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_73 (nat_lit 0) ec65329_3962_1_46 ec65329_3962_1_337 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 4) ec65329_3962_1_33 ec65329_3962_1_236 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) ec65329_3962_1_325) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)))))))))))) ((by decide +kernel))) fun (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt cse_31 cse_102) ↦
    let cse_0 := ec65329_3962_1_51 (nat_lit 3) cse_102 cse_28 cse_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 219895996778496) ec65329_3962_1_622 cse_320 (Nat.add ec65329_3962_1_1110 ec65329_3962_1_1112) cse_102 cse_53 ec65329_3962_1_716 (Nat.mul (nat_lit 8) ec65329_3962_1_692) cse_447 (cse_333 cse_28 ec65329_3962_1_692 (nat_lit 8) (cse_323 ec65329_3962_1_297 cse_28 cse_141 cse_455)) (nat_lit 409599) ((by decide +kernel)) Bool.true (cse_327 ec65329_3962_1_1110 ec65329_3962_1_1112 Bool.true Bool.true (cse_327 ec65329_3962_1_1093 ec65329_3962_1_1105 Bool.true Bool.false (cse_327 ec65329_3962_1_1054 ec65329_3962_1_1081 Bool.true Bool.true (cse_327 ec65329_3962_1_993 ec65329_3962_1_868 Bool.true Bool.true (cse_334 ec65329_3962_1_990 Bool.true (nat_lit 24) (cse_337 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) cse_122) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_102 ec65329_3962_1_119) ec65329_3962_1_763 ec65329_3962_1_878 (cse_333 cse_122 ec65329_3962_1_752 (nat_lit 65536) (cse_323 ec65329_3962_1_439 cse_122 cse_292 cse_432)) (cse_329 cse_102 ec65329_3962_1_119 ec65329_3962_1_716 ec65329_3962_1_635 cse_447 (cse_328 ec65329_3962_1_73 ec65329_3962_1_628 (nat_lit 1048576) cse_472)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s845 Bool.false cse_102).2.1 (cse_126.1 (cse_45.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules k ec65329_3962_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero X cse_9)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_78 cse_378))))) (cse_327 ec65329_3962_1_652 ec65329_3962_1_663 Bool.true Bool.false (cse_334 ec65329_3962_1_640 Bool.true (nat_lit 54973885684223) (cse_337 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_73 (nat_lit 0) ec65329_3962_1_628 cse_335 cse_472 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)) (cse_334 ec65329_3962_1_646 Bool.false (nat_lit 1638399) (cse_330 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_129 (nat_lit 0) ec65329_3962_1_639 cse_335 (cse_322 ec65329_3962_1_11 ec65329_3962_1_129 ec65329_3962_1_250 cse_468) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false))))) (cse_327 ec65329_3962_1_1009 ec65329_3962_1_1035 Bool.true Bool.false (cse_327 ec65329_3962_1_864 ec65329_3962_1_872 Bool.true Bool.false (cse_334 ec65329_3962_1_862 Bool.true (nat_lit 119295) (cse_337 ec65329_3962_1_135 ec65329_3962_1_371 ec65329_3962_1_641 ec65329_3962_1_661 (cse_339 (nat_lit 69) cse_473) (cse_328 ec65329_3962_1_362 ec65329_3962_1_645 (nat_lit 100) cse_467) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.1)) (cse_334 ec65329_3962_1_869 Bool.false (nat_lit 1638399) (cse_332 cse_32 cse_11 ec65329_3962_1_656 ec65329_3962_1_671 (cse_323 ec65329_3962_1_88 cse_32 ec65329_3962_1_561 cse_462) (cse_322 ec65329_3962_1_143 cse_11 cse_69 cse_460) he))) (cse_327 ec65329_3962_1_904 ec65329_3962_1_881 Bool.false Bool.false (cse_334 ec65329_3962_1_897 Bool.false (nat_lit 3276799) (cse_330 cse_14 cse_25 ec65329_3962_1_726 ec65329_3962_1_681 (cse_323 ec65329_3962_1_399 cse_14 cse_266 cse_439) (cse_322 ec65329_3962_1_218 cse_25 cse_94 cse_458) cse_54)) (cse_334 ec65329_3962_1_875 Bool.false (nat_lit 3276799) (cse_332 cse_25 cse_28 ec65329_3962_1_679 ec65329_3962_1_691 (cse_323 ec65329_3962_1_218 cse_25 cse_94 cse_458) (cse_322 ec65329_3962_1_297 cse_28 cse_141 cse_455) cse_27))))) (cse_327 ec65329_3962_1_1075 ec65329_3962_1_1094 Bool.false Bool.false (cse_327 ec65329_3962_1_911 ec65329_3962_1_1050 Bool.false Bool.false (cse_334 ec65329_3962_1_907 Bool.false (nat_lit 1638399) (cse_330 cse_102 cse_131 ec65329_3962_1_717 ec65329_3962_1_710 (cse_323 ec65329_3962_1_375 cse_102 cse_227 cse_445) (cse_322 ec65329_3962_1_361 cse_131 cse_213 cse_448) cse_115)) (cse_327 ec65329_3962_1_925 ec65329_3962_1_956 Bool.false Bool.false (cse_334 ec65329_3962_1_918 Bool.false (nat_lit 1638399) (cse_332 cse_15 cse_18 ec65329_3962_1_703 ec65329_3962_1_755 (cse_323 ec65329_3962_1_336 cse_15 cse_194 cse_452) (cse_328 cse_3 ec65329_3962_1_745 (nat_lit 2) cse_437) cse_56)) (cse_334 ec65329_3962_1_953 Bool.false (nat_lit 1638399) (cse_330 cse_16 cse_23 ec65329_3962_1_753 ec65329_3962_1_784 (cse_333 cse_3 ec65329_3962_1_742 (nat_lit 4) (cse_323 ec65329_3962_1_420 cse_3 cse_291 cse_434)) (cse_322 ec65329_3962_1_508 cse_23 cse_307 cse_423) cse_57)))) (cse_327 ec65329_3962_1_1057 ec65329_3962_1_1078 Bool.false Bool.false (cse_327 ec65329_3962_1_974 ec65329_3962_1_932 Bool.false Bool.false (cse_334 ec65329_3962_1_971 Bool.false (nat_lit 1638399) (cse_332 ec65329_3962_1_38 ec65329_3962_1_69 ec65329_3962_1_802 ec65329_3962_1_817 (cse_323 ec65329_3962_1_526 ec65329_3962_1_38 cse_310 cse_413) (cse_328 ec65329_3962_1_39 ec65329_3962_1_806 (nat_lit 6) (cse_322 ec65329_3962_1_548 ec65329_3962_1_39 cse_312 cse_403)) ec65329_3962_1_133)) (cse_334 ec65329_3962_1_928 Bool.false (nat_lit 3276799) (cse_332 ec65329_3962_1_39 ec65329_3962_1_362 ec65329_3962_1_808 ec65329_3962_1_645 cse_414 cse_467 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.false)))) (cse_327 ec65329_3962_1_980 ec65329_3962_1_1048 Bool.false Bool.false (cse_334 ec65329_3962_1_976 Bool.false (nat_lit 3276799) (cse_330 ec65329_3962_1_37 ec65329_3962_1_365 ec65329_3962_1_820 ec65329_3962_1_818 (cse_323 ec65329_3962_1_565 ec65329_3962_1_37 cse_315 cse_386) (cse_322 ec65329_3962_1_558 ec65329_3962_1_365 cse_313 cse_393) ec65329_3962_1_394_s845)) (cse_334 ec65329_3962_1_1046 Bool.false (nat_lit 3276799) (cse_330 ec65329_3962_1_237 ec65329_3962_1_37 ec65329_3962_1_978 ec65329_3962_1_821 (cse_331 ec65329_3962_1_87 ec65329_3962_1_36 ec65329_3962_1_815 ec65329_3962_1_825 (cse_333 ec65329_3962_1_39 ec65329_3962_1_808 (nat_lit 2) cse_414) (cse_323 ec65329_3962_1_574 ec65329_3962_1_36 cse_317 cse_373)) (cse_322 ec65329_3962_1_565 ec65329_3962_1_37 cse_315 cse_386) ec65329_3962_1_255_s845)))))) (cse_327 ec65329_3962_1_1104 ec65329_3962_1_1106 Bool.true Bool.true (cse_327 ec65329_3962_1_1083 ec65329_3962_1_1090 Bool.false Bool.true (cse_327 ec65329_3962_1_988 ec65329_3962_1_1056 Bool.false Bool.false (cse_334 ec65329_3962_1_983 Bool.false (nat_lit 3276799) (cse_330 ec65329_3962_1_68 ec65329_3962_1_36 ec65329_3962_1_836 ec65329_3962_1_824 (cse_333 ec65329_3962_1_40 ec65329_3962_1_829 (nat_lit 2) (cse_323 ec65329_3962_1_594 ec65329_3962_1_40 cse_319 cse_325)) (cse_322 ec65329_3962_1_574 ec65329_3962_1_36 cse_317 cse_373) ec65329_3962_1_136)) (cse_327 ec65329_3962_1_945 ec65329_3962_1_966 Bool.false Bool.false (cse_334 ec65329_3962_1_941 Bool.false (nat_lit 25599) (cse_336 ec65329_3962_1_381 ec65329_3962_1_82 ec65329_3962_1_657 ec65329_3962_1_837 (cse_333 ec65329_3962_1_362 ec65329_3962_1_649 (nat_lit 594) (cse_323 ec65329_3962_1_48 ec65329_3962_1_362 ec65329_3962_1_382 cse_465)) (cse_328 ec65329_3962_1_40 ec65329_3962_1_833 (nat_lit 256) (cse_322 ec65329_3962_1_594 ec65329_3962_1_40 cse_319 cse_325)) ec65329_3962_1_258_s845)) (cse_334 ec65329_3962_1_962 Bool.false (nat_lit 3276799) (cse_336 ec65329_3962_1_365 cse_3 ec65329_3962_1_812 ec65329_3962_1_745 (cse_323 ec65329_3962_1_558 ec65329_3962_1_365 cse_313 cse_393) cse_437 cse_228)))) (cse_327 ec65329_3962_1_1062 ec65329_3962_1_1060 Bool.true Bool.false (cse_327 ec65329_3962_1_916 ec65329_3962_1_1012 Bool.true Bool.false (cse_334 ec65329_3962_1_908 Bool.true (nat_lit 1638399) (cse_337 cse_131 cse_93 ec65329_3962_1_712 ec65329_3962_1_722 (cse_323 ec65329_3962_1_361 cse_131 cse_213 cse_448) (cse_322 ec65329_3962_1_387 cse_93 cse_239 cse_444) cse_1_1)) (cse_334 ec65329_3962_1_1010 Bool.false (nat_lit 1638399) (cse_332 cse_51 cse_49 ec65329_3962_1_772 ec65329_3962_1_929 (cse_323 ec65329_3962_1_472 cse_51 cse_302 cse_427) (cse_329 cse_32 ec65329_3962_1_38 ec65329_3962_1_659 ec65329_3962_1_801 (cse_322 ec65329_3962_1_88 cse_32 ec65329_3962_1_561 cse_462) (cse_322 ec65329_3962_1_526 ec65329_3962_1_38 cse_310 cse_413)) cse_179))) (cse_327 ec65329_3962_1_940 ec65329_3962_1_986 Bool.false Bool.false (cse_334 ec65329_3962_1_936 Bool.false (nat_lit 1638399) (cse_336 cse_10 cse_36 ec65329_3962_1_788 ec65329_3962_1_695 (cse_323 ec65329_3962_1_517 cse_10 cse_309 cse_420) (cse_322 ec65329_3962_1_301 cse_36 cse_173 cse_453) cse_176)) (cse_334 ec65329_3962_1_982 Bool.false (nat_lit 1638399) (cse_332 cse_36 cse_65 ec65329_3962_1_696 ec65329_3962_1_894 (cse_323 ec65329_3962_1_301 cse_36 cse_173 cse_453) (cse_329 cse_15 cse_1 ec65329_3962_1_701 ec65329_3962_1_708 (cse_322 ec65329_3962_1_336 cse_15 cse_194 cse_452) (cse_322 ec65329_3962_1_348 cse_1 cse_209 cse_450)) cse_197))))) (cse_327 ec65329_3962_1_1100 ec65329_3962_1_1088 Bool.false Bool.true (cse_327 ec65329_3962_1_1077 ec65329_3962_1_1079 Bool.false Bool.false (cse_327 ec65329_3962_1_1008 ec65329_3962_1_1024 Bool.false Bool.false (cse_334 ec65329_3962_1_1007 Bool.false (nat_lit 1638399) (cse_332 cse_93 cse_109 ec65329_3962_1_720 ec65329_3962_1_931 (cse_323 ec65329_3962_1_387 cse_93 cse_239 cse_444) (cse_340 cse_81 ec65329_3962_1_727 ec65329_3962_1_735 cse_443 (cse_322 ec65329_3962_1_408 cse_81 cse_285 cse_436)) cse_3_1)) (cse_334 ec65329_3962_1_1022 Bool.false (nat_lit 1638399) (cse_332 cse_81 cse_91 ec65329_3962_1_736 ec65329_3962_1_957 (cse_323 ec65329_3962_1_408 cse_81 cse_285 cse_436) (cse_329 cse_51 cse_35 ec65329_3962_1_770 ec65329_3962_1_776 (cse_322 ec65329_3962_1_472 cse_51 cse_302 cse_427) (cse_322 ec65329_3962_1_496 cse_35 cse_306 cse_425)) cse_5))) (cse_327 ec65329_3962_1_1026 ec65329_3962_1_1017 Bool.false Bool.false (cse_334 ec65329_3962_1_1025 Bool.false (nat_lit 1638399) (cse_332 cse_35 cse_63 ec65329_3962_1_778 ec65329_3962_1_948 (cse_323 ec65329_3962_1_496 cse_35 cse_306 cse_425) (cse_340 cse_10 ec65329_3962_1_727 ec65329_3962_1_793 cse_443 (cse_322 ec65329_3962_1_517 cse_10 cse_309 cse_420)) cse_6)) (cse_334 ec65329_3962_1_1013 Bool.false (nat_lit 1638399) (cse_330 cse_62 cse_40 ec65329_3962_1_939 ec65329_3962_1_762 (cse_331 cse_23 cse_1 ec65329_3962_1_785 ec65329_3962_1_704 (cse_323 ec65329_3962_1_508 cse_23 cse_307 cse_423) (cse_323 ec65329_3962_1_348 cse_1 cse_209 cse_450)) (cse_322 ec65329_3962_1_451 cse_40 cse_298 cse_430) cse_211)))) (cse_327 ec65329_3962_1_1065 ec65329_3962_1_1033 Bool.false Bool.true (cse_327 ec65329_3962_1_1021 ec65329_3962_1_906 Bool.false Bool.false (cse_334 ec65329_3962_1_1020 Bool.false (nat_lit 1638399) (cse_330 cse_135 cse_122 ec65329_3962_1_949 ec65329_3962_1_754 (cse_331 cse_40 cse_80 ec65329_3962_1_760 ec65329_3962_1_767 (cse_323 ec65329_3962_1_451 cse_40 cse_298 cse_430) (cse_323 ec65329_3962_1_462 cse_80 cse_300 cse_428)) (cse_322 ec65329_3962_1_439 cse_122 cse_292 cse_432) cse_381)) (cse_334 ec65329_3962_1_903 Bool.false (nat_lit 1638399) (cse_336 ec65329_3962_1_129 cse_80 ec65329_3962_1_644 ec65329_3962_1_764 (cse_323 ec65329_3962_1_11 ec65329_3962_1_129 ec65329_3962_1_250 cse_468) (cse_322 ec65329_3962_1_462 cse_80 cse_300 cse_428) cse_376))) (cse_327 ec65329_3962_1_884 ec65329_3962_1_896 Bool.true Bool.true (cse_334 ec65329_3962_1_879 Bool.true (nat_lit 819174) (cse_337 ec65329_3962_1_118 cse_102 ec65329_3962_1_638 ec65329_3962_1_716 (cse_339 (nat_lit 67108864) cse_473) cse_447 cse_461)) (cse_334 ec65329_3962_1_892 Bool.true (nat_lit 409599) (cse_337 cse_31 cse_102 ec65329_3962_1_676 ec65329_3962_1_716 (cse_333 cse_11 ec65329_3962_1_667 (nat_lit 4) (cse_323 ec65329_3962_1_143 cse_11 cse_69 cse_460)) cse_447 h))))))));
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 1679308) ec65329_3962_1_453 cse_267 (Nat.add ec65329_3962_1_1095 ec65329_3962_1_1103) (cse_279 ec65329_3962_1_1095 ec65329_3962_1_1103 Bool.true Bool.true (cse_279 ec65329_3962_1_1023 ec65329_3962_1_1087 Bool.true Bool.false (cse_279 ec65329_3962_1_865 ec65329_3962_1_890 Bool.true Bool.false (cse_279 ec65329_3962_1_747 ec65329_3962_1_500 Bool.true Bool.true (cse_274 ec65329_3962_1_739 Bool.true (nat_lit 1082) (cse_278 ec65329_3962_1_135 ec65329_3962_1_371 ec65329_3962_1_475 ec65329_3962_1_547 (cse_275 ec65329_3962_1_73 ec65329_3962_1_467 (nat_lit 69) (cse_272 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1679308)) cse_419)) (cse_286 (nat_lit 100) cse_409) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.1)) (cse_274 ec65329_3962_1_473 Bool.true (nat_lit 61926) (cse_283 ec65329_3962_1_73 (nat_lit 0) ec65329_3962_1_465 cse_277 cse_421 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))) (cse_279 ec65329_3962_1_536 ec65329_3962_1_798 Bool.false Bool.false (cse_274 ec65329_3962_1_524 Bool.false (nat_lit 6399) (cse_273 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_129 (nat_lit 0) ec65329_3962_1_509 cse_277 (cse_268 ec65329_3962_1_93 ec65329_3962_1_129 cse_90 cse_412) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false))) (cse_274 ec65329_3962_1_783 Bool.false (nat_lit 6399) (cse_273 cse_16 cse_23 ec65329_3962_1_533 ec65329_3962_1_579
    (cse_275 cse_3 ec65329_3962_1_523 (nat_lit 4) (cse_272 ec65329_3962_1_162 cse_3 cse_120 cse_410)) (cse_268 ec65329_3962_1_356 cse_23 cse_224 cse_391) cse_57)))) (cse_279 ec65329_3962_1_985 ec65329_3962_1_1064 Bool.false Bool.false (cse_279 ec65329_3962_1_805 ec65329_3962_1_854 Bool.false Bool.false (cse_274 ec65329_3962_1_792 Bool.false (nat_lit 38399) (cse_273 ec65329_3962_1_362 ec65329_3962_1_39 ec65329_3962_1_527 ec65329_3962_1_601 cse_408 (cse_268 ec65329_3962_1_367 ec65329_3962_1_39 cse_230 cse_389) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.false))) (cse_274 ec65329_3962_1_847 Bool.false (nat_lit 19199) (cse_273 ec65329_3962_1_37 ec65329_3962_1_365 ec65329_3962_1_634 ec65329_3962_1_620 (cse_272 ec65329_3962_1_402 ec65329_3962_1_37 cse_238 cse_374) (cse_268 ec65329_3962_1_374 ec65329_3962_1_365 cse_233 cse_385) ec65329_3962_1_394_s845))) (cse_279 ec65329_3962_1_946 ec65329_3962_1_1004 Bool.false Bool.false (cse_274 ec65329_3962_1_944 Bool.false (nat_lit 19199) (cse_273 ec65329_3962_1_237 ec65329_3962_1_37 ec65329_3962_1_851 ec65329_3962_1_636 (cse_276 ec65329_3962_1_87 ec65329_3962_1_36 ec65329_3962_1_617 ec65329_3962_1_650 (cse_275 ec65329_3962_1_39 ec65329_3962_1_592 (nat_lit 2) (cse_272 ec65329_3962_1_367 ec65329_3962_1_39 cse_230 cse_389)) (cse_272 ec65329_3962_1_410 ec65329_3962_1_36 cse_242 cse_371)) (cse_268 ec65329_3962_1_402 ec65329_3962_1_37 cse_238 cse_374) ec65329_3962_1_255_s845)) (cse_279 ec65329_3962_1_870 ec65329_3962_1_842 Bool.false Bool.false
    (cse_274 ec65329_3962_1_867 Bool.false (nat_lit 19199) (cse_273 ec65329_3962_1_68 ec65329_3962_1_36 ec65329_3962_1_669 ec65329_3962_1_647 (cse_275 ec65329_3962_1_40 ec65329_3962_1_662 (nat_lit 2) (cse_272 ec65329_3962_1_422 ec65329_3962_1_40 cse_260 cse_367)) (cse_268 ec65329_3962_1_410 ec65329_3962_1_36 cse_242 cse_371) ec65329_3962_1_136)) (cse_274 ec65329_3962_1_839 Bool.false (nat_lit 149) (cse_280 ec65329_3962_1_381 ec65329_3962_1_82 ec65329_3962_1_543 ec65329_3962_1_668 (cse_275 ec65329_3962_1_362 ec65329_3962_1_527 (nat_lit 594) cse_408) (cse_282 ec65329_3962_1_40 ec65329_3962_1_655 (nat_lit 256) (cse_268 ec65329_3962_1_422 ec65329_3962_1_40 cse_260 cse_367)) ec65329_3962_1_258_s845)))))) (cse_279 ec65329_3962_1_1073 ec65329_3962_1_1085 Bool.false Bool.true (cse_279 ec65329_3962_1_954 ec65329_3962_1_1045 Bool.false Bool.false (cse_279 ec65329_3962_1_804 ec65329_3962_1_730 Bool.false Bool.false (cse_274 ec65329_3962_1_797 Bool.false (nat_lit 19199) (cse_280 ec65329_3962_1_365 cse_3 ec65329_3962_1_619 ec65329_3962_1_518 (cse_272 ec65329_3962_1_374 ec65329_3962_1_365 cse_233 cse_385) cse_411 cse_228)) (cse_274 ec65329_3962_1_721 Bool.false (nat_lit 6399) (cse_280 cse_8 cse_3 ec65329_3962_1_479 ec65329_3962_1_518 (cse_272 ec65329_3962_1_1 cse_8 ec65329_3962_1_194 cse_416) cse_411 cse_143))) (cse_279 ec65329_3962_1_924 ec65329_3962_1_895 Bool.false Bool.false (cse_274 ec65329_3962_1_912 Bool.false (nat_lit 6399) (cse_273 cse_62 cse_40 ec65329_3962_1_832 ec65329_3962_1_553 (cse_276 cse_23 cse_1 ec65329_3962_1_578 ec65329_3962_1_630
    (cse_272 ec65329_3962_1_356 cse_23 cse_224 cse_391) (cse_272 ec65329_3962_1_392 cse_1 cse_236 cse_380)) (cse_268 ec65329_3962_1_311 cse_40 cse_210 cse_398) cse_211)) (cse_274 ec65329_3962_1_889 Bool.false (nat_lit 6399) (cse_273 cse_135 cse_122 ec65329_3962_1_791 ec65329_3962_1_540 (cse_276 cse_40 cse_80 ec65329_3962_1_556 ec65329_3962_1_564 (cse_272 ec65329_3962_1_311 cse_40 cse_210 cse_398) (cse_272 ec65329_3962_1_331 cse_80 cse_217 cse_395)) (cse_268 ec65329_3962_1_262 cse_122 cse_166 cse_404) cse_381)))) (cse_279 ec65329_3962_1_1001 ec65329_3962_1_1055 Bool.false Bool.true (cse_279 ec65329_3962_1_775 ec65329_3962_1_888 Bool.false Bool.false (cse_274 ec65329_3962_1_766 Bool.false (nat_lit 6399) (cse_280 ec65329_3962_1_129 cse_80 ec65329_3962_1_506 ec65329_3962_1_571 (cse_272 ec65329_3962_1_93 ec65329_3962_1_129 cse_90 cse_412) (cse_268 ec65329_3962_1_331 cse_80 cse_217 cse_395) cse_376)) (cse_274 ec65329_3962_1_885 Bool.false (nat_lit 6399) (cse_280 cse_48 cse_70 ec65329_3962_1_665 ec65329_3962_1_713 (cse_272 ec65329_3962_1_442 cse_48 cse_263 cse_269) (cse_281 cse_8 cse_21 ec65329_3962_1_478 ec65329_3962_1_491 (cse_268 ec65329_3962_1_1 cse_8 ec65329_3962_1_194 cse_416) (cse_268 ec65329_3962_1_56 cse_21 cse_55 cse_415)) cse_165))) (cse_279 ec65329_3962_1_654 ec65329_3962_1_1037 Bool.true Bool.true (cse_274 ec65329_3962_1_637 Bool.true (nat_lit 4799) (cse_283 cse_1 (nat_lit 0) ec65329_3962_1_632 cse_277 cse_384 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s845 cse_1 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_1 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_28 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (cse_64.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 ℓ).1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s845 cse_28 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_28 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_48 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_28 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_28) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eq cse_48 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s845 Bool.false cse_28).1 (cse_64.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 ℓ).1 cse_75)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 22052) ec65329_3962_1_47 cse_76 (Nat.add ec65329_3962_1_364 ec65329_3962_1_257) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_48 (nat_lit 0) (ec65329_3962_1_80 ec65329_3962_1_19)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_85) (cse_83 ec65329_3962_1_19 cse_48 ec65329_3962_1_230 cse_82) (nat_lit 319) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_85 ec65329_3962_1_364 ec65329_3962_1_257 Bool.true Bool.true (cse_89 ec65329_3962_1_117 cse_68 ec65329_3962_1_174 ec65329_3962_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_85 ec65329_3962_1_73 ec65329_3962_1_98 (nat_lit 5193) (cse_83 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22052)) cse_190)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_85 cse_48 ec65329_3962_1_146 (nat_lit 320) (cse_86 ec65329_3962_1_19 cse_48 ec65329_3962_1_230 cse_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 59720) ec65329_3962_1_167 cse_177 (Nat.add ec65329_3962_1_429 ec65329_3962_1_725) ec65329_3962_1_117 cse_68 (Nat.mul (nat_lit 5193) ec65329_3962_1_243) (Nat.mul (nat_lit 320) ec65329_3962_1_334) (cse_191 (nat_lit 5193) cse_316) (cse_187 cse_48 ec65329_3962_1_334 (nat_lit 320) (cse_181 ec65329_3962_1_95 cse_48 cse_140 cse_183)) (nat_lit 1) ((by decide +kernel)) (cse_189 ec65329_3962_1_429 ec65329_3962_1_725 Bool.true Bool.true (cse_186 ec65329_3962_1_409 Bool.true (nat_lit 191) (cse_185 ec65329_3962_1_377 ec65329_3962_1_131 ec65329_3962_1_305 ec65329_3962_1_289 (cse_187 ec65329_3962_1_362 ec65329_3962_1_287 (nat_lit 10) (cse_181 ec65329_3962_1_7 ec65329_3962_1_362 ec65329_3962_1_249 cse_296))
    (cse_191 (nat_lit 7) cse_316) ec65329_3962_1_1097_s845)) (cse_189 ec65329_3962_1_445 ec65329_3962_1_559 Bool.true Bool.false (cse_186 ec65329_3962_1_425 Bool.true (nat_lit 9) (cse_185 ec65329_3962_1_116 cse_133 ec65329_3962_1_263 ec65329_3962_1_328 (cse_187 ec65329_3962_1_73 ec65329_3962_1_235 (nat_lit 1173) (cse_181 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 59720)) cse_303)) (cse_188 cse_122 ec65329_3962_1_320 (nat_lit 64) (cse_180 ec65329_3962_1_63 cse_122 ec65329_3962_1_464 cse_258)) cse_440)) (cse_186 ec65329_3962_1_538 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_184 cse_122 cse_72 ec65329_3962_1_317 ec65329_3962_1_438 (cse_181 ec65329_3962_1_63 cse_122 ec65329_3962_1_464 cse_258) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_184 cse_48 ec65329_3962_1_376 ec65329_3962_1_338 ec65329_3962_1_312 (cse_180 ec65329_3962_1_95 cse_48 cse_140 cse_183) (cse_188 ec65329_3962_1_362 ec65329_3962_1_295 (nat_lit 3) (cse_180 ec65329_3962_1_7 ec65329_3962_1_362 ec65329_3962_1_249 cse_296))) cse_0)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_85 ec65329_3962_1_147 Bool.true (nat_lit 5192) (cse_89 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_73 (nat_lit 0) ec65329_3962_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_85) (cse_86 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22052)) cse_190) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))))))))))
    (cse_279 ec65329_3962_1_923 ec65329_3962_1_880 Bool.true Bool.true (cse_274 ec65329_3962_1_913 Bool.true (nat_lit 6399) (cse_278 cse_122 cse_72 ec65329_3962_1_542 ec65329_3962_1_838 (cse_272 ec65329_3962_1_262 cse_122 cse_166 cse_404) (cse_281 cse_48 ec65329_3962_1_376 ec65329_3962_1_673 ec65329_3962_1_544 (cse_268 ec65329_3962_1_442 cse_48 cse_263 cse_269) (cse_286 (nat_lit 3) cse_409)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt_s845 Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 3) cse_102 cse_28 cse_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 28147109278208000) ec65329_3962_1_648 cse_346 (Nat.add ec65329_3962_1_1111 ec65329_3962_1_1113) cse_102 cse_53 ec65329_3962_1_732 (Nat.mul (nat_lit 8) ec65329_3962_1_707) cse_464 (cse_357 cse_28 ec65329_3962_1_707 (nat_lit 8) (cse_348 ec65329_3962_1_292 cse_28 cse_142 cse_475)) (nat_lit 52427999) ((by decide +kernel)) (cse_361 ec65329_3962_1_1111 ec65329_3962_1_1113 Bool.true Bool.true (cse_361 ec65329_3962_1_1102 ec65329_3962_1_1107 Bool.true Bool.false (cse_361 ec65329_3962_1_1070 ec65329_3962_1_1086 Bool.true Bool.false (cse_361 ec65329_3962_1_1015 ec65329_3962_1_973 Bool.true Bool.true (cse_361 ec65329_3962_1_968 ec65329_3962_1_683 Bool.false Bool.true (cse_359 ec65329_3962_1_964 Bool.false (nat_lit 1638449) (cse_352 ec65329_3962_1_381 ec65329_3962_1_82 ec65329_3962_1_687 ec65329_3962_1_860 (cse_364 (nat_lit 594) cse_481) (cse_354 ec65329_3962_1_40 ec65329_3962_1_858 (nat_lit 256)
    (cse_351 ec65329_3962_1_633 ec65329_3962_1_40 cse_345 cse_350)) ec65329_3962_1_258_s845)) (cse_359 ec65329_3962_1_666 Bool.true (nat_lit 7036763341826229) (cse_360 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_73 (nat_lit 0) ec65329_3962_1_658 cse_353 cse_484 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))) (cse_361 ec65329_3962_1_693 ec65329_3962_1_876 Bool.false Bool.true (cse_359 ec65329_3962_1_682 Bool.false (nat_lit 209715199) (cse_356 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_3962_1_129 (nat_lit 0) ec65329_3962_1_664 cse_353 (cse_351 ec65329_3962_1_10 ec65329_3962_1_129 ec65329_3962_1_199 cse_482) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false))) (cse_359 ec65329_3962_1_873 Bool.true (nat_lit 4947350) (cse_360 ec65329_3962_1_371 ec65329_3962_1_127 ec65329_3962_1_685 ec65329_3962_1_670 (cse_364 (nat_lit 100) cse_481) (cse_363 (nat_lit 70) cse_484) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.2)))) (cse_361 ec65329_3962_1_1043 ec65329_3962_1_1047 Bool.false Bool.false (cse_361 ec65329_3962_1_886 ec65329_3962_1_927 Bool.false Bool.false (cse_359 ec65329_3962_1_882 Bool.false (nat_lit 209711999) (cse_358 cse_32 cse_11 ec65329_3962_1_690 ec65329_3962_1_694 (cse_348 ec65329_3962_1_108 cse_32 ec65329_3962_1_560 cse_478) (cse_351 ec65329_3962_1_145 cse_11 cse_71 cse_477) he)) (cse_359 ec65329_3962_1_921 Bool.false (nat_lit 419423999) (cse_356 cse_14 cse_25 ec65329_3962_1_749 ec65329_3962_1_698
    (cse_348 ec65329_3962_1_398 cse_14 cse_265 cse_454) (cse_351 ec65329_3962_1_216 cse_25 cse_95 cse_476) cse_54))) (cse_361 ec65329_3962_1_902 ec65329_3962_1_935 Bool.false Bool.false (cse_359 ec65329_3962_1_893 Bool.false (nat_lit 419423999) (cse_358 cse_25 cse_28 ec65329_3962_1_699 ec65329_3962_1_706 (cse_348 ec65329_3962_1_216 cse_25 cse_95 cse_476) (cse_351 ec65329_3962_1_292 cse_28 cse_142 cse_475) cse_27)) (cse_359 ec65329_3962_1_930 Bool.false (nat_lit 209711999) (cse_356 cse_102 cse_131 ec65329_3962_1_733 ec65329_3962_1_728 (cse_348 ec65329_3962_1_379 cse_102 cse_226 cse_459) (cse_351 ec65329_3962_1_363 cse_131 cse_214 cse_463) cse_115))))) (cse_361 ec65329_3962_1_1089 ec65329_3962_1_1098 Bool.false Bool.false (cse_361 ec65329_3962_1_1059 ec65329_3962_1_1061 Bool.false Bool.false (cse_361 ec65329_3962_1_947 ec65329_3962_1_975 Bool.false Bool.false (cse_359 ec65329_3962_1_943 Bool.false (nat_lit 209711999) (cse_358 cse_15 cse_18 ec65329_3962_1_715 ec65329_3962_1_796 (cse_348 ec65329_3962_1_340 cse_15 cse_192 cse_470) (cse_354 cse_3 ec65329_3962_1_786 (nat_lit 2) cse_442) cse_56)) (cse_359 ec65329_3962_1_972 Bool.false (nat_lit 209715199) (cse_356 cse_16 cse_23 ec65329_3962_1_794 ec65329_3962_1_826 (cse_357 cse_3 ec65329_3962_1_781 (nat_lit 4) (cse_348 ec65329_3962_1_459 cse_3 cse_297 cse_438)) (cse_351 ec65329_3962_1_546 cse_23 cse_314 cse_424) cse_57))) (cse_361 ec65329_3962_1_992 ec65329_3962_1_952 Bool.false Bool.false (cse_359 ec65329_3962_1_991 Bool.false (nat_lit 209711999)
    (cse_358 ec65329_3962_1_38 ec65329_3962_1_69 ec65329_3962_1_835 ec65329_3962_1_849 (cse_348 ec65329_3962_1_567 ec65329_3962_1_38 cse_321 cse_417) (cse_354 ec65329_3962_1_39 ec65329_3962_1_840 (nat_lit 6) (cse_351 ec65329_3962_1_581 ec65329_3962_1_39 cse_338 cse_407)) ec65329_3962_1_133)) (cse_359 ec65329_3962_1_951 Bool.false (nat_lit 838828799) (cse_358 ec65329_3962_1_39 ec65329_3962_1_362 ec65329_3962_1_841 ec65329_3962_1_680 cse_418 cse_480 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.false))))) (cse_361 ec65329_3962_1_1082 ec65329_3962_1_1068 Bool.false Bool.false (cse_361 ec65329_3962_1_997 ec65329_3962_1_1053 Bool.false Bool.false (cse_359 ec65329_3962_1_994 Bool.false (nat_lit 209721599) (cse_356 ec65329_3962_1_37 ec65329_3962_1_365 ec65329_3962_1_850 ec65329_3962_1_846 (cse_348 ec65329_3962_1_621 ec65329_3962_1_37 cse_342 cse_387) (cse_351 ec65329_3962_1_591 ec65329_3962_1_365 cse_341 cse_396) ec65329_3962_1_394_s845)) (cse_359 ec65329_3962_1_1051 Bool.false (nat_lit 209721599) (cse_356 ec65329_3962_1_237 ec65329_3962_1_37 ec65329_3962_1_996 ec65329_3962_1_852 (cse_355 ec65329_3962_1_87 ec65329_3962_1_36 ec65329_3962_1_843 ec65329_3962_1_856 (cse_357 ec65329_3962_1_39 ec65329_3962_1_841 (nat_lit 2) cse_418) (cse_348 ec65329_3962_1_626 ec65329_3962_1_36 cse_344 cse_375)) (cse_351 ec65329_3962_1_621 ec65329_3962_1_37 cse_342 cse_387) ec65329_3962_1_255_s845))) (cse_361 ec65329_3962_1_1005 ec65329_3962_1_981 Bool.false Bool.false (cse_359 ec65329_3962_1_1002 Bool.false
    (nat_lit 209721599) (cse_356 ec65329_3962_1_68 ec65329_3962_1_36 ec65329_3962_1_861 ec65329_3962_1_855 (cse_357 ec65329_3962_1_40 ec65329_3962_1_857 (nat_lit 2) (cse_348 ec65329_3962_1_633 ec65329_3962_1_40 cse_345 cse_350)) (cse_351 ec65329_3962_1_626 ec65329_3962_1_36 cse_344 cse_375) ec65329_3962_1_136)) (cse_359 ec65329_3962_1_979 Bool.false (nat_lit 209721599) (cse_352 ec65329_3962_1_365 cse_3 ec65329_3962_1_844 ec65329_3962_1_786 (cse_348 ec65329_3962_1_591 ec65329_3962_1_365 cse_341 cse_396) cse_442 cse_228)))))) (cse_361 ec65329_3962_1_1108 ec65329_3962_1_1109 Bool.true Bool.true (cse_361 ec65329_3962_1_1091 ec65329_3962_1_1099 Bool.true Bool.true (cse_361 ec65329_3962_1_1067 ec65329_3962_1_1058 Bool.true Bool.false (cse_361 ec65329_3962_1_938 ec65329_3962_1_1031 Bool.true Bool.false (cse_359 ec65329_3962_1_933 Bool.true (nat_lit 209711999) (cse_360 cse_131 cse_93 ec65329_3962_1_724 ec65329_3962_1_741 (cse_348 ec65329_3962_1_363 cse_131 cse_214 cse_463) (cse_351 ec65329_3962_1_389 cse_93 cse_240 cse_456) cse_1_1)) (cse_359 ec65329_3962_1_1030 Bool.false (nat_lit 209711999) (cse_358 cse_51 cse_49 ec65329_3962_1_813 ec65329_3962_1_950 (cse_348 ec65329_3962_1_516 cse_51 cse_308 cse_429) (cse_362 cse_32 ec65329_3962_1_38 ec65329_3962_1_684 ec65329_3962_1_834 (cse_351 ec65329_3962_1_108 cse_32 ec65329_3962_1_560 cse_478) (cse_351 ec65329_3962_1_567 ec65329_3962_1_38 cse_321 cse_417)) cse_179))) (cse_361 ec65329_3962_1_965 ec65329_3962_1_960 Bool.false Bool.false (cse_359 ec65329_3962_1_963 Bool.false
    (nat_lit 209715199) (cse_352 cse_8 cse_3 ec65329_3962_1_771 ec65329_3962_1_786 (cse_348 ec65329_3962_1_433 cse_8 cse_293 cse_446) cse_442 cse_143)) (cse_359 ec65329_3962_1_955 Bool.false (nat_lit 209711999) (cse_352 cse_10 cse_36 ec65329_3962_1_828 ec65329_3962_1_711 (cse_348 ec65329_3962_1_557 cse_10 cse_318 cse_422) (cse_351 ec65329_3962_1_302 cse_36 cse_174 cse_474) cse_176)))) (cse_361 ec65329_3962_1_1074 ec65329_3962_1_1080 Bool.false Bool.true (cse_361 ec65329_3962_1_1000 ec65329_3962_1_1018 Bool.false Bool.false (cse_359 ec65329_3962_1_995 Bool.false (nat_lit 209711999) (cse_358 cse_36 cse_65 ec65329_3962_1_714 ec65329_3962_1_914 (cse_348 ec65329_3962_1_302 cse_36 cse_174 cse_474) (cse_362 cse_15 cse_1 ec65329_3962_1_718 ec65329_3962_1_723 (cse_351 ec65329_3962_1_340 cse_15 cse_192 cse_470) cse_469) cse_197)) (cse_359 ec65329_3962_1_1016 Bool.false (nat_lit 209711999) (cse_358 cse_93 cse_109 ec65329_3962_1_743 ec65329_3962_1_942 (cse_348 ec65329_3962_1_389 cse_93 cse_240 cse_456) (cse_365 cse_81 ec65329_3962_1_750 ec65329_3962_1_759 cse_457 (cse_351 ec65329_3962_1_407 cse_81 cse_284 cse_451)) cse_3_1))) (cse_361 ec65329_3962_1_1040 ec65329_3962_1_1006 Bool.false Bool.true (cse_359 ec65329_3962_1_1038 Bool.false (nat_lit 209711999) (cse_358 cse_81 cse_91 ec65329_3962_1_761 ec65329_3962_1_977 (cse_348 ec65329_3962_1_407 cse_81 cse_284 cse_451) (cse_362 cse_51 cse_35 ec65329_3962_1_811 ec65329_3962_1_822 (cse_351 ec65329_3962_1_516 cse_51 cse_308 cse_429) (cse_351 ec65329_3962_1_525 cse_35 cse_311 cse_426)) cse_5))
    (cse_359 ec65329_3962_1_1003 Bool.true (nat_lit 3199) (cse_360 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) cse_21) (cse_7 ec65329_3962_1_119) ec65329_3962_1_787 ec65329_3962_1_891 (cse_357 cse_21 ec65329_3962_1_779 (nat_lit 65536) (cse_348 ec65329_3962_1_448 cse_21 cse_294 cse_441)) (cse_362 cse_1 ec65329_3962_1_119 ec65329_3962_1_723 ec65329_3962_1_672 cse_469 (cse_363 (nat_lit 1048576) cse_484)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s845 Bool.false cse_1).2.1 cse_75)))))) (cse_361 ec65329_3962_1_1101 ec65329_3962_1_1092 Bool.false Bool.true (cse_361 ec65329_3962_1_1084 ec65329_3962_1_1071 Bool.false Bool.false (cse_361 ec65329_3962_1_1044 ec65329_3962_1_1036 Bool.false Bool.false (cse_359 ec65329_3962_1_1041 Bool.false (nat_lit 209711999) (cse_358 cse_35 cse_63 ec65329_3962_1_819 ec65329_3962_1_969 (cse_348 ec65329_3962_1_525 cse_35 cse_311 cse_426) (cse_365 cse_10 ec65329_3962_1_750 ec65329_3962_1_830 cse_457 (cse_351 ec65329_3962_1_557 cse_10 cse_318 cse_422)) cse_6)) (cse_359 ec65329_3962_1_1032 Bool.false (nat_lit 209715199) (cse_356 cse_62 cse_40 ec65329_3962_1_959 ec65329_3962_1_799 (cse_355 cse_23 cse_1 ec65329_3962_1_827 ec65329_3962_1_719 (cse_348 ec65329_3962_1_546 cse_23 cse_314 cse_424) (cse_348 ec65329_3962_1_346 cse_1 cse_208 cse_466)) (cse_351 ec65329_3962_1_495 cse_40 cse_301 cse_433) cse_211))) (cse_361 ec65329_3962_1_1042 ec65329_3962_1_937 Bool.false Bool.false (cse_359 ec65329_3962_1_1039 Bool.false (nat_lit 209715199)
    (cse_356 cse_135 cse_122 ec65329_3962_1_970 ec65329_3962_1_790 (cse_355 cse_40 cse_80 ec65329_3962_1_800 ec65329_3962_1_810 (cse_348 ec65329_3962_1_495 cse_40 cse_301 cse_433) (cse_348 ec65329_3962_1_507 cse_80 cse_304 cse_431)) (cse_351 ec65329_3962_1_480 cse_122 cse_299 cse_435) cse_381)) (cse_359 ec65329_3962_1_934 Bool.false (nat_lit 209715199) (cse_352 ec65329_3962_1_129 cse_80 ec65329_3962_1_675 ec65329_3962_1_809 (cse_348 ec65329_3962_1_10 ec65329_3962_1_129 ec65329_3962_1_199 cse_482) (cse_351 ec65329_3962_1_507 cse_80 cse_304 cse_431) cse_376)))) (cse_361 ec65329_3962_1_1066 ec65329_3962_1_1063 Bool.true Bool.true (cse_361 ec65329_3962_1_905 ec65329_3962_1_1029 Bool.true Bool.false (cse_359 ec65329_3962_1_898 Bool.true (nat_lit 104855999) (cse_360 ec65329_3962_1_118 cse_102 ec65329_3962_1_674 ec65329_3962_1_732 (cse_357 ec65329_3962_1_73 ec65329_3962_1_660 (nat_lit 67108864) (cse_348 (nat_lit 1) ec65329_3962_1_73 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28147109278208000)) cse_483)) cse_464 cse_461)) (cse_359 ec65329_3962_1_1027 Bool.false (nat_lit 209715199) (cse_352 cse_48 cse_70 ec65329_3962_1_769 ec65329_3962_1_958 (cse_348 ec65329_3962_1_423 cse_48 cse_290 cse_449) (cse_362 cse_8 cse_21 ec65329_3962_1_773 ec65329_3962_1_780 (cse_351 ec65329_3962_1_433 cse_8 cse_293 cse_446) (cse_351 ec65329_3962_1_448 cse_21 cse_294 cse_441)) cse_165))) (cse_361 ec65329_3962_1_917 ec65329_3962_1_1014 Bool.true Bool.false (cse_359 ec65329_3962_1_910 Bool.true
    (nat_lit 52427999) (cse_360 cse_31 cse_102 ec65329_3962_1_702 ec65329_3962_1_732 (cse_357 cse_11 ec65329_3962_1_697 (nat_lit 4) (cse_348 ec65329_3962_1_145 cse_11 cse_71 cse_477)) cse_464 h)) (cse_359 ec65329_3962_1_1011 Bool.false (nat_lit 209715199) (cse_352 cse_122 cse_72 ec65329_3962_1_789 ec65329_3962_1_919 (cse_348 ec65329_3962_1_480 cse_122 cse_299 cse_435) (cse_362 cse_48 ec65329_3962_1_376 ec65329_3962_1_765 ec65329_3962_1_688 (cse_351 ec65329_3962_1_423 cse_48 cse_290 cse_449) (cse_354 ec65329_3962_1_362 ec65329_3962_1_680 (nat_lit 3) cse_480)) cse_0))))))))))) (cse_274 ec65329_3962_1_874 Bool.true (nat_lit 1599) (cse_278 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_21) (cse_7 ec65329_3962_1_128) ec65329_3962_1_505 ec65329_3962_1_777 (cse_275 cse_21 ec65329_3962_1_488 (nat_lit 4) (cse_272 ec65329_3962_1_56 cse_21 cse_55 cse_415)) (cse_281 cse_1 ec65329_3962_1_128 ec65329_3962_1_632 ec65329_3962_1_477 cse_384 (cse_282 ec65329_3962_1_73 ec65329_3962_1_465 (nat_lit 8) cse_421)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_growth_s845 Bool.false cse_1).1 cse_75)))))))) ((by decide +kernel))))
  · change (d : ℝ) * j ≤ exp U
    exact (by rename_i ec_h0 ec_h1; exact (let cse_0 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false X;
let cse_1 := ec65329_4070_1_202 X ℓ;
let cse_2 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false k;
let cse_3 := ec65329_4070_1_202 k ec65329_4070_1_51;
let cse_4 := ec65329_4070_1_108 X OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 hX;
let cse_5 := @OAI.NumberTheory.Vojta.normalizedLogDiscriminant L ec_h0 ec_h1;
let cse_6 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec65329_4070_1_10 ℓ);
let cse_7 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec65329_4070_1_10 j);
let cse_8 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_0;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec65329_4070_1_10 d);
let cse_10 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_0;
let cse_11 := ec65329_4070_1_65 cse_3 X;
let cse_12 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_1;
let cse_13 := ec65329_4070_1_65 (ec65329_4070_1_10 d) (ec65329_4070_1_10 j);
let cse_14 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_3;
let cse_15 := ec65329_4070_1_49 cse_2 ec65329_4070_1_160;
let cse_16 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_2;
let cse_17 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) cse_2;
let cse_18 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules_s845 Bool.false X ℓ).2.2.1;
let cse_19 := ec65329_4070_1_65 (ec65329_4070_1_10 ℓ) cse_0;
let cse_20 := OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.false ec65329_4070_1_63 X hX OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845;
let cse_21 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false cse_3 X;
let cse_22 := ec65329_4070_1_43 cse_14 ec65329_4070_1_191;
let cse_23 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) cse_14;
let cse_24 := ec65329_4070_1_84 ec65329_4070_1_294 cse_15;
let cse_25 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_13;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_11;
let cse_27 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s845 Bool.false k ec65329_4070_1_51 ((by decide +kernel))).2;
let cse_28 := ec65329_4070_1_123_s845 cse_24;
let cse_29 := ec65329_4070_1_131 cse_24;
let cse_30 := ec65329_4070_1_139 cse_24;
let cse_31 := ec65329_4070_1_125 cse_24;
let cse_32 := ec65329_4070_1_120 cse_24;
let cse_33 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) cse_19;
let cse_34 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_19;
let cse_35 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_s845 Bool.false cse_1 (ec65329_4070_1_10 d) heq;
let cse_36 := cse_21.2.2.2.2;
let cse_37 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec65329_4070_1_12 cse_5 ec65329_4070_1_182;
let cse_38 := cse_27.2.1;
let cse_39 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23888) ec65329_4070_1_22 cse_14 ec65329_4070_1_157;
let cse_40 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_38 cse_14 ec65329_4070_1_309;
let cse_41 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1714636) ec65329_4070_1_47 cse_14 ec65329_4070_1_306;
let cse_42 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_9 cse_7;
let cse_43 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_32;
let cse_44 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) cse_26;
let cse_45 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_37 cse_14 ec65329_4070_1_307;
let cse_46 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_14 cse_0;
let cse_47 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_42 cse_14 ec65329_4070_1_308;
let cse_48 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_32;
let cse_49 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_6 cse_10;
let cse_50 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_34 ec65329_4070_1_296;
let cse_51 := ec65329_4070_1_146 cse_0 ec65329_4070_1_203 cse_20;
let cse_52 := ec65329_4070_1_74 cse_0 cse_22;
let cse_53 := @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec65329_4070_1_63 cse_5;
let cse_54 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_53;
let cse_55 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23888) ec65329_4070_1_39 cse_2 cse_39;
let cse_56 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_73 cse_2 cse_47;
let cse_57 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1714636) ec65329_4070_1_67 cse_2 cse_41;
let cse_58 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_77 cse_2 cse_45;
let cse_59 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_79 cse_2 cse_40;
let cse_60 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 23888) ec65329_4070_1_80 cse_55;
let cse_61 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 23888) ec65329_4070_1_80 cse_55;
let cse_62 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 23888) ec65329_4070_1_80 cse_55;
let cse_63 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 23888) ec65329_4070_1_80 cse_55;
let cse_64 := ec65329_4070_1_65 cse_11 cse_53;
let cse_65 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 23888) ec65329_4070_1_80 cse_55;
let cse_66 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_118 ec65329_4070_1_288 cse_56;
let cse_67 := ec65329_4070_1_115 cse_26 cse_52;
let cse_68 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1714636) ec65329_4070_1_122 ec65329_4070_1_288 cse_57;
let cse_69 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_132 ec65329_4070_1_288 cse_58;
let cse_70 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s845 cse_64;
let cse_71 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_60;
let cse_72 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false cse_11 cse_53;
let cse_73 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_60;
let cse_74 := Real.exp cse_64;
let cse_75 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_124 ec65329_4070_1_288 cse_59;
let cse_76 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_60;
let cse_77 := OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4070_1_89 (ec65329_4070_1_10 ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec65329_4070_1_89 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_s845 ec65329_4070_1_89 ec65329_4070_1_63 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 ec65329_4070_1_46))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_s845 ec65329_4070_1_46 ℓ hℓ).1;
let cse_78 := cse_70.1;
let cse_79 := cse_70.2;
let cse_80 := ec65329_4070_1_196 cse_67;
let cse_81 := ec65329_4070_1_199 cse_67;
let cse_82 := ec65329_4070_1_192_s845 cse_67;
let cse_83 := ec65329_4070_1_171 cse_67;
let cse_84 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_64;
let cse_85 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_64 ec65329_4070_1_101;
let cse_86 := ec65329_4070_1_163 cse_67;
let cse_87 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false cse_74;
let cse_88 := cse_72.2.2.2.2;
let cse_89 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_80;
let cse_90 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_80;
let cse_91 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_80;
let cse_92 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_80;
let cse_93 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) cse_84;
let cse_94 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) cse_84;
let cse_95 := ec65329_4070_1_43 cse_84 ec65329_4070_1_191;
let cse_96 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_26 cse_54;
let cse_97 := cse_31 ec65329_4070_1_35 ec65329_4070_1_294 cse_15 cse_29;
let cse_98 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_187 ec65329_4070_1_294 cse_75;
let cse_99 := OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4070_1_95 (ec65329_4070_1_10 j) (ec65329_4070_1_108 ec65329_4070_1_95 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec65329_4070_1_95 ec65329_4070_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec65329_4070_1_95 ec65329_4070_1_63 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 ec65329_4070_1_50)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe_s845 ec65329_4070_1_50 j hj);
let cse_100 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec65329_4070_1_34 cse_53 cse_37;
let cse_101 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1714636) ec65329_4070_1_159 ec65329_4070_1_294 cse_68;
let cse_102 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_178 ec65329_4070_1_294 cse_66;
let cse_103 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) ec65329_4070_1_70 cse_84 ec65329_4070_1_500;
let cse_104 := OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.false (ec65329_4070_1_10 ℓ) k hℓk cse_77;
let cse_105 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 12) ec65329_4070_1_68 cse_100;
let cse_106 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 12) ec65329_4070_1_68 cse_100;
let cse_107 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 12) ec65329_4070_1_68 cse_100;
let cse_108 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 12) ec65329_4070_1_68 cse_100;
let cse_109 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec65329_4070_1_68 cse_100;
let cse_110 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118600) ec65329_4070_1_117 cse_103;
let cse_111 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 118600) ec65329_4070_1_117 cse_103;
let cse_112 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_180 cse_12 cse_69;
let cse_113 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_109;
let cse_114 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 118600) ec65329_4070_1_117 cse_103;
let cse_115 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_227 ec65329_4070_1_28 cse_98;
let cse_116 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_207 ec65329_4070_1_28 cse_102;
let cse_117 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 118600) ec65329_4070_1_117 cse_103;
let cse_118 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_109;
let cse_119 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1714636) ec65329_4070_1_225 ec65329_4070_1_28 cse_101;
let cse_120 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 118600) ec65329_4070_1_117 cse_103;
let cse_121 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_110;
let cse_122 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_110;
let cse_123 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_110;
let cse_124 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_110;
let cse_125 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_110;
let cse_126 := OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.false (ec65329_4070_1_10 j) k hjk cse_99;
let cse_127 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules_s845 Bool.false (ec65329_4070_1_10 ℓ) cse_0).2 ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 ℓ).2 cse_77);
let cse_128 := ec65329_4070_1_74 cse_26 cse_95;
let cse_129 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_253 ec65329_4070_1_30 cse_116;
let cse_130 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1714636) ec65329_4070_1_252 ec65329_4070_1_30 cse_119;
let cse_131 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_256 ec65329_4070_1_30 cse_115;
let cse_132 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_263 ec65329_4070_1_31 cse_129;
let cse_133 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_273 ec65329_4070_1_31 cse_131;
let cse_134 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1714636) ec65329_4070_1_269 ec65329_4070_1_31 cse_130;
let cse_135 := cse_31 ec65329_4070_1_18 cse_2 ec65329_4070_1_160 cse_97;
let cse_136 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_213 cse_19 cse_112;
let cse_137 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_280 ec65329_4070_1_29 cse_133;
let cse_138 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1714636) ec65329_4070_1_277 ec65329_4070_1_29 cse_134;
let cse_139 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_279 ec65329_4070_1_29 cse_132;
let cse_140 := ec65329_4070_1_115 cse_54 cse_128;
let cse_141 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1714636) ec65329_4070_1_293 cse_0 cse_138;
let cse_142 := ec65329_4070_1_196 cse_140;
let cse_143 := ec65329_4070_1_163 cse_140;
let cse_144 := ec65329_4070_1_199 cse_140;
let cse_145 := ec65329_4070_1_171 cse_140;
let cse_146 := ec65329_4070_1_192_s845 cse_140;
let cse_147 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_142;
let cse_148 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_142;
let cse_149 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_142;
let cse_150 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_291 cse_12 cse_137;
let cse_151 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_290 cse_12 cse_139;
let cse_152 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_142;
let cse_153 := cse_21.1 (cse_27.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec65329_4070_1_10 j) k cse_99 hjk)) cse_4;
let cse_154 := cse_61 ec65329_4070_1_39 cse_2 cse_39 cse_62;
let cse_155 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1714636) ec65329_4070_1_298 cse_34 cse_141;
let cse_156 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_300 cse_19 cse_151;
let cse_157 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_301 cse_19 cse_150;
let cse_158 := cse_36.2.2.2.2.2.2.1 cse_153;
let cse_159 := cse_86 ec65329_4070_1_71 cse_26 cse_52 cse_83;
let cse_160 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_245 cse_87 cse_136;
let cse_161 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1714636) ec65329_4070_1_314 cse_6 cse_155;
let cse_162 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1714636) ec65329_4070_1_320 cse_10 cse_161;
let cse_163 := cse_108 ec65329_4070_1_34 cse_53 cse_37 cse_106;
let cse_164 := cse_107 ec65329_4070_1_34 cse_53 cse_37 cse_106;
let cse_165 := cse_61 ec65329_4070_1_22 cse_14 ec65329_4070_1_157 cse_154;
let cse_166 := cse_120 ec65329_4070_1_70 cse_84 ec65329_4070_1_500 cse_114;
let cse_167 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_317 cse_87 cse_157;
let cse_168 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_313 cse_87 cse_156;
let cse_169 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_270 cse_64 cse_160;
let cse_170 := OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.false ec65329_4070_1_283 k hk (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 404) ec65329_4070_1_36 ec65329_4070_1_364 (Nat.add ec65329_4070_1_201 ec65329_4070_1_284) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4070_1_283 (nat_lit 0) (ec65329_4070_1_56 ec65329_4070_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 ec65329_4070_1_412) (ec65329_4070_1_409 ec65329_4070_1_4 ec65329_4070_1_283 ec65329_4070_1_161 ec65329_4070_1_408) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_4070_1_412 ec65329_4070_1_201 ec65329_4070_1_284 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_4070_1_412 ec65329_4070_1_129 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec65329_4070_1_412 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4070_1_63 (nat_lit 0) ec65329_4070_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 ec65329_4070_1_412) (ec65329_4070_1_411 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec65329_4070_1_736) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec65329_4070_1_412 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec65329_4070_1_63) ec65329_4070_1_283 ec65329_4070_1_110 ec65329_4070_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_4070_1_412 ec65329_4070_1_63 ec65329_4070_1_76 (nat_lit 100) (ec65329_4070_1_409 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec65329_4070_1_736)) (ec65329_4070_1_411 ec65329_4070_1_4 ec65329_4070_1_283 ec65329_4070_1_161 ec65329_4070_1_408) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec65329_4070_1_283 ec65329_4070_1_63 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 100))))));
let cse_171 := cse_86 ec65329_4070_1_41 cse_0 cse_22 cse_159;
let cse_172 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_282 cse_25 cse_169;
let cse_173 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1714636) ec65329_4070_1_337 cse_84 cse_162;
let cse_174 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_289 cse_9 cse_172;
let cse_175 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_327 cse_64 cse_168;
let cse_176 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_321 cse_64 cse_167;
let cse_177 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1714636) ec65329_4070_1_345 cse_26 cse_173;
let cse_178 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_299 cse_7 cse_174;
let cse_179 := cse_107 ec65329_4070_1_12 cse_5 ec65329_4070_1_182 cse_164;
let cse_180 := cse_120 ec65329_4070_1_40 ec65329_4070_1_288 ec65329_4070_1_310 cse_166;
let cse_181 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_332 cse_25 cse_176;
let cse_182 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_334 cse_25 cse_175;
let cse_183 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_315 cse_0 cse_178;
let cse_184 := cse_86 ec65329_4070_1_1 cse_14 ec65329_4070_1_191 cse_171;
let cse_185 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_343 cse_9 cse_182;
let cse_186 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_348 cse_9 cse_181;
let cse_187 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1714636) ec65329_4070_1_358 cse_54 cse_177;
let cse_188 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_326 cse_34 cse_183;
let cse_189 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 1714636) ec65329_4070_1_368 cse_187;
let cse_190 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 1714636) ec65329_4070_1_368 cse_187;
let cse_191 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 1714636) ec65329_4070_1_368 cse_187;
let cse_192 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 1714636) ec65329_4070_1_368 cse_187;
let cse_193 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1714636) ec65329_4070_1_368 cse_187;
let cse_194 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_359 cse_7 cse_185;
let cse_195 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_193;
let cse_196 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_193;
let cse_197 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_360 cse_7 cse_186;
let cse_198 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_193;
let cse_199 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_193;
let cse_200 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_193;
let cse_201 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_193;
let cse_202 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_193;
let cse_203 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_193;
let cse_204 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_193;
let cse_205 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_193;
let cse_206 := cse_202 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero;
let cse_207 := cse_201 ec65329_4070_1_288 ec65329_4070_1_434;
let cse_208 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_335 cse_6 cse_188;
let cse_209 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_365 cse_0 cse_197;
let cse_210 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_366 cse_0 cse_194;
let cse_211 := cse_105 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_179;
let cse_212 := cse_120 ec65329_4070_1_2 ec65329_4070_1_86 ec65329_4070_1_176 cse_180;
let cse_213 := cse_143 ec65329_4070_1_71 cse_54 cse_128 cse_145;
let cse_214 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_349 cse_10 cse_208;
let cse_215 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_378 cse_84 cse_210;
let cse_216 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_382 cse_84 cse_209;
let cse_217 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_355 cse_84 cse_214;
let cse_218 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_386 cse_26 cse_216;
let cse_219 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_385 cse_26 cse_215;
let cse_220 := cse_117 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118600)) cse_212;
let cse_221 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_363 cse_26 cse_217;
let cse_222 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5629793052) ec65329_4070_1_405 cse_54 cse_218;
let cse_223 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2781336348) ec65329_4070_1_398 cse_54 cse_219;
let cse_224 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 5629793052) ec65329_4070_1_417 cse_222;
let cse_225 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 2781336348) ec65329_4070_1_416 cse_223;
let cse_226 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5629793052) ec65329_4070_1_417 cse_222;
let cse_227 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 2781336348) ec65329_4070_1_416 cse_223;
let cse_228 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 5629793052) ec65329_4070_1_417 cse_222;
let cse_229 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 5629793052) ec65329_4070_1_417 cse_222;
let cse_230 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 2781336348) ec65329_4070_1_416 cse_223;
let cse_231 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2781336348) ec65329_4070_1_416 cse_223;
let cse_232 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 5629793052) ec65329_4070_1_417 cse_222;
let cse_233 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 2781336348) ec65329_4070_1_416 cse_223;
let cse_234 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_226;
let cse_235 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_231;
let cse_236 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_231;
let cse_237 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_231;
let cse_238 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_231;
let cse_239 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_226;
let cse_240 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_226;
let cse_241 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_226;
let cse_242 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_226;
let cse_243 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_231;
let cse_244 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_226;
let cse_245 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_226;
let cse_246 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_226;
let cse_247 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_231;
let cse_248 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_226;
let cse_249 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_226;
let cse_250 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_231;
let cse_251 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_231;
let cse_252 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_231;
let cse_253 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_231;
let cse_254 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_231;
let cse_255 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_226;
let cse_256 := cse_250 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero;
let cse_257 := cse_239 ec65329_4070_1_86;
let cse_258 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 659707206041600) ec65329_4070_1_376 cse_54 cse_221;
let cse_259 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 659707206041600) ec65329_4070_1_390 cse_258;
let cse_260 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 659707206041600) ec65329_4070_1_390 cse_258;
let cse_261 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 659707206041600) ec65329_4070_1_390 cse_258;
let cse_262 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 659707206041600) ec65329_4070_1_390 cse_258;
let cse_263 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 659707206041600) ec65329_4070_1_390 cse_258;
let cse_264 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_260;
let cse_265 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_260;
let cse_266 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_260;
let cse_267 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_260;
let cse_268 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_260;
let cse_269 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_260;
let cse_270 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_260;
let cse_271 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_260;
let cse_272 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_260;
let cse_273 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_260;
let cse_274 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_260;
let cse_275 := cse_267 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero;
let cse_276 := cse_264 ec65329_4070_1_63 ec65329_4070_1_406;
let cse_277 := cse_143 ec65329_4070_1_41 cse_26 cse_95 cse_213;
let cse_278 := cse_143 ec65329_4070_1_1 cse_84 ec65329_4070_1_191 cse_277;
let cse_279 := cse_192 ec65329_4070_1_358 cse_54 cse_177 cse_191;
let cse_280 := cse_225 ec65329_4070_1_398 cse_54 cse_219 cse_227;
let cse_281 := cse_229 ec65329_4070_1_405 cse_54 cse_218 cse_228;
let cse_282 := cse_259 ec65329_4070_1_376 cse_54 cse_221 cse_261;
let cse_283 := cse_192 ec65329_4070_1_345 cse_26 cse_173 cse_279;
let cse_284 := cse_118 ec65329_4070_1_238 ec65329_4070_1_369 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_109 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_5 (nat_lit 0) ec65329_4070_1_189 cse_113 (cse_105 ec65329_4070_1_12 cse_5 ec65329_4070_1_182 cse_164) hδ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_109 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec65329_4070_1_63 cse_5) cse_53 ec65329_4070_1_292 ec65329_4070_1_214 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_109 ec65329_4070_1_63 cse_5 ec65329_4070_1_130 ec65329_4070_1_195 (cse_108 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_179) (cse_108 ec65329_4070_1_12 cse_5 ec65329_4070_1_182 cse_164)) (cse_105 ec65329_4070_1_34 cse_53 cse_37 cse_106) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_s845 ec65329_4070_1_63 cse_5));
let cse_285 := cse_192 ec65329_4070_1_337 cse_84 cse_162 cse_283;
let cse_286 := ec65329_4070_1_45_s845 (nat_lit 0) ec65329_4070_1_63 cse_53 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 12) ec65329_4070_1_68 cse_100 ec65329_4070_1_475 ec65329_4070_1_63 cse_53 ec65329_4070_1_140 ec65329_4070_1_222 cse_211 cse_163 (nat_lit 0) ((by decide +kernel)) Bool.false cse_284);
let cse_287 := cse_225 ec65329_4070_1_385 cse_26 cse_215 cse_280;
let cse_288 := cse_229 ec65329_4070_1_386 cse_26 cse_216 cse_281;
let cse_289 := cse_259 ec65329_4070_1_363 cse_26 cse_217 cse_282;
let cse_290 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 12) ec65329_4070_1_68 cse_100 (Nat.add ec65329_4070_1_170 ec65329_4070_1_475) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_53 (nat_lit 0) ec65329_4070_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_109) cse_163 (nat_lit 0) ((by decide +kernel)) (cse_118 ec65329_4070_1_170 ec65329_4070_1_475 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_109 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4070_1_63 (nat_lit 0) ec65329_4070_1_140 cse_113 cse_211 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845) cse_284);
let cse_291 := cse_192 ec65329_4070_1_320 cse_10 cse_161 cse_285;
let cse_292 := cse_72.1 cse_153 cse_290;
let cse_293 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s845 Bool.false cse_64).2.1 (cse_88.1 (cse_36.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules k ec65329_4070_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero X cse_4)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_53 cse_290));
let cse_294 := cse_88.2.2.2.2.2.2.1 cse_292;
let cse_295 := cse_192 ec65329_4070_1_314 cse_6 cse_155 cse_291;
let cse_296 := cse_229 ec65329_4070_1_382 cse_84 cse_209 cse_288;
let cse_297 := cse_225 ec65329_4070_1_378 cse_84 cse_210 cse_287;
let cse_298 := cse_259 ec65329_4070_1_355 cse_84 cse_214 cse_289;
let cse_299 := cse_192 ec65329_4070_1_298 cse_34 cse_141 cse_295;
let cse_300 := cse_192 ec65329_4070_1_293 cse_0 cse_138 cse_299;
let cse_301 := cse_189 ec65329_4070_1_293 cse_0 cse_138 cse_299;
let cse_302 := cse_225 ec65329_4070_1_366 cse_0 cse_194 cse_297;
let cse_303 := cse_229 ec65329_4070_1_365 cse_0 cse_197 cse_296;
let cse_304 := cse_259 ec65329_4070_1_349 cse_10 cse_208 cse_298;
let cse_305 := cse_192 ec65329_4070_1_277 ec65329_4070_1_29 cse_134 cse_300;
let cse_306 := cse_229 ec65329_4070_1_360 cse_7 cse_186 cse_303;
let cse_307 := cse_225 ec65329_4070_1_359 cse_7 cse_185 cse_302;
let cse_308 := cse_192 ec65329_4070_1_269 ec65329_4070_1_31 cse_130 cse_305;
let cse_309 := cse_259 ec65329_4070_1_335 cse_6 cse_188 cse_304;
let cse_310 := cse_192 ec65329_4070_1_252 ec65329_4070_1_30 cse_119 cse_308;
let cse_311 := cse_225 ec65329_4070_1_343 cse_9 cse_182 cse_307;
let cse_312 := cse_229 ec65329_4070_1_348 cse_9 cse_181 cse_306;
let cse_313 := cse_192 ec65329_4070_1_225 ec65329_4070_1_28 cse_101 cse_310;
let cse_314 := cse_259 ec65329_4070_1_326 cse_34 cse_183 cse_309;
let cse_315 := cse_192 ec65329_4070_1_159 ec65329_4070_1_294 cse_68 cse_313;
let cse_316 := cse_190 ec65329_4070_1_122 ec65329_4070_1_288 cse_57 cse_315;
let cse_317 := cse_192 ec65329_4070_1_122 ec65329_4070_1_288 cse_57 cse_315;
let cse_318 := cse_189 ec65329_4070_1_122 ec65329_4070_1_288 cse_57 cse_315;
let cse_319 := cse_229 ec65329_4070_1_332 cse_25 cse_176 cse_312;
let cse_320 := cse_225 ec65329_4070_1_334 cse_25 cse_175 cse_311;
let cse_321 := cse_259 ec65329_4070_1_315 cse_0 cse_178 cse_314;
let cse_322 := cse_262 ec65329_4070_1_315 cse_0 cse_178 cse_314;
let cse_323 := cse_189 ec65329_4070_1_67 cse_2 cse_41 cse_317;
let cse_324 := cse_192 ec65329_4070_1_67 cse_2 cse_41 cse_317;
let cse_325 := cse_192 ec65329_4070_1_47 cse_14 ec65329_4070_1_306 cse_324;
let cse_326 := cse_225 ec65329_4070_1_327 cse_64 cse_168 cse_320;
let cse_327 := cse_230 ec65329_4070_1_327 cse_64 cse_168 cse_320;
let cse_328 := cse_229 ec65329_4070_1_321 cse_64 cse_167 cse_319;
let cse_329 := cse_259 ec65329_4070_1_299 cse_7 cse_174 cse_321;
let cse_330 := cse_192 ec65329_4070_1_13 ec65329_4070_1_86 ec65329_4070_1_169 cse_325;
let cse_331 := cse_189 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1714636)) cse_330;
let cse_332 := cse_225 ec65329_4070_1_313 cse_87 cse_156 cse_326;
let cse_333 := cse_229 ec65329_4070_1_317 cse_87 cse_157 cse_328;
let cse_334 := cse_259 ec65329_4070_1_289 cse_9 cse_172 cse_329;
let cse_335 := cse_225 ec65329_4070_1_300 cse_19 cse_151 cse_332;
let cse_336 := cse_229 ec65329_4070_1_301 cse_19 cse_150 cse_333;
let cse_337 := cse_259 ec65329_4070_1_282 cse_25 cse_169 cse_334;
let cse_338 := cse_225 ec65329_4070_1_290 cse_12 cse_139 cse_335;
let cse_339 := cse_229 ec65329_4070_1_291 cse_12 cse_137 cse_336;
let cse_340 := cse_262 ec65329_4070_1_270 cse_64 cse_160 cse_337;
let cse_341 := cse_259 ec65329_4070_1_270 cse_64 cse_160 cse_337;
let cse_342 := cse_229 ec65329_4070_1_280 ec65329_4070_1_29 cse_133 cse_339;
let cse_343 := cse_225 ec65329_4070_1_279 ec65329_4070_1_29 cse_132 cse_338;
let cse_344 := cse_225 ec65329_4070_1_263 ec65329_4070_1_31 cse_129 cse_343;
let cse_345 := cse_229 ec65329_4070_1_273 ec65329_4070_1_31 cse_131 cse_342;
let cse_346 := cse_259 ec65329_4070_1_245 cse_87 cse_136 cse_341;
let cse_347 := cse_229 ec65329_4070_1_256 ec65329_4070_1_30 cse_115 cse_345;
let cse_348 := cse_225 ec65329_4070_1_253 ec65329_4070_1_30 cse_116 cse_344;
let cse_349 := cse_259 ec65329_4070_1_213 cse_19 cse_112 cse_346;
let cse_350 := cse_229 ec65329_4070_1_227 ec65329_4070_1_28 cse_98 cse_347;
let cse_351 := cse_225 ec65329_4070_1_207 ec65329_4070_1_28 cse_102 cse_348;
let cse_352 := cse_259 ec65329_4070_1_180 cse_12 cse_69 cse_349;
let cse_353 := cse_229 ec65329_4070_1_187 ec65329_4070_1_294 cse_75 cse_350;
let cse_354 := cse_225 ec65329_4070_1_178 ec65329_4070_1_294 cse_66 cse_351;
let cse_355 := cse_259 ec65329_4070_1_132 ec65329_4070_1_288 cse_58 cse_352;
let cse_356 := cse_233 ec65329_4070_1_118 ec65329_4070_1_288 cse_56 cse_354;
let cse_357 := cse_225 ec65329_4070_1_118 ec65329_4070_1_288 cse_56 cse_354;
let cse_358 := cse_224 ec65329_4070_1_124 ec65329_4070_1_288 cse_59 cse_353;
let cse_359 := cse_229 ec65329_4070_1_124 ec65329_4070_1_288 cse_59 cse_353;
let cse_360 := cse_259 ec65329_4070_1_77 cse_2 cse_45 cse_355;
let cse_361 := cse_262 ec65329_4070_1_77 cse_2 cse_45 cse_355;
let cse_362 := cse_232 ec65329_4070_1_79 cse_2 cse_40 cse_359;
let cse_363 := cse_225 ec65329_4070_1_73 cse_2 cse_47 cse_357;
let cse_364 := cse_229 ec65329_4070_1_79 cse_2 cse_40 cse_359;
let cse_365 := cse_230 ec65329_4070_1_73 cse_2 cse_47 cse_357;
let cse_366 := cse_259 ec65329_4070_1_37 cse_14 ec65329_4070_1_307 cse_360;
let cse_367 := cse_225 ec65329_4070_1_42 cse_14 ec65329_4070_1_308 cse_363;
let cse_368 := cse_229 ec65329_4070_1_38 cse_14 ec65329_4070_1_309 cse_364;
let cse_369 := cse_259 ec65329_4070_1_24 ec65329_4070_1_86 ec65329_4070_1_155 cse_366;
let cse_370 := cse_225 ec65329_4070_1_8 ec65329_4070_1_86 ec65329_4070_1_193 cse_367;
let cse_371 := cse_229 ec65329_4070_1_7 ec65329_4070_1_86 ec65329_4070_1_156 cse_368;
let cse_372 := cse_224 ec65329_4070_1_7 ec65329_4070_1_86 ec65329_4070_1_156 cse_368;
let cse_373 := cse_262 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 659707206041600)) cse_369;
let cse_374 := cse_232 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5629793052)) cse_371;
let cse_375 := cse_230 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2781336348)) cse_370;
@Classical.byContradiction (@LE.le Real Real.instLE cse_13 cse_74) fun (h : Not (@LE.le Real Real.instLE cse_13 cse_74)) ↦
  let cse_0_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s845 cse_13 cse_74 h;
  let cse_1 := OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s845 Bool.false cse_74 cse_13 cse_0_1 cse_78;
  let cse_2_1 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false (ec65329_4070_1_10 d) (ec65329_4070_1_10 j)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_74 cse_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_74 cse_78) cse_0_1);
  let cse_3 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s845 cse_0 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_0 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_19 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.false (ec65329_4070_1_10 ℓ) cse_0).2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 ℓ).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 5629793052) ec65329_4070_1_417 cse_222 (Nat.add ec65329_4070_1_913 ec65329_4070_1_918) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_19 (nat_lit 0) (ec65329_4070_1_429 ec65329_4070_1_301) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_226) (cse_224 ec65329_4070_1_301 cse_19 cse_150 cse_333) (nat_lit 255) ((by decide +kernel)) (cse_242 ec65329_4070_1_913 ec65329_4070_1_918 Bool.true Bool.true (cse_242 ec65329_4070_1_892 ec65329_4070_1_904 Bool.true Bool.false (cse_242 ec65329_4070_1_810 ec65329_4070_1_873 Bool.true Bool.true (cse_242 ec65329_4070_1_750 ec65329_4070_1_483 Bool.false Bool.true (cse_249 ec65329_4070_1_744 Bool.false (nat_lit 524285) (cse_239 ec65329_4070_1_303 ec65329_4070_1_59 ec65329_4070_1_521 ec65329_4070_1_598 (cse_241 ec65329_4070_1_288 ec65329_4070_1_513 (nat_lit 594) cse_358) (cse_246 ec65329_4070_1_29 ec65329_4070_1_594 (nat_lit 256) (cse_232 ec65329_4070_1_280 ec65329_4070_1_29 cse_133 cse_339)) ec65329_4070_1_205_s845)) (cse_249 ec65329_4070_1_462 Bool.true (nat_lit 39058282) (cse_255 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4070_1_63 (nat_lit 0) ec65329_4070_1_444 cse_248 cse_374 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))) (cse_242 ec65329_4070_1_497 ec65329_4070_1_854 Bool.false Bool.true (cse_249 ec65329_4070_1_476 Bool.false (nat_lit 33554431) (cse_245 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4070_1_86 (nat_lit 0) ec65329_4070_1_455 cse_248 (cse_232 ec65329_4070_1_7 ec65329_4070_1_86 ec65329_4070_1_156 cse_368) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false))) (cse_242 ec65329_4070_1_704 ec65329_4070_1_784 Bool.true Bool.false (cse_249 ec65329_4070_1_693 Bool.true (nat_lit 4456430) (cse_255 ec65329_4070_1_107 ec65329_4070_1_302 ec65329_4070_1_454 ec65329_4070_1_516 (cse_241 ec65329_4070_1_63 ec65329_4070_1_436 (nat_lit 69) (cse_224 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5629793052)) cse_371)) (cse_246 ec65329_4070_1_288 ec65329_4070_1_512 (nat_lit 100) (cse_232 ec65329_4070_1_124 ec65329_4070_1_288 cse_59 cse_353)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.1)) (cse_249 ec65329_4070_1_779 Bool.false (nat_lit 255) (cse_245 cse_9 cse_12 ec65329_4070_1_643 ec65329_4070_1_604 (cse_224 ec65329_4070_1_348 cse_9 cse_181 cse_306) (cse_232 ec65329_4070_1_291 cse_12 cse_137 cse_336) cse_35))))) (cse_242 ec65329_4070_1_866 ec65329_4070_1_887 Bool.false Bool.false (cse_242 ec65329_4070_1_774 ec65329_4070_1_785 Bool.false Bool.false (cse_249 ec65329_4070_1_769 Bool.false (nat_lit 255) (cse_240 cse_12 cse_19 ec65329_4070_1_599 ec65329_4070_1_610 (cse_224 ec65329_4070_1_291 cse_12 cse_137 cse_336) (cse_232 ec65329_4070_1_301 cse_19 cse_150 cse_333) cse_18)) (cse_249 ec65329_4070_1_778 Bool.false (nat_lit 255) (cse_245 cse_64 cse_87 ec65329_4070_1_630 ec65329_4070_1_622 (cse_224 ec65329_4070_1_321 cse_64 cse_167 cse_319) (cse_232 ec65329_4070_1_317 cse_87 cse_157 cse_328) cse_79))) (cse_242 ec65329_4070_1_702 ec65329_4070_1_871 Bool.false Bool.false (cse_249 ec65329_4070_1_694 Bool.false (nat_lit 16777215) (cse_245 cse_16 cse_14 ec65329_4070_1_501 ec65329_4070_1_472 (cse_241 cse_2 ec65329_4070_1_488 (nat_lit 4) (cse_224 ec65329_4070_1_79 cse_2 cse_40 cse_359)) (cse_232 ec65329_4070_1_38 cse_14 ec65329_4070_1_309 cse_364) cse_38)) (cse_242 ec65329_4070_1_733 ec65329_4070_1_816 Bool.false Bool.false (cse_249 ec65329_4070_1_724 Bool.false (nat_lit 67108607) (cse_245 ec65329_4070_1_28 ec65329_4070_1_294 ec65329_4070_1_554 ec65329_4070_1_520 (cse_224 ec65329_4070_1_227 ec65329_4070_1_28 cse_98 cse_347) (cse_232 ec65329_4070_1_187 ec65329_4070_1_294 cse_75 cse_350) ec65329_4070_1_319_s845)) (cse_249 ec65329_4070_1_813 Bool.false (nat_lit 67108607) (cse_245 ec65329_4070_1_162 ec65329_4070_1_28 ec65329_4070_1_748 ec65329_4070_1_557 (cse_244 ec65329_4070_1_64 ec65329_4070_1_31 ec65329_4070_1_587 ec65329_4070_1_580 (cse_241 ec65329_4070_1_30 ec65329_4070_1_572 (nat_lit 2) (cse_224 ec65329_4070_1_256 ec65329_4070_1_30 cse_115 cse_345)) (cse_224 ec65329_4070_1_273 ec65329_4070_1_31 cse_131 cse_342)) (cse_232 ec65329_4070_1_227 ec65329_4070_1_28 cse_98 cse_347) ec65329_4070_1_204_s845)))))) (cse_242 ec65329_4070_1_901 ec65329_4070_1_914 Bool.true Bool.true (cse_242 ec65329_4070_1_853 ec65329_4070_1_882 Bool.false Bool.true (cse_242 ec65329_4070_1_730 ec65329_4070_1_762 Bool.false Bool.false (cse_249 ec65329_4070_1_725 Bool.false (nat_lit 134217215) (cse_245 ec65329_4070_1_288 ec65329_4070_1_30 ec65329_4070_1_513 ec65329_4070_1_577 cse_358 (cse_232 ec65329_4070_1_256 ec65329_4070_1_30 cse_115 cse_345) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.false))) (cse_249 ec65329_4070_1_756 Bool.false (nat_lit 67108607) (cse_245 ec65329_4070_1_54 ec65329_4070_1_31 ec65329_4070_1_600 ec65329_4070_1_582 (cse_241 ec65329_4070_1_29 ec65329_4070_1_590 (nat_lit 2) (cse_224 ec65329_4070_1_280 ec65329_4070_1_29 cse_133 cse_339)) (cse_232 ec65329_4070_1_273 ec65329_4070_1_31 cse_131 cse_342) ec65329_4070_1_87))) (cse_242 ec65329_4070_1_715 ec65329_4070_1_864 Bool.false Bool.true (cse_249 ec65329_4070_1_707 Bool.false (nat_lit 67108607) (cse_239 ec65329_4070_1_294 cse_2 ec65329_4070_1_528 ec65329_4070_1_493 (cse_224 ec65329_4070_1_187 ec65329_4070_1_294 cse_75 cse_350) cse_362 cse_170)) (cse_242 ec65329_4070_1_763 ec65329_4070_1_788 Bool.false Bool.true (cse_249 ec65329_4070_1_754 Bool.false (nat_lit 16777215) (cse_257 cse_0 ec65329_4070_1_458 ec65329_4070_1_655 cse_372 (cse_232 ec65329_4070_1_365 cse_0 cse_197 cse_296) cse_20)) (cse_249 ec65329_4070_1_782 Bool.true (nat_lit 255) (cse_255 cse_87 cse_25 ec65329_4070_1_619 ec65329_4070_1_636 (cse_224 ec65329_4070_1_317 cse_87 cse_157 cse_328) (cse_232 ec65329_4070_1_332 cse_25 cse_176 cse_312) cse_1))))) (cse_242 ec65329_4070_1_897 ec65329_4070_1_900 Bool.true Bool.false (cse_242 ec65329_4070_1_765 ec65329_4070_1_890 Bool.false Bool.true (cse_249 ec65329_4070_1_760 Bool.false (nat_lit 255) (cse_239 cse_7 cse_2 ec65329_4070_1_651 ec65329_4070_1_493 (cse_224 ec65329_4070_1_360 cse_7 cse_186 cse_303) cse_362 cse_126)) (cse_242 ec65329_4070_1_848 ec65329_4070_1_832 Bool.false Bool.true (cse_249 ec65329_4070_1_846 Bool.false (nat_lit 255) (cse_240 cse_25 cse_42 ec65329_4070_1_641 ec65329_4070_1_793 (cse_224 ec65329_4070_1_332 cse_25 cse_176 cse_312) (cse_234 cse_9 cse_7 ec65329_4070_1_645 ec65329_4070_1_652 (cse_232 ec65329_4070_1_348 cse_9 cse_181 cse_306) (cse_232 ec65329_4070_1_360 cse_7 cse_186 cse_303)) cse_2_1)) (cse_249 ec65329_4070_1_830 Bool.true (nat_lit 255) (cse_255 cse_93 cse_85 ec65329_4070_1_665 ec65329_4070_1_740 (cse_241 cse_84 ec65329_4070_1_661 (nat_lit 65536) (cse_224 ec65329_4070_1_382 cse_84 cse_209 cse_288)) (cse_234 cse_64 ec65329_4070_1_101 ec65329_4070_1_627 ec65329_4070_1_452 (cse_232 ec65329_4070_1_321 cse_64 cse_167 cse_319) (cse_246 ec65329_4070_1_63 ec65329_4070_1_444 (nat_lit 1048576) cse_374)) cse_293)))) (cse_242 ec65329_4070_1_841 ec65329_4070_1_884 Bool.false Bool.false (cse_249 ec65329_4070_1_836 Bool.false (nat_lit 16777215) (cse_245 cse_46 cse_26 ec65329_4070_1_759 ec65329_4070_1_668 (cse_244 cse_14 cse_0 ec65329_4070_1_470 ec65329_4070_1_658 (cse_224 ec65329_4070_1_38 cse_14 ec65329_4070_1_309 cse_364) (cse_224 ec65329_4070_1_365 cse_0 cse_197 cse_296)) (cse_232 ec65329_4070_1_386 cse_26 cse_216 cse_281) cse_158)) (cse_242 ec65329_4070_1_862 ec65329_4070_1_773 Bool.false Bool.false (cse_249 ec65329_4070_1_856 Bool.false (nat_lit 16777215) (cse_245 cse_96 cse_84 ec65329_4070_1_806 ec65329_4070_1_663 (cse_244 cse_26 cse_54 ec65329_4070_1_669 ec65329_4070_1_674 (cse_224 ec65329_4070_1_386 cse_26 cse_216 cse_281) (cse_224 ec65329_4070_1_405 cse_54 cse_218 cse_228)) (cse_232 ec65329_4070_1_382 cse_84 cse_209 cse_288) cse_294)) (cse_249 ec65329_4070_1_768 Bool.false (nat_lit 16777215) (cse_257 cse_54 ec65329_4070_1_458 ec65329_4070_1_671 cse_372 (cse_232 ec65329_4070_1_405 cse_54 cse_218 cse_228) cse_286)))))))));
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 1714636) ec65329_4070_1_368 cse_187 (Nat.add ec65329_4070_1_908 ec65329_4070_1_915) (cse_200 ec65329_4070_1_908 ec65329_4070_1_915 Bool.true Bool.true (cse_200 ec65329_4070_1_868 ec65329_4070_1_896 Bool.true Bool.false (cse_200 ec65329_4070_1_790 ec65329_4070_1_770 Bool.true Bool.true (cse_200 ec65329_4070_1_711 ec65329_4070_1_410 Bool.false Bool.true (cse_198 ec65329_4070_1_700 Bool.false (nat_lit 6399) (cse_196 cse_6 cse_2 ec65329_4070_1_583 ec65329_4070_1_420 (cse_190 ec65329_4070_1_314 cse_6 cse_155 cse_291) cse_323 cse_104)) (cse_198 ec65329_4070_1_389 Bool.true (nat_lit 70758) (cse_206 ec65329_4070_1_63 (nat_lit 0) ec65329_4070_1_374 cse_205 cse_331 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))) (cse_200 ec65329_4070_1_427 ec65329_4070_1_679 Bool.false Bool.true (cse_198 ec65329_4070_1_407 Bool.false (nat_lit 6399) (cse_204 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4070_1_86 (nat_lit 0) ec65329_4070_1_383 cse_205 (cse_189 ec65329_4070_1_13 ec65329_4070_1_86 ec65329_4070_1_169 cse_325) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false))) (cse_198 ec65329_4070_1_675 Bool.true (nat_lit 1210) (cse_202 ec65329_4070_1_107 ec65329_4070_1_302 ec65329_4070_1_388 ec65329_4070_1_446 (cse_195 ec65329_4070_1_63 ec65329_4070_1_375 (nat_lit 69) (cse_190 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1714636)) cse_330))
    (cse_207 (nat_lit 100) cse_318) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.1)))) (cse_200 ec65329_4070_1_824 ec65329_4070_1_880 Bool.false Bool.false (cse_200 ec65329_4070_1_678 ec65329_4070_1_691 Bool.false Bool.false (cse_198 ec65329_4070_1_676 Bool.false (nat_lit 6399) (cse_204 cse_16 cse_14 ec65329_4070_1_433 ec65329_4070_1_403 (cse_195 cse_2 ec65329_4070_1_413 (nat_lit 4) (cse_190 ec65329_4070_1_67 cse_2 cse_41 cse_317)) (cse_189 ec65329_4070_1_47 cse_14 ec65329_4070_1_306 cse_324) cse_38)) (cse_198 ec65329_4070_1_685 Bool.false (nat_lit 19199) (cse_204 ec65329_4070_1_28 ec65329_4070_1_294 ec65329_4070_1_473 ec65329_4070_1_447 (cse_190 ec65329_4070_1_225 ec65329_4070_1_28 cse_101 cse_310) (cse_189 ec65329_4070_1_159 ec65329_4070_1_294 cse_68 cse_313) ec65329_4070_1_319_s845))) (cse_200 ec65329_4070_1_798 ec65329_4070_1_839 Bool.false Bool.false (cse_198 ec65329_4070_1_795 Bool.false (nat_lit 19199) (cse_204 ec65329_4070_1_162 ec65329_4070_1_28 ec65329_4070_1_706 ec65329_4070_1_479 (cse_199 ec65329_4070_1_64 ec65329_4070_1_31 ec65329_4070_1_510 ec65329_4070_1_507 (cse_195 ec65329_4070_1_30 ec65329_4070_1_491 (nat_lit 2) (cse_190 ec65329_4070_1_252 ec65329_4070_1_30 cse_119 cse_308)) (cse_190 ec65329_4070_1_269 ec65329_4070_1_31 cse_130 cse_305)) (cse_189 ec65329_4070_1_225 ec65329_4070_1_28 cse_101 cse_310) ec65329_4070_1_204_s845)) (cse_200 ec65329_4070_1_690 ec65329_4070_1_728 Bool.false Bool.false (cse_198 ec65329_4070_1_684 Bool.false (nat_lit 38399)
    (cse_204 ec65329_4070_1_288 ec65329_4070_1_30 ec65329_4070_1_442 ec65329_4070_1_495 cse_316 (cse_189 ec65329_4070_1_252 ec65329_4070_1_30 cse_119 cse_308) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.false))) (cse_198 ec65329_4070_1_718 Bool.false (nat_lit 19199) (cse_204 ec65329_4070_1_54 ec65329_4070_1_31 ec65329_4070_1_549 ec65329_4070_1_509 (cse_195 ec65329_4070_1_29 ec65329_4070_1_529 (nat_lit 2) (cse_190 ec65329_4070_1_277 ec65329_4070_1_29 cse_134 cse_300)) (cse_189 ec65329_4070_1_269 ec65329_4070_1_31 cse_130 cse_305) ec65329_4070_1_87)))))) (cse_200 ec65329_4070_1_898 ec65329_4070_1_906 Bool.false Bool.true (cse_200 ec65329_4070_1_829 ec65329_4070_1_881 Bool.false Bool.false (cse_200 ec65329_4070_1_709 ec65329_4070_1_681 Bool.false Bool.false (cse_198 ec65329_4070_1_699 Bool.false (nat_lit 149) (cse_196 ec65329_4070_1_303 ec65329_4070_1_59 ec65329_4070_1_449 ec65329_4070_1_561 (cse_195 ec65329_4070_1_288 ec65329_4070_1_442 (nat_lit 594) cse_316) (cse_201 ec65329_4070_1_29 ec65329_4070_1_517 (nat_lit 256) (cse_189 ec65329_4070_1_277 ec65329_4070_1_29 cse_134 cse_300)) ec65329_4070_1_205_s845)) (cse_198 ec65329_4070_1_680 Bool.false (nat_lit 19199) (cse_196 ec65329_4070_1_294 cse_2 ec65329_4070_1_461 ec65329_4070_1_420 (cse_190 ec65329_4070_1_159 ec65329_4070_1_294 cse_68 cse_313) cse_323 cse_170))) (cse_200 ec65329_4070_1_807 ec65329_4070_1_833 Bool.false Bool.false (cse_198 ec65329_4070_1_803 Bool.false (nat_lit 6399) (cse_204 cse_46 cse_26 ec65329_4070_1_689 ec65329_4070_1_614
    (cse_199 cse_14 cse_0 ec65329_4070_1_401 ec65329_4070_1_558 (cse_190 ec65329_4070_1_47 cse_14 ec65329_4070_1_306 cse_324) (cse_190 ec65329_4070_1_293 cse_0 cse_138 cse_299)) (cse_189 ec65329_4070_1_345 cse_26 cse_173 cse_279) cse_158)) (cse_198 ec65329_4070_1_827 Bool.false (nat_lit 6399) (cse_204 cse_96 cse_84 ec65329_4070_1_775 ec65329_4070_1_609 (cse_199 cse_26 cse_54 ec65329_4070_1_613 ec65329_4070_1_618 (cse_190 ec65329_4070_1_345 cse_26 cse_173 cse_279) (cse_190 ec65329_4070_1_358 cse_54 cse_177 cse_191)) (cse_189 ec65329_4070_1_337 cse_84 cse_162 cse_283) cse_294)))) (cse_200 ec65329_4070_1_869 ec65329_4070_1_885 Bool.false Bool.true (cse_200 ec65329_4070_1_720 ec65329_4070_1_822 Bool.false Bool.false (cse_198 ec65329_4070_1_712 Bool.false (nat_lit 6399) (cse_196 ec65329_4070_1_86 cse_54 ec65329_4070_1_387 ec65329_4070_1_623 (cse_190 ec65329_4070_1_13 ec65329_4070_1_86 ec65329_4070_1_169 cse_325) (cse_189 ec65329_4070_1_358 cse_54 cse_177 cse_191) cse_286)) (cse_198 ec65329_4070_1_817 Bool.false (nat_lit 6399) (cse_196 cse_34 cse_49 ec65329_4070_1_570 ec65329_4070_1_753 (cse_190 ec65329_4070_1_298 cse_34 cse_141 cse_295) (cse_203 cse_6 cse_10 ec65329_4070_1_579 ec65329_4070_1_589 (cse_189 ec65329_4070_1_314 cse_6 cse_155 cse_291) (cse_189 ec65329_4070_1_320 cse_10 cse_161 cse_285)) cse_127))) (cse_200 ec65329_4070_1_588 ec65329_4070_1_878 Bool.true Bool.true (cse_198 ec65329_4070_1_574 Bool.true (nat_lit 4799) (cse_206 cse_0 (nat_lit 0) ec65329_4070_1_556 cse_205 cse_301 cse_3))
    (cse_200 ec65329_4070_1_811 ec65329_4070_1_802 Bool.true Bool.true (cse_198 ec65329_4070_1_808 Bool.true (nat_lit 6399) (cse_202 cse_84 cse_50 ec65329_4070_1_605 ec65329_4070_1_705 (cse_190 ec65329_4070_1_337 cse_84 cse_162 cse_283) (cse_203 cse_34 ec65329_4070_1_296 ec65329_4070_1_575 ec65329_4070_1_451 (cse_189 ec65329_4070_1_298 cse_34 cse_141 cse_295) (cse_207 (nat_lit 1) cse_318)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt_s845 Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) cse_64 cse_19 cse_292 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 659707206041600) ec65329_4070_1_390 cse_258 (Nat.add ec65329_4070_1_909 ec65329_4070_1_916) cse_64 cse_33 ec65329_4070_1_546 (Nat.mul (nat_lit 2) ec65329_4070_1_511) cse_340 (cse_268 cse_19 ec65329_4070_1_511 (nat_lit 2) (cse_263 ec65329_4070_1_213 cse_19 cse_112 cse_346)) (nat_lit 2457599) ((by decide +kernel)) (cse_266 ec65329_4070_1_909 ec65329_4070_1_916 Bool.true Bool.true (cse_266 ec65329_4070_1_876 ec65329_4070_1_895 Bool.true Bool.false (cse_266 ec65329_4070_1_801 ec65329_4070_1_789 Bool.true Bool.true (cse_266 ec65329_4070_1_738 ec65329_4070_1_445 Bool.true Bool.true (cse_271 ec65329_4070_1_729 Bool.true (nat_lit 4915199) (cse_267 cse_87 cse_25 ec65329_4070_1_515 ec65329_4070_1_569 (cse_263 ec65329_4070_1_245 cse_87 cse_136 cse_341) (cse_262 ec65329_4070_1_282 cse_25 cse_169 cse_334) cse_1)) (cse_271 ec65329_4070_1_422 Bool.true (nat_lit 164926716805119) (cse_275 ec65329_4070_1_63
    (nat_lit 0) ec65329_4070_1_406 cse_274 cse_373 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))) (cse_266 ec65329_4070_1_465 ec65329_4070_1_688 Bool.false Bool.true (cse_271 ec65329_4070_1_441 Bool.false (nat_lit 1638399) (cse_269 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4070_1_86 (nat_lit 0) ec65329_4070_1_415 cse_274 (cse_262 ec65329_4070_1_24 ec65329_4070_1_86 ec65329_4070_1_155 cse_366) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false))) (cse_271 ec65329_4070_1_682 Bool.true (nat_lit 16383) (cse_267 ec65329_4070_1_302 ec65329_4070_1_93 ec65329_4070_1_494 ec65329_4070_1_421 (cse_268 ec65329_4070_1_288 ec65329_4070_1_478 (nat_lit 100) (cse_263 ec65329_4070_1_132 ec65329_4070_1_288 cse_58 cse_352)) (cse_276 (nat_lit 70) cse_373) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.2)))) (cse_266 ec65329_4070_1_843 ec65329_4070_1_877 Bool.false Bool.false (cse_266 ec65329_4070_1_732 ec65329_4070_1_710 Bool.false Bool.false (cse_271 ec65329_4070_1_723 Bool.false (nat_lit 4915199) (cse_269 cse_9 cse_12 ec65329_4070_1_585 ec65329_4070_1_492 (cse_263 ec65329_4070_1_289 cse_9 cse_172 cse_329) (cse_262 ec65329_4070_1_180 cse_12 cse_69 cse_349) cse_35)) (cse_271 ec65329_4070_1_698 Bool.false (nat_lit 4915199) (cse_273 cse_12 cse_19 ec65329_4070_1_487 ec65329_4070_1_502 (cse_263 ec65329_4070_1_180 cse_12 cse_69 cse_349) (cse_262 ec65329_4070_1_213 cse_19 cse_112 cse_346) cse_18))) (cse_266 ec65329_4070_1_731 ec65329_4070_1_837 Bool.false Bool.false
    (cse_271 ec65329_4070_1_722 Bool.false (nat_lit 4915199) (cse_269 cse_64 cse_87 ec65329_4070_1_553 ec65329_4070_1_514 (cse_263 ec65329_4070_1_270 cse_64 cse_160 cse_337) (cse_262 ec65329_4070_1_245 cse_87 cse_136 cse_341) cse_79)) (cse_266 ec65329_4070_1_687 ec65329_4070_1_727 Bool.false Bool.false (cse_271 ec65329_4070_1_683 Bool.false (nat_lit 1638399) (cse_269 cse_16 cse_14 ec65329_4070_1_482 ec65329_4070_1_435 (cse_268 cse_2 ec65329_4070_1_453 (nat_lit 4) (cse_263 ec65329_4070_1_77 cse_2 cse_45 cse_355)) (cse_262 ec65329_4070_1_37 cse_14 ec65329_4070_1_307 cse_360) cse_38)) (cse_271 ec65329_4070_1_717 Bool.false (nat_lit 4915199) (cse_270 cse_7 cse_2 ec65329_4070_1_593 ec65329_4070_1_450 (cse_263 ec65329_4070_1_299 cse_7 cse_174 cse_321) cse_361 cse_126)))))) (cse_266 ec65329_4070_1_910 ec65329_4070_1_907 Bool.true Bool.true (cse_266 ec65329_4070_1_875 ec65329_4070_1_899 Bool.false Bool.true (cse_266 ec65329_4070_1_742 ec65329_4070_1_821 Bool.false Bool.false (cse_271 ec65329_4070_1_737 Bool.false (nat_lit 1638399) (cse_270 cse_6 cse_2 ec65329_4070_1_625 ec65329_4070_1_450 (cse_263 ec65329_4070_1_335 cse_6 cse_188 cse_304) cse_361 cse_104)) (cse_271 ec65329_4070_1_818 Bool.false (nat_lit 4915199) (cse_273 cse_25 cse_42 ec65329_4070_1_573 ec65329_4070_1_752 (cse_263 ec65329_4070_1_282 cse_25 cse_169 cse_334) (cse_265 cse_9 cse_7 ec65329_4070_1_586 ec65329_4070_1_592 (cse_262 ec65329_4070_1_289 cse_9 cse_172 cse_329) (cse_262 ec65329_4070_1_299 cse_7 cse_174 cse_321)) cse_2_1)))
    (cse_266 ec65329_4070_1_819 ec65329_4070_1_888 Bool.true Bool.false (cse_271 ec65329_4070_1_814 Bool.true (nat_lit 24) (cse_267 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) cse_10) (cse_8 ec65329_4070_1_101) ec65329_4070_1_640 ec65329_4070_1_713 (cse_268 cse_10 ec65329_4070_1_629 (nat_lit 65536) (cse_263 ec65329_4070_1_349 cse_10 cse_208 cse_298)) (cse_265 cse_0 ec65329_4070_1_101 ec65329_4070_1_603 ec65329_4070_1_414 cse_322 (cse_276 (nat_lit 1048576) cse_373)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s845 Bool.false cse_0).2.1 cse_51))) (cse_266 ec65329_4070_1_823 ec65329_4070_1_850 Bool.false Bool.false (cse_271 ec65329_4070_1_820 Bool.false (nat_lit 1638399) (cse_269 cse_46 cse_26 ec65329_4070_1_719 ec65329_4070_1_648 (cse_272 cse_14 cse_0 ec65329_4070_1_437 ec65329_4070_1_602 (cse_263 ec65329_4070_1_37 cse_14 ec65329_4070_1_307 cse_360) (cse_263 ec65329_4070_1_315 cse_0 cse_178 cse_314)) (cse_262 ec65329_4070_1_363 cse_26 cse_217 cse_282) cse_158)) (cse_271 ec65329_4070_1_844 Bool.false (nat_lit 1638399) (cse_269 cse_96 cse_84 ec65329_4070_1_792 ec65329_4070_1_639 (cse_272 cse_26 cse_54 ec65329_4070_1_646 ec65329_4070_1_650 (cse_263 ec65329_4070_1_363 cse_26 cse_217 cse_282) (cse_263 ec65329_4070_1_376 cse_54 cse_221 cse_261)) (cse_262 ec65329_4070_1_355 cse_84 cse_214 cse_289) cse_294))))) (cse_266 ec65329_4070_1_847 ec65329_4070_1_894 Bool.true Bool.true (cse_266 ec65329_4070_1_751 ec65329_4070_1_697 Bool.false Bool.true (cse_271 ec65329_4070_1_743 Bool.false
    (nat_lit 1638399) (cse_270 ec65329_4070_1_86 cse_54 ec65329_4070_1_419 ec65329_4070_1_653 (cse_263 ec65329_4070_1_24 ec65329_4070_1_86 ec65329_4070_1_155 cse_366) (cse_262 ec65329_4070_1_376 cse_54 cse_221 cse_261) cse_286)) (cse_271 ec65329_4070_1_692 Bool.true (nat_lit 2457599) (cse_267 ec65329_4070_1_100 cse_64 ec65329_4070_1_418 ec65329_4070_1_546 (cse_268 ec65329_4070_1_63 ec65329_4070_1_404 (nat_lit 67108864) (cse_263 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 659707206041600)) cse_369)) cse_340 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s845 cse_64 ec65329_4070_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_64 ec65329_4070_1_100) cse_84 ec65329_4070_1_353 (ec65329_4070_1_45_s845 (nat_lit 26) cse_64 ec65329_4070_1_63 cse_292) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 118600) ec65329_4070_1_117 cse_103 (Nat.add ec65329_4070_1_508 ec65329_4070_1_505) ec65329_4070_1_353 cse_84 (Nat.add ec65329_4070_1_230 ec65329_4070_1_268) (ec65329_4070_1_144 ec65329_4070_1_70) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_110 ec65329_4070_1_86 ec65329_4070_1_305 ec65329_4070_1_230 ec65329_4070_1_268 (cse_117 ec65329_4070_1_2 ec65329_4070_1_86 ec65329_4070_1_176 cse_180) (cse_122 ec65329_4070_1_288 ec65329_4070_1_249 (nat_lit 26) (cse_117 ec65329_4070_1_40 ec65329_4070_1_288 ec65329_4070_1_310 cse_166))) (cse_111 ec65329_4070_1_70 cse_84 ec65329_4070_1_500 cse_114)
    (nat_lit 639) ((by decide +kernel)) (cse_121 ec65329_4070_1_508 ec65329_4070_1_505 Bool.true Bool.true (cse_121 ec65329_4070_1_275 ec65329_4070_1_361 Bool.false Bool.true (cse_123 ec65329_4070_1_254 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_110 ec65329_4070_1_86 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4070_1_208 (nat_lit 0) (cse_111 ec65329_4070_1_2 ec65329_4070_1_86 ec65329_4070_1_176 cse_180) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_110) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s845 ec65329_4070_1_86 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false)))) (cse_123 ec65329_4070_1_350 Bool.true (nat_lit 1663) (cse_125 ec65329_4070_1_304 ec65329_4070_1_103 ec65329_4070_1_272 ec65329_4070_1_236 (cse_124 ec65329_4070_1_288 ec65329_4070_1_242 (nat_lit 10) (cse_111 ec65329_4070_1_40 ec65329_4070_1_288 ec65329_4070_1_310 cse_166)) (cse_122 ec65329_4070_1_63 ec65329_4070_1_172 (nat_lit 7) cse_220) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 680) ec65329_4070_1_48 ec65329_4070_1_377 (Nat.add ec65329_4070_1_154 ec65329_4070_1_119) ec65329_4070_1_304 ec65329_4070_1_103 (Nat.mul (nat_lit 10) ec65329_4070_1_111) (Nat.mul (nat_lit 7) ec65329_4070_1_82) (ec65329_4070_1_438 ec65329_4070_1_288 ec65329_4070_1_111 (nat_lit 10) (ec65329_4070_1_426 ec65329_4070_1_26 ec65329_4070_1_288 ec65329_4070_1_166 ec65329_4070_1_425))
    (ec65329_4070_1_439 ec65329_4070_1_63 ec65329_4070_1_82 (nat_lit 7) (ec65329_4070_1_423 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec65329_4070_1_746)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec65329_4070_1_424 ec65329_4070_1_302 ec65329_4070_1_93 ec65329_4070_1_154 ec65329_4070_1_119 (ec65329_4070_1_439 ec65329_4070_1_288 ec65329_4070_1_121 (nat_lit 100) (ec65329_4070_1_423 ec65329_4070_1_26 ec65329_4070_1_288 ec65329_4070_1_166 ec65329_4070_1_425)) (ec65329_4070_1_438 ec65329_4070_1_63 ec65329_4070_1_83 (nat_lit 70) (ec65329_4070_1_426 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec65329_4070_1_746)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.2))))) (cse_121 ec65329_4070_1_370 ec65329_4070_1_259 Bool.true Bool.true (cse_123 ec65329_4070_1_356 Bool.true (nat_lit 9) (cse_125 ec65329_4070_1_97 cse_94 ec65329_4070_1_237 ec65329_4070_1_281 (cse_124 ec65329_4070_1_63 ec65329_4070_1_177 (nat_lit 1173) (cse_111 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118600)) cse_212)) (cse_122 cse_84 ec65329_4070_1_261 (nat_lit 64) (cse_117 ec65329_4070_1_70 cse_84 ec65329_4070_1_500 cse_114)) (ec65329_4070_1_184_s845 cse_140 (Nat.add ec65329_4070_1_351 ec65329_4070_1_635) ec65329_4070_1_97 cse_94 ec65329_4070_1_235 (Nat.mul (nat_lit 64) ec65329_4070_1_219)
    (cse_148 ec65329_4070_1_63 ec65329_4070_1_168 (nat_lit 1173) (cse_144 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5460)) cse_278)) (cse_147 cse_84 ec65329_4070_1_219 (nat_lit 64) (cse_146 ec65329_4070_1_1 cse_84 ec65329_4070_1_191 cse_277)) (nat_lit 0) ((by decide +kernel)) (cse_149 ec65329_4070_1_351 ec65329_4070_1_635 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_142 ec65329_4070_1_97 cse_44 ec65329_4070_1_226 ec65329_4070_1_264 (cse_147 ec65329_4070_1_63 ec65329_4070_1_174 (nat_lit 1173) (cse_146 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5460)) cse_278)) (cse_148 cse_26 ec65329_4070_1_248 (nat_lit 64) (cse_144 ec65329_4070_1_41 cse_26 cse_95 cse_213)) (ec65329_4070_1_184_s845 cse_67 (Nat.add ec65329_4070_1_333 ec65329_4070_1_631) ec65329_4070_1_97 cse_44 ec65329_4070_1_235 (Nat.mul (nat_lit 64) ec65329_4070_1_271) (cse_90 ec65329_4070_1_63 ec65329_4070_1_168 (nat_lit 1173) (cse_81 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5460)) cse_184)) (cse_89 cse_26 ec65329_4070_1_271 (nat_lit 64) (cse_82 ec65329_4070_1_71 cse_26 cse_52 cse_83)) (nat_lit 0) ((by decide +kernel)) (cse_91 ec65329_4070_1_333 ec65329_4070_1_631 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_80 ec65329_4070_1_97 cse_23 ec65329_4070_1_226 ec65329_4070_1_257 (cse_89 ec65329_4070_1_63 ec65329_4070_1_174
    (nat_lit 1173) (cse_82 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5460)) cse_184)) (cse_90 cse_14 ec65329_4070_1_223 (nat_lit 64) (cse_81 ec65329_4070_1_1 cse_14 ec65329_4070_1_191 cse_171)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 23888) ec65329_4070_1_80 cse_55 (Nat.add ec65329_4070_1_342 ec65329_4070_1_340) ec65329_4070_1_97 cse_23 (Nat.mul (nat_lit 1173) ec65329_4070_1_135) (Nat.mul (nat_lit 64) ec65329_4070_1_158) (cse_76 ec65329_4070_1_63 ec65329_4070_1_135 (nat_lit 1173) (cse_63 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23888)) cse_165)) (cse_73 cse_14 ec65329_4070_1_158 (nat_lit 64) (cse_65 ec65329_4070_1_22 cse_14 ec65329_4070_1_157 cse_154)) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_60 ec65329_4070_1_342 ec65329_4070_1_340 Bool.true Bool.false (cse_71 ec65329_4070_1_328 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_60 ec65329_4070_1_97 cse_17 ec65329_4070_1_175 ec65329_4070_1_255 (cse_73 ec65329_4070_1_63 ec65329_4070_1_137 (nat_lit 1173) (cse_65 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 23888)) cse_165)) (cse_76 cse_2 ec65329_4070_1_229 (nat_lit 256) (cse_63 ec65329_4070_1_39 cse_2 cse_39 cse_62)) (ec65329_4070_1_126_s845 cse_24 ec65329_4070_1_534 ec65329_4070_1_97 cse_17 ec65329_4070_1_153 ec65329_4070_1_228
    (cse_43 ec65329_4070_1_63 ec65329_4070_1_136 (nat_lit 1173) (cse_30 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6740)) cse_135)) (cse_48 cse_2 ec65329_4070_1_194 (nat_lit 256) (cse_28 ec65329_4070_1_18 cse_2 ec65329_4070_1_160 cse_97)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_32 ec65329_4070_1_325 ec65329_4070_1_329 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_32 ec65329_4070_1_97 ec65329_4070_1_297 ec65329_4070_1_188 ec65329_4070_1_244 (cse_48 ec65329_4070_1_63 ec65329_4070_1_138 (nat_lit 1173) (cse_28 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6740)) cse_135)) (cse_43 ec65329_4070_1_294 ec65329_4070_1_221 (nat_lit 256) (cse_30 ec65329_4070_1_35 ec65329_4070_1_294 cse_15 cse_29)) (ec65329_4070_1_126_s845 ec65329_4070_1_468 ec65329_4070_1_534 ec65329_4070_1_97 ec65329_4070_1_297 ec65329_4070_1_153 ec65329_4070_1_228 (ec65329_4070_1_563 ec65329_4070_1_63 ec65329_4070_1_136 (nat_lit 1173) (ec65329_4070_1_541_s845 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6740)) ec65329_4070_1_860_s845)) (ec65329_4070_1_562 ec65329_4070_1_294 ec65329_4070_1_194 (nat_lit 256) (ec65329_4070_1_551_s845 ec65329_4070_1_18 ec65329_4070_1_294 ec65329_4070_1_160 ec65329_4070_1_799_s845)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_4070_1_545 ec65329_4070_1_325 ec65329_4070_1_329 Bool.true Bool.false
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec65329_4070_1_545 ec65329_4070_1_97 ec65329_4070_1_53 ec65329_4070_1_188 ec65329_4070_1_244 (ec65329_4070_1_562 ec65329_4070_1_63 ec65329_4070_1_138 (nat_lit 1173) (ec65329_4070_1_551_s845 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6740)) ec65329_4070_1_860_s845)) (ec65329_4070_1_563 ec65329_4070_1_28 ec65329_4070_1_221 (nat_lit 256) (ec65329_4070_1_541_s845 ec65329_4070_1_35 ec65329_4070_1_28 ec65329_4070_1_380 ec65329_4070_1_543)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 21970000) ec65329_4070_1_141 ec65329_4070_1_428 (Nat.add ec65329_4070_1_362 ec65329_4070_1_677) ec65329_4070_1_97 ec65329_4070_1_53 (Nat.mul (nat_lit 1173) ec65329_4070_1_165) (Nat.mul (nat_lit 256) ec65329_4070_1_215) (ec65329_4070_1_535 ec65329_4070_1_63 ec65329_4070_1_165 (nat_lit 1173) (ec65329_4070_1_522 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21970000)) ec65329_4070_1_874_s845)) (ec65329_4070_1_531 ec65329_4070_1_28 ec65329_4070_1_215 (nat_lit 256) (ec65329_4070_1_526_s845 ec65329_4070_1_27 ec65329_4070_1_28 ec65329_4070_1_150 ec65329_4070_1_851_s845)) (nat_lit 2499) ((by decide +kernel)) (ec65329_4070_1_536 ec65329_4070_1_362 ec65329_4070_1_677 Bool.true Bool.true (ec65329_4070_1_532 ec65329_4070_1_346 Bool.true (nat_lit 12799) (ec65329_4070_1_533 ec65329_4070_1_107 ec65329_4070_1_58 ec65329_4070_1_231 ec65329_4070_1_274
    (ec65329_4070_1_642_s845 (nat_lit 69) ec65329_4070_1_879_s845) (ec65329_4070_1_535 ec65329_4070_1_30 ec65329_4070_1_251 (nat_lit 100) (ec65329_4070_1_522 ec65329_4070_1_33 ec65329_4070_1_30 ec65329_4070_1_286 ec65329_4070_1_791_s845)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 1076) ec65329_4070_1_75 ec65329_4070_1_466 (Nat.add ec65329_4070_1_311 ec65329_4070_1_331) ec65329_4070_1_107 ec65329_4070_1_58 (Nat.mul (nat_lit 69) ec65329_4070_1_112) (Nat.mul (nat_lit 100) ec65329_4070_1_232) (ec65329_4070_1_564 ec65329_4070_1_63 ec65329_4070_1_112 (nat_lit 69) (ec65329_4070_1_537 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec65329_4070_1_858_s845)) (ec65329_4070_1_566 ec65329_4070_1_30 ec65329_4070_1_232 (nat_lit 100) (ec65329_4070_1_550_s845 ec65329_4070_1_44 ec65329_4070_1_30 ec65329_4070_1_379 ec65329_4070_1_544)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_4070_1_538 ec65329_4070_1_311 ec65329_4070_1_331 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec65329_4070_1_538 ec65329_4070_1_107 ec65329_4070_1_302 ec65329_4070_1_200 ec65329_4070_1_211 (ec65329_4070_1_566 ec65329_4070_1_63 ec65329_4070_1_128 (nat_lit 69) (ec65329_4070_1_550_s845 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec65329_4070_1_858_s845)) (ec65329_4070_1_564 ec65329_4070_1_288 ec65329_4070_1_183
    (nat_lit 100) (ec65329_4070_1_537 ec65329_4070_1_19 ec65329_4070_1_288 ec65329_4070_1_197 ec65329_4070_1_797_s845)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_4070_1_538 ec65329_4070_1_318 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec65329_4070_1_538 ec65329_4070_1_288 ec65329_4070_1_30 ec65329_4070_1_181 ec65329_4070_1_224 (ec65329_4070_1_550_s845 ec65329_4070_1_19 ec65329_4070_1_288 ec65329_4070_1_197 ec65329_4070_1_797_s845) (ec65329_4070_1_537 ec65329_4070_1_44 ec65329_4070_1_30 ec65329_4070_1_379 ec65329_4070_1_544) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.false))))))) (ec65329_4070_1_536 ec65329_4070_1_372 ec65329_4070_1_499 Bool.true Bool.false (ec65329_4070_1_532 ec65329_4070_1_354 Bool.true (nat_lit 99) (ec65329_4070_1_533 ec65329_4070_1_94 ec65329_4070_1_55 ec65329_4070_1_239 ec65329_4070_1_276 (ec65329_4070_1_642_s845 (nat_lit 20493) ec65329_4070_1_879_s845) (ec65329_4070_1_535 ec65329_4070_1_31 ec65329_4070_1_267 (nat_lit 6400) (ec65329_4070_1_522 ec65329_4070_1_69 ec65329_4070_1_31 ec65329_4070_1_344 ec65329_4070_1_524)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 317544) ec65329_4070_1_81 ec65329_4070_1_347 (Nat.add ec65329_4070_1_341 ec65329_4070_1_339) ec65329_4070_1_94 ec65329_4070_1_55 (Nat.mul (nat_lit 20493) ec65329_4070_1_116) (Nat.mul (nat_lit 6400) ec65329_4070_1_173) (ec65329_4070_1_402 ec65329_4070_1_63 ec65329_4070_1_116
    (nat_lit 20493) (ec65329_4070_1_393 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544)) ec65329_4070_1_804_s845)) (ec65329_4070_1_399 ec65329_4070_1_31 ec65329_4070_1_173 (nat_lit 6400) (ec65329_4070_1_394_s845 ec65329_4070_1_6 ec65329_4070_1_31 ec65329_4070_1_164 ec65329_4070_1_714_s845)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_4070_1_391 ec65329_4070_1_341 ec65329_4070_1_339 Bool.true Bool.false (ec65329_4070_1_400 ec65329_4070_1_324 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec65329_4070_1_391 ec65329_4070_1_94 ec65329_4070_1_62 ec65329_4070_1_186 ec65329_4070_1_247 (ec65329_4070_1_399 ec65329_4070_1_63 ec65329_4070_1_133 (nat_lit 20493) (ec65329_4070_1_394_s845 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544)) ec65329_4070_1_804_s845)) (ec65329_4070_1_402 ec65329_4070_1_29 ec65329_4070_1_220 (nat_lit 12800) (ec65329_4070_1_393 ec65329_4070_1_32 ec65329_4070_1_29 ec65329_4070_1_285 ec65329_4070_1_397)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 503944) ec65329_4070_1_66 ec65329_4070_1_467 (Nat.add ec65329_4070_1_330 ec65329_4070_1_352) ec65329_4070_1_94 ec65329_4070_1_62 (Nat.mul (nat_lit 20493) ec65329_4070_1_114) (Nat.mul (nat_lit 12800) ec65329_4070_1_217) (ec65329_4070_1_565 ec65329_4070_1_63 ec65329_4070_1_114 (nat_lit 20493) (ec65329_4070_1_560
    (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec65329_4070_1_859_s845)) (ec65329_4070_1_568 ec65329_4070_1_29 ec65329_4070_1_217 (nat_lit 12800) (ec65329_4070_1_552_s845 ec65329_4070_1_52 ec65329_4070_1_29 ec65329_4070_1_381 ec65329_4070_1_547)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_4070_1_539 ec65329_4070_1_330 ec65329_4070_1_352 Bool.true Bool.false (ec65329_4070_1_567 ec65329_4070_1_316 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec65329_4070_1_539 ec65329_4070_1_107 ec65329_4070_1_302 ec65329_4070_1_190 ec65329_4070_1_206 (ec65329_4070_1_568 ec65329_4070_1_63 ec65329_4070_1_113 (nat_lit 69) (ec65329_4070_1_552_s845 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec65329_4070_1_859_s845)) (ec65329_4070_1_565 ec65329_4070_1_288 ec65329_4070_1_185 (nat_lit 100) (ec65329_4070_1_560 ec65329_4070_1_11 ec65329_4070_1_288 ec65329_4070_1_152 ec65329_4070_1_796_s845)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.1)) (ec65329_4070_1_567 ec65329_4070_1_338 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 ec65329_4070_1_539 ec65329_4070_1_303 ec65329_4070_1_59 ec65329_4070_1_212 ec65329_4070_1_258 (ec65329_4070_1_568 ec65329_4070_1_288 ec65329_4070_1_167 (nat_lit 594) (ec65329_4070_1_552_s845 ec65329_4070_1_11 ec65329_4070_1_288 ec65329_4070_1_152 ec65329_4070_1_796_s845))
    (ec65329_4070_1_565 ec65329_4070_1_29 ec65329_4070_1_209 (nat_lit 256) (ec65329_4070_1_560 ec65329_4070_1_52 ec65329_4070_1_29 ec65329_4070_1_381 ec65329_4070_1_547)) ec65329_4070_1_205_s845)))))) (ec65329_4070_1_400 ec65329_4070_1_322 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec65329_4070_1_391 ec65329_4070_1_54 ec65329_4070_1_31 ec65329_4070_1_250 ec65329_4070_1_179 (ec65329_4070_1_399 ec65329_4070_1_29 ec65329_4070_1_234 (nat_lit 2) (ec65329_4070_1_394_s845 ec65329_4070_1_32 ec65329_4070_1_29 ec65329_4070_1_285 ec65329_4070_1_397)) (ec65329_4070_1_393 ec65329_4070_1_6 ec65329_4070_1_31 ec65329_4070_1_164 ec65329_4070_1_714_s845) ec65329_4070_1_87)))))) (ec65329_4070_1_532 ec65329_4070_1_474 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec65329_4070_1_530 ec65329_4070_1_162 ec65329_4070_1_28 ec65329_4070_1_367 ec65329_4070_1_233 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 ec65329_4070_1_530 ec65329_4070_1_64 ec65329_4070_1_31 ec65329_4070_1_262 ec65329_4070_1_260 (ec65329_4070_1_531 ec65329_4070_1_30 ec65329_4070_1_243 (nat_lit 2) (ec65329_4070_1_526_s845 ec65329_4070_1_33 ec65329_4070_1_30 ec65329_4070_1_286 ec65329_4070_1_791_s845)) (ec65329_4070_1_526_s845 ec65329_4070_1_69 ec65329_4070_1_31 ec65329_4070_1_344 ec65329_4070_1_524)) (ec65329_4070_1_522 ec65329_4070_1_27 ec65329_4070_1_28 ec65329_4070_1_150 ec65329_4070_1_851_s845) ec65329_4070_1_204_s845)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_4070_1_545 ec65329_4070_1_312 Bool.false
    (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec65329_4070_1_545 ec65329_4070_1_28 ec65329_4070_1_294 ec65329_4070_1_216 ec65329_4070_1_198 (ec65329_4070_1_551_s845 ec65329_4070_1_35 ec65329_4070_1_28 ec65329_4070_1_380 ec65329_4070_1_543) (ec65329_4070_1_541_s845 ec65329_4070_1_18 ec65329_4070_1_294 ec65329_4070_1_160 ec65329_4070_1_799_s845) ec65329_4070_1_319_s845))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_32 ec65329_4070_1_312 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_32 ec65329_4070_1_294 cse_2 ec65329_4070_1_216 ec65329_4070_1_198 (cse_28 ec65329_4070_1_35 ec65329_4070_1_294 cse_15 cse_29) (cse_30 ec65329_4070_1_18 cse_2 ec65329_4070_1_160 cse_97) cse_170)))))) (cse_71 ec65329_4070_1_323 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_60 cse_16 cse_14 ec65329_4070_1_241 ec65329_4070_1_149 (cse_73 cse_2 ec65329_4070_1_210 (nat_lit 4) (cse_65 ec65329_4070_1_39 cse_2 cse_39 cse_62)) (cse_63 ec65329_4070_1_22 cse_14 ec65329_4070_1_157 cse_154) cse_38))))) (cse_91 ec65329_4070_1_287 ec65329_4070_1_484 Bool.false Bool.false (cse_92 ec65329_4070_1_266 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_80 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_0 (nat_lit 0) ec65329_4070_1_248 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_80) (cse_81 ec65329_4070_1_41 cse_0 cse_22 cse_159) cse_51))
    (cse_92 ec65329_4070_1_464 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_80 cse_46 cse_26 ec65329_4070_1_336 ec65329_4070_1_265 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_80 cse_14 cse_0 ec65329_4070_1_219 ec65329_4070_1_246 (cse_82 ec65329_4070_1_1 cse_14 ec65329_4070_1_191 cse_171) (cse_82 ec65329_4070_1_41 cse_0 cse_22 cse_159)) (cse_81 ec65329_4070_1_71 cse_26 cse_52 cse_83) cse_158)))))) (cse_149 ec65329_4070_1_295 ec65329_4070_1_486 Bool.false Bool.false (cse_152 ec65329_4070_1_278 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_142 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_54 (nat_lit 0) ec65329_4070_1_265 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_142) (cse_144 ec65329_4070_1_71 cse_54 cse_128 cse_145) (ec65329_4070_1_146 cse_54 ec65329_4070_1_203 cse_286))) (cse_152 ec65329_4070_1_463 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_142 cse_96 cse_84 ec65329_4070_1_357 ec65329_4070_1_223 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_142 cse_26 cse_54 ec65329_4070_1_246 ec65329_4070_1_271 (cse_146 ec65329_4070_1_41 cse_26 cse_95 cse_213) (cse_146 ec65329_4070_1_71 cse_54 cse_128 cse_145)) (cse_144 ec65329_4070_1_1 cse_84 ec65329_4070_1_191 cse_277) cse_294))))))) (cse_123 ec65329_4070_1_218 Bool.true (nat_lit 81) (cse_125 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4070_1_63
    (nat_lit 0) ec65329_4070_1_172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_110) cse_220 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)))))))))) (cse_266 ec65329_4070_1_835 ec65329_4070_1_863 Bool.false Bool.true (cse_271 ec65329_4070_1_834 Bool.false (nat_lit 1638399) (cse_270 cse_34 cse_49 ec65329_4070_1_617 ec65329_4070_1_776 (cse_263 ec65329_4070_1_326 cse_34 cse_183 cse_309) (cse_265 cse_6 cse_10 ec65329_4070_1_624 ec65329_4070_1_628 (cse_262 ec65329_4070_1_335 cse_6 cse_188 cse_304) (cse_262 ec65329_4070_1_349 cse_10 cse_208 cse_298)) cse_127)) (cse_266 ec65329_4070_1_626 ec65329_4070_1_826 Bool.true Bool.false (cse_271 ec65329_4070_1_611 Bool.true (nat_lit 1638374) (cse_275 cse_0 (nat_lit 0) ec65329_4070_1_603 cse_274 cse_322 cse_3)) (cse_271 ec65329_4070_1_825 Bool.false (nat_lit 1638399) (cse_270 cse_84 cse_50 ec65329_4070_1_637 ec65329_4070_1_739 (cse_263 ec65329_4070_1_355 cse_84 cse_214 cse_289) (cse_265 cse_34 ec65329_4070_1_296 ec65329_4070_1_616 ec65329_4070_1_489 (cse_262 ec65329_4070_1_326 cse_34 cse_183 cse_309) (cse_264 ec65329_4070_1_288 ec65329_4070_1_480 (nat_lit 1) (cse_262 ec65329_4070_1_132 ec65329_4070_1_288 cse_58 cse_352))) (ec65329_4070_1_45_s845 (nat_lit 1) cse_64 cse_19 cse_292 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 2781336348) ec65329_4070_1_416 cse_223 (Nat.add ec65329_4070_1_912 ec65329_4070_1_917) cse_64 cse_33 ec65329_4070_1_633 (Nat.mul (nat_lit 2) ec65329_4070_1_615) cse_327
    (cse_247 cse_19 ec65329_4070_1_615 (nat_lit 2) (cse_233 ec65329_4070_1_300 cse_19 cse_151 cse_332)) (nat_lit 127) ((by decide +kernel)) Bool.true (cse_237 ec65329_4070_1_912 ec65329_4070_1_917 Bool.true Bool.true (cse_237 ec65329_4070_1_893 ec65329_4070_1_905 Bool.true Bool.false (cse_237 ec65329_4070_1_809 ec65329_4070_1_872 Bool.true Bool.true (cse_237 ec65329_4070_1_749 ec65329_4070_1_485 Bool.false Bool.true (cse_254 ec65329_4070_1_745 Bool.false (nat_lit 262141) (cse_243 ec65329_4070_1_303 ec65329_4070_1_59 ec65329_4070_1_525 ec65329_4070_1_597 (cse_247 ec65329_4070_1_288 ec65329_4070_1_504 (nat_lit 594) cse_356) (cse_251 ec65329_4070_1_29 ec65329_4070_1_596 (nat_lit 256) (cse_230 ec65329_4070_1_279 ec65329_4070_1_29 cse_132 cse_338)) ec65329_4070_1_205_s845)) (cse_254 ec65329_4070_1_456 Bool.true (nat_lit 19528554) (cse_256 ec65329_4070_1_63 (nat_lit 0) ec65329_4070_1_443 cse_238 cse_375 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))) (cse_237 ec65329_4070_1_498 ec65329_4070_1_857 Bool.false Bool.true (cse_254 ec65329_4070_1_471 Bool.false (nat_lit 8388607) (cse_252 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4070_1_86 (nat_lit 0) ec65329_4070_1_457 cse_238 (cse_230 ec65329_4070_1_8 ec65329_4070_1_86 ec65329_4070_1_193 cse_367) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.false))) (cse_237 ec65329_4070_1_701 ec65329_4070_1_786 Bool.true Bool.false (cse_254 ec65329_4070_1_695 Bool.true (nat_lit 2228206) (cse_250 ec65329_4070_1_107 ec65329_4070_1_302 ec65329_4070_1_460 ec65329_4070_1_527
    (cse_247 ec65329_4070_1_63 ec65329_4070_1_440 (nat_lit 69) (cse_233 (nat_lit 1) ec65329_4070_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2781336348)) cse_370)) (cse_251 ec65329_4070_1_288 ec65329_4070_1_506 (nat_lit 100) (cse_230 ec65329_4070_1_118 ec65329_4070_1_288 cse_56 cse_354)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s845.1)) (cse_254 ec65329_4070_1_780 Bool.false (nat_lit 255) (cse_252 cse_9 cse_12 ec65329_4070_1_647 ec65329_4070_1_601 (cse_233 ec65329_4070_1_343 cse_9 cse_182 cse_307) (cse_230 ec65329_4070_1_290 cse_12 cse_139 cse_335) cse_35))))) (cse_237 ec65329_4070_1_867 ec65329_4070_1_886 Bool.false Bool.false (cse_237 ec65329_4070_1_772 ec65329_4070_1_783 Bool.false Bool.false (cse_254 ec65329_4070_1_767 Bool.false (nat_lit 255) (cse_236 cse_12 cse_19 ec65329_4070_1_606 ec65329_4070_1_612 (cse_233 ec65329_4070_1_290 cse_12 cse_139 cse_335) (cse_230 ec65329_4070_1_300 cse_19 cse_151 cse_332) cse_18)) (cse_254 ec65329_4070_1_777 Bool.false (nat_lit 255) (cse_252 cse_64 cse_87 ec65329_4070_1_632 ec65329_4070_1_621 (cse_233 ec65329_4070_1_327 cse_64 cse_168 cse_320) (cse_230 ec65329_4070_1_313 cse_87 cse_156 cse_326) cse_79))) (cse_237 ec65329_4070_1_703 ec65329_4070_1_870 Bool.false Bool.false (cse_254 ec65329_4070_1_696 Bool.false (nat_lit 8388607) (cse_252 cse_16 cse_14 ec65329_4070_1_503 ec65329_4070_1_481 (cse_247 cse_2 ec65329_4070_1_496 (nat_lit 4) (cse_233 ec65329_4070_1_73 cse_2 cse_47 cse_357)) (cse_230 ec65329_4070_1_42 cse_14 ec65329_4070_1_308 cse_363) cse_38))
    (cse_237 ec65329_4070_1_734 ec65329_4070_1_815 Bool.false Bool.false (cse_254 ec65329_4070_1_726 Bool.false (nat_lit 33554175) (cse_252 ec65329_4070_1_28 ec65329_4070_1_294 ec65329_4070_1_555 ec65329_4070_1_519 (cse_233 ec65329_4070_1_207 ec65329_4070_1_28 cse_102 cse_348) (cse_230 ec65329_4070_1_178 ec65329_4070_1_294 cse_66 cse_351) ec65329_4070_1_319_s845)) (cse_254 ec65329_4070_1_812 Bool.false (nat_lit 33554175) (cse_252 ec65329_4070_1_162 ec65329_4070_1_28 ec65329_4070_1_747 ec65329_4070_1_542 (cse_235 ec65329_4070_1_64 ec65329_4070_1_31 ec65329_4070_1_584 ec65329_4070_1_581 (cse_247 ec65329_4070_1_30 ec65329_4070_1_571 (nat_lit 2) (cse_233 ec65329_4070_1_253 ec65329_4070_1_30 cse_116 cse_344)) (cse_233 ec65329_4070_1_263 ec65329_4070_1_31 cse_129 cse_343)) (cse_230 ec65329_4070_1_207 ec65329_4070_1_28 cse_102 cse_348) ec65329_4070_1_204_s845)))))) (cse_237 ec65329_4070_1_902 ec65329_4070_1_911 Bool.true Bool.true (cse_237 ec65329_4070_1_852 ec65329_4070_1_883 Bool.false Bool.true (cse_237 ec65329_4070_1_735 ec65329_4070_1_761 Bool.false Bool.false (cse_254 ec65329_4070_1_721 Bool.false (nat_lit 67108351) (cse_252 ec65329_4070_1_288 ec65329_4070_1_30 ec65329_4070_1_504 ec65329_4070_1_576 cse_356 (cse_230 ec65329_4070_1_253 ec65329_4070_1_30 cse_116 cse_344) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.false))) (cse_254 ec65329_4070_1_755 Bool.false (nat_lit 33554175) (cse_252 ec65329_4070_1_54 ec65329_4070_1_31 ec65329_4070_1_607 ec65329_4070_1_578
    (cse_247 ec65329_4070_1_29 ec65329_4070_1_595 (nat_lit 2) (cse_233 ec65329_4070_1_279 ec65329_4070_1_29 cse_132 cse_338)) (cse_230 ec65329_4070_1_263 ec65329_4070_1_31 cse_129 cse_343) ec65329_4070_1_87))) (cse_237 ec65329_4070_1_716 ec65329_4070_1_865 Bool.false Bool.true (cse_254 ec65329_4070_1_708 Bool.false (nat_lit 33554175) (cse_243 ec65329_4070_1_294 cse_2 ec65329_4070_1_523 ec65329_4070_1_490 (cse_233 ec65329_4070_1_178 ec65329_4070_1_294 cse_66 cse_351) cse_365 cse_170)) (cse_237 ec65329_4070_1_787 ec65329_4070_1_764 Bool.true Bool.false (cse_254 ec65329_4070_1_781 Bool.true (nat_lit 255) (cse_250 cse_87 cse_25 ec65329_4070_1_620 ec65329_4070_1_638 (cse_233 ec65329_4070_1_313 cse_87 cse_156 cse_326) (cse_230 ec65329_4070_1_334 cse_25 cse_175 cse_311) cse_1)) (cse_254 ec65329_4070_1_758 Bool.false (nat_lit 255) (cse_243 cse_7 cse_2 ec65329_4070_1_654 ec65329_4070_1_490 (cse_233 ec65329_4070_1_359 cse_7 cse_185 cse_302) cse_365 cse_126))))) (cse_237 ec65329_4070_1_903 ec65329_4070_1_891 Bool.true Bool.true (cse_237 ec65329_4070_1_849 ec65329_4070_1_889 Bool.false Bool.true (cse_254 ec65329_4070_1_845 Bool.false (nat_lit 255) (cse_236 cse_25 cse_42 ec65329_4070_1_634 ec65329_4070_1_794 (cse_233 ec65329_4070_1_334 cse_25 cse_175 cse_311) (cse_253 cse_9 cse_7 ec65329_4070_1_644 ec65329_4070_1_649 (cse_230 ec65329_4070_1_343 cse_9 cse_182 cse_307) (cse_230 ec65329_4070_1_359 cse_7 cse_185 cse_302)) cse_2_1)) (cse_237 ec65329_4070_1_831 ec65329_4070_1_840 Bool.true Bool.false
    (cse_254 ec65329_4070_1_828 Bool.true (nat_lit 127) (cse_250 cse_93 cse_85 ec65329_4070_1_667 ec65329_4070_1_741 (cse_247 cse_84 ec65329_4070_1_662 (nat_lit 65536) (cse_233 ec65329_4070_1_378 cse_84 cse_210 cse_287)) (cse_253 cse_64 ec65329_4070_1_101 ec65329_4070_1_633 ec65329_4070_1_448 cse_327 (cse_251 ec65329_4070_1_63 ec65329_4070_1_443 (nat_lit 1048576) cse_375)) cse_293)) (cse_254 ec65329_4070_1_838 Bool.false (nat_lit 8388607) (cse_252 cse_46 cse_26 ec65329_4070_1_757 ec65329_4070_1_664 (cse_235 cse_14 cse_0 ec65329_4070_1_477 ec65329_4070_1_657 (cse_233 ec65329_4070_1_42 cse_14 ec65329_4070_1_308 cse_363) (cse_233 ec65329_4070_1_366 cse_0 cse_194 cse_297)) (cse_230 ec65329_4070_1_385 cse_26 cse_215 cse_280) cse_158)))) (cse_237 ec65329_4070_1_861 ec65329_4070_1_842 Bool.false Bool.true (cse_254 ec65329_4070_1_855 Bool.false (nat_lit 8388607) (cse_252 cse_96 cse_84 ec65329_4070_1_805 ec65329_4070_1_659 (cse_235 cse_26 cse_54 ec65329_4070_1_666 ec65329_4070_1_672 (cse_233 ec65329_4070_1_385 cse_26 cse_215 cse_280) (cse_233 ec65329_4070_1_398 cse_54 cse_219 cse_227)) (cse_230 ec65329_4070_1_378 cse_84 cse_210 cse_287) cse_294)) (cse_237 ec65329_4070_1_771 ec65329_4070_1_670 Bool.false Bool.true (cse_254 ec65329_4070_1_766 Bool.false (nat_lit 8388607) (cse_243 ec65329_4070_1_86 cse_54 ec65329_4070_1_459 ec65329_4070_1_673 (cse_233 ec65329_4070_1_8 ec65329_4070_1_86 ec65329_4070_1_193 cse_367) (cse_230 ec65329_4070_1_398 cse_54 cse_219 cse_227) cse_286)) (cse_254 ec65329_4070_1_660 Bool.true
    (nat_lit 8388607) (cse_256 cse_0 (nat_lit 0) ec65329_4070_1_656 cse_238 (cse_230 ec65329_4070_1_366 cse_0 cse_194 cse_297) cse_3)))))))))))))))))))) (cse_198 ec65329_4070_1_800 Bool.true (nat_lit 1599) (cse_202 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_10) (cse_8 ec65329_4070_1_90) ec65329_4070_1_608 ec65329_4070_1_686 (cse_195 cse_10 ec65329_4070_1_591 (nat_lit 4) (cse_190 ec65329_4070_1_320 cse_10 cse_161 cse_285)) (cse_203 cse_0 ec65329_4070_1_90 ec65329_4070_1_556 ec65329_4070_1_384 cse_301 (cse_201 ec65329_4070_1_63 ec65329_4070_1_374 (nat_lit 8) cse_331)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_growth_s845 Bool.false cse_0).1 cse_51)))))))) ((by decide +kernel))))
  · let M := s * (s * m) + s
    change 1024 * (s : ℝ) ^ 2 * M * (64 * j * (M * U)) ≤
      k ^ 100 * ((d : ℝ) ^ u * (1 + normalizedLogDiscriminant L))
    exact (by rename_i ec_h0 ec_h1; exact (let cse_0 := ec65329_4298_1_99 X ec65329_4298_1_26;
let cse_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true k;
let cse_2 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true X;
let cse_3 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s845 Bool.true k;
let cse_4 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul_s845 s m;
let cse_5 := ec65329_4298_1_56 (ec65329_4298_1_8 s);
let cse_6 := ec65329_4298_1_99 k ec65329_4298_1_25;
let cse_7 := ec65329_4298_1_99 k ec65329_4298_1_21;
let cse_8 := ec65329_4298_1_99 k ec65329_4298_1_23;
let cse_9 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 (ec65329_4298_1_8 s);
let cse_10 := @OAI.NumberTheory.Vojta.normalizedLogDiscriminant L ec_h0 ec_h1;
let cse_11 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec65329_4298_1_8 s);
let cse_12 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec65329_4298_1_8 j);
let cse_13 := cse_5 ec65329_4298_1_38;
let cse_14 := ec65329_4298_1_56 ec65329_4298_1_123 (ec65329_4298_1_8 j);
let cse_15 := ec65329_4298_1_99 (ec65329_4298_1_8 s) ec65329_4298_1_21;
let cse_16 := ec65329_4298_1_62 X OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 hX;
let cse_17 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true (ec65329_4298_1_8 s);
let cse_18 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec65329_4298_1_8 m);
let cse_19 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_0;
let cse_20 := cse_5 (ec65329_4298_1_8 m);
let cse_21 := ec65329_4298_1_56 cse_6 X;
let cse_22 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_6;
let cse_23 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_7;
let cse_24 := ec65329_4298_1_56 cse_7 X;
let cse_25 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_8;
let cse_26 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_11;
let cse_27 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_14;
let cse_28 := cse_17 (ec65329_4298_1_8 m);
let cse_29 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true cse_6 X;
let cse_30 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1024) cse_15;
let cse_31 := ec65329_4298_1_56 ec65329_4298_1_118 cse_15;
let cse_32 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_15;
let cse_33 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 cse_31;
let cse_34 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_21;
let cse_35 := ec65329_4298_1_83 (ec65329_4298_1_8 j) ec65329_4298_1_160_s845 (ec65329_4298_1_34 j hj);
let cse_36 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_24;
let cse_37 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_20;
let cse_38 := ec65329_4298_1_56 cse_31;
let cse_39 := ec65329_4298_1_7 cse_15 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4100));
let cse_40 := (cse_3 ec65329_4298_1_23 ((by decide +kernel))).2;
let cse_41 := ec65329_4298_1_83 (ec65329_4298_1_8 m) ec65329_4298_1_160_s845 (ec65329_4298_1_34 m hm.1);
let cse_42 := (cse_3 ec65329_4298_1_25 ((by decide +kernel))).2;
let cse_43 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s845 Bool.true X ec65329_4298_1_26 ((by decide +kernel))).2;
let cse_44 := cse_5 cse_20;
let cse_45 := @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) s;
let cse_46 := cse_38 ec65329_4298_1_38;
let cse_47 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_31;
let cse_48 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s845 Bool.true (ec65329_4298_1_8 s) ec65329_4298_1_21 ((by decide +kernel))).2;
let cse_49 := cse_45 m;
let cse_50 := cse_17 cse_20;
let cse_51 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_s845 ec65329_4298_1_123 (ec65329_4298_1_8 j) Bool.false (nat_lit 64) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 64));
let cse_52 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) (nat_lit 1) cse_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260));
let cse_53 := ec65329_4298_1_8 cse_49;
let cse_54 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_44;
let cse_55 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_s845 ec65329_4298_1_118 cse_15 Bool.false (nat_lit 1024) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 1024));
let cse_56 := @HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec65329_4298_1_8 d) u;
let cse_57 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) (nat_lit 1) cse_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 937936));
let cse_58 := @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec65329_4298_1_38 cse_10;
let cse_59 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_56;
let cse_60 := cse_5 cse_53;
let cse_61 := OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec65329_4298_1_8 j) k cse_35 hjk;
let cse_62 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_60;
let cse_63 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 260) ec65329_4298_1_0 (ec65329_4298_1_8 j) cse_52;
let cse_64 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_58;
let cse_65 := ec65329_4298_1_30 cse_31 cse_39;
let cse_66 := ec65329_4298_1_29 cse_58 ec65329_4298_1_97;
let cse_67 := ec65329_4298_1_44_s845 cse_65;
let cse_68 := ec65329_4298_1_57 cse_65;
let cse_69 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_60;
let cse_70 := ec65329_4298_1_48 cse_65;
let cse_71 := ec65329_4298_1_53 cse_65;
let cse_72 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_4 ec65329_4298_1_38 cse_57;
let cse_73 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 260) ec65329_4298_1_28 cse_63;
let cse_74 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 260) ec65329_4298_1_28 cse_63;
let cse_75 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 260) ec65329_4298_1_28 cse_63;
let cse_76 := cse_45 cse_49;
let cse_77 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 260) ec65329_4298_1_28 cse_63;
let cse_78 := ec65329_4298_1_8 cse_76;
let cse_79 := ec65329_4298_1_56 cse_21 cse_58;
let cse_80 := ec65329_4298_1_52 cse_10 cse_66;
let cse_81 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add_s845 cse_76 s;
let cse_82 := OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4298_1_59 (ec65329_4298_1_8 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec65329_4298_1_59 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_s845 ec65329_4298_1_59 ec65329_4298_1_38 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 ec65329_4298_1_20))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_s845 ec65329_4298_1_20 s hs).1;
let cse_83 := ec65329_4298_1_81 cse_80;
let cse_84 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_79;
let cse_85 := ec65329_4298_1_73 cse_80;
let cse_86 := ec65329_4298_1_72_s845 cse_80;
let cse_87 := ec65329_4298_1_74 cse_80;
let cse_88 := ec65329_4298_1_68 cse_80;
let cse_89 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_78 (ec65329_4298_1_8 s);
let cse_90 := ec65329_4298_1_6 cse_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12));
let cse_91 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_87;
let cse_92 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_87;
let cse_93 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) cse_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20));
let cse_94 := ec65329_4298_1_29 (ec65329_4298_1_8 s) cse_90;
let cse_95 := ec65329_4298_1_56 cse_56 cse_58;
let cse_96 := @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) cse_76 s;
let cse_97 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 cse_31 cse_15 Bool.false (nat_lit 1024) (nat_lit 0) cse_55;
let cse_98 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true cse_56 cse_58;
let cse_99 := ec65329_4298_1_8 cse_96;
let cse_100 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_95;
let cse_101 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 cse_96).1;
let cse_102 := OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single_s845 cse_99;
let cse_103 := ec65329_4298_1_56 cse_99;
let cse_104 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true cse_99;
let cse_105 := ec65329_4298_1_56 cse_8 cse_95;
let cse_106 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_99;
let cse_107 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec65329_4298_1_9 (ec65329_4298_1_8 s) cse_93;
let cse_108 := cse_103 ec65329_4298_1_38;
let cse_109 := cse_48.1 cse_82;
let cse_110 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true cse_8 cse_95;
let cse_111 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_105;
let cse_112 := cse_103 cse_15;
let cse_113 := cse_110.2.2.2.2;
let cse_114 := cse_38 cse_99;
let cse_115 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1024) cse_112;
let cse_116 := cse_28.1 cse_82 cse_41;
let cse_117 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_33 cse_69 cse_72;
let cse_118 := cse_38 cse_108;
let cse_119 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_114;
let cse_120 := ec65329_4298_1_7 cse_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4100));
let cse_121 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true cse_31 cse_99).2.2.2.2;
let cse_122 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_54 ec65329_4298_1_126 cse_117;
let cse_123 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec65329_4298_1_22 cse_60 cse_107;
let cse_124 := ec65329_4298_1_51 cse_65 ec65329_4298_1_3 cse_31 cse_39 cse_68;
let cse_125 := cse_103 cse_79;
let cse_126 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_63 cse_22 cse_122;
let cse_127 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 260) ec65329_4298_1_28 cse_63 ec65329_4298_1_0 (ec65329_4298_1_8 j) cse_52 cse_75;
let cse_128 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_125;
let cse_129 := (cse_104 cse_79).2.2.2.2.2;
let cse_130 := ec65329_4298_1_56 cse_14 cse_125;
let cse_131 := ec65329_4298_1_52 cse_99 cse_94;
let cse_132 := ec65329_4298_1_73 cse_131;
let cse_133 := ec65329_4298_1_81 cse_131;
let cse_134 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_130;
let cse_135 := ec65329_4298_1_74 cse_131;
let cse_136 := ec65329_4298_1_72_s845 cse_131;
let cse_137 := ec65329_4298_1_68 cse_131;
let cse_138 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_135;
let cse_139 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_135;
let cse_140 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true cse_14 cse_125).2.2.2.2.2;
let cse_141 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_89 cse_37 cse_126;
let cse_142 := cse_88 ec65329_4298_1_27 cse_10 cse_66 cse_83;
let cse_143 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_105 cse_18 cse_141;
let cse_144 := ec65329_4298_1_30 cse_112 cse_120;
let cse_145 := ec65329_4298_1_53 cse_144;
let cse_146 := ec65329_4298_1_44_s845 cse_144;
let cse_147 := ec65329_4298_1_57 cse_144;
let cse_148 := ec65329_4298_1_48 cse_144;
let cse_149 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec65329_4298_1_50 cse_99 cse_123;
let cse_150 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec65329_4298_1_66 cse_149;
let cse_151 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_113 cse_54 cse_143;
let cse_152 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 20) ec65329_4298_1_66 cse_149;
let cse_153 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 20) ec65329_4298_1_66 cse_149;
let cse_154 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 20) ec65329_4298_1_66 cse_149;
let cse_155 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 20) ec65329_4298_1_66 cse_149;
let cse_156 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_150;
let cse_157 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_150;
let cse_158 := ec65329_4298_1_56 cse_114 cse_130;
let cse_159 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_114 cse_36 cse_151;
let cse_160 := OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true cse_158;
let cse_161 := (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true cse_114 cse_130).2.2.2.2.2;
let cse_162 := cse_88 ec65329_4298_1_11 cse_58 ec65329_4298_1_97 cse_142;
let cse_163 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_119 cse_23 cse_159;
let cse_164 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_124 cse_2 cse_163;
let cse_165 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_129 cse_19 cse_164;
let cse_166 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_131 cse_59 cse_165;
let cse_167 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_134 ec65329_4298_1_125 cse_166;
let cse_168 := cse_137 ec65329_4298_1_27 cse_99 cse_94 cse_133;
let cse_169 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_135 cse_111 cse_167;
let cse_170 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_137 cse_25 cse_169;
let cse_171 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_138 ec65329_4298_1_14 cse_170;
let cse_172 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_141 cse_100 cse_171;
let cse_173 := ec65329_4298_1_51 cse_144 ec65329_4298_1_3 cse_112 cse_120 cse_147;
let cse_174 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_143 ec65329_4298_1_16 cse_172;
let cse_175 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_144 ec65329_4298_1_19 cse_174;
let cse_176 := cse_152 ec65329_4298_1_50 cse_99 cse_123 cse_153;
let cse_177 := cse_137 ec65329_4298_1_11 (ec65329_4298_1_8 s) cse_90 cse_168;
let cse_178 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_145 cse_160 cse_175;
let cse_179 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_150 cse_119 cse_178;
let cse_180 := cse_154 ec65329_4298_1_22 cse_60 cse_107 cse_176;
let cse_181 := cse_152 ec65329_4298_1_22 cse_60 cse_107 cse_176;
let cse_182 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_152 cse_134 cse_179;
let cse_183 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_153 cse_1 cse_182;
let cse_184 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_154 cse_64 cse_183;
let cse_185 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_156 cse_47 cse_184;
let cse_186 := cse_152 ec65329_4298_1_9 (ec65329_4298_1_8 s) cse_93 cse_181;
let cse_187 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_158 cse_106 cse_185;
let cse_188 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_159 cse_27 cse_187;
let cse_189 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_162 cse_128 cse_188;
let cse_190 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_163 cse_32 cse_189;
let cse_191 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_164 ec65329_4298_1_17 cse_190;
let cse_192 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_165 cse_84 cse_191;
let cse_193 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_166 cse_12 cse_192;
let cse_194 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_167 ec65329_4298_1_18 cse_193;
let cse_195 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_168 cse_11 cse_194;
let cse_196 := @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 937936) ec65329_4298_1_169 ec65329_4298_1_15 cse_195;
let cse_197 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 937936) ec65329_4298_1_170 cse_196;
let cse_198 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 937936) ec65329_4298_1_170 cse_196;
let cse_199 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 937936) ec65329_4298_1_170 cse_196;
let cse_200 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 937936) ec65329_4298_1_170 cse_196;
let cse_201 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 937936) ec65329_4298_1_170 cse_196;
let cse_202 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_198;
let cse_203 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_198;
let cse_204 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_198;
let cse_205 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s845 cse_198;
let cse_206 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_198;
let cse_207 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_198;
let cse_208 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_198;
let cse_209 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s845 cse_198;
let cse_210 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_198;
let cse_211 := OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_198;
let cse_212 := cse_205 ec65329_4298_1_15 ec65329_4298_1_257;
let cse_213 := cse_207 cse_11;
let cse_214 := cse_205 cse_1 ec65329_4298_1_228;
let cse_215 := cse_98.1 ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.rpow_rules_s845 Bool.true (ec65329_4298_1_8 d) u).2.1 (ec65329_4298_1_62 (ec65329_4298_1_8 d) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845 hd)) (ec65329_4298_1_70_s845 cse_80 (ec65329_4298_1_98 ec65329_4298_1_157) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_58 (nat_lit 0) ec65329_4298_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_87) (cse_86 ec65329_4298_1_11 cse_58 ec65329_4298_1_97 cse_142) (nat_lit 0) ((by decide +kernel)) (cse_91 ec65329_4298_1_96 ec65329_4298_1_157 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_87 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4298_1_38 (nat_lit 0) ec65329_4298_1_67 cse_92 (cse_85 (nat_lit 1) ec65329_4298_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_162) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845) (cse_91 ec65329_4298_1_111 ec65329_4298_1_139 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_87 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_10 (nat_lit 0) ec65329_4298_1_107 cse_92 (cse_85 ec65329_4298_1_27 cse_10 cse_66 cse_83) hδ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_87 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec65329_4298_1_38 cse_10) cse_58 ec65329_4298_1_128 ec65329_4298_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_87 ec65329_4298_1_38 cse_10 ec65329_4298_1_75 ec65329_4298_1_102 (cse_86 (nat_lit 1) ec65329_4298_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_162) (cse_86 ec65329_4298_1_27 cse_10 cse_66 cse_83)) (cse_85 ec65329_4298_1_11 cse_58 ec65329_4298_1_97 cse_142) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_s845 ec65329_4298_1_38 cse_10)))));
let cse_216 := cse_110.1 (cse_40.1 cse_61) cse_215;
let cse_217 := cse_199 ec65329_4298_1_169 ec65329_4298_1_15 cse_195 cse_197;
let cse_218 := cse_201 ec65329_4298_1_169 ec65329_4298_1_15 cse_195 cse_197;
let cse_219 := ec65329_4298_1_70_s845 cse_131 (ec65329_4298_1_98 ec65329_4298_1_155) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_99 (nat_lit 0) ec65329_4298_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_135) (cse_136 ec65329_4298_1_27 cse_99 cse_94 cse_133) (nat_lit 0) ((by decide +kernel)) (cse_138 ec65329_4298_1_96 ec65329_4298_1_155 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_135 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_78 (nat_lit 0) ec65329_4298_1_67 cse_139 (cse_132 (nat_lit 1) cse_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_177) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 cse_76).1) (cse_138 ec65329_4298_1_106 ec65329_4298_1_140 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_135 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec65329_4298_1_8 s) (nat_lit 0) ec65329_4298_1_88 cse_139 (cse_132 ec65329_4298_1_11 (ec65329_4298_1_8 s) cse_90 cse_168) cse_82) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_135 cse_89 cse_99 ec65329_4298_1_127 ec65329_4298_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s845 cse_135 cse_78 (ec65329_4298_1_8 s) ec65329_4298_1_75 ec65329_4298_1_86 (cse_136 (nat_lit 1) cse_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) cse_177) (cse_136 ec65329_4298_1_11 (ec65329_4298_1_8 s) cse_90 cse_168)) (cse_132 ec65329_4298_1_27 cse_99 cse_94 cse_133) cse_81)));
let cse_220 := cse_201 ec65329_4298_1_168 cse_11 cse_194 cse_218;
let cse_221 := cse_199 ec65329_4298_1_168 cse_11 cse_194 cse_218;
let cse_222 := cse_201 ec65329_4298_1_167 ec65329_4298_1_18 cse_193 cse_220;
let cse_223 := cse_201 ec65329_4298_1_166 cse_12 cse_192 cse_222;
let cse_224 := cse_201 ec65329_4298_1_165 cse_84 cse_191 cse_223;
let cse_225 := cse_201 ec65329_4298_1_164 ec65329_4298_1_17 cse_190 cse_224;
let cse_226 := cse_201 ec65329_4298_1_163 cse_32 cse_189 cse_225;
let cse_227 := cse_201 ec65329_4298_1_162 cse_128 cse_188 cse_226;
let cse_228 := cse_201 ec65329_4298_1_159 cse_27 cse_187 cse_227;
let cse_229 := cse_199 ec65329_4298_1_158 cse_106 cse_185 cse_228;
let cse_230 := cse_201 ec65329_4298_1_158 cse_106 cse_185 cse_228;
let cse_231 := cse_201 ec65329_4298_1_156 cse_47 cse_184 cse_230;
let cse_232 := cse_201 ec65329_4298_1_154 cse_64 cse_183 cse_231;
let cse_233 := cse_201 ec65329_4298_1_153 cse_1 cse_182 cse_232;
let cse_234 := cse_199 ec65329_4298_1_153 cse_1 cse_182 cse_232;
let cse_235 := cse_201 ec65329_4298_1_152 cse_134 cse_179 cse_233;
let cse_236 := cse_201 ec65329_4298_1_150 cse_119 cse_178 cse_235;
let cse_237 := cse_201 ec65329_4298_1_145 cse_160 cse_175 cse_236;
let cse_238 := cse_201 ec65329_4298_1_144 ec65329_4298_1_19 cse_174 cse_237;
let cse_239 := cse_201 ec65329_4298_1_143 ec65329_4298_1_16 cse_172 cse_238;
let cse_240 := cse_201 ec65329_4298_1_141 cse_100 cse_171 cse_239;
let cse_241 := cse_201 ec65329_4298_1_138 ec65329_4298_1_14 cse_170 cse_240;
let cse_242 := cse_201 ec65329_4298_1_137 cse_25 cse_169 cse_241;
let cse_243 := cse_201 ec65329_4298_1_135 cse_111 cse_167 cse_242;
let cse_244 := cse_201 ec65329_4298_1_134 ec65329_4298_1_125 cse_166 cse_243;
let cse_245 := cse_201 ec65329_4298_1_131 cse_59 cse_165 cse_244;
let cse_246 := cse_201 ec65329_4298_1_129 cse_19 cse_164 cse_245;
let cse_247 := cse_201 ec65329_4298_1_124 cse_2 cse_163 cse_246;
let cse_248 := cse_199 ec65329_4298_1_124 cse_2 cse_163 cse_246;
let cse_249 := cse_201 ec65329_4298_1_119 cse_23 cse_159 cse_247;
let cse_250 := cse_201 ec65329_4298_1_114 cse_36 cse_151 cse_249;
let cse_251 := cse_201 ec65329_4298_1_113 cse_54 cse_143 cse_250;
let cse_252 := cse_201 ec65329_4298_1_105 cse_18 cse_141 cse_251;
let cse_253 := cse_201 ec65329_4298_1_89 cse_37 cse_126 cse_252;
let cse_254 := cse_201 ec65329_4298_1_63 cse_22 cse_122 cse_253;
let cse_255 := cse_201 ec65329_4298_1_54 ec65329_4298_1_126 cse_117 cse_254;
let cse_256 := cse_199 ec65329_4298_1_54 ec65329_4298_1_126 cse_117 cse_254;
let cse_257 := cse_200 ec65329_4298_1_54 ec65329_4298_1_126 cse_117 cse_254;
let cse_258 := cse_201 ec65329_4298_1_33 cse_69 cse_72 cse_255;
let cse_259 := cse_201 ec65329_4298_1_4 ec65329_4298_1_38 cse_57 cse_258;
@Classical.byContradiction (@LE.le Real Real.instLE cse_158 cse_105) fun (h : Not (@LE.le Real Real.instLE cse_158 cse_105)) ↦
  let cse_0_1 := OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s845 cse_158 cse_105 h;
  let cse_1_1 := OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_105 cse_158 (cse_113.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules k ec65329_4298_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 50))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_95 cse_215)) cse_0_1;
  let cse_2_1 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s845 cse_130 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_130 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_158 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (cse_161.1 (cse_121.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 4100) ec65329_4298_1_31 cse_65 (Nat.add ec65329_4298_1_101 ec65329_4298_1_120) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_31 (nat_lit 0) ec65329_4298_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_70) (cse_67 ec65329_4298_1_3 cse_31 cse_39 cse_68) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_70 ec65329_4298_1_101 ec65329_4298_1_120 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_70 ec65329_4298_1_64 Bool.false (nat_lit 1023) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_70 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_15 (nat_lit 0) ec65329_4298_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_70) (cse_71 (nat_lit 1) cse_15 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4100)) cse_124) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec65329_4298_1_8 s) ec65329_4298_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_70 cse_30 cse_31 ec65329_4298_1_76 ec65329_4298_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_70 cse_15 ec65329_4298_1_55 (nat_lit 1024) (cse_67 (nat_lit 1) cse_15 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4100)) cse_124)) (cse_71 ec65329_4298_1_3 cse_31 cse_39 cse_68) cse_97))) cse_101)) cse_1_1);
  let cse_3_1 := OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s845 cse_125 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s845 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_125 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_130 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (cse_140.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 260) ec65329_4298_1_28 cse_63 (Nat.add ec65329_4298_1_109 ec65329_4298_1_121) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_14 (nat_lit 0) (ec65329_4298_1_41 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_77) (cse_74 (nat_lit 1) cse_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) cse_127) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_77 ec65329_4298_1_109 ec65329_4298_1_121 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_77 ec65329_4298_1_94 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_77 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec65329_4298_1_8 j) (nat_lit 0) ec65329_4298_1_71 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_77) (cse_73 ec65329_4298_1_0 (ec65329_4298_1_8 j) cse_52 cse_75) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 j).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_77 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec65329_4298_1_8 j)) cse_14 ec65329_4298_1_91 ec65329_4298_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_77 (ec65329_4298_1_8 j) ec65329_4298_1_79 (nat_lit 64) (cse_74 ec65329_4298_1_0 (ec65329_4298_1_8 j) cse_52 cse_75)) (cse_73 (nat_lit 1) cse_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 260)) cse_127) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 cse_14 (ec65329_4298_1_8 j) Bool.false (nat_lit 64) (nat_lit 0) cse_51))))) cse_2_1);
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s845 (nat_lit 937936) ec65329_4298_1_170 cse_196 (Nat.add ec65329_4298_1_375 ec65329_4298_1_376) (cse_202 ec65329_4298_1_375 ec65329_4298_1_376 Bool.true Bool.true (cse_202 ec65329_4298_1_370 ec65329_4298_1_372 Bool.true Bool.false (cse_202 ec65329_4298_1_358 ec65329_4298_1_365 Bool.true Bool.false (cse_202 ec65329_4298_1_330 ec65329_4298_1_333 Bool.true Bool.false (cse_202 ec65329_4298_1_307 ec65329_4298_1_182 Bool.false Bool.true (cse_204 ec65329_4298_1_305 Bool.false (nat_lit 767) (cse_206 cse_11 cse_1 ec65329_4298_1_252 ec65329_4298_1_228 (cse_200 ec65329_4298_1_168 cse_11 cse_194 cse_218) cse_234 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true (ec65329_4298_1_8 s) k hsk cse_82))) (cse_204 ec65329_4298_1_177 Bool.true (nat_lit 69945) (cse_208 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4298_1_38 (nat_lit 0) ec65329_4298_1_175 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_198) (cse_199 ec65329_4298_1_4 ec65329_4298_1_38 cse_57 cse_258) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))) (cse_202 ec65329_4298_1_262 ec65329_4298_1_272 Bool.false Bool.false (cse_204 ec65329_4298_1_261 Bool.false (nat_lit 69945) (cse_203 ec65329_4298_1_38 ec65329_4298_1_126 ec65329_4298_1_176 ec65329_4298_1_180 (cse_200 ec65329_4298_1_4 ec65329_4298_1_38 cse_57 cse_258) cse_256 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec65329_4298_1_126 ec65329_4298_1_38 Bool.false
    (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo_s845))) (cse_204 ec65329_4298_1_270 Bool.false (nat_lit 127) (cse_203 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) cse_2) cse_19 ec65329_4298_1_199 ec65329_4298_1_201 (cse_210 cse_2 ec65329_4298_1_198 (nat_lit 3) (cse_200 ec65329_4298_1_124 cse_2 cse_163 cse_246)) (cse_199 ec65329_4298_1_129 cse_19 cse_164 cse_245) cse_43.2.1)))) (cse_202 ec65329_4298_1_349 ec65329_4298_1_353 Bool.false Bool.false (cse_202 ec65329_4298_1_284 ec65329_4298_1_296 Bool.false Bool.false (cse_204 ec65329_4298_1_282 Bool.false (nat_lit 255) (cse_209 cse_23 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) cse_1) ec65329_4298_1_195 ec65329_4298_1_231 (cse_200 ec65329_4298_1_119 cse_23 cse_159 cse_247) (cse_214 (nat_lit 2) cse_234) (cse_3 ec65329_4298_1_21 ((by decide +kernel))).2.2.1)) (cse_204 ec65329_4298_1_291 Bool.false (nat_lit 127) (cse_203 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) cse_1) cse_25 ec65329_4298_1_230 ec65329_4298_1_208 (cse_210 cse_1 ec65329_4298_1_227 (nat_lit 100) (cse_200 ec65329_4298_1_153 cse_1 cse_182 cse_232)) (cse_199 ec65329_4298_1_137 cse_25 cse_169 cse_241) cse_40.2.1))) (cse_202 ec65329_4298_1_312 ec65329_4298_1_315 Bool.false Bool.false (cse_204 ec65329_4298_1_309 Bool.false (nat_lit 127) (cse_209 cse_32 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) cse_11) ec65329_4298_1_242 ec65329_4298_1_255
    (cse_200 ec65329_4298_1_163 cse_32 cse_189 cse_225) (cse_205 cse_11 ec65329_4298_1_253 (nat_lit 2) cse_221) cse_48.2.1)) (cse_204 ec65329_4298_1_313 Bool.false (nat_lit 127) (cse_209 ec65329_4298_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec65329_4298_1_15) ec65329_4298_1_244 ec65329_4298_1_260 (cse_200 ec65329_4298_1_164 ec65329_4298_1_17 cse_190 cse_224) (cse_212 (nat_lit 10) cse_217) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_s845 Bool.true (nat_lit 1024) (nat_lit 10) (nat_lit 2) ((by decide +kernel)))))))) (cse_202 ec65329_4298_1_362 ec65329_4298_1_367 Bool.false Bool.false (cse_202 ec65329_4298_1_351 ec65329_4298_1_339 Bool.false Bool.false (cse_202 ec65329_4298_1_318 ec65329_4298_1_293 Bool.false Bool.false (cse_204 ec65329_4298_1_316 Bool.false (nat_lit 127) (cse_209 ec65329_4298_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec65329_4298_1_15) ec65329_4298_1_250 ec65329_4298_1_258 (cse_200 ec65329_4298_1_167 ec65329_4298_1_18 cse_193 cse_220) (cse_212 (nat_lit 6) cse_217) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_s845 Bool.true (nat_lit 64) (nat_lit 6) (nat_lit 2) ((by decide +kernel))))) (cse_204 ec65329_4298_1_290 Bool.false (nat_lit 19711) (cse_203 ec65329_4298_1_126 ec65329_4298_1_15 ec65329_4298_1_181 ec65329_4298_1_257 cse_257 cse_217 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_s845 Bool.true)))) (cse_202 ec65329_4298_1_279 ec65329_4298_1_265 Bool.false Bool.false
    (cse_204 ec65329_4298_1_277 Bool.false (nat_lit 127) (cse_209 cse_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) cse_1) ec65329_4298_1_185 ec65329_4298_1_229 (cse_200 ec65329_4298_1_63 cse_22 cse_122 cse_253) (cse_214 (nat_lit 4) cse_234) cse_42.2.1)) (cse_204 ec65329_4298_1_264 Bool.false (nat_lit 255) (cse_209 cse_69 cse_54 ec65329_4298_1_179 ec65329_4298_1_192 (cse_200 ec65329_4298_1_33 cse_69 cse_72 cse_255) (cse_199 ec65329_4298_1_113 cse_54 cse_143 cse_250) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_s845 Bool.true cse_60 cse_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_s845 (ec65329_4298_1_8 s) cse_53 cse_20 cse_60 cse_44 cse_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_44) cse_4)))))) (cse_202 ec65329_4298_1_354 ec65329_4298_1_357 Bool.false Bool.false (cse_202 ec65329_4298_1_280 ec65329_4298_1_335 Bool.false Bool.false (cse_204 ec65329_4298_1_278 Bool.false (nat_lit 10879) (cse_203 ec65329_4298_1_14 ec65329_4298_1_125 ec65329_4298_1_211 ec65329_4298_1_204 (cse_200 ec65329_4298_1_138 ec65329_4298_1_14 cse_170 cse_240) (cse_199 ec65329_4298_1_134 ec65329_4298_1_125 cse_166 cse_243) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_s845 Bool.true ec65329_4298_1_116 Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 100))))) (cse_204 ec65329_4298_1_334 Bool.false (nat_lit 10879) (cse_203 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec65329_4298_1_35 ec65329_4298_1_16) ec65329_4298_1_14 ec65329_4298_1_301 ec65329_4298_1_210
    (cse_211 ec65329_4298_1_35 ec65329_4298_1_16 ec65329_4298_1_259 ec65329_4298_1_214 (cse_210 ec65329_4298_1_15 ec65329_4298_1_256 (nat_lit 2) (cse_200 ec65329_4298_1_169 ec65329_4298_1_15 cse_195 cse_197)) (cse_200 ec65329_4298_1_143 ec65329_4298_1_16 cse_172 cse_238)) (cse_199 ec65329_4298_1_138 ec65329_4298_1_14 cse_170 cse_240) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_s845 Bool.true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel)))))) (cse_202 ec65329_4298_1_294 ec65329_4298_1_347 Bool.false Bool.false (cse_204 ec65329_4298_1_289 Bool.false (nat_lit 10879) (cse_203 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec65329_4298_1_19) ec65329_4298_1_16 ec65329_4298_1_218 ec65329_4298_1_215 (cse_210 ec65329_4298_1_19 ec65329_4298_1_216 (nat_lit 2) (cse_200 ec65329_4298_1_144 ec65329_4298_1_19 cse_174 cse_237)) (cse_199 ec65329_4298_1_143 ec65329_4298_1_16 cse_172 cse_238) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_s845 Bool.true (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel))))) (cse_202 ec65329_4298_1_276 ec65329_4298_1_288 Bool.false Bool.false (cse_204 ec65329_4298_1_273 Bool.false (nat_lit 84) (cse_206 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec65329_4298_1_126) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec65329_4298_1_19) ec65329_4298_1_186 ec65329_4298_1_220 (cse_210 ec65329_4298_1_126 ec65329_4298_1_181
    (nat_lit 594) cse_257) (cse_205 ec65329_4298_1_19 ec65329_4298_1_217 (nat_lit 256) (cse_199 ec65329_4298_1_144 ec65329_4298_1_19 cse_174 cse_237)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_s845 Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)) (cse_204 ec65329_4298_1_287 Bool.false (nat_lit 10879) (cse_206 ec65329_4298_1_125 cse_1 ec65329_4298_1_205 ec65329_4298_1_228 (cse_200 ec65329_4298_1_134 ec65329_4298_1_125 cse_166 cse_243) cse_234 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true ec65329_4298_1_116 k hk (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 404) ec65329_4298_1_24 ec65329_4298_1_142 (Nat.add ec65329_4298_1_100 ec65329_4298_1_117) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4298_1_116 (nat_lit 0) (ec65329_4298_1_36 ec65329_4298_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 ec65329_4298_1_147) (ec65329_4298_1_149 ec65329_4298_1_2 ec65329_4298_1_116 ec65329_4298_1_90 ec65329_4298_1_146) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 ec65329_4298_1_147 ec65329_4298_1_100 ec65329_4298_1_117 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 ec65329_4298_1_147 ec65329_4298_1_77 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 ec65329_4298_1_147 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec65329_4298_1_38
    (nat_lit 0) ec65329_4298_1_43 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 ec65329_4298_1_147) (ec65329_4298_1_148 (nat_lit 1) ec65329_4298_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec65329_4298_1_222) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 ec65329_4298_1_147 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec65329_4298_1_38) ec65329_4298_1_116 ec65329_4298_1_78 ec65329_4298_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 ec65329_4298_1_147 ec65329_4298_1_38 ec65329_4298_1_46 (nat_lit 100) (ec65329_4298_1_149 (nat_lit 1) ec65329_4298_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) ec65329_4298_1_222)) (ec65329_4298_1_148 ec65329_4298_1_2 ec65329_4298_1_116 ec65329_4298_1_90 ec65329_4298_1_146) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec65329_4298_1_116 ec65329_4298_1_38 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 (nat_lit 100)))))))))))))) (cse_202 ec65329_4298_1_373 ec65329_4298_1_374 Bool.false Bool.true (cse_202 ec65329_4298_1_363 ec65329_4298_1_371 Bool.false Bool.false (cse_202 ec65329_4298_1_348 ec65329_4298_1_350 Bool.false Bool.false (cse_202 ec65329_4298_1_304 ec65329_4298_1_268 Bool.false Bool.false (cse_204 ec65329_4298_1_303 Bool.false (nat_lit 127) (cse_206 cse_12 cse_1 ec65329_4298_1_249 ec65329_4298_1_228
    (cse_200 ec65329_4298_1_166 cse_12 cse_192 cse_222) cse_234 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true (ec65329_4298_1_8 j) k hjk cse_35))) (cse_204 ec65329_4298_1_266 Bool.false (nat_lit 255) (cse_206 cse_18 cse_36 ec65329_4298_1_189 ec65329_4298_1_193 (cse_200 ec65329_4298_1_105 cse_18 cse_141 cse_251) (cse_199 ec65329_4298_1_114 cse_36 cse_151 cse_249) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true (ec65329_4298_1_8 m) cse_24 hm.2 cse_41)))) (cse_202 ec65329_4298_1_275 ec65329_4298_1_314 Bool.false Bool.false (cse_204 ec65329_4298_1_271 Bool.false (nat_lit 127) (cse_206 cse_19 cse_59 ec65329_4298_1_200 ec65329_4298_1_202 (cse_200 ec65329_4298_1_129 cse_19 cse_164 cse_245) (cse_199 ec65329_4298_1_131 cse_59 cse_165 cse_244) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true cse_0 cse_56 hcub (cse_43.1 cse_16)))) (cse_204 ec65329_4298_1_311 Bool.false (nat_lit 255) (cse_209 cse_36 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_23 cse_2) ec65329_4298_1_194 ec65329_4298_1_269 (cse_200 ec65329_4298_1_114 cse_36 cse_151 cse_249) (cse_207 cse_23 cse_2 ec65329_4298_1_196 ec65329_4298_1_197 (cse_199 ec65329_4298_1_119 cse_23 cse_159 cse_247) cse_248) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true cse_7 X).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec65329_4298_1_8 m) cse_24 cse_41 hm.2)))))) (cse_202 ec65329_4298_1_361 ec65329_4298_1_366 Bool.false Bool.false
    (cse_202 ec65329_4298_1_327 ec65329_4298_1_346 Bool.false Bool.false (cse_204 ec65329_4298_1_326 Bool.false (nat_lit 127) (cse_203 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_59 cse_64) cse_100 ec65329_4298_1_286 ec65329_4298_1_213 (cse_211 cse_59 cse_64 ec65329_4298_1_203 ec65329_4298_1_232 (cse_200 ec65329_4298_1_131 cse_59 cse_165 cse_244) (cse_200 ec65329_4298_1_154 cse_64 cse_183 cse_231)) (cse_199 ec65329_4298_1_141 cse_100 cse_171 cse_239) (cse_98.2.2.2.2.2.2.2.2.2.2.1 cse_215))) (cse_204 ec65329_4298_1_345 Bool.false (nat_lit 127) (cse_209 cse_27 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_12 ec65329_4298_1_18) ec65329_4298_1_238 ec65329_4298_1_310 (cse_200 ec65329_4298_1_159 cse_27 cse_187 cse_227) (cse_207 cse_12 ec65329_4298_1_18 ec65329_4298_1_248 ec65329_4298_1_251 (cse_199 ec65329_4298_1_166 cse_12 cse_192 cse_222) (cse_199 ec65329_4298_1_167 ec65329_4298_1_18 cse_193 cse_220)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_s845 Bool.true cse_14 (ec65329_4298_1_8 j) Bool.false (nat_lit 64) (nat_lit 1) cse_51 ((by decide +kernel))).1 cse_35)))) (cse_202 ec65329_4298_1_323 ec65329_4298_1_359 Bool.false Bool.false (cse_204 ec65329_4298_1_320 Bool.false (nat_lit 255) (cse_209 cse_37 (cse_26 cse_18) ec65329_4298_1_188 ec65329_4298_1_295 (cse_200 ec65329_4298_1_89 cse_37 cse_126 cse_252) (cse_213 cse_18 ec65329_4298_1_253 ec65329_4298_1_190 cse_221 (cse_199 ec65329_4298_1_105 cse_18 cse_141 cse_251)) (cse_28.2.2.2.2.2.2.2.2.2.2.1 cse_116)))
    (cse_202 ec65329_4298_1_325 ec65329_4298_1_343 Bool.false Bool.false (cse_204 ec65329_4298_1_322 Bool.false (nat_lit 127) (cse_203 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_25 cse_100) cse_111 ec65329_4298_1_281 ec65329_4298_1_207 (cse_211 cse_25 cse_100 ec65329_4298_1_209 ec65329_4298_1_212 (cse_200 ec65329_4298_1_137 cse_25 cse_169 cse_241) (cse_200 ec65329_4298_1_141 cse_100 cse_171 cse_239)) (cse_199 ec65329_4298_1_135 cse_111 cse_167 cse_242) (cse_113.2.2.2.2.2.2.1 cse_216))) (cse_204 ec65329_4298_1_341 Bool.false (nat_lit 127) (cse_209 cse_47 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_32 ec65329_4298_1_17) ec65329_4298_1_234 ec65329_4298_1_308 (cse_200 ec65329_4298_1_156 cse_47 cse_184 cse_230) (cse_207 cse_32 ec65329_4298_1_17 ec65329_4298_1_243 ec65329_4298_1_245 (cse_199 ec65329_4298_1_163 cse_32 cse_189 cse_225) (cse_199 ec65329_4298_1_164 ec65329_4298_1_17 cse_190 cse_224)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_s845 Bool.true cse_31 cse_15 Bool.false (nat_lit 1024) (nat_lit 1) cse_55 ((by decide +kernel))).1 cse_109))))))) (cse_202 ec65329_4298_1_368 ec65329_4298_1_369 Bool.true Bool.false (cse_202 ec65329_4298_1_352 ec65329_4298_1_360 Bool.true Bool.false (cse_202 ec65329_4298_1_324 ec65329_4298_1_285 Bool.false Bool.true (cse_204 ec65329_4298_1_321 Bool.false (nat_lit 255) (cse_209 cse_54 (cse_26 cse_37) ec65329_4298_1_191 ec65329_4298_1_292 (cse_200 ec65329_4298_1_113 cse_54 cse_143 cse_250) (cse_213 cse_37 ec65329_4298_1_253 ec65329_4298_1_187 cse_221
    (cse_199 ec65329_4298_1_89 cse_37 cse_126 cse_252)) (cse_50.2.2.2.2.2.2.2.2.2.2.1 (cse_50.1 cse_82 cse_116)))) (cse_204 ec65329_4298_1_283 Bool.true (nat_lit 127) (cse_208 cse_111 cse_160 ec65329_4298_1_206 ec65329_4298_1_219 (cse_200 ec65329_4298_1_135 cse_111 cse_167 cse_242) (cse_199 ec65329_4298_1_145 cse_160 cse_175 cse_236) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s845 Bool.true cse_105 cse_158 cse_0_1 cse_216)))) (cse_202 ec65329_4298_1_332 ec65329_4298_1_337 Bool.false Bool.false (cse_204 ec65329_4298_1_331 Bool.false (nat_lit 127) (cse_209 cse_160 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_119 cse_134) ec65329_4298_1_221 ec65329_4298_1_297 (cse_200 ec65329_4298_1_145 cse_160 cse_175 cse_236) (cse_207 cse_119 cse_134 ec65329_4298_1_224 ec65329_4298_1_226 (cse_199 ec65329_4298_1_150 cse_119 cse_178 cse_235) (cse_199 ec65329_4298_1_152 cse_134 cse_179 cse_233)) (cse_161.2.2.2.2.2.1 cse_1_1))) (cse_204 ec65329_4298_1_336 Bool.false (nat_lit 127) (cse_209 cse_119 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_47 cse_106) ec65329_4298_1_223 ec65329_4298_1_298 (cse_200 ec65329_4298_1_150 cse_119 cse_178 cse_235) (cse_207 cse_47 cse_106 ec65329_4298_1_235 ec65329_4298_1_237 (cse_199 ec65329_4298_1_156 cse_47 cse_184 cse_230) cse_229) (cse_121.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s845 (nat_lit 4100) ec65329_4298_1_31 cse_144 (Nat.add ec65329_4298_1_108 ec65329_4298_1_122) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_114
    (nat_lit 0) ec65329_4298_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s845 cse_148) (cse_146 (nat_lit 1) cse_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4100)) cse_173) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 cse_148 ec65329_4298_1_108 ec65329_4298_1_122 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s845 cse_148 ec65329_4298_1_87 Bool.true (nat_lit 1023) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s845 cse_148 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_112 (nat_lit 0) ec65329_4298_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 cse_148) (cse_145 ec65329_4298_1_3 cse_112 cse_120 cse_147) ((cse_104 cse_15).1 cse_219 cse_109))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 cse_148 cse_115 cse_114 ec65329_4298_1_92 ec65329_4298_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_148 cse_112 ec65329_4298_1_69 (nat_lit 1024) (cse_146 ec65329_4298_1_3 cse_112 cse_120 cse_147)) (cse_145 (nat_lit 1) cse_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4100)) cse_173) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist_s845 cse_99 cse_31 cse_30 cse_114 cse_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_s845 (cse_103 cse_31) cse_114 cse_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 cse_99 cse_31 cse_108 cse_46 cse_118 cse_102 cse_33
    (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR_s845 cse_31 cse_108 ec65329_4298_1_38 cse_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_s845 cse_108))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 cse_31 cse_99 cse_46 cse_108 cse_118 cse_33 cse_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL_s845 cse_31 ec65329_4298_1_38 cse_108 cse_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left_s845 cse_108)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale_s845 cse_99 (nat_lit 1024) cse_15 cse_112 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' cse_112)) cse_97))))))))) (cse_202 ec65329_4298_1_356 ec65329_4298_1_364 Bool.false Bool.false (cse_202 ec65329_4298_1_344 ec65329_4298_1_300 Bool.false Bool.false (cse_204 ec65329_4298_1_342 Bool.false (nat_lit 127) (cse_209 cse_128 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_106 cse_84) ec65329_4298_1_241 ec65329_4298_1_306 (cse_200 ec65329_4298_1_162 cse_128 cse_188 cse_226) (cse_207 cse_106 cse_84 ec65329_4298_1_237 ec65329_4298_1_247 cse_229 (cse_199 ec65329_4298_1_165 cse_84 cse_191 cse_223)) (cse_129.2.2.2.2.2.1 cse_3_1))) (cse_204 ec65329_4298_1_299 Bool.false (nat_lit 127) (cse_209 cse_34 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_22 cse_2) ec65329_4298_1_174 ec65329_4298_1_267 (cse_200 (nat_lit 1) cse_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 937936)) cse_259)
    (cse_207 cse_22 cse_2 ec65329_4298_1_184 ec65329_4298_1_197 (cse_199 ec65329_4298_1_63 cse_22 cse_122 cse_253) cse_248) (cse_29.2.2.2.2.2.2.2.2.2.2.1 (cse_29.1 (cse_42.1 cse_61) cse_16))))) (cse_202 ec65329_4298_1_340 ec65329_4298_1_355 Bool.false Bool.false (cse_204 ec65329_4298_1_338 Bool.false (nat_lit 127) (cse_209 cse_134 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_27 cse_128) ec65329_4298_1_225 ec65329_4298_1_302 (cse_200 ec65329_4298_1_152 cse_134 cse_179 cse_233) (cse_207 cse_27 cse_128 ec65329_4298_1_239 ec65329_4298_1_240 (cse_199 ec65329_4298_1_159 cse_27 cse_187 cse_227) (cse_199 ec65329_4298_1_162 cse_128 cse_188 cse_226)) (cse_140.2.2.2.2.2.1 cse_2_1))) (cse_202 ec65329_4298_1_329 ec65329_4298_1_319 Bool.false Bool.false (cse_204 ec65329_4298_1_328 Bool.false (nat_lit 127) (cse_209 cse_84 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_34 cse_64) ec65329_4298_1_246 ec65329_4298_1_274 (cse_200 ec65329_4298_1_165 cse_84 cse_191 cse_223) (cse_207 cse_34 cse_64 ec65329_4298_1_173 ec65329_4298_1_233 (cse_199 (nat_lit 1) cse_34 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 937936)) cse_259) (cse_199 ec65329_4298_1_154 cse_64 cse_183 cse_231)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s845 Bool.true cse_21 cse_58).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s845 cse_79 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s845
    (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le cse_79 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) cse_125 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (cse_129.1 cse_101) cse_3_1))))) (cse_204 ec65329_4298_1_317 Bool.false (nat_lit 255) (cse_206 cse_106 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add cse_69 ec65329_4298_1_130) ec65329_4298_1_236 ec65329_4298_1_263 (cse_200 ec65329_4298_1_158 cse_106 cse_185 cse_228) (cse_207 cse_69 ec65329_4298_1_130 ec65329_4298_1_178 ec65329_4298_1_183 (cse_199 ec65329_4298_1_33 cse_69 cse_72 cse_255) (cse_205 ec65329_4298_1_126 ec65329_4298_1_180 (nat_lit 1) cse_256)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_s845 Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) cse_99 cse_60 cse_219 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s845 (nat_lit 20) ec65329_4298_1_66 cse_149 (Nat.add ec65329_4298_1_151 ec65329_4298_1_161) cse_99 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) cse_60) (ec65329_4298_1_82 ec65329_4298_1_50) (Nat.mul (nat_lit 2) ec65329_4298_1_112) (cse_154 ec65329_4298_1_50 cse_99 cse_123 cse_153) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 cse_150 cse_60 ec65329_4298_1_112 (nat_lit 2) (cse_155 ec65329_4298_1_22 cse_60 cse_107 cse_176)) (nat_lit 0) ((by decide +kernel)) Bool.false (cse_157 ec65329_4298_1_151 ec65329_4298_1_161 Bool.false Bool.false (cse_156 cse_99 cse_89 ec65329_4298_1_115 ec65329_4298_1_132 (cse_155 ec65329_4298_1_50 cse_99 cse_123 cse_153)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s845 cse_150 cse_78 (ec65329_4298_1_8 s) ec65329_4298_1_93 ec65329_4298_1_104 (cse_154 (nat_lit 1) cse_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) cse_186) (cse_154 ec65329_4298_1_9 (ec65329_4298_1_8 s) cse_93 cse_181)) cse_81) (cse_157 ec65329_4298_1_133 ec65329_4298_1_136 Bool.false Bool.false (cse_156 cse_78 cse_60 ec65329_4298_1_95 ec65329_4298_1_110 (cse_155 (nat_lit 1) cse_78 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) cse_186) cse_180 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul_s845 s cse_49)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 cse_150 (ec65329_4298_1_8 s) cse_60 ec65329_4298_1_103 ec65329_4298_1_110 (cse_155 ec65329_4298_1_9 (ec65329_4298_1_8 s) cse_93 cse_181) cse_180 (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe_s845 (ec65329_4298_1_8 s) ec65329_4298_1_38 cse_53 (ec65329_4298_1_8 s) cse_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join_s845 cse_13 (ec65329_4298_1_8 s) cse_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge_s845 (ec65329_4298_1_8 s) ec65329_4298_1_38 cse_13 ec65329_4298_1_38 cse_13 cse_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec65329_4298_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right_s845 cse_13)) cse_9) cse_62 cse_82 ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 cse_49).2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero cse_20 cse_53 cse_116
    (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 cse_53 cse_20 cse_4))))))))))))))))) ((by decide +kernel))))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

theorem solution : type_of% @OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.encode_s845_oai := @OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.encode_s845_oai
