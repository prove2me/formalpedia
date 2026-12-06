-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BcAcris.adic_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:26:32.59658+00:00
-- url     : https://prove2.me/submissions/30178769-7bc1-4b77-86b2-21a6ed556831

import Mathlib
import Definitions.hex_64.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_BWMorL
import Definitions.hex_c7.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_OB
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_bb.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilpotentIdentityMorphismCompatStatement
import Definitions.hex_b1.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAcrisTruncatedWittStatement
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c0.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrisZeroSurjective
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BcAcris
universe w w'
namespace GlobalTheory.CompanionTheory.BcAcris
theorem _root_.solution {R : Type} [CommRing R] (x : R) (n : ℕ) (a : AdicCompletion (Ideal.span {x}) R)
    (h : AdicCompletion.eval (Ideal.span {x}) R n a = 0) :
    ∃ b : AdicCompletion (Ideal.span {x}) R, a = algebraMap R _ x ^ n * b := by
  have key := AdicCompletion.pow_smul_top_eq_ker_eval (I := Ideal.span {x}) (M := R) (n := n) (Submodule.fg_span_singleton _)
  have hm : a ∈ (AdicCompletion.eval (Ideal.span {x}) R n).ker := h
  rw [← key, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at hm
  obtain ⟨b, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hm
  refine ⟨b, ?_⟩
  rw [Algebra.smul_def, map_pow]
end GlobalTheory.CompanionTheory.BcAcris
