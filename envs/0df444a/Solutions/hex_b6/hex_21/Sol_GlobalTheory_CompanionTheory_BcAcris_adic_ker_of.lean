-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BcAcris.adic_ker_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:37:03.133119+00:00
-- url     : https://prove2.me/submissions/a274d542-9dd4-4101-a8c3-cf0329626501

import Mathlib
import Definitions.hex_64.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_BWMorL
import Definitions.hex_c7.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PeriodBaseChange_OB
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_bb.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilpotentIdentityMorphismCompatStatement
import Definitions.hex_b1.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAcrisTruncatedWittStatement
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c0.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrisZeroSurjective
import Theorems.hex_7e.hex_d2.Thm_GlobalTheory_CompanionTheory_BcAcris_adic_ker
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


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
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (x : R) (n : ℕ) (f : AdicCompletion (Ideal.span {x}) R →+* S)
    (hx : f (algebraMap R _ x) ^ n = 0) (hk : ∀ y : R, f (algebraMap R _ y) = 0 → ∃ c, y = c * x ^ n)
    (a : AdicCompletion (Ideal.span {x}) R) (ha : f a = 0) : ∃ b, a = algebraMap R _ x ^ n * b := by
  obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval (Ideal.span {x}) R n a)
  have e1 : AdicCompletion.eval (Ideal.span {x}) R n (a - algebraMap R _ y) = 0 := by
    rw [map_sub, ← hy, AdicCompletion.algebraMap_apply, AdicCompletion.eval_of]
    exact sub_self _
  obtain ⟨b, hb⟩ := adic_ker x n _ e1
  have e2 : f (algebraMap R _ y) = 0 := by
    have := congrArg f hb
    rw [map_sub, map_mul, map_pow, hx, zero_mul, ha, zero_sub, neg_eq_zero] at this
    exact this
  obtain ⟨c, rfl⟩ := hk y e2
  refine ⟨algebraMap R _ c + b, ?_⟩
  rw [mul_add, ← hb, map_mul, map_pow]
  ring
end GlobalTheory.CompanionTheory.BcAcris
