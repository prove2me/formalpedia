-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AnalyticBound.lie_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:14:44.984275+00:00
-- url     : https://prove2.me/submissions/4f4f5514-e99f-415f-a318-f3222050545d

import Mathlib
import Definitions.hex_1b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SkewAdjointCasimirSpectralStatement
import Definitions.hex_13.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieSkewAdjointL2Statement
import Definitions.hex_5f.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirSignatureMemCenterStatement
import Definitions.hex_e3.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterCommutesLieActionStatement
import Definitions.hex_df.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimStableSubspaceStatement
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_7f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiePowerL2FactorialBound
import Theorems.hex_19.hex_50.Thm_GlobalTheory_CompanionTheory_AnalyticBound_real_smul_end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AnalyticBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.AnalyticBound
theorem _root_.solution {ι : Type} [Fintype ι] (Z : ι → GlobalTheory.CuspRep.Lie E a) (r : ι → ℝ) :
    lie E a (∑ l, r l • Z l) = ∑ l, (r l : ℂ) • lie E a (Z l) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, real_smul_end]
end GlobalTheory.CompanionTheory.AnalyticBound
