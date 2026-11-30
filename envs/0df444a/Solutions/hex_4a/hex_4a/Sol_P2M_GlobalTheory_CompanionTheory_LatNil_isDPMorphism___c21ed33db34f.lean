-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_LatNil_isDPMorphism___c21ed33db34f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:56:07.126978+00:00
-- url     : https://prove2.me/submissions/e6cafa14-e405-47ba-86c0-7f0b555a4f1a

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_54.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerFiltrationSpanPowStatement
import Definitions.hex_da.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeFiltrationTopEqBot
import Theorems.hex_ec.hex_d0.Thm_P2M_CrystallineSemistableComparison_Pb_Lat_____f16bd60a9c33


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatNil
namespace GlobalTheory.CompanionTheory.LatNil
theorem _root_.solution {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
    (hc : Lat.DPClosed (Lat.ι f ξ l M) (Lat.γB f ξ)) :
    IsDPMorphism (Lat.γ f ξ l M hc) (Lat.γB f ξ) (Lat.ι f ξ l M) := by
  refine ⟨Ideal.map_comap_le, ?_⟩
  intro n a ha
  exact (Lat.ι_γ f ξ l M hc ha).symm
end GlobalTheory.CompanionTheory.LatNil
