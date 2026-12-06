-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PsiCondLoc.pairA_nsmul_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:28:08.43975+00:00
-- url     : https://prove2.me/submissions/ed10e3d0-25a4-4e80-9de4-d3e17efeec6e

import Mathlib
import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_0e.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCovering_NCovAd
import Definitions.hex_09.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraMore
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PsiCondLoc
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain Filter Topology Metric
open Formalism.L2.SG.Pf.RescaleCore.NCov.AdCocptW
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.PsiCondLoc
theorem _root_.solution (n : ℕ) (u : Af F) : pairA F 0 (n • u) = n • pairA F 0 u := by
  show ((0 : Ainf F), n • u) = n • ((0 : Ainf F), u)
  rw [Prod.smul_mk, smul_zero]
end GlobalTheory.CompanionTheory.PsiCondLoc
