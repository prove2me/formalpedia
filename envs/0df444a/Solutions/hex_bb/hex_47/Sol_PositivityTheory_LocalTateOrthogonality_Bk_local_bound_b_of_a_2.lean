-- Prove2me | solution 2 for PositivityTheory.LocalTateOrthogonality.Bk.local_bound_b_of_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:23.069563+00:00
-- url     : https://prove2.me/submissions/594e09c3-4eb1-4466-a561-e8bc0c450191

import Mathlib
import Definitions.hex_f6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateH2OfFiniteDuality
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_b9.hex_81.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsDualLatticesStatement
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_d6.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ActQIsLocallyConstant
import Definitions.hex_66.hex_92.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsTorRange
import Definitions.hex_88.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualQOfTopInj
import Definitions.hex_13.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualDOfDualQ
import Definitions.hex_e1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsLimitOfCauchyAdicFiltration
import Definitions.hex_c9.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_H2LineOfTateH2AndCoboundaries
import Definitions.hex_b1.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsFinsetSep
import Definitions.hex_6c.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_T2SpaceOfLatticeNhdsBasis
import Definitions.hex_d3.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GrowthGaloisInvariantsModPrimePowerLattice
import Definitions.hex_a9.hex_58.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_MemOfMkMemRange
import Definitions.hex_1f.hex_d9.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_LocalBoundOfAllInputs
import Definitions.hex_1f.hex_95.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_ExistsDivClass
import Definitions.hex_01.hex_ba.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_EquivariantB
import Definitions.hex_07.hex_a5.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_BkMain
import Theorems.hex_e5.hex_a7.Thm_PositivityTheory_LocalTateOrthogonality_Bk_forms
import Theorems.hex_b6.hex_d3.Thm_PositivityTheory_LocalTateOrthogonality_Bk_bkB_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.CompanionTheory.LocDual
open PositivityTheory PositivityTheory.LocalTateOrthogonality PositivityTheory.LocalTateOrthogonality.Bk
namespace PositivityTheory.LocalTateOrthogonality.Bk
theorem _root_.solution : Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ (D : D7) (l : ℕ) [Fact l.Prime] (K : FinExt l), bkACore ((D.loc l).PD K) → bkBCore ((D.loc l).PD K) :=
  fun hT hE D l _ K hA =>
    bkB_core D l K (forms hT hE D l K).2.2.2.1 (forms hT hE D l K).2.2.2.2.1 hA
end PositivityTheory.LocalTateOrthogonality.Bk
