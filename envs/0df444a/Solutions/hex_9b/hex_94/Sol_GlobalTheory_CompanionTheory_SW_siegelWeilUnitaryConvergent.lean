-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.siegelWeilUnitaryConvergent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:46:50.351571+00:00
-- url     : https://prove2.me/submissions/361db99b-a2eb-4346-832e-a1267871f0e9

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_9c.hex_34.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitaryGroupFiniteVolume
import Definitions.hex_73.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelDensitiesOfHermitianFormStatement
import Definitions.hex_73.hex_d3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_Imports
import Theorems.hex_d8.hex_0e.Thm_GlobalTheory_CompanionTheory_SW_finVol_unitaryGroup
import Theorems.hex_0d.hex_ac.Thm_GlobalTheory_T_siegel_densities_of_hermitian_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW
namespace GlobalTheory.CompanionTheory.SW
theorem _root_.solution : HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent :=
  fun F E _ _ _ _ _ σ hσ M J hJ =>
    ⟨finVol_unitaryGroup F E σ hσ M J hJ, GlobalTheory.T.siegel_densities_of_hermitian_form F E σ hσ M J hJ⟩
end GlobalTheory.CompanionTheory.SW
