-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.PrAdm.zalg_comm_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:40:43.285699+00:00
-- url     : https://prove2.me/submissions/9776dfb5-6a5a-4251-b4c1-f3e9cb270b33

import Definitions.hex_71.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_IsStableSquareIntegrableForms
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_93.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableLevelDecomposition
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_31.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAdm
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_8a.hex_ce.Thm_GlobalTheory_CuspRep_Zalg_mul_lie
import Theorems.hex_9e.hex_5f.Thm_GlobalTheory_CuspStab_zalg_comm_fin
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_38.hex_b9.Thm_GlobalTheory_ZalgCpt_zalg_comm_cptRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CapOrth
  GlobalTheory.LevelTypeProj GlobalTheory.PRep GlobalTheory.CuspRep.LocEx
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PrAdm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
namespace PositivityTheory.Rg.Rs.PrAdm
theorem _root_.solution {z : Module.End ℂ (Sm E N)} (hz : z ∈ Zalg E N) (o : Op E N) : z * act o = act o * z := by
  cases o with
  | fin k => exact GlobalTheory.CuspStab.zalg_comm_fin k hz
  | cpt k => exact GlobalTheory.ZalgCpt.zalg_comm_cptRep E N k z hz
  | lie X => exact GlobalTheory.CuspRep.Zalg_mul_lie E N X z hz
end PositivityTheory.Rg.Rs.PrAdm
