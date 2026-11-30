-- Prove2me | solution 1 for PoleLengthBounds.filtLenGr_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:40:43.693569+00:00
-- url     : https://prove2.me/submissions/398e019f-5058-4189-974d-5928c61bc00c

import Definitions.hex_f2.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_LenBaseOf
import Definitions.hex_97.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseMemHK
import Definitions.hex_56.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FiltLenF
import Definitions.hex_91.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SumAntidiagonalTuple
import Definitions.hex_8b.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorRep
import Definitions.hex_84.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseSmul
import Definitions.hex_84.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseVan
import Definitions.hex_ac.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_Column
import Definitions.hex_e6.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_UInjOfColumn
import Definitions.hex_24.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseOpSmul
import Definitions.hex_06.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_Assembly
import Theorems.hex_46.hex_31.Thm_filtration_length_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
namespace PoleLengthBounds
theorem _root_.solution : FiltLenGr := by
  intro R W _ _ _ F a hF h0 ha V _ _ φ hker M N P Q hNM hP hQ
  refine filtration_length_bound R W F a hF h0 ha V φ hker M N P Q hNM
    (fun k hk => Submodule.map_le_iff_le_comap.2 fun x hx => hP k hk x hx) (fun k hk v hv => ?_)
  obtain ⟨x, hx, rfl⟩ := hQ k hk v hv
  exact Submodule.mem_map_of_mem hx
end PoleLengthBounds
