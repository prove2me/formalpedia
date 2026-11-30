-- Prove2me | solution 1 for HcInf.cayleyLoc_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:27:22.468445+00:00
-- url     : https://prove2.me/submissions/7e169fd4-399d-4184-a95a-470196ee324c

import Definitions.hex_cd.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ContinuousAdelicGL2Det
import Definitions.hex_6c.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PreimageSubsetImage
import Theorems.hex_62.hex_6f.Thm_HcInf_cayleyDens_of
import Theorems.hex_ec.hex_f8.Thm_HcInf_cayleyLoc_of
import Theorems.hex_57.hex_0e.Thm_HcInf_cayley_inverse_iff
import Theorems.hex_93.hex_fc.Thm_HcInf_cayley_inverse_measurable
import Theorems.hex_8b.hex_ae.Thm_HcInf_cayley_set_measurable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HcInf
open HcS.BasicNotions Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace HcInf
theorem _root_.solution (hH : HuaInv) (hL : LocalHaarUnique) (hE : ExpCay) : CayleyLoc := by
  exact cayleyLoc_of cayley_inverse_measurable cayley_inverse_iff cayley_set_measurable (cayleyDens_of hH hL hE)
end HcInf
