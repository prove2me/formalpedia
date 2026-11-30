-- Prove2me | solution 1 for PI.VolSemiDirect.W.volume_unipotent_of_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:00:38.359865+00:00
-- url     : https://prove2.me/submissions/962307a0-5d4b-4834-a9de-1bf6aeb81682

import Mathlib
import Definitions.hex_36.hex_54.Def_Formalism_PeriodIntegrals_VolSemiDirect
import Definitions.hex_a7.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_VolumeUnipotentOfSteps
import Definitions.hex_fd.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_SubgroupLocallyCompactHolds
import Definitions.hex_17.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_FundamentalDomainExists
import Definitions.hex_62.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_VolumeQuotientHolds
import Definitions.hex_cd.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProdHaar
import Definitions.hex_52.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_Assemble
import Theorems.hex_23.hex_d4.Thm_PI_VolSemiDirect_W_fundamental_domain_exists
import Theorems.hex_1b.hex_28.Thm_PI_VolSemiDirect_W_product_haar_measure_holds
import Theorems.hex_18.hex_4d.Thm_PI_VolSemiDirect_W_subgroup_locally_compact_holds
import Theorems.hex_cc.hex_05.Thm_PI_VolSemiDirect_W_volume_quotient_holds
import Theorems.hex_bd.hex_70.Thm_PI_VolSemiDirect_W_volume_unipotent_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolSemiDirect PI.VolSemiDirect.W
namespace PI.VolSemiDirect.W
theorem _root_.solution (hLC : LcscHA) (hD : DiscHA) (hCl : ClosedStep) (hSe : SemiStep)
    (hCo : ConjStep) : PI.VolSemiDirect.VolumeUnipotentAllCM :=
  volume_unipotent_of_steps subgroup_locally_compact_holds fundamental_domain_exists product_haar_measure_holds volume_quotient_holds hLC hD hCl hSe hCo
end PI.VolSemiDirect.W
