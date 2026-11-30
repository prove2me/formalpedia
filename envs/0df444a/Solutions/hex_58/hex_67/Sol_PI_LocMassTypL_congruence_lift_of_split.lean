-- Prove2me | solution 1 for PI.LocMassTypL.congruence_lift_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:44:18.189336+00:00
-- url     : https://prove2.me/submissions/20d93100-7853-4367-9399-6a2152c1c7f0

import Definitions.hex_46.hex_a4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WCoreG
import Definitions.hex_e9.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_MemSecondProjectionIff
import Definitions.hex_5f.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SaturatedSplitLattice
import Definitions.hex_61.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxStep
import Definitions.hex_2a.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup
import Definitions.hex_16.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_CongruenceLiftOfBasis
import Theorems.hex_8c.hex_43.Thm_PI_LocMassTypL_congruence_lift_of_basis
import Theorems.hex_48.hex_a2.Thm_PI_LocMassTypL_exists_SD
import Theorems.hex_25.hex_73.Thm_PI_LocMassTypL_latStd_SD
import Theorems.hex_a5.hex_93.Thm_PI_LocMassTypW_saturated_split_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypL
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
  PI.LocMassTypW
open scoped TensorProduct
namespace PI.LocMassTypL
theorem _root_.solution (hS : SplitR) : CongruenceSubgroupLift := by
  intro F E _ _ _ _ _ σ n J ψ v r g P Λ T μS0 hyp k hk
  obtain ⟨hStd, -, hSD, hUn, -, hgv, -, hEta, hPr, hLat, -⟩ := hyp
  obtain ⟨D⟩ := exists_SD hS σ J ψ v hStd hUn hEta
  obtain ⟨Q, hQΛ, hQh⟩ := latStd_SD D hStd.2.1 hSD hLat
  exact congruence_lift_of_basis D Q hQΛ hQh saturated_split_lattice hPr hgv k hk
end PI.LocMassTypL
