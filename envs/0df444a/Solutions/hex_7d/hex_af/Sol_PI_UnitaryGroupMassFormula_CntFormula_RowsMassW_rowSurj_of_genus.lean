-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.rowSurj_of_genus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:26:32.55124+00:00
-- url     : https://prove2.me/submissions/ee634e30-ccd7-4a64-8d35-b41461c69303

import Mathlib
import Definitions.hex_aa.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LatticeUnimodular
import Definitions.hex_ae.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentCoprimeSplit
import Definitions.hex_09.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowSurjOfGenus
import Theorems.hex_d8.hex_e2.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_lamUnimod
import Theorems.hex_5e.hex_f8.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_lattice_flag_exists
import Theorems.hex_d5.hex_50.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_lattice_integral
import Theorems.hex_5c.hex_1d.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_local_genus_exists
import Theorems.hex_46.hex_88.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_partner_vector_exists
import Theorems.hex_13.hex_54.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rowSurj_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (hJ : UnimodOneGenus) : RowSurj :=
  rowSurj_of hJ partner_vector_exists lattice_integral lamUnimod lattice_flag_exists local_genus_exists
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
