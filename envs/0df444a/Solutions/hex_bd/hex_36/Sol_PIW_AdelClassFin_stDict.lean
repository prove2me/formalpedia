-- Prove2me | solution 1 for PIW.AdelClassFin.stDict
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T03:23:38.387166+00:00
-- url     : https://prove2.me/submissions/487d3516-3cd6-4e1a-a617-8ed4f0164fdb

import Mathlib
import Definitions.hex_0b.hex_61.Def_Formalism_PeriodIntegrals_AdelClassFin
import Definitions.hex_c0.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_StGenusOf
import Definitions.hex_34.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictPlan
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_18.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictInter
import Definitions.hex_61.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictLat
import Definitions.hex_6e.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictGen
import Definitions.hex_fe.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictTop
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Theorems.hex_05.hex_c8.Thm_PIW_AdelClassFin_stDict_of
import Theorems.hex_d6.hex_46.Thm_PIW_AdelClassFin_lattice_map_injective
import Theorems.hex_90.hex_32.Thm_PIW_AdelClassFin_lattice_m_is_lattice
import Theorems.hex_43.hex_15.Thm_PIW_AdelClassFin_lattice_m_equiv
import Theorems.hex_95.hex_ec.Thm_PIW_AdelClassFin_lattice_m_dual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PIW PIW.AdelClassFin
theorem solution : StDict := by
  first
  | exact (PIW.AdelClassFin.stDict_of PIW.AdelClassFin.lattice_m_is_lattice PIW.AdelClassFin.lattice_m_dual PIW.AdelClassFin.lattice_map_injective PIW.AdelClassFin.lattice_m_equiv)
  | (intros; exact (PIW.AdelClassFin.stDict_of PIW.AdelClassFin.lattice_m_is_lattice PIW.AdelClassFin.lattice_m_dual PIW.AdelClassFin.lattice_map_injective PIW.AdelClassFin.lattice_m_equiv))
  | (apply PIW.AdelClassFin.lattice_m_dual <;> first | assumption | infer_instance)
