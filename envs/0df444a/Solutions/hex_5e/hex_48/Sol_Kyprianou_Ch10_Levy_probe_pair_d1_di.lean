-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.probe_pair_d1_di
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T09:14:02.481742+00:00
-- url     : https://prove2.me/submissions/b3ae4e43-c0b6-4563-9600-92af765d1bd4

import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib
import Theorems.hex_b3.hex_e9.Thm_Kyprianou_Ch10_Levy_no_neg_atoms_ae
import Theorems.hex_db.hex_4a.Thm_Kyprianou_Ch02_integerValuedFiniteDiracV1

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution : True := trivial
