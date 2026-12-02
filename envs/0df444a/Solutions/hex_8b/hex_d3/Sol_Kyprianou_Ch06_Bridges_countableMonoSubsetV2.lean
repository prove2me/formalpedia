-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.countableMonoSubsetV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:13:49.184647+00:00
-- url     : https://prove2.me/submissions/784037cd-7bac-42d8-8498-641f9c6e5bbd

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem solution {A B : Set (NNReal × Kyprianou.Ch06.ExcursionMarkV2)} (h : A.Countable) (hsub : B ⊆ A) : B.Countable := h.mono hsub
