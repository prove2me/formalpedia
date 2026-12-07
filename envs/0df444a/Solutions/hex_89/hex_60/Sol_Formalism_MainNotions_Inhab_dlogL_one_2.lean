-- Prove2me | solution 2 for Formalism.MainNotions.Inhab.dlogL_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:34:32.598484+00:00
-- url     : https://prove2.me/submissions/4feb33ea-99a1-47ec-b337-4d7d39b92f9a

import Definitions.hex_1a.hex_c9.Def_Formalism_SharpRestriction_InertJacobiLevels_SizeDataAt
import Definitions.hex_64.hex_62.Def_Formalism_SharpRestriction_InertJacobiLevels_GenSplit
import Definitions.hex_49.hex_26.Def_Formalism_SharpRestriction_InertJacobiLevels_PrimeSupply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
theorem solution (D : D7) : dlogL D 1 = dlogQ D.host.d D.host.hyp.2.1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
