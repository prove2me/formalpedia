-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.P.kappa_constant_assembly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T13:54:57.043927+00:00
-- url     : https://prove2.me/submissions/38c4ff25-4974-48ce-a319-a65ceed3f7ea

import Definitions.hex_c6.hex_91.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_CoefficientLeOperatorNorm
import Definitions.hex_d3.hex_9e.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExtensionInterSubspace
import Definitions.hex_03.hex_fb.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_NearFarVolumeBounds
import Definitions.hex_c7.hex_4e.Def_Formalism_LatticeRigidity_RecursionUnrestrictedFalse
import Definitions.hex_91.hex_d4.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_KappaConstantAssembly
import Theorems.hex_84.hex_af.Thm_Formalism_HermitianLatticeCounting_P_kappaAssembly_of
import Theorems.hex_75.hex_a5.Thm_Formalism_HermitianLatticeCounting_P_volume_ratio


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
namespace Formalism.HermitianLatticeCounting.P
theorem _root_.solution : Formalism.HermitianLatticeCounting.S7.KappaAssembly := kappaAssembly_of volume_ratio
end Formalism.HermitianLatticeCounting.P
