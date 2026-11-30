-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.coe_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:00:53.186023+00:00
-- url     : https://prove2.me/submissions/8b9d0b3f-c11e-4adf-8b9a-cac463f89737

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bf.hex_16.Def_Lemmata_GeneralBFactThirdVersion_Imports
import Definitions.hex_16.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_NatSmulMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module E V] [Module (𝓞 E) V]
  [IsScalarTower (𝓞 E) E V]
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution (o : 𝓞 E) (v : V) : (o : E) • v = o • v := algebraMap_smul E o v
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
