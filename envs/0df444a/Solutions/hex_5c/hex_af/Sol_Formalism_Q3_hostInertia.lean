-- Prove2me | solution 1 for Formalism.Q3.hostInertia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T12:42:19.647803+00:00
-- url     : https://prove2.me/submissions/5701183e-f97d-41fa-bde1-1d42dfd30cf9

import Definitions.hex_c7.hex_20.Def_Formalism_CMTypeGalois_CMTypeFrobenius_MQGalois
import Definitions.hex_00.hex_74.Def_Formalism_CMTypeGalois_CMTypeFrobenius_MQKummer
import Definitions.hex_af.hex_37.Def_Formalism_CMTypeGalois_CMTypeFrobenius_MQFrob
import Definitions.hex_f9.hex_40.Def_Formalism_CMTypeGalois_CMTypeFrobenius_KroneckerMeaning
import Definitions.hex_f4.hex_c2.Def_Formalism_CMTypeGalois_CMTypeFrobenius_TypesA
import Definitions.hex_21.hex_e4.Def_Formalism_CMTypeGalois_CMTypeFrobenius_TypesB
import Mathlib
import Definitions.hex_37.hex_14.Def_Formalism_CMTypeGalois_CMTypeFrobenius_HostFrob
import Definitions.hex_57.hex_5f.Def_Formalism_CMTypeGalois_CMTypeFrobenius_HostConj
import Definitions.hex_1a.hex_d3.Def_Formalism_CMTypeGalois_CMTypeFrobenius_HostInertia
import Definitions.hex_89.hex_05.Def_Formalism_CMTypeGalois_CMTypeFrobenius_HostMu
import Definitions.hex_a4.hex_ed.Def_Formalism_CMTypeGalois_CMTypeFrobenius_HostEmb
import Definitions.hex_06.hex_d5.Def_Formalism_CMTypeGalois_HalfTypesFromGeneral
import Theorems.hex_63.hex_c5.Thm_Formalism_Q3_hostGalois
import Theorems.hex_f2.hex_43.Thm_Formalism_Q3_hostInertia_of
import Theorems.hex_05.hex_1f.Thm_Formalism_Q3_mqGalois


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Ideal
open Formalism Formalism.Q3
namespace Formalism.Q3
theorem _root_.solution : HostInertia := hostInertia_of hostGalois mqGalois
end Formalism.Q3
