-- Prove2me | solution 1 for Formalism.Q3.hostFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T12:39:30.72484+00:00
-- url     : https://prove2.me/submissions/94620db3-e5d5-4067-bc52-0c29acf7c8cb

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
import Theorems.hex_49.hex_61.Thm_Formalism_Q3_mqFrob
import Theorems.hex_63.hex_c5.Thm_Formalism_Q3_hostGalois
import Theorems.hex_e4.hex_5f.Thm_Formalism_Q3_hostFrob_of
import Theorems.hex_f0.hex_cf.Thm_Formalism_Q3_kroneckerMeaning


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
theorem _root_.solution : HostFrob := hostFrob_of mqFrob hostGalois kroneckerMeaning
end Formalism.Q3
