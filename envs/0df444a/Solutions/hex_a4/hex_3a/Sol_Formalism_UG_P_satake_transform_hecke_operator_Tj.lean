-- Prove2me | solution 1 for Formalism.UG.P.satake_transform_hecke_operator_Tj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T13:56:04.789502+00:00
-- url     : https://prove2.me/submissions/17799811-64cc-4790-bf32-5cd280d2f5f4

import Definitions.hex_69.hex_47.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Heckecomm
import Definitions.hex_e7.hex_ea.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Cartan
import Definitions.hex_d9.hex_8f.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Satake
import Definitions.hex_db.hex_c2.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Spherical
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_4f.hex_89.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Ecompose
import Theorems.hex_1e.hex_b4.Thm_Formalism_UG_P_Tj_double_coset_decomposition
import Theorems.hex_61.hex_2e.Thm_Formalism_UG_P_exists_spherical_function
import Theorems.hex_01.hex_53.Thm_Formalism_UG_P_satake_Tj_of_spherical_cosets


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.UG Formalism.UG.P
namespace Formalism.UG.P
theorem _root_.solution : Formalism.UG.SatakeTj := satake_Tj_of_spherical_cosets exists_spherical_function Tj_double_coset_decomposition
end Formalism.UG.P
