-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDictZ.anisotropic_vector_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:57:37.043275+00:00
-- url     : https://prove2.me/submissions/0f737c2b-5b89-4fd8-b93b-451e0f2865fd

import Mathlib
import Definitions.hex_0d.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ZOrbitOfOpen
import Definitions.hex_fb.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZPlane
import Definitions.hex_3c.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZGlue
import Definitions.hex_8c.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZPfZ
import Theorems.hex_a9.hex_9a.Thm_Formalism_L2_SG_Pf_LatDictZ_Z2_primitive_plane_local
import Theorems.hex_34.hex_82.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_adelic_gluing
import Theorems.hex_c2.hex_21.Thm_Formalism_L2_SG_Pf_LatDictZ_zOrbit_of_open


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LatDictZ
namespace Formalism.L2.SG.Pf.LatDictZ
theorem _root_.solution : LatDictZ.ZOrbit :=
  zOrbit_of_open Z2.primitive_plane_local Z5.adelic_gluing
end Formalism.L2.SG.Pf.LatDictZ
