-- Prove2me | solution 1 for GroundTheory.PAdicHodge.AInf.fontaineTheta_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T03:49:23.734963+00:00
-- url     : https://prove2.me/submissions/da8216dc-b63a-40a3-9c65-ba54b76a2973

import Mathlib
import Definitions.hex_7c.hex_cf.Def_GroundTheory_PAdicHodge_KerFontaineThetaCompFrobeniusEquivSymmPow
import Definitions.hex_0b.hex_79.Def_GroundTheory_PAdicHodge_AInfTopology
import Definitions.hex_90.hex_66.Def_GroundTheory_PAdicHodge_TiltMap
import Definitions.hex_40.hex_f7.Def_GroundTheory_PAdicHodge_TiltAlgebra
import Definitions.hex_e1.hex_ec.Def_GroundTheory_PAdicHodge_GaloisOnCp
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Theorems.hex_c9.hex_a7.Thm_GroundTheory_PAdicHodge_fontaineTheta_map_preTiltMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.AInf
variable {K L M : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [NontriviallyNormedField M]
  [IsUltrametricDist M]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [IsPerfectoidField L p]
  [IsPerfectoidField M p]
namespace GroundTheory.PAdicHodge.AInf
theorem _root_.solution (φ : K →+* L) (hφ : ∀ x, ‖φ x‖ = ‖x‖) (w : AInf K p) :
    WittVector.fontaineTheta (normInteger L) p (map p φ hφ w) =
      integerMap φ hφ (WittVector.fontaineTheta (normInteger K) p w) :=
  fontaineTheta_map_preTiltMap φ hφ w
end GroundTheory.PAdicHodge.AInf
