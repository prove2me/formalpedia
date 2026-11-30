-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_nuV_anti_e430374a0320
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:41.738476+00:00
-- url     : https://prove2.me/submissions/d0ac3393-bb34-4c09-b104-3517e27f9282

import Definitions.hex_24.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevB
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_75.hex_e0.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevC
import Theorems.hex_d6.hex_b3.Thm_Formalism_L2_G_Model_toNat_antitone
import Theorems.hex_62.hex_fe.Thm_P2M_Formalism_L2_G_Model_lamAt_antitone__79f2ef5b24bd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (v : Fin P.nV) (s : Fin (P.n' v)) : Antitone (nuV P v s) :=
  toNat_antitone _ (lamAt_antitone' _ (P.dom v) s)
end Formalism.BasicNotions.Examples₂.NZ
