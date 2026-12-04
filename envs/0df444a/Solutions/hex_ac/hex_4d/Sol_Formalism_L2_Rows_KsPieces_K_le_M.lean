-- Prove2me | solution 1 for Formalism.L2.Rows.KsPieces.K_le_M
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:25:16.393424+00:00
-- url     : https://prove2.me/submissions/8110e5e1-a36f-4e82-9774-c94b1b61314e

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_17.hex_45.Def_Formalism_LocalToGlobal_HilbertRowConditions_IsHilbertCF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Rows
open Formalism.BasicNotions Formalism.L2.Host
attribute [local instance] Formalism.L2.Rows.nfOfFin
namespace Formalism.L2.Rows
namespace KsPieces
theorem _root_.solution {D : D7} {T : HostTied D} (P : KsPieces D T) : Formalism.L2.Host.KQ D.host.d ≤ P.M :=
  le_trans (P.HK_hilb.1.1) P.HK_le_M
end KsPieces
end Formalism.L2.Rows
