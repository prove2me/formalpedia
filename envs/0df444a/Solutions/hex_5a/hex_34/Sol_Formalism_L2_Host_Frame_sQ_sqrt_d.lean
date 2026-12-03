-- Prove2me | solution 1 for Formalism.L2.Host.Frame.sQ_sqrt_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:29:53.78123+00:00
-- url     : https://prove2.me/submissions/6c05830f-0e02-4eab-ad69-5e25bde680b0

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Theorems.hex_7b.hex_0c.Thm_Formalism_L2_Host_Frame_sQ_acts
import Theorems.hex_3d.hex_4e.Thm_Formalism_HC_HostRaw_ActsAs_sqrt_d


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
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.L2.Host.Frame
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} (T : Frame H)
namespace Formalism.L2.Host.Frame
theorem _root_.solution (g : R.GG) (x : H.EQ) (hx : (x : Qb) ∈ sqrts (-(H.d : ℤ))) :
    T.sQ g x = (((g.1.2 : ℤˣ) : ℤ) : Qb) * x := (T.sQ_acts g).sqrt_d x hx
end Formalism.L2.Host.Frame
