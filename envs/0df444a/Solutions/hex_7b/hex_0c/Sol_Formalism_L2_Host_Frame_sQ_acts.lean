-- Prove2me | solution 1 for Formalism.L2.Host.Frame.sQ_acts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:45:59.397854+00:00
-- url     : https://prove2.me/submissions/3804707c-bb80-44c8-b3c5-d252a9cdb0cb

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Theorems.hex_57.hex_7f.Thm_Formalism_L2_Host_Frame_galE_acts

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
theorem _root_.solution (g : R.GG) : H.ActsAs (T.sQ g) g := by
  have h := T.galE_acts (H.sigmaOf g)
  have hg : H.galE (H.sigmaOf g) = g := (H.gal).apply_symm_apply g
  rwa [hg] at h
end Formalism.L2.Host.Frame
