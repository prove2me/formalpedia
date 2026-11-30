-- Prove2me | solution 1 for Formalism.BasicNotions.D7.ramL_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:39:50.924286+00:00
-- url     : https://prove2.me/submissions/1b07f10b-7921-4d0b-80b9-17372a1f17c7

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.D7
variable (D : D7)
namespace Formalism.BasicNotions.D7
theorem _root_.solution (u : D.what₂.Word) : (D.fm u).ramL.FG := by
  have : Module.Finite (𝓞 D.what₂.LL) ((D.fm u).lat 0).L := Module.Finite.iff_fg.2 ((D.fm u).lat_good 0).2.1
  have : IsNoetherian (𝓞 D.what₂.LL) ((D.fm u).lat 0).L := inferInstance
  have h : (D.fm u).ramL ≤ ((D.fm u).lat 0).L := inf_le_left
  have := (IsNoetherian.noetherian ((D.fm u).ramL.comap ((D.fm u).lat 0).L.subtype)).map ((D.fm u).lat 0).L.subtype
  rwa [Submodule.map_comap_subtype, inf_eq_right.2 h] at this
end Formalism.BasicNotions.D7
