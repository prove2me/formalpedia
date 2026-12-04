-- Prove2me | solution 1 for Formalism.BasicNotions.LatCmp.sizeDataLat_of_latDefs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:39:01.93115+00:00
-- url     : https://prove2.me/submissions/a4748531-08c7-440c-9f2f-7693c7d564ad

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_25.hex_ef.Thm_Formalism_BasicNotions_LatCmp_sizeDataLat_of_fin
import Theorems.hex_b9.hex_a0.Thm_P2M_Formalism_BasicNotions_LatCmp_length_quotient_ne_top__f4300bdd3fbf
import Theorems.hex_de.hex_6e.Thm_Formalism_BasicNotions_LatCmp_frac_of_ties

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
open Formalism.BasicNotions.LatCmp
open Formalism.MainNotions.G IsDedekindDomain IsDiscreteValuationRing
variable {D : D7} (c : LatCmp D)
namespace Formalism.BasicNotions.LatCmp
theorem _root_.solution {L : SizeData₂ D} (hT : GatTies D) (X : Inst D L) (Y : LatInst D) (K : Consts) (hNu : DV.NuDef D L)
    (hl : LatDefs D L X Y K c) (hun : NuUnserved X K) (hd : c.NPDesc X Y K)
    (w : D.what₂.places.Pl) : LatticeLengthsAtPlace X Y K w :=
  c.sizeDataLat_of_fin X Y K hNu hl hun hd (frac_of_ties hT)
    (fun u w hg _ => haveI := frac_of_ties hT u w hg; c.length_quotient_ne_top₂ X Y K hl.vram u w hg) w
end Formalism.BasicNotions.LatCmp
