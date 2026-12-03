-- Prove2me | solution 1 for Formalism.BasicNotions.LatCmp.M_inf_Vram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:30.877405+00:00
-- url     : https://prove2.me/submissions/3fea236e-8380-4174-b4e7-c77d084032e8

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_db.hex_50.Thm_Formalism_BasicNotions_D7_MramL_map
import Theorems.hex_bb.hex_cf.Thm_Formalism_BasicNotions_FBC_flat_ext
import Theorems.hex_fc.hex_04.Thm_Formalism_BasicNotions_LatCmp_embW_val
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
theorem _root_.solution (Y : LatInst D) (hv : c.VramDef Y) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    [IsFractionRing (D.gat u w hg).O (D.gat u w hg).Kf] :
    (D.gat u w hg).M ⊓ Y.Vram u w hg =
      Submodule.span (D.gat u w hg).O (c.cmpN u w hg '' (DV.MramL D u : Set (D.div.Nu u).V)) := by
  have h2 := (FBC.flat_ext (D.plEq w) (c.embW u w hg) (c.embW_val u w hg) (c.cmp u w hg) (c.cmp_smul u w hg)
    ((D.fm u).lat 0).b (c.cmp_li u w hg)).2 ((D.fm u).lat 0).L (D.fm u).ramSub
  have hV : Y.Vram u w hg = (Submodule.span (D.gat u w hg).Kf
      (c.cmp u w hg '' ((D.fm u).ramSub : Set ((D.fm u).lat 0).V))).restrictScalars (D.gat u w hg).O :=
    SetLike.coe_injective (hv u w hg)
  rw [← c.cmp_M u w hg, hV, h2]
  have h3 : (((D.fm u).lat 0).L ⊓ (D.fm u).ramSub.restrictScalars (𝓞 D.what₂.LL) :
      Submodule (𝓞 D.what₂.LL) ((D.fm u).lat 0).V) = (D.fm u).ramL := rfl
  rw [h3, ← D.MramL_map u, Submodule.map_coe, Set.image_image]
  rfl
end Formalism.BasicNotions.LatCmp
