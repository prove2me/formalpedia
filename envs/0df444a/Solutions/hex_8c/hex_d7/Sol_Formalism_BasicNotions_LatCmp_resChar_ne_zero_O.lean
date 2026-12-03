-- Prove2me | solution 1 for Formalism.BasicNotions.LatCmp.resChar_ne_zero_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:27:52.085946+00:00
-- url     : https://prove2.me/submissions/13f410b5-d718-4a5b-88f0-bafc44425e3c

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_e4.hex_fa.Thm_Formalism_BasicNotions_FBC_toO_injective
import Theorems.hex_fc.hex_04.Thm_Formalism_BasicNotions_LatCmp_embW_val
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
include c
namespace Formalism.BasicNotions.LatCmp
theorem _root_.solution (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    [IsFractionRing (D.gat u w hg).O (D.gat u w hg).Kf] :
    ((D.what₂.places.resChar w : ℕ) : (D.gat u w hg).O) ≠ 0 := by
  intro h0
  have h1 : FBC.toO (D.plEq w) (c.embW u w hg) (c.embW_val u w hg) ((D.what₂.places.resChar w : ℕ) : 𝓞 D.what₂.LL) = 0 := by
    rw [map_natCast, h0]
  have h2 := FBC.toO_injective (D.plEq w) (c.embW u w hg) (c.embW_val u w hg) (h1.trans (map_zero _).symm)
  exact (D.what₂.places.resChar_prime w).ne_zero (by exact_mod_cast h2)
end Formalism.BasicNotions.LatCmp
