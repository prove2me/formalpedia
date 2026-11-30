-- Prove2me | solution 1 for Formalism.BasicNotions.LatCmp.NP_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:03:56.680106+00:00
-- url     : https://prove2.me/submissions/90f190cc-8fb0-44ec-909a-a690765ed865

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_d8.hex_f4.Thm_Formalism_BasicNotions_FBC_span_image_le_of_loc
import Theorems.hex_fc.hex_04.Thm_Formalism_BasicNotions_LatCmp_embW_val
import Theorems.hex_87.hex_2d.Thm_Formalism_BasicNotions_LatCmp_cmpN_smul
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
theorem _root_.solution {L : SizeData₂ D} (X : Inst D L) (Y : LatInst D) (K : Consts) (hNu : DV.NuDef D L)
    (hs : c.NuServedDef X Y K) (hd : c.NPDesc X Y K) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    [IsFractionRing (D.gat u w hg).O (D.gat u w hg).Kf]
    (hVV : VV X K (aL L) (bL L) (D.what₂.places.resChar w) ≠ ∅) :
    NP X Y K u w hg = Submodule.span (D.gat u w hg).O
      (c.cmpN u w hg '' ((L.NuLat u ⊓ DV.MramL D u : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) : Set (D.div.Nu u).V)) := by
  have hT : D.what₂.places.resChar w ≠ (D.mem u).A.T := by
    intro h
    exact hg.2.2.2.2.2 (h ▸ dvd_rfl)
  apply le_antisymm
  · refine (hd u w hg hVV).trans ?_
    have h1 : c.cmp u w hg '' {y | y ∈ (D.fm u).ramSub ∧ c.cmp u w hg y ∈ NP X Y K u w hg} =
        c.cmpN u w hg '' {x | InLoc (D.plEq w) (L.NuLat u) x} := by
      ext z
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        rw [← D.nuIn_range u] at hy1
        obtain ⟨x, rfl⟩ := hy1
        exact ⟨x, (hs u w hg hVV x).2 hy2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨D.nuIn u x, ⟨?_, (hs u w hg hVV x).1 hx⟩, rfl⟩
        rw [← D.nuIn_range u]
        exact ⟨x, rfl⟩
    rw [h1]
    apply FBC.span_image_le_of_loc (D.plEq w) (c.embW u w hg) (c.embW_val u w hg) (c.cmpN u w hg) (c.cmpN_smul u w hg)
    rintro x ⟨s, hs1, hs2⟩
    obtain ⟨s', hs1', hs2'⟩ := hNu.1 u w hT _ hs2
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hs2'
    refine ⟨s' * s, ?_, ?_, ?_⟩
    · exact fun h => ((D.plEq w).isPrime.mem_or_mem h).elim hs1' hs1
    · rw [mul_smul]; exact Submodule.smul_mem _ _ hs2
    · rw [mul_smul]; exact hs2'
  · rw [Submodule.span_le]
    rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
    exact (hs u w hg hVV x).1 ⟨1, fun h => (D.plEq w).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by rwa [one_smul]⟩
end Formalism.BasicNotions.LatCmp
