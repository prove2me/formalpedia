-- Prove2me | solution 1 for Formalism.BasicNotions.D7.lenLoc_atT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:50:49.080151+00:00
-- url     : https://prove2.me/submissions/37f68a3a-24b8-4a45-9316-8ba0db97d871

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
import Theorems.hex_47.hex_cf.Thm_Formalism_BasicNotions_FBC_length_valuationRing
import Theorems.hex_2d.hex_25.Thm_Formalism_BasicNotions_FBC_length_congr
import Theorems.hex_cb.hex_62.Thm_Formalism_BasicNotions_D7_val_nonneg_iff
import Theorems.hex_9a.hex_dd.Thm_Formalism_BasicNotions_D7_mem_locW_iff
import Theorems.hex_84.hex_01.Thm_Formalism_BasicNotions_InLoc_inf_iff
import Theorems.hex_f4.hex_cb.Thm_Formalism_BasicNotions_InLoc_map_iff
import Theorems.hex_d0.hex_34.Thm_Formalism_BasicNotions_D7_intW_dvr
import Theorems.hex_1b.hex_29.Thm_Formalism_BasicNotions_D7_intW_frac
import Theorems.hex_7c.hex_d2.Thm_Formalism_BasicNotions_D7_Sram_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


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
open IsDedekindDomain
variable (D : D7)
namespace Formalism.BasicNotions.D7
theorem _root_.solution {L : SizeData₂ D} (hAtT : NuAtTDef D L) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hw : D.what₂.places.resChar w = (D.mem u).A.T) :
    DV.lenLoc (D.plEq w) (L.NuLat u) (DV.MramL D u) =
      Module.length (LT.Ow D w) (↥(LT.Sram D u w) ⧸ (LT.Nlam D u w).comap (LT.Sram D u w).subtype) := by
  haveI := D.intW_dvr w
  haveI := D.intW_frac w
  have hσ : ∀ x : D.what₂.LL, (D.plEq w).valuation D.what₂.LL x ≤ 1 ↔
      (RingHom.id D.what₂.LL) x ∈ Set.range (algebraMap (intW D.what₂.places w) D.what₂.LL) := by
    intro x
    rw [← D.val_nonneg_iff w x]
    constructor
    · exact fun h => ⟨⟨x, h⟩, rfl⟩
    · rintro ⟨c, hc⟩
      have hc' : (c : D.what₂.LL) = x := hc
      rw [← hc']
      exact c.2
  have key := FBC.length_valuationRing (D.plEq w) (RingHom.id D.what₂.LL) hσ (fun c => ⟨c, rfl⟩)
    (D.nuIn u).toAddMonoidHom (fun a x => map_smul (D.nuIn u) a x) (D.div.Nu u).b
    ((D.div.Nu u).b.linearIndependent.map' (D.nuIn u) (LinearMap.ker_eq_bot.2 (D.nuIn_inj u)))
    (L.NuLat u ⊓ DV.MramL D u) (DV.MramL D u) inf_le_right
  have hcomap : (L.NuLat u ⊓ DV.MramL D u).comap (DV.MramL D u).subtype = (L.NuLat u).comap (DV.MramL D u).subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]
  rw [hcomap] at key
  have key' : _ = DV.lenLoc (D.plEq w) (L.NuLat u) (DV.MramL D u) := key
  rw [← key']
  have hA : Submodule.span (intW D.what₂.places w) ((D.nuIn u).toAddMonoidHom '' (DV.MramL D u : Set (D.div.Nu u).V)) =
      LT.Sram D u w := by
    rw [D.Sram_eq u w, ← D.MramL_map u]
    rfl
  have hB : Submodule.span (intW D.what₂.places w) ((D.nuIn u).toAddMonoidHom ''
      ((L.NuLat u ⊓ DV.MramL D u : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) : Set (D.div.Nu u).V)) =
      LT.Nlam D u w ⊓ LT.Sram D u w := by
    have h1 : Submodule.span (intW D.what₂.places w) ((D.nuIn u).toAddMonoidHom ''
        ((L.NuLat u ⊓ DV.MramL D u : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) : Set (D.div.Nu u).V)) =
        locW D.what₂.places w ((L.NuLat u ⊓ DV.MramL D u).map ((D.nuIn u).restrictScalars (𝓞 D.what₂.LL))) := rfl
    rw [h1]
    ext y
    rw [D.mem_locW_iff, Submodule.mem_inf, D.Sram_eq u w, D.mem_locW_iff, ← D.MramL_map u]
    have hinj : Function.Injective ((D.nuIn u).restrictScalars (𝓞 D.what₂.LL)) := D.nuIn_inj u
    have hrange : ∀ (A : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V),
        InLoc (D.plEq w) (A.map ((D.nuIn u).restrictScalars (𝓞 D.what₂.LL))) y → ∃ x, D.nuIn u x = y := by
      rintro A ⟨s, hs, x, -, hx⟩
      have hs0 : algebraMap (𝓞 D.what₂.LL) D.what₂.LL s ≠ 0 := by
        intro h0
        have : s = 0 := (FaithfulSMul.algebraMap_injective (𝓞 D.what₂.LL) D.what₂.LL) (h0.trans (map_zero _).symm)
        exact hs (this ▸ (D.plEq w).asIdeal.zero_mem)
      refine ⟨(algebraMap (𝓞 D.what₂.LL) D.what₂.LL s)⁻¹ • x, ?_⟩
      have hx' : D.nuIn u x = s • y := hx
      rw [map_smul, hx', ← algebraMap_smul D.what₂.LL s y, smul_smul, inv_mul_cancel₀ hs0, one_smul]
    constructor
    · intro h
      obtain ⟨x, rfl⟩ := hrange _ h
      have h2 := (InLoc.map_iff (D.plEq w) _ hinj _ x).1 h
      rw [InLoc.inf_iff] at h2
      exact ⟨(hAtT u w hw x).1 h2.1, (InLoc.map_iff (D.plEq w) _ hinj _ x).2 h2.2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨x, rfl⟩ := hrange _ h2
      apply (InLoc.map_iff (D.plEq w) _ hinj _ x).2
      rw [InLoc.inf_iff]
      exact ⟨(hAtT u w hw x).2 h1, (InLoc.map_iff (D.plEq w) _ hinj _ x).1 h2⟩
  rw [FBC.length_congr hA hB, Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]
end Formalism.BasicNotions.D7
