-- Prove2me | solution 1 for GlobalTheory.SW.Lev.selfD_idq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:16:28.679142+00:00
-- url     : https://prove2.me/submissions/2dbbbf3b-d0d7-4166-819e-a63287a0e972

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Theorems.hex_9f.hex_c7.Thm_GlobalTheory_SW_Lev_mem_of_loc
import Theorems.hex_2b.hex_95.Thm_GlobalTheory_SW_Lev_exists_gen
import Theorems.hex_50.hex_a3.Thm_GlobalTheory_SW_Lev_coe_bar
import Theorems.hex_c6.hex_0f.Thm_GlobalTheory_SW_Lev_bar_bar
import Theorems.hex_a0.hex_97.Thm_GlobalTheory_SW_Lev_mem_conjI
import Theorems.hex_9d.hex_5c.Thm_GlobalTheory_SW_Lev_O_smul
import Theorems.hex_b6.hex_ca.Thm_GlobalTheory_SW_Lev_EF_smulE
import Theorems.hex_df.hex_8e.Thm_GlobalTheory_SW_Lev_EF_smul
import Theorems.hex_7f.hex_10.Thm_GlobalTheory_SW_Lev_EF_add_left
import Theorems.hex_0e.hex_f3.Thm_GlobalTheory_SW_Lev_EF_add_right
import Theorems.hex_c4.hex_d7.Thm_GlobalTheory_SW_Lev_smul_le_idq
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
namespace GlobalTheory.SW.Lev
theorem _root_.solution {P : Ideal (𝓞 E)} (h0 : P ≠ ⊥) (h1 : P ≠ ⊤) (hc : IsCoprime P (conjI P))
    {L : Lt E r} (hL : SelfD X L) : SelfD X (idq P (conjI P) L) := by
  have hb {a : 𝓞 E} (ha : a ∈ P) : bar a ∈ conjI P := mem_conjI.2 (by rwa [bar_bar])
  obtain ⟨p, hp, hp0, t, ht, hgen⟩ := exists_gen h0 h0 h1
  have hp0' : (p : E) ≠ 0 := by simpa using hp0
  refine ⟨?_, fun x => ⟨fun hx y hy => ?_, fun h b hb' => ?_⟩⟩
  · have hq : bar p ≠ 0 := fun e => hp0 (by rw [← bar_bar p, e, map_zero])
    refine Submodule.fg_of_fg_map_injective (LinearMap.lsmul (𝓞 E) _ (bar p))
      (LinearMap.lsmul_injective hq) ?_
    refine Submodule.FG.of_le hL.1 ?_
    rintro _ ⟨v, hv, rfl⟩
    exact Submodule.smul_le_right (hv _ (hb hp))
  · obtain ⟨m, hm, m', hm', e⟩ := Ideal.isCoprime_iff_exists.1 hc
    have k1 : ∀ z ∈ P • L, ∃ k : ℤ, EF X x z = k := fun z hz => by
      refine Submodule.smul_induction_on hz (fun a ha l hl => ?_) ?_
      · rw [← bar_bar a, ← EF_smul]
        exact (hL.2 _).1 (Submodule.smul_le_right (hx _ (hb ha))) l hl
      · rintro u v ⟨k, hk⟩ ⟨l, hl⟩
        exact ⟨k + l, by rw [EF_add_right, hk, hl, Int.cast_add]⟩
    have k2 : ∀ z ∈ P • L, ∃ k : ℤ, EF X z y = k := fun z hz => by
      refine Submodule.smul_induction_on hz (fun a ha l hl => ?_) ?_
      · rw [EF_smul]
        exact (hL.2 _).1 hl _ (Submodule.smul_le_right (hy _ (hb ha)))
      · rintro u v ⟨k, hk⟩ ⟨l, hl⟩
        exact ⟨k + l, by rw [EF_add_left, hk, hl, Int.cast_add]⟩
    obtain ⟨k, hk⟩ := k1 _ (hy _ (hb hm))
    obtain ⟨l, hl⟩ := k2 _ (hx _ hm')
    refine ⟨k + l, ?_⟩
    rw [← one_smul (𝓞 E) x, ← e, add_smul, EF_add_left, EF_smul, hk, hl, Int.cast_add]
  · have hm := mem_conjI.1 hb'
    have hz : b • x ∈ L := (hL.2 _).2 fun l hl => by
      rw [EF_smul]
      exact h _ (smul_le_idq _ _ _ (Submodule.smul_mem_smul hm hl))
    refine mem_of_loc hz le_rfl ⟨t, ht, ?_⟩
    have hw : ((t : E) * b / p) • x ∈ L := (hL.2 _).2 fun l hl => by
      rw [EF_smulE]
      refine h _ fun a ha => ?_
      obtain ⟨c, hc⟩ := hgen _ (mem_conjI.1 ha)
      have : a • cc ((t : E) * b / p) • l = bar b • bar c • l := by
        have e : (t : E) * cc (a : E) = p * c := by
          rw [← coe_bar]; exact_mod_cast congrArg (fun z : 𝓞 E => (z : E)) hc
        rw [O_smul, O_smul, O_smul, smul_smul, smul_smul, coe_bar, coe_bar]
        congr 1
        have e2 : (c : E) = t * cc (a : E) / p := by rw [e]; field_simp
        rw [e2]
        simp only [cc, map_mul, map_div₀, IsCMField.complexConj_apply_apply]
        ring
      rw [this]
      exact Submodule.smul_mem_smul hm (L.smul_mem _ hl)
    have : t • b • x = p • ((t : E) * b / p) • x := by
      rw [O_smul, O_smul, O_smul, smul_smul, smul_smul]; congr 1; field_simp
    rw [this]
    exact Submodule.smul_mem_smul hp hw
end GlobalTheory.SW.Lev
