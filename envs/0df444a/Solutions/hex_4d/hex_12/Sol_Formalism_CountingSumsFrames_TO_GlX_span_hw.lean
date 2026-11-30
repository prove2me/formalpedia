-- Prove2me | solution 1 for Formalism.CountingSumsFrames.TO.GlX.span_hw
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T23:18:01.309056+00:00
-- url     : https://prove2.me/submissions/32b09699-8b96-4262-a8e0-2190c1e8bdff

import Definitions.hex_a1.hex_79.Def_Formalism_PolynomialDimension_MultinomialDepth_PartnerM
import Definitions.hex_2a.hex_c1.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_WeightSpaceDimensionMonotone
import Definitions.hex_93.hex_dc.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_GamInt
import Definitions.hex_5d.hex_49.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_LieMat
import Definitions.hex_c9.hex_c7.Def_Formalism_PolynomialDimension_MultinomialDepth_TieOps
import Theorems.hex_70.hex_24.Thm_Formalism_CountingSumsFrames_TO_GlX_qlist_ne
import Theorems.hex_c9.hex_bb.Thm_Formalism_CountingSumsFrames_TO_GlX_cprod_mod
import Theorems.hex_58.hex_c3.Thm_Formalism_CountingSumsFrames_TO_GlX_iSup_stable
import Theorems.hex_b0.hex_5f.Thm_Formalism_CountingSumsFrames_TO_GlX_gen_kill
import Theorems.hex_d0.hex_4d.Thm_Formalism_GM_DimensionMonotonicity_Dle_antisymm
import Theorems.hex_c3.hex_40.Thm_Formalism_GM_DimensionMonotonicity_Dle_raise
import Theorems.hex_1b.hex_f9.Thm_Formalism_GM_DimensionMonotonicity_GlW_E_cprod
import Theorems.hex_9e.hex_7a.Thm_Formalism_GM_DimensionMonotonicity_GlW_comp_cprod
import Theorems.hex_c3.hex_14.Thm_Formalism_GM_DimensionMonotonicity_GlW_cprod_mem
import Theorems.hex_c2.hex_7e.Thm_Formalism_GM_DimensionMonotonicity_GlW_dom_of_hwmod
import Theorems.hex_e5.hex_01.Thm_Formalism_GM_DimensionMonotonicity_GlW_exists_hwmod
import Theorems.hex_4a.hex_c1.Thm_Formalism_GM_DimensionMonotonicity_GlW_gS_stable
import Theorems.hex_94.hex_5d.Thm_Formalism_GM_DimensionMonotonicity_GlW_graded_of
import Theorems.hex_09.hex_fc.Thm_Formalism_GM_DimensionMonotonicity_GlW_isWt_E
import Theorems.hex_1a.hex_ea.Thm_Formalism_GM_DimensionMonotonicity_GlW_raising_of
import Theorems.hex_92.hex_70.Thm_Formalism_GM_DimensionMonotonicity_GlW_subset_gS
import Theorems.hex_7d.hex_0a.Thm_Formalism_GM_DimensionMonotonicity_cprod_ne
import Theorems.hex_63.hex_ad.Thm_Formalism_GM_DimensionMonotonicity_dl_ne_zero
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last



set_option autoImplicit false
open Formalism Formalism.CountingSumsFrames Formalism.CountingSumsFrames.TO
open Formalism.GM.DimensionMonotonicity Finset
open Formalism.CountingSumsFrames.TO.GlX
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {r : ℕ} (G : GlW K V r)
namespace Formalism.CountingSumsFrames.TO.GlX
theorem _root_.solution {W : Submodule K V} (hW : G.Stable W) {S : Finset (Fin r → ℤ)}
    (hS : ∀ x ∈ W, ∀ μ ∉ S, G.comp μ x = 0) {ι : Type*} (h : ι → V) (la : ι → Fin r → ℤ)
    (hh : ∀ i, G.IsHW (la i) (h i)) (hhW : ∀ i, h i ∈ W) (hh0 : ∀ i, h i ≠ 0)
    (hsp : ∀ μ v, v ∈ W → G.IsHW μ v → v ∈ Submodule.span K (Set.range h)) :
    W ≤ ⨆ i, G.gS {h i} := by
  classical
  have hUs : G.Stable (⨆ i, G.gS {h i}) := iSup_stable G (fun i => G.gS_stable _)
  by_contra hn
  obtain ⟨v, hvW, hvU, μ, hvw, hr⟩ := G.exists_hwmod (G.graded_of hW) (G.raising_of hW) ⟨S, hS⟩ hn
  have hμ : DomW μ := G.dom_of_hwmod hUs hW ⟨S, hS⟩ hvW hvU hvw hr
  have hs : (((qlist S (GlW.casI μ)).map (fun c => (((GlW.casI μ - c : ℤ)) : K))).prod) ≠ 0 :=
    cprod_ne (V := V) (GlW.casI μ) _ (qlist_ne S _)
  have hmod := cprod_mod G hUs hvw hr (qlist S (GlW.casI μ))
  have hv'U : ((((qlist S (GlW.casI μ)).map (fun c => (((GlW.casI μ - c : ℤ)) : K))).prod)⁻¹ •
      G.cprod (qlist S (GlW.casI μ)) v) - v ∈ ⨆ i, G.gS {h i} := by
    have := Submodule.smul_mem _ ((((qlist S (GlW.casI μ)).map (fun c => (((GlW.casI μ - c : ℤ)) : K))).prod)⁻¹) hmod
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hs, one_smul] at this
  have hkill : ∀ a b, a < b → ∀ y ∈ ⨆ i, G.gS {h i},
      G.cprod (qlist S (GlW.casI μ)) (G.comp (μ + dl a b) y) = 0 := by
    intro a b hab y hy
    refine Submodule.iSup_induction _ (motive := fun y => G.cprod (qlist S (GlW.casI μ)) (G.comp (μ + dl a b) y) = 0) hy
      (fun i x hx => gen_kill G hW hS (hh i) (hhW i) (hh0 i) hμ (Dle_raise μ hab) ?_ x hx) (by simp) ?_
    · intro hle hlaμ
      rw [hlaμ] at hle
      have := Dle_antisymm hle (Dle_raise μ hab)
      exact dl_ne_zero (ne_of_lt hab) (by simpa using this)
    · intro x y hx hy; rw [map_add, map_add, hx, hy, add_zero]
  apply hvU
  have hv'hw : G.IsHW μ ((((qlist S (GlW.casI μ)).map (fun c => (((GlW.casI μ - c : ℤ)) : K))).prod)⁻¹ •
      G.cprod (qlist S (GlW.casI μ)) v) := by
    refine ⟨?_, fun a b hab => ?_⟩
    · show G.comp μ _ = _
      rw [map_smul, G.comp_cprod, hvw]
    · rw [map_smul, G.E_cprod]
      have hw := G.isWt_E hvw a b
      have := hkill a b hab _ (hr a b hab)
      rw [hw] at this
      rw [this, smul_zero]
  have hin := hsp μ _ (W.smul_mem _ (G.cprod_mem hW _ hvW)) hv'hw
  have hin' : _ ∈ ⨆ i, G.gS {h i} := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩; exact Submodule.mem_iSup_of_mem i (G.subset_gS _ (Set.mem_singleton _))) hin
  have hfin := Submodule.sub_mem _ hin' hv'U
  rwa [sub_sub_cancel] at hfin
end Formalism.CountingSumsFrames.TO.GlX
