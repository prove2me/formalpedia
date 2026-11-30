-- Prove2me | solution 1 for Formalism.L2.SG.Pf.G7.glueExists_of_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:35:33.760056+00:00
-- url     : https://prove2.me/submissions/4861becf-1c7a-4694-9a7f-4e2c7a0c12eb

import Mathlib
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanExists
import Definitions.hex_56.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocFSubspace
import Definitions.hex_90.hex_04.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_IsUnimodularAtIffVd
import Definitions.hex_b9.hex_f8.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ApplyMemSmulOfMemAutSub
import Definitions.hex_d4.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueExistsOfOf
import Theorems.hex_32.hex_c5.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_locF_inf_locF
import Theorems.hex_49.hex_57.Thm_Formalism_HermitianLattices_Ext_L3_LocF_locF_idem
import Theorems.hex_76.hex_e5.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_locF_idem
import Theorems.hex_3f.hex_7d.Thm_Formalism_HermitianLattices_Ext_L3_exists_unique_patch
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_SG_Pf_G7_eq_of_locF
import Theorems.hex_55.hex_a0.Thm_Formalism_L2_SG_Pf_G7_locF_dual
import Theorems.hex_74.hex_e0.Thm_Formalism_L2_SG_Pf_G7_locF_subspace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.G7
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
namespace Formalism.L2.SG.Pf.G7
theorem _root_.solution (hloc : GlueLocal) (hfin : BadFinite) : GlueExists := by
  intro K F V _ _ _ _ _ _ _ _ _ _ _ hK hF h hs hnd U hUc hpos hΛ₀' M hM hMi hc
  obtain ⟨Λ₀, hΛ₀, hΛ₀u⟩ := hΛ₀'
  obtain ⟨s, hsM⟩ := hfin K F V hK hF Λ₀ hΛ₀ U M hM
  choose T hT using fun 𝔭 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal} =>
    hloc K F V hK hF h hs hnd U hUc hpos ⟨Λ₀, hΛ₀, hΛ₀u⟩ M hM hMi 𝔭.1 𝔭.2 (hc 𝔭.1 𝔭.2)
  obtain ⟨Λ, ⟨hΛ, hΛs, hΛn⟩, -⟩ := exists_unique_patch hK hF hΛ₀ s T (fun 𝔭 _ => by
    obtain ⟨A, hA, e⟩ := (hT 𝔭).1
    exact ⟨by rw [← e, LocF.locF_idem], A, hA, e⟩)
  have key : ∀ 𝔭 : {𝔭 : Ideal (𝓞 F) // 𝔭.IsMaximal},
      locF 𝔭.1 Λ ⊓ U.restrictScalars (𝓞 K) = locF 𝔭.1 M ∧
        dualF h 𝔭.1 (locF 𝔭.1 Λ) = locF 𝔭.1 Λ := by
    intro 𝔭
    by_cases hp : 𝔭 ∈ s
    · rw [hΛs 𝔭 hp]
      exact ⟨(hT 𝔭).2.2, (hT 𝔭).2.1⟩
    · rw [hΛn 𝔭 hp]
      refine ⟨?_, ?_⟩
      · rw [← hsM 𝔭 hp, LIOrb.locF_inf_locF 𝔭.2, locF_subspace U 𝔭.2.isPrime]
      · rw [← locF_dual hF h hΛ₀.fg 𝔭.2.isPrime]
        exact congrArg (locF 𝔭.1) hΛ₀u
  refine ⟨Λ, hΛ, ?_, ?_⟩
  · show Formalism.HermitianLatticesTheory.dual h Λ = Λ
    apply eq_of_locF (F := F)
    intro 𝔭 h𝔭
    rw [locF_dual hF h hΛ.fg h𝔭.isPrime]
    exact (key ⟨𝔭, h𝔭⟩).2
  · apply eq_of_locF (F := F)
    intro 𝔭 h𝔭
    rw [LIOrb.locF_inf_locF h𝔭, locF_subspace U h𝔭.isPrime]
    exact (key ⟨𝔭, h𝔭⟩).1
end Formalism.L2.SG.Pf.G7
