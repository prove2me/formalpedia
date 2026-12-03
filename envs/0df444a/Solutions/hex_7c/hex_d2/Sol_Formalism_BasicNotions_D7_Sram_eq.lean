-- Prove2me | solution 1 for Formalism.BasicNotions.D7.Sram_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:11:07.653537+00:00
-- url     : https://prove2.me/submissions/29fd86c9-29ca-4f3e-bf9f-c8fbf8684447

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_9a.hex_dd.Thm_Formalism_BasicNotions_D7_mem_locW_iff
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
theorem _root_.solution (u : D.what₂.Word) (w : D.what₂.places.Pl) :
    LT.Sram D u w = locW D.what₂.places w (D.fm u).ramL := by
  ext y
  rw [D.mem_locW_iff]
  unfold LT.Sram MemberForms.S
  rw [Submodule.mem_inf, D.mem_locW_iff]
  constructor
  · rintro ⟨⟨s, hs, h1⟩, h2⟩
    refine ⟨s, hs, h1, ?_⟩
    have h3 : y ∈ (D.fm u).ramSub := h2
    show s • y ∈ (D.fm u).ramSub
    rw [← algebraMap_smul D.what₂.LL s y]
    exact Submodule.smul_mem _ _ h3
  · rintro ⟨s, hs, h1, h2⟩
    refine ⟨⟨s, hs, h1⟩, ?_⟩
    have h3 : s • y ∈ (D.fm u).ramSub := h2
    have hs0 : algebraMap (𝓞 D.what₂.LL) D.what₂.LL s ≠ 0 := by
      intro h0
      have : s = 0 := (FaithfulSMul.algebraMap_injective (𝓞 D.what₂.LL) D.what₂.LL) (h0.trans (map_zero _).symm)
      exact hs (this ▸ (D.plEq w).asIdeal.zero_mem)
    rw [← algebraMap_smul D.what₂.LL s y] at h3
    exact ((D.fm u).ramSub.smul_mem_iff hs0).1 h3
end Formalism.BasicNotions.D7
