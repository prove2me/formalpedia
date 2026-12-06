-- Prove2me | solution 1 for GlobalTheory.TwFin.prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:45:09.552715+00:00
-- url     : https://prove2.me/submissions/73bfbad9-95ee-4f50-bb37-2e95c6f38380

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwFin
import Definitions.hex_c4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessGl1UnramifiedStatement
import Definitions.hex_07.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFinitenessSeparableNormStatement
import Definitions.hex_cd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerDecomposition
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.TwFin
namespace GlobalTheory.TwFin
theorem _root_.solution {H₁ H₂ : Type} [Group H₁] [Group H₂] (θ₁ : H₁ →* H₁) (θ₂ : H₂ →* H₂) (K₁ : Subgroup H₁)
    (K₂ : Subgroup H₂) (δ₁ N₁ : H₁) (δ₂ N₂ : H₂) (h₁ : TwFin θ₁ K₁ δ₁ N₁) (h₂ : TwFin θ₂ K₂ δ₂ N₂) :
    TwFin (θ₁.prodMap θ₂) (K₁.prod K₂) (δ₁, δ₂) (N₁, N₂) := by
  intro E
  obtain ⟨D₁, hD₁⟩ := h₁ (E.image Prod.fst)
  obtain ⟨D₂, hD₂⟩ := h₂ (E.image Prod.snd)
  refine ⟨D₁ ×ˢ D₂, fun t ht ⟨e, he, k, hk, hte⟩ => ?_⟩
  have ht1 : t.1 * N₁ = N₁ * t.1 := congrArg Prod.fst ht
  have ht2 : t.2 * N₂ = N₂ * t.2 := congrArg Prod.snd ht
  obtain ⟨u₁, hu₁, d₁, hd₁, k₁, hk₁, e₁⟩ :=
    hD₁ t.1 ht1 ⟨e.1, Finset.mem_image_of_mem _ he, k.1, hk.1, congrArg Prod.fst hte⟩
  obtain ⟨u₂, hu₂, d₂, hd₂, k₂, hk₂, e₂⟩ :=
    hD₂ t.2 ht2 ⟨e.2, Finset.mem_image_of_mem _ he, k.2, hk.2, congrArg Prod.snd hte⟩
  refine ⟨(u₁, u₂), ?_, (d₁, d₂), Finset.mem_product.2 ⟨hd₁, hd₂⟩, (k₁, k₂), ⟨hk₁, hk₂⟩, Prod.ext e₁ e₂⟩
  exact Prod.ext hu₁ hu₂
end GlobalTheory.TwFin
