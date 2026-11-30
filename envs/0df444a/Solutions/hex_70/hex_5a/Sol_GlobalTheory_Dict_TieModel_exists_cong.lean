-- Prove2me | solution 1 for GlobalTheory.Dict.TieModel.exists_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:12:59.747925+00:00
-- url     : https://prove2.me/submissions/7f1f0e72-51fd-480f-9d9f-100abadab368

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_2b.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_CoeffCongFactor
import Theorems.hex_67.hex_ce.Thm_GlobalTheory_SW_Lev_cong_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open GlobalTheory.SW.Lev
open Formalism.L2.Pj
open scoped Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.TieModel
noncomputable section
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {r n : ℕ} {X : Data E r}
namespace GlobalTheory.Dict.TieModel
theorem _root_.solution {𝔞 : Ideal (𝓞 E)} {N : Submodule (𝓞 E) (Fin r → E)} {v : Fin r → E} (hv : v ∈ loc 𝔞 X.Λ)
    (h : v ∈ loc 𝔞 (N ⊔ loc 𝔞 (𝔞 • X.Λ))) : ∃ u ∈ N, Cong X 𝔞 v u := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨u, hu, w, hw, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨a, m, hm, e'⟩ := cop_iff.1 hs
  refine ⟨a • u, N.smul_mem _ hu, ?_⟩
  have : v - a • u = m • v + a • w := by
    conv_lhs => rw [← one_smul (𝓞 E) v, ← e', add_smul, mul_smul, ← e, smul_add]
    abel
  rw [cong_iff, this]
  refine add_mem ?_ (Submodule.smul_mem _ _ hw)
  obtain ⟨t, ht, hv⟩ := hv
  exact ⟨t, ht, by rw [smul_comm]; exact Submodule.smul_mem_smul hm hv⟩
end GlobalTheory.Dict.TieModel
