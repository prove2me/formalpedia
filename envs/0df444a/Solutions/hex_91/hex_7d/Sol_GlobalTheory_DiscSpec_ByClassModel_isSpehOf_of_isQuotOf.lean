-- Prove2me | solution 1 for GlobalTheory.DiscSpec.ByClassModel.isSpehOf_of_isQuotOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:48:30.881681+00:00
-- url     : https://prove2.me/submissions/22645247-3d34-4a82-9d7c-7d4c010f91a6

import Mathlib
import Definitions.hex_86.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ResidualSpectrumByClass_ddb5f91ade2d48c9
import Definitions.hex_75.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DegreesPos_87e90d87123b4ca3
import Definitions.hex_22.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsSpehOfOfIsQuotOf_748c7605b929c844
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DiscSpec GlobalTheory.DiscSpec.ByClassModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
namespace GlobalTheory.DiscSpec.ByClassModel
theorem _root_.solution {V V' : Submodule ℂ (Sm E N)} (hq : IsQuotOf V' V) {a d : ℕ} {π : CuspSub E a}
    (h : IsSpehOf V π d) : IsSpehOf V' π d := by
  obtain ⟨h, ν, hν, f, hf, hc⟩ := h
  obtain ⟨g, hg, hd⟩ := hq
  refine ⟨h, ν, hν, g ∘ₗ f, by rw [Submodule.map_comp, hf, hg], fun o φ hφ => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hc o φ hφ, hd o _ (hf ▸ Submodule.mem_map_of_mem hφ)]
end GlobalTheory.DiscSpec.ByClassModel
