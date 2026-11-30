-- Prove2me | solution 1 for GlobalTheory.KTypeDatum.isKTypeDatum_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:08:03.677823+00:00
-- url     : https://prove2.me/submissions/3e62e060-8b61-4842-8275-ff1af3e7894a

import Mathlib
import Definitions.hex_3c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsKTypeDatum
import Definitions.hex_c6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfCompRangeRestrict
import Theorems.hex_48.hex_f7.Thm_GlobalTheory_KTypeDatum_isKMap_comp_rangeRestrict
import Theorems.hex_88.hex_a1.Thm_GlobalTheory_KTypeDatum_isKMap_comp_subtype
import Theorems.hex_f6.hex_bc.Thm_GlobalTheory_KTypeDatum_eq_zero_of_comp_rangeRestrict
import Theorems.hex_33.hex_50.Thm_GlobalTheory_KTypeDatum_comp_subtype_ne_zero
import Theorems.hex_c6.hex_04.Thm_GlobalTheory_KTypeDatum_comp_rangeRestrict_comp
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.KTypeTest GlobalTheory.KTypeDatum
open GlobalTheory GlobalTheory.KTypeDatum
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.KTypeDatum
theorem _root_.solution {π₀ : IrrGL k} {t N : ℕ} {J : Subgroup (KO k (Fin N))} {W : Type} [AddCommGroup W]
    [Module ℂ W] {τ : Representation ℂ J W} {q : ℕ} {T : ℕ → Module.End ℂ (indSpace J τ)}
    (h : IsHeckeTypeDatum π₀ t J τ q T) (e : Module.End ℂ (indSpace J τ)) (he : e * e = e)
    (heT : ∀ i, i + 1 < t → e * T i = (q : ℂ) • e)
    (hc : ∀ κ : KO k (Fin N), ind J τ κ * e = e * ind J τ κ)
    (hfix : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (F : indSpace J τ →ₗ[ℂ] V),
      (∀ i, i + 1 < t → F ∘ₗ T i = (q : ℂ) • F) → F ∘ₗ e = F) :
    IsKTypeDatum π₀ t J τ (LinearMap.range e) (range_stable hc) := by
  obtain ⟨-, hfd, h1, h3, -, -, -, -, h4, hN, F5, hF5, hK5, hT5⟩ := h
  refine ⟨h1, ?_, h3, ?_, ?_⟩
  · haveI := hfd; infer_instance
  · intro r y hd hs hin hn f hf
    exact eq_zero_of_comp_rangeRestrict he (h4 r y hd hs hin hn _ (isKMap_comp_rangeRestrict hc hf)
      fun i hi => comp_rangeRestrict_comp (heT i hi))
  · exact ⟨hN, _, comp_subtype_ne_zero hF5 (hfix _ F5 hT5), isKMap_comp_subtype hc hK5⟩
end GlobalTheory.KTypeDatum
