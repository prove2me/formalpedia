-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.complete_reducibility_findim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:52:42.808158+00:00
-- url     : https://prove2.me/submissions/359c4869-2897-4d10-a95a-e466c554ec85

import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightComponentsMemInvariant
import Definitions.hex_20.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightDominantHolds
import Definitions.hex_e7.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsHighestWeightVectorFindim
import Theorems.hex_88.hex_e0.Thm_Formalism_MainNotions_G_GLWeightTheory_exists_highest_weight_vector_findim
import Theorems.hex_90.hex_da.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_sum_stable
import Theorems.hex_6e.hex_92.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_isGLRep
import Theorems.hex_35.hex_4f.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_isHWV_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (K V : Type) [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (n : ℕ) (E : GLOps n K V) (hE : IsGLRep E) :
    (⨆ mu : Fin n → ℤ, isoSub E mu) = ⊤ := by
  obtain ⟨U', hc, hst⟩ := h2 K V n E hE (⨆ mu : Fin n → ℤ, isoSub E mu)
    (fun a b x hx => isotypic_sum_stable E a b hx)
  have hbot : U' = ⊥ := by
    by_contra hne
    have : Nontrivial U' := Submodule.nontrivial_iff_ne_bot.2 hne
    obtain ⟨mu, v, hv⟩ := exists_highest_weight_vector_findim (restricted_isGLRep E U' hst hE)
    have hv' := (restricted_isHWV_iff E U' hst mu v).1 hv
    have h1 : (v : V) ∈ ⨆ mu : Fin n → ℤ, isoSub E mu :=
      Submodule.mem_iSup_of_mem mu (Submodule.subset_span ⟨1, (Umon E).one_mem, (v : V), hv', rfl⟩)
    have h3 : (v : V) ∈ (⨆ mu : Fin n → ℤ, isoSub E mu) ⊓ U' := ⟨h1, v.2⟩
    rw [hc.inf_eq_bot] at h3
    exact hv'.1 ((Submodule.mem_bot K).1 h3)
  have := hc.sup_eq_top
  rwa [hbot, sup_bot_eq] at this
end Formalism.MainNotions.G.GLWeightTheory
