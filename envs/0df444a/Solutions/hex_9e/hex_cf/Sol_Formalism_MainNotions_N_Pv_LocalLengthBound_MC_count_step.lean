-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.MC.count_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:58:28.005047+00:00
-- url     : https://prove2.me/submissions/e01f0a90-980c-4649-a4ff-257317685058

import Mathlib
import Definitions.hex_81.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSAddLeft
import Definitions.hex_51.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IndepOfSpan
import Theorems.hex_22.hex_fc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_sumAt_apply
import Theorems.hex_df.hex_94.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_mem_Ub
import Theorems.hex_e7.hex_66.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_Ub_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.MC
open Module Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]
variable {r : ℕ} {Fil : ℤ → Submodule LL E} (hFa : Antitone Fil) (D : Submodule LL E)
  [FiniteDimensional LL D] {e : Fin r → ℤ → E}
include hFa
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.MC
theorem _root_.solution (he : ∀ m k, e m k ∈ D ⊓ Fil (-k))
    (hS : ∀ k : ℤ, ∀ w ∈ D ⊓ Fil (-k), ∃ c : Fin r → LL,
      (∀ j < k, ∑ m, c m • e m j ∈ Fil (-j + 1)) ∧ ∑ m, c m • e m k - w ∈ Fil (-k + 1))
    (j : ℤ) :
    finrank LL ↥(Ub Fil e (j + 1)) + finrank LL ↥(D ⊓ Fil (-j)) =
      finrank LL ↥(Ub Fil e j) + finrank LL ↥(D ⊓ Fil (-j + 1)) := by
  let ψ : ↥(Ub Fil e j) →ₗ[LL] E ⧸ Fil (-j + 1) :=
    (Fil (-j + 1)).mkQ ∘ₗ sumAt e j ∘ₗ (Ub Fil e j).subtype
  have hle : Ub Fil e (j + 1) ≤ Ub Fil e j := Ub_anti Fil e (by omega)
  have hker : LinearMap.ker ψ = (Ub Fil e (j + 1)).comap (Ub Fil e j).subtype := by
    ext ⟨c, hc⟩
    simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, sumAt_apply]
    rw [mem_Ub]
    constructor
    · intro h i hi
      rcases lt_or_eq_of_le (show i ≤ j by omega) with hi' | rfl
      · exact (mem_Ub Fil e j c).1 hc i hi'
      · exact h
    · intro h
      exact h j (by omega)
  have hrange : LinearMap.range ψ = (D ⊓ Fil (-j)).map (Fil (-j + 1)).mkQ := by
    apply le_antisymm
    · rintro _ ⟨⟨c, hc⟩, rfl⟩
      refine ⟨sumAt e j c, ?_, rfl⟩
      rw [sumAt_apply]
      exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (he m j)
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨c, hlow, hk⟩ := hS j w hw
      refine ⟨⟨c, (mem_Ub Fil e j c).2 hlow⟩, ?_⟩
      simp only [ψ, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply]
      rw [Submodule.Quotient.eq, sumAt_apply]
      exact hk
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hker, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, hrange] at h1
  have : FiniteDimensional LL ↥(D ⊓ Fil (-j)) := Submodule.finiteDimensional_of_le inf_le_left
  let φ : ↥(D ⊓ Fil (-j)) →ₗ[LL] E ⧸ Fil (-j + 1) := (Fil (-j + 1)).mkQ ∘ₗ (D ⊓ Fil (-j)).subtype
  have hle' : D ⊓ Fil (-j + 1) ≤ D ⊓ Fil (-j) := inf_le_inf_left _ (hFa (by omega))
  have hφr : LinearMap.range φ = (D ⊓ Fil (-j)).map (Fil (-j + 1)).mkQ := by
    simp only [φ, LinearMap.range_comp, Submodule.range_subtype]
  have hφk : LinearMap.ker φ = (D ⊓ Fil (-j + 1)).comap (D ⊓ Fil (-j)).subtype := by
    ext ⟨x, hx⟩
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.mem_inf]
    exact ⟨fun h => ⟨(Submodule.mem_inf.1 hx).1, h⟩, fun h => h.2⟩
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hφr, hφk, (Submodule.comapSubtypeEquivOfLe hle').finrank_eq] at h2
  omega
end Formalism.MainNotions.N.Pv.LocalLengthBound.MC
