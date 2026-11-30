-- Prove2me | solution 1 for P2M_GlobalTheory_Proof_exists_semisimplification__partial_of_stable_c7ccd27d772b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:09:56.979546+00:00
-- url     : https://prove2.me/submissions/6794338b-1b1c-48e3-8146-31a4a1ebac1d

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Theorems.hex_e1.hex_8f.Thm_P2M_GlobalTheory_Proof_exists_semisimplification__partial_bot_d5f44018ba3f
import Theorems.hex_f2.hex_0f.Thm_P2M_GlobalTheory_Proof_exists_semisimplification__partial_step_204b8730740f
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
namespace GlobalTheory.Proof.exists_semisimplification'
variable {k Γ : Type} [Field k] [Group Γ] {V : Type} [AddCommGroup V] [Module k V]
private theorem partial_of_stable_finrank [FiniteDimensional k V] (ρ : Representation k Γ V) (n : ℕ) :
    ∀ U : Submodule k V, Module.finrank k U = n → Stable ρ U → Partial ρ U := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hn hU
    by_cases hb : U = ⊥
    · subst hb
      exact partial_bot ρ
    · have hbot : Stable ρ (⊥ : Submodule k V) := by
        intro g v hv
        rw [Submodule.mem_bot] at hv ⊢
        rw [hv, map_zero]
      have hne : {X : Submodule k V | Stable ρ X ∧ X < U}.Nonempty :=
        ⟨⊥, hbot, bot_lt_iff_ne_bot.mpr hb⟩
      obtain ⟨U', ⟨hU', hlt⟩, hmin⟩ := (wellFounded_gt (α := Submodule k V)).has_min _ hne
      have hmax : ∀ X, Stable ρ X → U' ≤ X → X ≤ U → X = U' ∨ X = U := by
        intro X hX h1 h2
        by_cases hXU : X = U
        · exact Or.inr hXU
        · left
          by_contra hne'
          exact hmin X ⟨hX, lt_of_le_of_ne h2 hXU⟩ (lt_of_le_of_ne h1 (Ne.symm hne'))
      exact partial_step ρ U U' hU hU' hlt.le hmax
        (ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) U' rfl hU')
end GlobalTheory.Proof.exists_semisimplification'
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.exists_semisimplification'
variable {k Γ : Type} [Field k] [Group Γ] {V : Type} [AddCommGroup V] [Module k V]
namespace GlobalTheory.Proof.exists_semisimplification'
theorem _root_.solution [FiniteDimensional k V] (ρ : Representation k Γ V) (U : Submodule k V) :
    Stable ρ U → Partial ρ U := by
  intro hU
  exact partial_of_stable_finrank ρ _ U rfl hU
end GlobalTheory.Proof.exists_semisimplification'
