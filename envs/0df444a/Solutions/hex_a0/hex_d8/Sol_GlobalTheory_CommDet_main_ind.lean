-- Prove2me | solution 1 for GlobalTheory.CommDet.main_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:25:23.453598+00:00
-- url     : https://prove2.me/submissions/5441b8ce-5f49-4211-b742-c6d61334e333

import Mathlib
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStableGraphOfEqualAnnihilators
import Theorems.hex_53.hex_51.Thm_GlobalTheory_CommDet_kills_iff_map
import Theorems.hex_6c.hex_67.Thm_GlobalTheory_CommDet_eig_drop
import Theorems.hex_12.hex_87.Thm_GlobalTheory_CommDet_graph_of_scalars
import Theorems.hex_ae.hex_9c.Thm_GlobalTheory_CommDet_drop_le
import Theorems.hex_8a.hex_df.Thm_GlobalTheory_CommDet_comm_drop
import Theorems.hex_44.hex_fb.Thm_GlobalTheory_CommDet_map_le_self
import Theorems.hex_9e.hex_57.Thm_GlobalTheory_CommDet_stab_drop
import Theorems.hex_9b.hex_cc.Thm_GlobalTheory_CommDet_irr_drop
import Theorems.hex_f8.hex_c0.Thm_GlobalTheory_CommDet_kills_drop
import Theorems.hex_e1.hex_7b.Thm_GlobalTheory_CommDet_glue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.CommDet
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}
namespace GlobalTheory.CommDet
theorem _root_.solution (n : ℕ) : ∀ (C : ι → Subalgebra ℂ (Module.End ℂ V)) (U₁ U₂ : Submodule ℂ V),
    FiniteDimensional ℂ U₁ → finrank ℂ U₁ = n → U₁ ≠ ⊥ → U₂ ≠ ⊥ →
    Stab C U₁ → Stab C U₂ → Comm C U₁ → Comm C U₂ →
    (∀ v, ∀ c ∈ C v, Kills c U₁ ↔ Kills c U₂) → Irr C U₁ → Irr C U₂ →
    ∃ X, Graph C U₁ U₂ X := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C U₁ U₂ hfd hn h₁ h₂ hS₁ hS₂ hC₁ hC₂ hK hI₁ hI₂
  classical
  haveI := hfd
  by_cases hB : ∀ v, ∀ a ∈ C v, ∃ μ : ℂ, ∀ x ∈ U₁, a x = μ • x
  · apply graph_of_scalars C U₁ U₂ h₁ h₂
    intro v a ha
    obtain ⟨μ, hμ⟩ := hB v a ha
    refine ⟨μ, hμ, ?_⟩
    have hm : a - algebraMap ℂ (Module.End ℂ V) μ ∈ C v :=
      sub_mem ha (Subalgebra.algebraMap_mem _ μ)
    have hk : Kills (a - algebraMap ℂ (Module.End ℂ V) μ) U₁ := by
      intro x hx
      simp [hμ x hx]
    intro x hx
    have := (hK v _ hm).mp hk x hx
    simpa [sub_eq_zero] using this
  push_neg at hB
  obtain ⟨v₁, a₁, ha₁, hna⟩ := hB
  obtain ⟨μ₁, hμ₁⟩ := eig_drop U₁ h₁ a₁ (fun x hx => hS₁ v₁ a₁ ha₁ x hx)
  have he₁m : a₁ - algebraMap ℂ (Module.End ℂ V) μ₁ ∈ C v₁ :=
    sub_mem ha₁ (Subalgebra.algebraMap_mem _ μ₁)
  have he₁ne : U₁.map (a₁ - algebraMap ℂ (Module.End ℂ V) μ₁) ≠ ⊥ := by
    intro h
    obtain ⟨x, hx, hne⟩ := hna μ₁
    apply hne
    have := (kills_iff_map _ U₁).mpr h x hx
    simpa [sub_eq_zero] using this
  have hex : ∃ m, ∃ v, ∃ c ∈ C v, U₁.map c ≠ ⊥ ∧ finrank ℂ (U₁.map c) = m :=
    ⟨_, v₁, _, he₁m, he₁ne, rfl⟩
  obtain ⟨v, c₀, hc₀, hc₀ne, hc₀fr⟩ := Nat.find_spec hex
  have hmin : ∀ w, ∀ c ∈ C w, U₁.map c ≠ ⊥ → Nat.find hex ≤ finrank ℂ (U₁.map c) :=
    fun w c hc hne => Nat.find_min' hex ⟨w, c, hc, hne, rfl⟩
  have hlt : finrank ℂ (U₁.map c₀) < n := by
    have := hmin v₁ _ he₁m he₁ne
    omega
  have hsc : ∀ a ∈ C v, ∃ μ : ℂ, (∀ x ∈ U₁, c₀ (a (c₀ x)) = μ • c₀ x) ∧
      (∀ x ∈ U₂, c₀ (a (c₀ x)) = μ • c₀ x) := by
    intro a ha
    have hg : ∀ x ∈ U₁.map c₀, (c₀ * a) x ∈ U₁.map c₀ := by
      rintro _ ⟨y, hy, rfl⟩
      exact Submodule.mem_map_of_mem (hS₁ v a ha _ (hS₁ v c₀ hc₀ y hy))
    obtain ⟨μ, hμ⟩ := eig_drop (U₁.map c₀) hc₀ne (c₀ * a) hg
    have hem : (c₀ * a - algebraMap ℂ (Module.End ℂ V) μ) * c₀ ∈ C v :=
      mul_mem (sub_mem (mul_mem hc₀ ha) (Subalgebra.algebraMap_mem _ μ)) hc₀
    have hmap : U₁.map ((c₀ * a - algebraMap ℂ (Module.End ℂ V) μ) * c₀) =
        (U₁.map c₀).map (c₀ * a - algebraMap ℂ (Module.End ℂ V) μ) := by
      rw [Module.End.mul_eq_comp, Submodule.map_comp]
    have hk : Kills ((c₀ * a - algebraMap ℂ (Module.End ℂ V) μ) * c₀) U₁ := by
      rw [kills_iff_map]
      by_contra hne
      have := hmin v _ hem hne
      rw [hmap] at this
      omega
    refine ⟨μ, fun x hx => ?_, fun x hx => ?_⟩
    · have := hk x hx
      simpa [sub_eq_zero] using this
    · have := (hK v _ hem).mp hk x hx
      simpa [sub_eq_zero] using this
  have hk₁ : ¬ Kills c₀ U₁ := fun h => hc₀ne ((kills_iff_map c₀ U₁).mp h)
  have hk₂ : ¬ Kills c₀ U₂ := fun h => hk₁ ((hK v c₀ hc₀).mpr h)
  have h₂' : U₂.map c₀ ≠ ⊥ := fun h => hk₂ ((kills_iff_map c₀ U₂).mpr h)
  have hsc₁ : ∀ a ∈ C v, ∃ μ : ℂ, ∀ x ∈ U₁, c₀ (a (c₀ x)) = μ • c₀ x :=
    fun a ha => (hsc a ha).imp fun _ h => h.1
  have hsc₂ : ∀ a ∈ C v, ∃ μ : ℂ, ∀ x ∈ U₂, c₀ (a (c₀ x)) = μ • c₀ x :=
    fun a ha => (hsc a ha).imp fun _ h => h.2
  obtain ⟨X', hX'⟩ := ih _ hlt (drop C v) (U₁.map c₀) (U₂.map c₀) inferInstance rfl hc₀ne h₂'
    (stab_drop hS₁ hC₁ hc₀) (stab_drop hS₂ hC₂ hc₀)
    (comm_drop C v hC₁ (map_le_self hS₁ hc₀)) (comm_drop C v hC₂ (map_le_self hS₂ hc₀))
    (fun w d hd => by
      rw [kills_drop hS₁ hC₁ hI₁ hc₀ hc₀ne w d hd, kills_drop hS₂ hC₂ hI₂ hc₀ h₂' w d hd]
      exact hK w d (drop_le C v w hd))
    (irr_drop hS₁ hC₁ hI₁ hc₀ hsc₁) (irr_drop hS₂ hC₂ hI₂ hc₀ hsc₂)
  exact glue C v hc₀ hS₁ hS₂ hC₁ hC₂ hI₁ hI₂ hk₁ hk₂ hsc hX'
end GlobalTheory.CommDet
