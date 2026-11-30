-- Prove2me | solution 1 for PeterfalviProblem.commute_conj_of_le_closure_twisted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:48:01.855741+00:00
-- url     : https://prove2.me/submissions/1719ae45-3ec7-477e-a5a8-50cf60595957

import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group
import Definitions.hex_44.hex_b6.Def_PeterfalviProblem_Proof_GroupIdentities
import Theorems.hex_7f.hex_ec.Thm_PeterfalviProblem_cross_commute_of_three_relations

set_option autoImplicit false
open PeterfalviProblem
variable {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution {P : Subgroup G}
    (hP : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) {g : G} (σ : G → G)
    (hσmul : ∀ a ∈ P, ∀ b ∈ P, σ (a * b) = σ a * σ b)
    (hσP : ∀ v ∈ P, σ v ∈ P) {S : Set G} (hSP : S ⊆ (P : Set G))
    (hrel : ∀ s ∈ S,
      (g⁻¹ * (g⁻¹ * σ (σ s) * g) * g) * (g⁻¹ * σ s * g) * s = 1)
    {t : G} (ht : t ∈ S)
    (hspan : P ≤ Subgroup.closure (σ '' {s | s ∈ S ∧ s * t ∈ S})) :
    ∀ v ∈ P, t * (g⁻¹ * v * g) = (g⁻¹ * v * g) * t := by
  -- The elements commuting with `t` after conjugation form a subgroup.
  set C : Subgroup G :=
    (Subgroup.centralizer ({t} : Set G)).comap (MulAut.conj g⁻¹).toMonoidHom with hC
  have hmemC : ∀ v : G, v ∈ C ↔ t * (g⁻¹ * v * g) = (g⁻¹ * v * g) * t := by
    intro v
    constructor
    · intro hv
      have := (Subgroup.mem_centralizer_iff.mp hv) t rfl
      simpa [MulAut.conj_apply, mul_assoc] using this
    · intro hv
      refine Subgroup.mem_centralizer_iff.mpr ?_
      rintro m rfl
      simpa [MulAut.conj_apply, mul_assoc] using hv
  have hgen : σ '' {s | s ∈ S ∧ s * t ∈ S} ⊆ (C : Set G) := by
    rintro _ ⟨s, ⟨hs, hst⟩, rfl⟩
    have ha := hrel s hs
    have hb := hrel t ht
    have hab := hrel (s * t) hst
    have hab' : (g⁻¹ * (g⁻¹ * σ (σ s) * g) * g) * (g⁻¹ * (g⁻¹ * σ (σ t) * g) * g) *
        ((g⁻¹ * σ s * g) * (g⁻¹ * σ t * g)) * (s * t) = 1 := by
      rw [← hab, hσmul s (hSP hs) t (hSP ht),
        hσmul (σ s) (hσP s (hSP hs)) (σ t) (hσP t (hSP ht))]
      group
    have h₁ : (g⁻¹ * σ s * g) * (g⁻¹ * σ t * g) = (g⁻¹ * σ t * g) * (g⁻¹ * σ s * g) := by
      have hcomm := hP (σ s) (hσP s (hSP hs)) (σ t) (hσP t (hSP ht))
      have hcs : g⁻¹ * σ s * g * (g⁻¹ * σ t * g) = g⁻¹ * (σ s * σ t) * g := by group
      have hct : g⁻¹ * σ t * g * (g⁻¹ * σ s * g) = g⁻¹ * (σ t * σ s) * g := by group
      rw [hcs, hct, hcomm]
    have h₀ : s * t = t * s := hP s (hSP hs) t (hSP ht)
    exact (hmemC (σ s)).mpr (cross_commute_of_three_relations ha hb hab' h₁ h₀).symm
  intro v hv
  exact (hmemC v).mp ((Subgroup.closure_le C).mpr hgen (hspan hv))
end PeterfalviProblem
