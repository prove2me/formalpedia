-- Prove2me | solution 1 for LevelTowerAlt.exists_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:04.958133+00:00
-- url     : https://prove2.me/submissions/25dc1c88-e10a-44b0-bc00-4341daa7b116

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
import Theorems.hex_ae.hex_2b.Thm_LevelTowerAlt_index_ne_zero
import Theorems.hex_75.hex_d0.Thm_LevelTowerAlt_eq_zero_of_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace LevelTowerAlt
section Index
variable {E : Type} [Field E] [NumberField E] {M N : Type} [AddCommGroup M] [Module (𝓞 E) M] [AddCommGroup N]
  [Module (𝓞 E) N]
private theorem mem_span_range_subtype_iff {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {I : Submodule R N}
    {r : ℕ} (v : Fin r → I) (z : I) :
    z ∈ Submodule.span R (Set.range v) ↔ (z : N) ∈ Submodule.span R (Set.range fun a => (v a : N)) := by
  have hmap : (Submodule.span R (Set.range v)).map I.subtype =
      Submodule.span R (Set.range fun a => (v a : N)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← hmap, Submodule.mem_map]
  constructor
  · intro h
    exact ⟨z, h, rfl⟩
  · rintro ⟨y, hy, hyz⟩
    rwa [← Subtype.ext hyz]
private theorem relIndex_span_coe_eq_index_span {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {I : Submodule R N}
    {r : ℕ} (v : Fin r → I) :
    (Submodule.span R (Set.range fun a => (v a : N))).toAddSubgroup.relIndex I.toAddSubgroup =
      (Submodule.span R (Set.range v)).toAddSubgroup.index := by
  rw [AddSubgroup.relIndex]
  congr 1
  ext z
  simp only [AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup]
  exact (mem_span_range_subtype_iff v z).symm
end Index
section Riem
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ] (R : RiemLat E g Λ)
end Riem
end LevelTowerAlt
end
end

set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] {M N : Type} [AddCommGroup M] [Module (𝓞 E) M] [AddCommGroup N]
  [Module (𝓞 E) N]
namespace LevelTowerAlt
theorem _root_.solution [Module.Free ℤ M] [Module.Finite ℤ M] {I : Submodule (𝓞 E) M} (hI : I ≠ ⊥) :
    ∃ r v, IsNzFamily I r v := by
  haveI : Module.Finite (𝓞 E) M := Module.Finite.of_restrictScalars_finite ℤ (𝓞 E) M
  haveI : IsNoetherian (𝓞 E) M := isNoetherian_of_isNoetherianRing_of_finite (𝓞 E) M
  obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank (R := 𝓞 E) (M := I)
    (le_refl (Module.finrank (𝓞 E) I))
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine ⟨Module.finrank (𝓞 E) I, fun a => (u a : M), ?_, fun a => (u a).2,
    hu.map' I.subtype I.ker_subtype, ?_⟩
  · have hl : LinearIndependent (𝓞 E) (fun _ : Fin 1 => (⟨x, hxI⟩ : I)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc0 : c 0 • x = 0 := by simpa using congrArg Subtype.val hc
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      by_contra hne
      exact hx0 (eq_zero_of_smul hne hc0)
    simpa using hl.fintype_card_le_finrank
  · rw [relIndex_span_coe_eq_index_span u]
    apply index_ne_zero (E := E) (M := I)
    rw [finrank_span_eq_card hu]
    simp
end LevelTowerAlt
