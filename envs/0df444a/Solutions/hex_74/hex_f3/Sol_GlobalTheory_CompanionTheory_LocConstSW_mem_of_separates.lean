-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocConstSW.mem_of_separates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:56:54.626651+00:00
-- url     : https://prove2.me/submissions/a53576dd-f922-4beb-8051-dfa3cacf999f

import Mathlib
import Definitions.hex_86.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantSeparatingSubalgebra
import Theorems.hex_25.hex_a2.Thm_GlobalTheory_CompanionTheory_LocConstSW_indicator_level_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocConstSW
open Set Topology
variable {B : Type} [TopologicalSpace B]
namespace GlobalTheory.CompanionTheory.LocConstSW
theorem _root_.solution : ∀ (B : Type) [TopologicalSpace B] [CompactSpace B]
    (V : Submodule ℂ (B → ℂ)), (1 : B → ℂ) ∈ V → (∀ f ∈ V, ∀ g ∈ V, f * g ∈ V) →
    (∀ f ∈ V, IsLocallyConstant f) → ∀ Φ : B → ℂ, IsLocallyConstant Φ →
    (∀ p q, Φ p ≠ Φ q → ∃ f ∈ V, f p ≠ f q) → Φ ∈ V := by
  intro B _ _ V h1 hmul hlc Φ hΦ hsep
  classical

  let P : Set B → Prop := fun C => C.indicator (1 : B → ℂ) ∈ V
  have hPinter : ∀ C D, P C → P D → P (C ∩ D) := by
    intro C D hC hD
    have : (C ∩ D).indicator (1 : B → ℂ) = C.indicator 1 * D.indicator 1 := by
      funext x
      by_cases hx : x ∈ C <;> by_cases hy : x ∈ D <;> simp [Set.indicator, hx, hy]
    show (C ∩ D).indicator (1 : B → ℂ) ∈ V
    rw [this]
    exact hmul _ hC _ hD
  have hPcompl : ∀ C, P C → P Cᶜ := by
    intro C hC
    have : (Cᶜ).indicator (1 : B → ℂ) = 1 - C.indicator 1 := by
      funext x
      by_cases hx : x ∈ C <;> simp [Set.indicator, hx]
    show (Cᶜ).indicator (1 : B → ℂ) ∈ V
    rw [this]
    exact V.sub_mem h1 hC
  have hPunion : ∀ C D, P C → P D → P (C ∪ D) := by
    intro C D hC hD
    have := hPcompl _ (hPinter _ _ (hPcompl C hC) (hPcompl D hD))
    rwa [Set.compl_inter, compl_compl, compl_compl] at this
  have hPuniv : P Set.univ := by
    show (Set.univ : Set B).indicator (1 : B → ℂ) ∈ V
    rw [Set.indicator_univ]
    exact h1
  have hPempty : P ∅ := by
    show (∅ : Set B).indicator (1 : B → ℂ) ∈ V
    rw [Set.indicator_empty]
    exact V.zero_mem

  have hPopen : ∀ C, P C → IsOpen C := by
    intro C hC
    have := (hlc _ hC).isOpen_fiber (1 : ℂ)
    convert this using 1
    ext x
    by_cases hx : x ∈ C <;> simp [Set.indicator, hx]
  have hlevel : ∀ v : ℂ, P (Φ ⁻¹' {v}) := by
    intro v
    set K : Set B := Φ ⁻¹' {v} with hK
    have hKopen : IsOpen K := hΦ.isOpen_fiber v
    have hKclosed : IsClosed K := hΦ.isClosed_fiber v

    have hstep : ∀ p ∈ K, ∃ C, P C ∧ p ∈ C ∧ C ∩ Kᶜ = ∅ := by
      intro p hp
      have hcomp : IsCompact (Kᶜ) := hKopen.isClosed_compl.isCompact
      have : ∃ C, P C ∧ p ∈ C ∧ C ∩ Kᶜ = ∅ := by
        refine hcomp.induction_on (p := fun s => ∃ C, P C ∧ p ∈ C ∧ C ∩ s = ∅) ?_ ?_ ?_ ?_
        · exact ⟨Set.univ, hPuniv, trivial, by simp⟩
        · rintro s t hst ⟨C, hC, hpC, hCt⟩
          refine ⟨C, hC, hpC, ?_⟩
          exact Set.subset_empty_iff.mp (hCt ▸ Set.inter_subset_inter_right C hst)
        · rintro s t ⟨C, hC, hpC, hCs⟩ ⟨D, hD, hpD, hDt⟩
          refine ⟨C ∩ D, hPinter _ _ hC hD, ⟨hpC, hpD⟩, ?_⟩
          ext x
          simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨hxC, hxD⟩, hxs | hxt⟩
          · exact (Set.eq_empty_iff_forall_notMem.mp hCs x) ⟨hxC, hxs⟩
          · exact (Set.eq_empty_iff_forall_notMem.mp hDt x) ⟨hxD, hxt⟩
        · intro q hq
          have hne : Φ p ≠ Φ q := by
            have hp' : Φ p = v := hp
            have hq' : Φ q ≠ v := hq
            rw [hp']
            exact Ne.symm hq'
          obtain ⟨f, hfV, hfpq⟩ := hsep p q hne
          have hC : P {x | f x = f p} := indicator_level_mem V h1 hmul hfV (hlc f hfV) (f p)
          have hopen : IsOpen ({x | f x = f p}ᶜ : Set B) := (hlc f hfV).isClosed_fiber (f p) |>.isOpen_compl
          refine ⟨{x | f x = f p}ᶜ, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds ?_), _, hC, rfl, ?_⟩
          · exact fun h => hfpq h.symm
          · simp
      exact this
    have hKcomp : IsCompact K := hKclosed.isCompact
    have : ∃ C, P C ∧ K ⊆ C ∧ C ⊆ K := by
      refine hKcomp.induction_on (p := fun s => ∃ C, P C ∧ s ⊆ C ∧ C ⊆ K) ?_ ?_ ?_ ?_
      · exact ⟨∅, hPempty, subset_rfl, Set.empty_subset _⟩
      · rintro s t hst ⟨C, hC, htC, hCK⟩
        exact ⟨C, hC, hst.trans htC, hCK⟩
      · rintro s t ⟨C, hC, hsC, hCK⟩ ⟨D, hD, htD, hDK⟩
        exact ⟨C ∪ D, hPunion _ _ hC hD, Set.union_subset_union hsC htD,
          Set.union_subset hCK hDK⟩
      · intro p hp
        obtain ⟨C, hC, hpC, hCK⟩ := hstep p hp
        refine ⟨C, mem_nhdsWithin_of_mem_nhds ((hPopen C hC).mem_nhds hpC), C, hC, subset_rfl, ?_⟩
        intro x hx
        by_contra hxK
        exact (Set.eq_empty_iff_forall_notMem.mp hCK x) ⟨hx, hxK⟩
    obtain ⟨C, hC, hKC, hCK⟩ := this
    have : C = K := Set.Subset.antisymm hCK hKC
    rw [← this]
    exact hC

  have hfin : (Set.range Φ).Finite := hΦ.range_finite
  have hsum : Φ = ∑ v ∈ hfin.toFinset, v • (Φ ⁻¹' {v}).indicator (1 : B → ℂ) := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single (Φ x)]
    · simp [Set.indicator]
    · intro b _ hb
      have : x ∉ Φ ⁻¹' {b} := fun h => hb (by simpa using h.symm)
      simp [Set.indicator_of_notMem this]
    · intro h
      exact absurd (by simp) h
  rw [hsum]
  exact V.sum_mem fun v _ => V.smul_mem _ (hlevel v)
end GlobalTheory.CompanionTheory.LocConstSW
