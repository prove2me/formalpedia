-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPf.spread
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:32:43.909011+00:00
-- url     : https://prove2.me/submissions/769f5e11-7826-4bf6-a495-b940e2f46546

import Definitions.hex_26.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
import Definitions.hex_a0.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPf
open LateralTheory.E.LeafChartRingPf
open scoped Pointwise
namespace LateralTheory.E.LeafCoordsPf
theorem _root_.solution (d e : ℕ) (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B)
    (P : Ideal B) (t : Fin d → B) (y : Fin e → B) (h : B) (hh : h ∉ P)
    (ht : ∀ j, t j ∈ I) (hI : h • I ≤ Ideal.span (Set.range t))
    (hΩ : h • (⊤ : Submodule B Ω[B⁄A]) ≤ Submodule.span B (Set.range (dyt (A := A) y t))) :
    ∃ g ∉ P,
    I.map (algebraMap B (Localization.Away g)) = Ideal.span (Set.range fun j => algebraMap B (Localization.Away g) (t j)) ∧
    Submodule.span (Localization.Away g) (Set.range (Sum.elim
      (fun k => KaehlerDifferential.D A (Localization.Away g) (algebraMap B _ (y k)))
      (fun j => KaehlerDifferential.D A (Localization.Away g) (algebraMap B _ (t j))))) = ⊤ := by
  have hu : IsUnit (algebraMap B (Localization.Away h) h) := IsLocalization.Away.algebraMap_isUnit h
  refine ⟨h, hh, ?_, ?_⟩
  · apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      have h1 : h * x ∈ Ideal.span (Set.range t) := hI (Submodule.smul_mem_pointwise_smul x h I hx)
      have h2 := Ideal.mem_map_of_mem (algebraMap B (Localization.Away h)) h1
      rw [Ideal.map_span, ← Set.range_comp, map_mul] at h2
      exact (Ideal.unit_mul_mem_iff_mem _ hu).mp h2
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.mem_map_of_mem _ (ht j)
  · set T := Localization.Away h
    set S := Submodule.span T (Set.range (Sum.elim
      (fun k => KaehlerDifferential.D A T (algebraMap B T (y k)))
      (fun j => KaehlerDifferential.D A T (algebraMap B T (t j)))))
    let f := KaehlerDifferential.map A A B T
    have hspan : Submodule.span B (Set.range (dyt (A := A) y t)) ≤ (S.restrictScalars B).comap f := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rcases i with k | j
      · exact Submodule.subset_span ⟨Sum.inl k, by simp [dyt, f, KaehlerDifferential.map_D]⟩
      · exact Submodule.subset_span ⟨Sum.inr j, by simp [dyt, f, KaehlerDifferential.map_D]⟩
    rw [eq_top_iff]
    intro ω _
    obtain ⟨⟨m, u⟩, rfl⟩ := IsLocalizedModule.mk'_surjective (Submonoid.powers h) f ω
    have huu : IsUnit (algebraMap B T (u : B)) := IsLocalization.map_units T u
    have hm : f (h • m) ∈ S := hspan (hΩ (Submodule.smul_mem_pointwise_smul m h ⊤ trivial))
    have key : (algebraMap B T h * algebraMap B T (u : B)) • IsLocalizedModule.mk' f m u = f (h • m) := by
      rw [mul_smul, algebraMap_smul, algebraMap_smul, LinearMap.map_smul]
      congr 1
      exact IsLocalizedModule.mk'_cancel' f m u
    rw [← key] at hm
    exact (Submodule.smul_mem_iff_of_isUnit S (hu.mul huu)).mp hm
end LateralTheory.E.LeafCoordsPf
