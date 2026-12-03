-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeBasis.heckeBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:30:30.328675+00:00
-- url     : https://prove2.me/submissions/c1b57010-5871-4f78-9cd8-17c693a6552f

import Mathlib
import Definitions.hex_3c.hex_f3.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_InhabitedFinite
import Definitions.hex_75.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeOperatorsSpanAndFaithful
import Theorems.hex_09.hex_ff.Thm_GlobalTheory_CompanionTheory_HeckeBasis_delta_fixed_eval
import Theorems.hex_ea.hex_b2.Thm_GlobalTheory_CompanionTheory_HeckeBasis_eq_zero_of_delta
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_CompanionTheory_HeckeBasis_heckeOp_delta
import Theorems.hex_d2.hex_5f.Thm_GlobalTheory_CompanionTheory_HeckeBasis_exists_mem_span_delta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Rg.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeBasis
variable {G : Type} [Group G] (K : Subgroup G)
variable {K}
variable (K)
variable {K}
variable (K)
variable {K}
namespace GlobalTheory.CompanionTheory.HeckeBasis
theorem _root_.solution : ∀ (G : Type) [Group G] (K : Subgroup G), IsHeckePair K → ∃ T : G → Hk K, (∀ (g : G) (S : Finset (G ⧸ K)), (↑S : Set (G ⧸ K)) = MulAction.orbit K (g : G ⧸ K) → (T g : Module.End ℂ ((G ⧸ K) →₀ ℂ)) (Finsupp.single ((1 : G) : G ⧸ K) 1) = ∑ y ∈ S, Finsupp.single y (1 : ℂ)) ∧ Submodule.span ℂ (Set.range T) = ⊤ ∧ ∀ h : Hk K, (h : Module.End ℂ ((G ⧸ K) →₀ ℂ)) (Finsupp.single ((1 : G) : G ⧸ K) 1) = 0 → h = 0 := by
  intro G _ K hK
  refine ⟨heckeOp hK, ?_, ?_, fun h h0 => eq_zero_of_delta h h0⟩
  · intro g S hS
    have hSe : S = (hK g).toFinset := by
      ext z
      rw [Set.Finite.mem_toFinset, ← hS, Finset.mem_coe]
    have := heckeOp_delta hK g
    rw [orbitVec, ← hSe] at this
    exact this
  · rw [eq_top_iff]
    intro h _
    obtain ⟨t, ht, hte⟩ := exists_mem_span_delta hK _
      ((h : Module.End ℂ ((G ⧸ K) →₀ ℂ)) (delta K)) (delta_fixed_eval K h) le_rfl
    have : h - t = 0 := eq_zero_of_delta (h - t) (by
      have e : ((h - t : Hk K) : Module.End ℂ ((G ⧸ K) →₀ ℂ)) (delta K) =
          (h : Module.End ℂ ((G ⧸ K) →₀ ℂ)) (delta K) -
            (t : Module.End ℂ ((G ⧸ K) →₀ ℂ)) (delta K) := rfl
      rw [e, hte, sub_self])
    rw [sub_eq_zero.1 this]
    exact ht
end GlobalTheory.CompanionTheory.HeckeBasis
