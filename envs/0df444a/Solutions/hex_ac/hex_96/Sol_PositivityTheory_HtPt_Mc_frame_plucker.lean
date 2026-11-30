-- Prove2me | solution 1 for PositivityTheory.HtPt.Mc.frame_plucker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:03:02.646497+00:00
-- url     : https://prove2.me/submissions/1999a646-15b4-43c0-8581-7e2f6609578d

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_a4.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_McCramer
import Theorems.hex_8d.hex_1a.Thm_PositivityTheory_HtPt_Mc_det_mem
import Theorems.hex_8a.hex_df.Thm_PositivityTheory_HtPt_Mc_det_mem_span
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mc
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
namespace PositivityTheory.HtPt.Mc
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] (E : Type) [AddCommGroup E] [Module Ω E] (A : Subring Ω) [IsLocalRing A] (r : ℕ) (b : Module.Basis (Fin r) Ω E) (κ : Type) (z : κ → E) (f : Fin r → E), LinearIndependent Ω f → Submodule.span A (Set.range z) = Submodule.span A (Set.range f) → ∃ c₀ : Fin r → κ, b.det (z ∘ c₀) ≠ 0 ∧ ∀ c : Fin r → κ, b.det (z ∘ c) / b.det (z ∘ c₀) ∈ A := by
  intro Ω _ E _ _ A _ r b κ z f li h
  classical
  haveI := Module.Finite.of_basis b
  have sp : Submodule.span Ω (Set.range f) = ⊤ :=
    li.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_eq_card_basis b])
  let B := Module.Basis.mk li sp.ge
  have hB : (B : Fin r → E) = f := Module.Basis.coe_mk _ _
  have hd : b.det f ≠ 0 := ((Module.Basis.is_basis_iff_det b).1 ⟨li, sp⟩).ne_zero
  have hbB : ∀ v, b.det v = b.det f * B.det v := fun v => by
    conv_lhs => rw [b.det.eq_smul_basis_det B, hB]
    rfl
  have hA : ∀ c : Fin r → κ, B.det (z ∘ c) ∈ A := fun c =>
    det_mem A B _ fun i => by rw [hB, ← h]; exact Submodule.subset_span ⟨c i, rfl⟩
  have h1 := det_mem_span A B z f fun i => by rw [h]; exact Submodule.subset_span ⟨i, rfl⟩
  rw [← hB, B.det_self] at h1
  have : ∃ c₀, IsUnit (⟨_, hA c₀⟩ : A) := by
    by_contra hn
    push Not at hn
    have : Submodule.span A (Set.range fun c : Fin r → κ => B.det (z ∘ c)) ≤
        Submodule.map (Algebra.linearMap A Ω) (IsLocalRing.maximalIdeal A) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, rfl⟩
      exact ⟨⟨_, hA c⟩, hn c, rfl⟩
    obtain ⟨y, hy, e⟩ := this h1
    have : y = 1 := Subtype.ext e
    exact hy (this ▸ isUnit_one)
  obtain ⟨c₀, hu⟩ := this
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hw' : B.det (z ∘ c₀) * (w : Ω) = 1 := congrArg Subtype.val hw
  refine ⟨c₀, by rw [hbB]; exact mul_ne_zero hd (left_ne_zero_of_mul_eq_one hw'), fun c => ?_⟩
  rw [hbB, hbB (z ∘ c₀), mul_div_mul_left _ _ hd, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right hw']
  exact A.mul_mem (hA c) w.2
end PositivityTheory.HtPt.Mc
