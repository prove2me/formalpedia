-- Prove2me | solution 1 for GlobalTheory.ExtRes.term_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:08:57.927319+00:00
-- url     : https://prove2.me/submissions/4c8e12f7-3515-48db-b962-5ec05b2c26f5

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_7c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousVanishingHyperplaneExtendStatement
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothVanishingHyperplanesFactorStatement
import Definitions.hex_9e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueSumHyperplaneZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory GlobalTheory.ExtRes
namespace GlobalTheory.ExtRes
theorem _root_.solution {k : ℕ} {K : Type} (M : Finset K) (Ls : Finset (A0 k)) (v l : K → A0 k) (r : K → ℝ)
    (hl : ∀ a ∈ M, l a ∈ Ls) (hv : ∀ a ∈ M, v a = r a • l a) (hinj : Set.InjOn l M)
    (c : ℂ) (x : A0 k) (hx : ∀ a ∈ M, ⟪x, v a⟫_ℝ ≠ 0) :
    c * ((∏ a ∈ M, (r a : ℂ))⁻¹ * ∏ l' ∈ Ls \ M.image l, (⟪x, l'⟫_ℝ : ℂ)) =
      (∏ l' ∈ Ls, (⟪x, l'⟫_ℝ : ℂ)) * (c * ∏ a ∈ M, (⟪x, v a⟫_ℝ : ℂ)⁻¹) := by
  have h1 : ∏ a ∈ M, (⟪x, v a⟫_ℝ : ℂ) = (∏ a ∈ M, (r a : ℂ)) * ∏ l' ∈ M.image l, (⟪x, l'⟫_ℝ : ℂ) := by
    rw [Finset.prod_image (fun a ha b hb h => hinj ha hb h), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [hv a ha, real_inner_smul_right]; push_cast; ring
  have hsub : M.image l ⊆ Ls := by
    intro y hy; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy; exact hl a ha
  have hne : ∏ a ∈ M, (⟪x, v a⟫_ℝ : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a ha => by exact_mod_cast hx a ha
  rw [h1] at hne
  have hR : ∏ a ∈ M, (r a : ℂ) ≠ 0 := left_ne_zero_of_mul hne
  have hI : ∏ l' ∈ M.image l, (⟪x, l'⟫_ℝ : ℂ) ≠ 0 := right_ne_zero_of_mul hne
  rw [Finset.prod_inv_distrib, h1, ← Finset.prod_sdiff hsub]
  field_simp
end GlobalTheory.ExtRes
