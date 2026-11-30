-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_abs_trForm_le_70faa9531f29
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:16:12.43646+00:00
-- url     : https://prove2.me/submissions/d6d6a5d6-fcd2-4df2-a5b4-3bee7fd1f054

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
import Theorems.hex_26.hex_79.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_emb_hermForm_0e145000e433
import Theorems.hex_79.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_form_witt_a35c832b340d
import Theorems.hex_6f.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_norm_sign_form_le_ccdee27e0f34
import Theorems.hex_bf.hex_97.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_abs_trace_le_6c1f4e7bd6dd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
open GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
namespace GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
theorem _root_.solution (A : HermDatum Em Ψ N j) {P : Ψ → Matrix (Fin N) (Fin N) ℂ} (hP : A.IsWittPoint P)
    (x y : Fin N → Em) :
    |((trForm Em A.ξ A.H x y : ℚ) : ℝ)| ≤ A.hodgeNorm P x * A.hodgeNorm P y := by
  set nx : Ψ → ℝ := fun τ => Real.sqrt (∑ c, ‖((P τ)⁻¹ *ᵥ fun a => A.emb τ (x a)) c‖ ^ 2) with hnx
  set ny : Ψ → ℝ := fun τ => Real.sqrt (∑ c, ‖((P τ)⁻¹ *ᵥ fun a => A.emb τ (y a)) c‖ ^ 2) with hny
  set s : Ψ → ℝ := fun τ => Real.sqrt (2 * ‖A.emb τ A.ξ‖) with hs
  have hτ : ∀ τ, ‖A.emb τ (A.ξ * hermForm Em A.H x y)‖ ≤ ‖A.emb τ A.ξ‖ * (nx τ * ny τ) := by
    intro τ
    rw [map_mul, norm_mul, emb_hermForm, form_witt (hP τ)]
    exact mul_le_mul_of_nonneg_left (norm_sign_form_le _ _) (norm_nonneg _)
  have hw : ∀ τ, 2 * (‖A.emb τ A.ξ‖ * (nx τ * ny τ)) = (s τ * nx τ) * (s τ * ny τ) := by
    intro τ
    have h := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * ‖A.emb τ A.ξ‖)
    calc 2 * (‖A.emb τ A.ξ‖ * (nx τ * ny τ))
        = (Real.sqrt (2 * ‖A.emb τ A.ξ‖) * Real.sqrt (2 * ‖A.emb τ A.ξ‖)) * (nx τ * ny τ) := by rw [h]; ring
      _ = (s τ * nx τ) * (s τ * ny τ) := by simp only [hs]; ring
  have hsq : ∀ u : Fin N → Em, ∑ τ, (s τ * Real.sqrt (∑ c, ‖((P τ)⁻¹ *ᵥ fun a => A.emb τ (u a)) c‖ ^ 2)) ^ 2 =
      A.hodgeNormSq P u := by
    intro u
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  calc |((trForm Em A.ξ A.H x y : ℚ) : ℝ)| ≤ ∑ τ, 2 * ‖A.emb τ (A.ξ * hermForm Em A.H x y)‖ := abs_trace_le A _
    _ ≤ ∑ τ, 2 * (‖A.emb τ A.ξ‖ * (nx τ * ny τ)) :=
        Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hτ τ) (by norm_num)
    _ = ∑ τ, (s τ * nx τ) * (s τ * ny τ) := Finset.sum_congr rfl fun τ _ => hw τ
    _ ≤ Real.sqrt (∑ τ, (s τ * nx τ) ^ 2) * Real.sqrt (∑ τ, (s τ * ny τ) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = A.hodgeNorm P x * A.hodgeNorm P y := by rw [hsq x, hsq y]; rfl
end GroundTheory.Heights₂.Heights.NineStatements.ShortIsotropic
