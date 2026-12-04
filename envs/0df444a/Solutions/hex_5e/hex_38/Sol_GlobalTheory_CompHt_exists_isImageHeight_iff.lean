-- Prove2me | solution 1 for GlobalTheory.CompHt.exists_isImageHeight_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:52:58.285165+00:00
-- url     : https://prove2.me/submissions/7408072d-7237-4a73-8ae6-1f2d1a2d63d3

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Theorems.hex_65.hex_40.Thm_GlobalTheory_CompHt_isChowFormInt_basis
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_c3.hex_ab.Thm_GlobalTheory_CompHt_IsImageDeg_imageDeg_eq
import Theorems.hex_29.hex_57.Thm_GlobalTheory_CompHt_imageDeg_pos_iff
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField Module Filter Topology GlobalTheory.ChowHt
open scoped ENNReal
variable {K V Ω : Type} [Field K] [AddCommGroup V] [Module K V] [Field Ω] [Algebra K Ω]
variable [NumberField K] [Module (𝓞 K) V]
variable {Nm : (K →+* ℂ) → V → ℝ} {L : Submodule (𝓞 K) V} {ev : V →ₗ[K] Ω} {D : ℕ}
namespace GlobalTheory.CompHt
theorem _root_.solution : (∃ x, IsImageHeight Nm L ev D x) ↔
    (∃ (N n : ℕ) (b : Basis (Fin N) K V) (w : Matrix (Fin N) (Fin n) K) (A : (K →+* ℂ) → Matrix (Fin N) (Fin N) ℂ),
      IsFrame Nm L b w A) ∧ 0 < imageDeg ev D := by
  constructor
  · rintro ⟨x, N, n, b, w, A, δ, f, hF, hf, -⟩
    exact ⟨⟨N, n, b, w, A, hF⟩, IsImageDeg.imageDeg_eq ⟨N, b, f, hf⟩ ▸ hf.pos⟩
  · rintro ⟨⟨N, n, b, w, A, hF⟩, hd⟩
    obtain ⟨N', b', f, hf⟩ := (imageDeg_pos_iff ev D).1 hd
    refine ⟨formHeight (imageDeg ev D) w A (linSubst (b'.toMatrix b) f) / (((D : ℝ) + 1) * imageDeg ev D), N, n, b, w, A,
      _, _, hF, isChowFormInt_basis ev b' b hf, ?_⟩
    exact mul_div_cancel₀ _ (mul_ne_zero (by positivity) (Nat.cast_ne_zero.2 hd.ne'))
end GlobalTheory.CompHt
