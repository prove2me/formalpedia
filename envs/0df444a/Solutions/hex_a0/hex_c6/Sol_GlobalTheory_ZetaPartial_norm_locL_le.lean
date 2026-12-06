-- Prove2me | solution 1 for GlobalTheory.ZetaPartial.norm_locL_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:25:02.656169+00:00
-- url     : https://prove2.me/submissions/85a0b47b-76ca-4c1b-81c1-fe488b18cd87

import Mathlib
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLFactorProductBounded
import Theorems.hex_36.hex_4b.Thm_GlobalTheory_LFun_norm_npow
import Theorems.hex_13.hex_57.Thm_GlobalTheory_ZetaPartial_invSq_le_half
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
section Product
variable {K : Type} [Field K] [NumberField K]
end Product
end GlobalTheory.LFun
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ZetaPartial
open Formalism.L2.Host (aboveF)
variable {E : Type} [Field E] [NumberField E]
theorem solution (w : HeightOneSpectrum (𝓞 E)) {s : ℕ} (hs : 2 ≤ s) :
    ‖locL (fun _ : HeightOneSpectrum (𝓞 E) => ({1} : Multiset ℂˣ)) w (s : ℂ)‖ ≤ Real.exp (2 * invSq w) := by
  have hN : (1 : ℝ) < ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) := by exact_mod_cast one_lt_absNorm w
  have e : locL (fun _ : HeightOneSpectrum (𝓞 E) => ({1} : Multiset ℂˣ)) w (s : ℂ) = (1 - npow w (-(s : ℂ)))⁻¹ := by
    simp [locL]
  set z := npow w (-(s : ℂ)) with hzdef
  have hz : ‖z‖ ≤ invSq w := by
    rw [hzdef, norm_npow]
    simp only [Complex.neg_re, Complex.natCast_re]
    exact Real.rpow_le_rpow_of_exponent_le hN.le (by have : (2 : ℝ) ≤ s := (by exact_mod_cast hs); linarith)
  have hh := invSq_le_half w
  have h1 : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa using norm_sub_norm_le (1 : ℂ) z
  have hpos : 0 < 1 - ‖z‖ := by linarith
  rw [e, norm_inv]
  calc ‖1 - z‖⁻¹ ≤ (1 - ‖z‖)⁻¹ := inv_anti₀ hpos h1
    _ ≤ 1 + 2 * ‖z‖ := by
        have hm := inv_mul_cancel₀ hpos.ne'
        have hi := inv_pos.2 hpos
        nlinarith [norm_nonneg z]
    _ ≤ 1 + 2 * invSq w := by linarith
    _ ≤ Real.exp (2 * invSq w) := by linarith [Real.add_one_le_exp (2 * invSq w)]
