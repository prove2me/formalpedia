-- Prove2me | solution 1 for UpperTheory.Esk.ReproducingFormulaLemmas.pt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:35:07.643057+00:00
-- url     : https://prove2.me/submissions/992a77cd-51d3-422d-8bfe-52f332d1bb9a

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_31.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExtendMatrixByIdentityAlongIndicesMul
import Theorems.hex_6a.hex_b1.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_extendHalfPlane_of_im_ne_zero
import Theorems.hex_b6.hex_c8.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_extendMatrixByIdentityAlongIndices_mul
import Theorems.hex_8a.hex_ac.Thm_UpperTheory_Esk_ReproducingFormulaLemmas_disc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Real
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ReproducingFormulaLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.ReproducingFormulaLemmas
theorem _root_.solution (f : P → ℂ) (m : ℕ) {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ((4 * r / (1 - r ^ 2) ^ 2 : ℝ) : ℂ) * ext1 (fun w => q1 (m + 2) iP w * f w)
      (Complex.I * (1 + circleMap 0 r θ) / (1 - circleMap 0 r θ)) =
    ((((m : ℝ) + 1) / π * r * (1 - r ^ 2) ^ m : ℝ) : ℂ) *
      (ext1 f (Complex.I * (1 + circleMap 0 r θ) / (1 - circleMap 0 r θ)) /
        (1 - circleMap 0 r θ) ^ (m + 2)) := by
  have hns : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr0]
  obtain ⟨h1s, hwim⟩ := disc (circleMap 0 r θ) (by rw [hns]; exact hr1)
  have hsq : Complex.normSq (circleMap 0 r θ) = r ^ 2 := by rw [Complex.normSq_eq_norm_sq, hns]
  set s := circleMap 0 r θ with hs
  set w := Complex.I * (1 + s) / (1 - s) with hw
  rw [extendMatrixByIdentityAlongIndices_mul f _ hwim.ne', extendHalfPlane_of_im_ne_zero f hwim.ne']
  have hqi : q1 (m + 2) iP (mkP w hwim.ne') =
      (((m + 2 : ℕ) : ℂ) - 1) / (4 * π) * ((w - conj w) / (Complex.I - conj w)) ^ (m + 2) := by
    unfold q1
    rw [if_pos (by show 0 < Complex.I.im * w.im; rw [Complex.I_im, one_mul]; exact hwim)]
    rfl
  have hcs : s * conj s = (r : ℂ) ^ 2 := by rw [Complex.mul_conj, hsq]; push_cast; ring
  have h1c : (1 - conj s) ≠ 0 := by
    intro h; apply h1s
    have := congrArg conj h
    simpa using this
  have hcw : conj w = -Complex.I * (1 + conj s) / (1 - conj s) := by
    rw [hw, map_div₀, map_mul, map_add, map_sub, map_one, Complex.conj_I]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hD : Complex.I - conj w = 2 * Complex.I / (1 - conj s) := by
    rw [hcw]; field_simp; ring
  have hN : w - conj w = 2 * Complex.I * (1 - s * conj s) / ((1 - s) * (1 - conj s)) := by
    rw [hcw, hw]; field_simp; ring
  have hratio : (w - conj w) / (Complex.I - conj w) = (1 - (r : ℂ) ^ 2) / (1 - s) := by
    rw [hN, hD, hcs]; field_simp
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hr2 : (1 - (r : ℂ) ^ 2) ≠ 0 := by
    have : (1 - r ^ 2 : ℝ) ≠ 0 := by nlinarith
    exact_mod_cast this
  rw [hqi, hratio, div_pow]
  have key : ((4 * r / (1 - r ^ 2) ^ 2 : ℝ) : ℂ) * ((((m + 2 : ℕ) : ℂ) - 1) / (4 * π)) *
      (1 - (r : ℂ) ^ 2) ^ (m + 2) = ((((m : ℝ) + 1) / π * r * (1 - r ^ 2) ^ m : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [← key]
  ring
end UpperTheory.Esk.ReproducingFormulaLemmas
