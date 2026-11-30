-- Prove2me | solution 1 for UpperTheory.Esk.DiagonalIntegrandLemmas.integral_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:00:34.755811+00:00
-- url     : https://prove2.me/submissions/e60f9748-ace5-4e34-85aa-dec3050452e8

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a3.hex_a7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalIntegrandVanishesProof
import Theorems.hex_9c.hex_86.Thm_UpperTheory_Esk_DiagonalIntegrandLemmas_D_ne
import Theorems.hex_e6.hex_83.Thm_UpperTheory_Esk_DiagonalIntegrandLemmas_integrable_D
import Theorems.hex_fd.hex_3f.Thm_UpperTheory_Esk_DiagonalIntegrandLemmas_tendsto_inv_D

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.DiagonalIntegrandLemmas
namespace UpperTheory.Esk.DiagonalIntegrandLemmas
theorem _root_.solution {A s : ℝ} (hA : A ≠ 0) (hs : 1 ≤ s) (n : ℕ) (hn : 4 ≤ n + 2) :
    ∫ x, (D A s x ^ (n + 2))⁻¹ = 0 := by
  have hs0 : s ≠ 0 := by linarith
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA
  have hn' : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hderiv : ∀ x, HasDerivAt (fun x => (-((n : ℂ) + 1) * A)⁻¹ * (D A s x ^ (n + 1))⁻¹)
      ((D A s x ^ (n + 2))⁻¹) x := by
    intro x
    have hD : HasDerivAt (D A s) (A : ℂ) x := by
      have := (((hasDerivAt_id x).ofReal_comp).const_mul (A : ℂ)).add_const ((s : ℂ) * Complex.I)
      simp only [id, Complex.ofReal_one, mul_one] at this
      exact this
    have h2 := ((hD.pow (n + 1)).fun_inv (pow_ne_zero _ (D_ne hs0 x))).const_mul (-((n : ℂ) + 1) * A)⁻¹
    refine h2.congr_deriv ?_
    have hx := D_ne (A := A) hs0 x
    simp only [Pi.pow_apply, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have key := integral_of_hasDerivAt_of_tendsto hderiv (integrable_D hA hs hn)
    (by simpa using (tendsto_inv_D (s := s) hA tendsto_abs_atBot_atTop n).const_mul (-((n : ℂ) + 1) * A)⁻¹)
    (by simpa using (tendsto_inv_D (s := s) hA tendsto_abs_atTop_atTop n).const_mul (-((n : ℂ) + 1) * A)⁻¹)
  rw [key, sub_self]
end UpperTheory.Esk.DiagonalIntegrandLemmas
