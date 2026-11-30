-- Prove2me | solution 1 for Formalism.L2.DIV.ps_fockF_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:30:03.631086+00:00
-- url     : https://prove2.me/submissions/72e4916c-830f-4568-884f-09b8fd43cbc1

import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
namespace Formalism.L2.DIV
theorem _root_.solution {σ : Type} (f : MvPolynomial σ ℂ) (hf : f ≠ 0) : 0 < Formalism.REAL.fockF f f := by
  unfold Formalism.REAL.fockF
  have hne : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    exact hf
  apply Finset.sum_pos _ hne
  intro m hm
  have hc : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : f.coeff m * star (f.coeff m) = ((Complex.normSq (f.coeff m) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  rw [h1]
  have h2 : (0 : ℝ) < Complex.normSq (f.coeff m) := Complex.normSq_pos.2 hc
  have h3 : (0 : ℝ) < ((∏ k ∈ m.support, (m k).factorial : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun k _ => Nat.factorial_pos _
  have e : ((Complex.normSq (f.coeff m) : ℝ) : ℂ) * ((∏ k ∈ m.support, (m k).factorial : ℕ) : ℂ) =
      ((Complex.normSq (f.coeff m) * ((∏ k ∈ m.support, (m k).factorial : ℕ) : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e]
  exact Complex.zero_lt_real.2 (mul_pos h2 h3)
end Formalism.L2.DIV
