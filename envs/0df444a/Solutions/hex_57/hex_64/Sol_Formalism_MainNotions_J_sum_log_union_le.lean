-- Prove2me | solution 1 for Formalism.MainNotions.J.sum_log_union_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:14:11.469082+00:00
-- url     : https://prove2.me/submissions/b94d377b-7479-4b9e-989e-3cfd01953944

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
namespace Formalism.MainNotions.J
theorem _root_.solution (A B : Finset ℕ) :
    ∑ p ∈ A ∪ B, Real.log (p : ℝ) ≤ ∑ p ∈ A, Real.log (p : ℝ) + ∑ p ∈ B, Real.log (p : ℝ) := by
  have h : ∑ p ∈ A ∪ B, Real.log (p : ℝ) + ∑ p ∈ A ∩ B, Real.log (p : ℝ) =
      ∑ p ∈ A, Real.log (p : ℝ) + ∑ p ∈ B, Real.log (p : ℝ) := Finset.sum_union_inter
  have h2 : 0 ≤ ∑ p ∈ A ∩ B, Real.log (p : ℝ) :=
    Finset.sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
  linarith
end Formalism.MainNotions.J
