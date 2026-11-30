-- Prove2me | solution 1 for Formalism.MainNotions.J.sum_lwP_le_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:55:38.262691+00:00
-- url     : https://prove2.me/submissions/840f3471-9e89-4c76-9ce7-0edcddabe9ab

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_a1.hex_e0.Thm_Formalism_MainNotions_J_sum_lwP_le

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
theorem _root_.solution (D : D7) (S : Finset D.what₂.places.Pl) (P : Finset ℕ)
    (h : ∀ w ∈ S, D.what₂.places.resChar w ∈ P) :
    ∑ w ∈ S, SizeData₂.lwP w ≤ ∑ p ∈ P, Real.log p := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to h]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : p.Prime
  · exact sum_lwP_le D p hp _ (fun w hw => (Finset.mem_filter.1 hw).2)
  · have : S.filter (fun w => D.what₂.places.resChar w = p) = ∅ :=
      Finset.filter_eq_empty_iff.2 (fun w _ hw => hp (hw ▸ D.what₂.places.resChar_prime w))
    rw [this, Finset.sum_empty]
    exact Real.log_natCast_nonneg _
end Formalism.MainNotions.J
