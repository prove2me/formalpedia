-- Prove2me | solution 1 for GlobalTheory.HenQ.Regroup.fac_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:07:05.181306+00:00
-- url     : https://prove2.me/submissions/9f1cd2ff-76c3-484a-9506-d7a7e2fb3521

import Mathlib
import Definitions.hex_e2.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaPair
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvOneSubBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.HenQ
noncomputable section
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.Regroup
open IsDedekindDomain NumberField
namespace GlobalTheory.HenQ.Regroup
namespace _root_.GlobalTheory.HenQ.Regroup
theorem _root_.solution (B' : Multiset ℂ) (X : ℂ) :
    (Multiset.map (fun (b : ℂ) ↦ ((1 : ℂ) - b * X)⁻¹) (B' + Multiset.map Neg.neg B')).prod =
      (Multiset.map (fun (b : ℂ) ↦ ((1 : ℂ) - b * X ^ (2 : ℕ))⁻¹)
        (Multiset.map (fun (x : ℂ) ↦ x ^ (2 : ℕ)) B')).prod := by
  induction B' using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.cons_add, Multiset.prod_cons, Multiset.map_add,
      Multiset.prod_add] at ih ⊢
    rw [← ih]
    have hfac : ((1 : ℂ) - a ^ 2 * X ^ 2)⁻¹ = (1 - a * X)⁻¹ * (1 - -a * X)⁻¹ := by
      rw [← mul_inv]
      congr 1
      ring
    rw [hfac]
    ring
end _root_.GlobalTheory.HenQ.Regroup
end GlobalTheory.HenQ.Regroup
