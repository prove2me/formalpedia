-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeight.inner_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:37.517711+00:00
-- url     : https://prove2.me/submissions/df31cd17-8450-441c-b01a-e21ac722d2f3

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_90.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootOfUnityCharacterPeriodic
import Theorems.hex_3c.hex_38.Thm_GlobalTheory_CompanionTheory_HalfWeight_root_of_unity_character_add
import Theorems.hex_81.hex_93.Thm_GlobalTheory_CompanionTheory_HalfWeight_root_of_unity_character_periodic
import Theorems.hex_eb.hex_5a.Thm_GlobalTheory_CompanionTheory_HalfWeight_sum_affine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight
open Finset
namespace GlobalTheory.CompanionTheory.HalfWeight
theorem _root_.solution (M d : ℕ) (hd : 0 < d) (a b c' n : ℤ) (hcop : IsCoprime (M : ℤ) (d : ℤ))
    (hyp : a * d - b * (4 * (M : ℤ) ^ 2 * c') = 1) :
    ∑ x ∈ range d, e1 d (b * (M : ℤ) ^ 2 * (x : ℤ) ^ 2 + n * x) = e1 d (c' * n ^ 2) * GS b d := by
  have hper : ∀ (A B : ℤ) (x : ℤ), e1 d (A * (x + d) ^ 2 + B * (x + d)) = e1 d (A * x ^ 2 + B * x) := by
    intro A B x
    rw [← root_of_unity_character_periodic d hd (A * x ^ 2 + B * x) (A * (2 * x + d) + B)]
    congr 1
    ring
  have h1 := sum_affine d hd (fun x => e1 d (b * (M : ℤ) ^ 2 * x ^ 2 + n * x))
    (fun x => hper (b * (M : ℤ) ^ 2) n x) 1 (2 * c' * n)
    isCoprime_one_left
  have h2 := sum_affine d hd (fun x => e1 d (b * x ^ 2 + 0 * x))
    (fun x => hper b 0 x) M 0 hcop
  rw [← h1]
  have h3 : ∀ x : ℕ, e1 d (b * (M : ℤ) ^ 2 * (1 * (x : ℤ) + 2 * c' * n) ^ 2 + n * (1 * (x : ℤ) + 2 * c' * n)) =
      e1 d (c' * n ^ 2) * e1 d (b * ((M : ℤ) * x + 0) ^ 2 + 0 * ((M : ℤ) * x + 0)) := by
    intro x
    rw [← root_of_unity_character_add, ← root_of_unity_character_periodic d hd _ (-(a * (n * x + c' * n ^ 2)))]
    congr 1
    linear_combination (n * x + c' * n ^ 2) * (-hyp)
  rw [Finset.sum_congr rfl fun x _ => h3 x, ← Finset.mul_sum, h2]
  congr 1
  unfold GS e1
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  push_cast
  ring
end GlobalTheory.CompanionTheory.HalfWeight
