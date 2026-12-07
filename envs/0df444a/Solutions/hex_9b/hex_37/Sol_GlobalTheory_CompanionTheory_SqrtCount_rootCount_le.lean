-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SqrtCount.rootCount_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:34.391161+00:00
-- url     : https://prove2.me/submissions/7694706f-debb-4a4a-8a2a-03adc7736754

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_fe.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountOfNotDvdJacobi
import Theorems.hex_d2.hex_b4.Thm_GlobalTheory_CompanionTheory_SqrtCount_rootCount_eq_card
import Theorems.hex_bb.hex_aa.Thm_GlobalTheory_CompanionTheory_SqrtCount_rootCount_le_of_lt
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SqrtCount
namespace GlobalTheory.CompanionTheory.SqrtCount
theorem _root_.solution {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (n : ℤ) (v j : ℕ)
    (hv : ¬ (p : ℤ) ^ (v + 1) ∣ n) : rootCount n (p ^ j) ≤ 2 * p ^ v := by
  classical
  have hp : p.Prime := Fact.out
  rcases Nat.lt_or_ge v j with hj | hj
  · exact (rootCount_le_of_lt hodd n v j hv hj).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos (Nat.div_le_self v 2)))
  · have h1 : rootCount n (p ^ j) ≤ p ^ j := by
      rw [rootCount_eq_card]
      refine (card_le_univ _).trans ?_
      rw [ZMod.card]
    have h2 : p ^ j ≤ p ^ v := Nat.pow_le_pow_right hp.pos hj
    omega
end GlobalTheory.CompanionTheory.SqrtCount
