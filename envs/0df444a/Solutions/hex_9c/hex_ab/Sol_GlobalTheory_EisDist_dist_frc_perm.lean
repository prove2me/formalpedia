-- Prove2me | solution 1 for GlobalTheory.EisDist.dist_frc_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:03:56.067471+00:00
-- url     : https://prove2.me/submissions/e009b9d9-8728-48ff-afde-28dedc2969af

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution
import Theorems.hex_2b.hex_da.Thm_GlobalTheory_EisDist_dist_shift
import Theorems.hex_32.hex_07.Thm_GlobalTheory_EisDist_dist_emod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisDist
namespace GlobalTheory.EisDist
theorem _root_.solution {α : Type} [AddCommMonoid α] (p M : ℕ) (hp : 0 < p) (hM : 0 < M) (a : ℤ) (g : ℚ → α) :
    ∑ i ∈ range p, g (frc (p * M) (a + M * i)) = ∑ k ∈ range p, g ((frc M a + k) / p) := by
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hterm : ∀ i : ℕ, frc (p * M) (a + M * i) = (frc M a + (((a / M + i) % p : ℤ) : ℚ)) / p := by
    intro i
    simp only [frc]
    rw [dist_emod p M hp hM a i]
    push_cast
    field_simp
  simp only [hterm]
  exact (dist_shift p hp (a / M) fun n : ℤ => g ((frc M a + n) / p)).trans (by simp)
end GlobalTheory.EisDist
