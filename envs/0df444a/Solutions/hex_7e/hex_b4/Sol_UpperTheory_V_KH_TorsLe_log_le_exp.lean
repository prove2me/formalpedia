-- Prove2me | solution 1 for UpperTheory.V.KH.TorsLe.log_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:36:27.829233+00:00
-- url     : https://prove2.me/submissions/71ecafa6-1336-4924-8756-8b8f6ea4397c

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_c4.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_Transport
import Definitions.hex_4a.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TorsStep
import Definitions.hex_1e.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_GroupHomologyLongExact
import Definitions.hex_a8.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_ImageRep
import Definitions.hex_fa.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermCard
import Definitions.hex_1b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_Imports
import Definitions.hex_9d.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_L1MapDomainLeAndL1FaceDSingleLe
import Definitions.hex_03.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_LogLeExp
import Theorems.hex_7a.hex_a6.Thm_UpperTheory_V_KH_TorsLe_log_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.KH
namespace UpperTheory.V.KH
namespace TorsLe
theorem _root_.solution {M : Type} [AddCommGroup M] {m A s : ℕ} {a σ : ℝ} (hs : 1 ≤ s)
    (hA : (A : ℝ) ≤ Real.exp a) (hσ : (s : ℝ) ≤ Real.exp σ)
    (h : TorsLe M (bound m A s (m + 2))) :
    Real.log (Nat.card (AddCommGroup.torsion M)) ≤ Real.exp (a + (m + 1) * σ + 2 * m) := by
  refine (h.log_le hs (by omega)).trans ?_
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have h2 : Real.log ((m + 2 : ℕ) : ℝ) ≤ m + 1 := by
    have := Real.log_le_sub_one_of_pos (x := ((m + 2 : ℕ) : ℝ)) (by positivity)
    push_cast at this ⊢; linarith
  have h3 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h4 : (1 : ℝ) ≤ (s : ℝ) ^ (m + 1) := one_le_pow₀ h1
  have h5 : (s : ℝ) ^ (m + 1) ≤ Real.exp ((m + 1) * σ) := by
    have := pow_le_pow_left₀ (by positivity) hσ (m + 1)
    rw [← Real.exp_nat_mul] at this
    exact_mod_cast this
  have h6 : (2 * m + 1 : ℝ) ≤ Real.exp (2 * m) := Real.add_one_le_exp _
  have h7 : (s : ℝ) ^ m * Real.log s ≤ (s : ℝ) ^ (m + 1) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  calc (A : ℝ) * Real.log ((m + 2 : ℕ) : ℝ) + m * A * (s : ℝ) ^ m * Real.log s
      ≤ A * ((m + 1) * (s : ℝ) ^ (m + 1)) + m * A * (s : ℝ) ^ (m + 1) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (h2.trans ?_) hA0) ?_
        · exact le_mul_of_one_le_right (by positivity) h4
        · rw [mul_assoc (m * A : ℝ)]
          exact mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = A * (s : ℝ) ^ (m + 1) * (2 * m + 1) := by ring
    _ ≤ Real.exp a * Real.exp ((m + 1) * σ) * Real.exp (2 * m) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]
end TorsLe
end UpperTheory.V.KH
