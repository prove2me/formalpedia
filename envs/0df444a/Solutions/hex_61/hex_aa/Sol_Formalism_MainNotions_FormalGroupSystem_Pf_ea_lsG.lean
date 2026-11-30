-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_lsG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:07:24.345743+00:00
-- url     : https://prove2.me/submissions/5794437b-0112-4552-a5ae-a8695e94a1a0

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss
import Theorems.hex_3f.hex_b6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_alG
import Theorems.hex_ca.hex_70.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_sum_colH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' k1 : ℕ} {p t m c r : ℕ} {TT : Finset (Fin n')} {a b : Fin n' → ℤ}
  {lam0 : Fin n' → Fin (k1 + 1) → ℤ} {w : ℕ → Fin n' → ℤ} {ν : ℕ} [NeZero ν] (hn : n' = 2 * ν)
variable (h : Std p n' k1 t m c r TT a b lam0 w) {J : ℕ} (hJ1 : 1 ≤ J) (hJ : J ≤ m)
include h hJ1 hJ
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (s : ZMod (2 * ν)) :
    ((Formalism.InvariantFactorPaths.G7.lsG (ea_tT hn TT) (ea_cN hn t lam0 w J) (ea_hT hn t lam0 w J) s : ℕ) : ℤ) =
      lsz t TT lam0 w J ((ea_eS hn).symm s) := by
  have hle : Formalism.InvariantFactorPaths.G7.alG (ea_tT hn TT) (ea_cN hn t lam0 w J) (ea_hT hn t lam0 w J) s ≤
      ∑ c : Fin (ea_cN hn t lam0 w J s), ea_hT hn t lam0 w J s c := by
    unfold Formalism.InvariantFactorPaths.G7.alG
    split_ifs
    · rw [Finset.card_filter]
      exact Finset.sum_le_sum fun c _ => by split_ifs with h1 <;> omega
    · exact Nat.zero_le _
  unfold Formalism.InvariantFactorPaths.G7.lsG lsz
  rw [Nat.cast_sub hle, ea_alG hn h hJ1 hJ s, ← ea_sum_colH h hJ1 hJ]
  congr 2
  unfold ea_hT ea_cN
  exact Fin.sum_univ_eq_sum_range (fun x => ea_colH t lam0 w J ((ea_eS hn).symm s) x) _
end Formalism.MainNotions.FormalGroupSystem.Pf
