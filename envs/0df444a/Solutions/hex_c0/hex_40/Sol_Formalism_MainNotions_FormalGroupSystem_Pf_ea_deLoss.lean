-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_deLoss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:17:32.443494+00:00
-- url     : https://prove2.me/submissions/a90c96c2-b4af-4c7a-a5f1-caa6e4acb7e9

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss
import Theorems.hex_d9.hex_1d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_lg
import Theorems.hex_3f.hex_b6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_alG
import Theorems.hex_61.hex_aa.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_lsG
import Theorems.hex_fd.hex_ae.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_sum_tT
import Theorems.hex_a6.hex_37.Thm_Formalism_InvariantFactorPaths_G7_CSym_sum_comp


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
theorem _root_.solution :
    Formalism.InvariantFactorPaths.G7.deLoss p (NN k1 t (J - 1)) (NN k1 t J) (ea_tT hn TT)
      (Formalism.InvariantFactorPaths.G7.alG (ea_tT hn TT) (ea_cN hn t lam0 w J) (ea_hT hn t lam0 w J))
      (Formalism.InvariantFactorPaths.G7.lsG (ea_tT hn TT) (ea_cN hn t lam0 w J) (ea_hT hn t lam0 w J)) = de p t TT lam0 w J := by
  have hal : ∀ s, ((Formalism.InvariantFactorPaths.G7.lgN p (Formalism.InvariantFactorPaths.G7.alG (ea_tT hn TT) (ea_cN hn t lam0 w J)
      (ea_hT hn t lam0 w J) s) : ℕ) : ℝ) = (lgp p (al TT lam0 ((ea_eS hn).symm s)) : ℝ) := by
    intro s; rw [ea_lg, ea_alG hn h hJ1 hJ s]
  have hls : ∀ s, ((Formalism.InvariantFactorPaths.G7.lgN p (Formalism.InvariantFactorPaths.G7.lsG (ea_tT hn TT) (ea_cN hn t lam0 w J)
      (ea_hT hn t lam0 w J) s) : ℕ) : ℝ) = (lgp p (lsz t TT lam0 w J ((ea_eS hn).symm s)) : ℝ) := by
    intro s; rw [ea_lg, ea_lsG hn h hJ1 hJ s]
  unfold Formalism.InvariantFactorPaths.G7.deLoss de
  congr 1
  · rw [← (ea_eS hn).sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hal, hls, Equiv.symm_apply_apply]
  · rw [ea_sum_tT hn]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hal, Equiv.symm_apply_apply]
end Formalism.MainNotions.FormalGroupSystem.Pf
