-- Prove2me | solution 1 for Formalism.MainNotions.GrowthW.ExpUp.pow_entry_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:17:03.250704+00:00
-- url     : https://prove2.me/submissions/24bf7c5e-cbc7-4053-a757-91d4126b84ee

import Definitions.hex_4c.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_Growth
import Definitions.hex_ff.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_ExpUpper
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_37.hex_f2.Thm_PI_WUN_InLieN_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GrowthW Formalism.MainNotions.GrowthW.ExpUp
open Formalism.MainNotions.GrowthW
variable {m : ℕ}
namespace Formalism.MainNotions.GrowthW.ExpUp
theorem _root_.solution {X : Matrix (Fin m) (Fin m) ℂ} (hX : SUpper X) :
    ∀ (p : ℕ) (i j : Fin m), (j : ℕ) < i + p → (X ^ p) i j = 0 := by
  intro p
  induction p with
  | zero =>
    intro i j hij
    rw [pow_zero, Matrix.one_apply_ne]
    intro h
    subst h
    omega
  | succ p ih =>
    intro i j hij
    rw [pow_succ X p, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : (l : ℕ) < i + p
    · rw [ih i l hl, zero_mul]
    · rw [hX l j (Fin.le_iff_val_le_val.mpr (by omega)), mul_zero]
end Formalism.MainNotions.GrowthW.ExpUp
