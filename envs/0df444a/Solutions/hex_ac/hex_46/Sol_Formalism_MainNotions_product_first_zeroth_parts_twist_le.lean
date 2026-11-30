-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.twist_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:39:51.20004+00:00
-- url     : https://prove2.me/submissions/b56af249-98d7-42fc-be65-e3612b4ba11f

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_99.hex_12.Thm_Formalism_MainNotions_product_first_zeroth_parts_two_le_N
import Theorems.hex_14.hex_96.Thm_Formalism_MainNotions_product_first_zeroth_parts_bTop_le
import Theorems.hex_95.hex_1a.Thm_Formalism_MainNotions_product_first_zeroth_parts_wsum_le
import Theorems.hex_75.hex_73.Thm_Formalism_BasicNotions_Ranks_N_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
variable (D u)
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution {τ : D.what₂.Tau} (hτ : τ ∈ tops D) :
    ((wsum ((D.fm u).lam 0 τ) : ℝ) + (D.R.k : ℝ) * ((D.fm u).bTop τ : ℝ)) / (D.R.k : ℝ) ≤
      (amax D u : ℝ) / D.R.k + 2 * (Wt D u τ : ℝ) := by
  have hk2 : 2 ≤ D.R.k := by have := two_le_N D.R 0; rwa [D.R.N_zero] at this
  have hk : (0 : ℝ) < (D.R.k : ℝ) := by exact_mod_cast (by omega : 0 < D.R.k)
  have h1 : (wsum ((D.fm u).lam 0 τ) : ℝ) ≤ (amax D u : ℝ) + ((D.R.k : ℝ) - 1) * (Wt D u τ : ℝ) := by
    have := wsum_le (u := u) hτ
    rw [show ((D.R.N 0 - 1 : ℕ) : ℤ) = ((D.R.k - 1 : ℕ) : ℤ) from by rw [D.R.N_zero]] at this
    have h' : ((wsum ((D.fm u).lam 0 τ) : ℤ) : ℝ) ≤
        ((amax D u + ((D.R.k - 1 : ℕ) : ℤ) * (Wt D u τ : ℤ) : ℤ) : ℝ) := by exact_mod_cast this
    push_cast [Nat.cast_sub (by omega : 1 ≤ D.R.k)] at h'
    exact h'
  have h2 : ((D.fm u).bTop τ : ℝ) ≤ (Wt D u τ : ℝ) := by exact_mod_cast bTop_le (u := u) τ
  have hW : (0 : ℝ) ≤ (Wt D u τ : ℝ) := Nat.cast_nonneg _
  rw [div_add' _ _ _ hk.ne', div_le_div_iff_of_pos_right hk]
  nlinarith [mul_le_mul_of_nonneg_left h2 hk.le]
end Formalism.MainNotions.product_first_zeroth_parts
