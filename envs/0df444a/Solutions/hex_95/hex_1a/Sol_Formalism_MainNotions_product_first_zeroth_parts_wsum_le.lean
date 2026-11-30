-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.wsum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:29:31.833133+00:00
-- url     : https://prove2.me/submissions/f6f247f9-d4e1-4db6-93dd-cc323c2df91e

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_8a.hex_28.Thm_Formalism_MainNotions_product_first_zeroth_parts_entry_le
import Theorems.hex_9e.hex_ff.Thm_Formalism_MainNotions_product_first_zeroth_parts_aTop_le_amax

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
    wsum ((D.fm u).lam 0 τ) ≤ amax D u + ((D.R.N 0 - 1 : ℕ) : ℤ) * (Wt D u τ : ℤ) := by
  unfold wsum
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, D.R.N_pos 0⟩ : Fin (D.R.N 0)))]
  refine add_le_add (aTop_le_amax hτ) ?_
  have h := Finset.sum_le_card_nsmul (Finset.univ.erase (⟨0, D.R.N_pos 0⟩ : Fin (D.R.N 0)))
    (fun i => ((D.fm u).lam 0 τ).w i) (Wt D u τ : ℤ) (fun i hi => by
      have hne : i.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      have h1 := entry_le (u := u) τ i hne
      have h2 : ((D.fm u).lam 0 τ).w i ≤ ((((D.fm u).lam 0 τ).w i).natAbs : ℤ) := by
        rw [Int.natCast_natAbs]; exact le_abs_self _
      exact le_trans h2 (by exact_mod_cast h1))
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h
end Formalism.MainNotions.product_first_zeroth_parts
