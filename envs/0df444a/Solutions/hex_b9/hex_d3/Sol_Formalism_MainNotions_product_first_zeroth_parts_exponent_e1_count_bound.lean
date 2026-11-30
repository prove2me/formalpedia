-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.exponent_e1_count_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:35:09.754482+00:00
-- url     : https://prove2.me/submissions/fc69cdd1-1905-4cc9-8805-fe413b3b3591

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_7b.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_t_le_N
import Theorems.hex_fd.hex_05.Thm_Formalism_MainNotions_product_first_zeroth_parts_card_Tau
import Theorems.hex_6c.hex_67.Thm_Formalism_HermitianLattices_LocalLatticeBases_exponent_loss_per_embedding
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core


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
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (C : ℝ) (w : D.what₂.places.Pl) :
    ∑ τ, (2 * (Wt D u τ : ℝ) + C * D.R.N D.R.m + if τ ∉ tops D then 2 * (Wt D u τ : ℝ) + D.R.t else 0) ≤
      4 * ∑ τ, (Wt D u τ : ℝ) + (C + 1) * D.R.f * D.R.N D.R.m := by
  have core := Formalism.HermitianLattices.LocalLatticeBases.exponent_loss_per_embedding D.what₂.Tau Finset.univ (fun τ => τ ∉ tops D) (fun τ => (Wt D u τ : ℝ))
    (fun τ => 2 * (Wt D u τ : ℝ) + D.R.t) C (D.R.N D.R.m) D.R.t (fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast t_le_N D.R) (fun τ _ _ => le_rfl)
  rw [Finset.card_univ, card_Tau u w] at core
  exact core
end Formalism.MainNotions.product_first_zeroth_parts
