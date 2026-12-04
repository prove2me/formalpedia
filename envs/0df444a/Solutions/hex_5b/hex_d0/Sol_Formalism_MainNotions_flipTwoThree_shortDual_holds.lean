-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.shortDual_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:24:06.556374+00:00
-- url     : https://prove2.me/submissions/0bd41c63-4adf-4419-b48d-8096814b2c50

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_ec.hex_b9.Thm_Formalism_MainNotions_flipTwoThree_exists_short_basis_dual
import Theorems.hex_29.hex_46.Thm_Formalism_MainNotions_flipTwoThree_finrank_cmField_eq_two_mul
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3c.hex_d5.Thm_Formalism_BasicNotions_D7_X_form_pos
import Theorems.hex_75.hex_73.Thm_Formalism_BasicNotions_Ranks_N_zero
import Theorems.hex_41.hex_07.Thm_Formalism_BasicNotions_Spaces_X_form_pos
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_7b.hex_b1.Thm_transference_successive_minima


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Module NumberField Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) : ShortDual D := by
  intro u c hLat
  have hr : (D.sp.X 0).rank = D.R.N 0 := D.sp.X_rank 0 (Nat.zero_le _)
  obtain ⟨y, hy1, hy2, hy3⟩ := exists_short_basis_dual transference_successive_minima (D.sp.X 0)
    (fun τ x hx => D.X_form_pos 0 (Nat.zero_le _) τ x hx) (D.clsLat u 0 c) (D.clsLat_lat u 0 c) hLat.1
    (by rw [hr]; exact rank_zero_pos D)
  refine ⟨y ∘ Fin.cast hr.symm, fun a => hy1 _, hy2.comp _ (Fin.cast_injective _), fun a => ?_⟩
  have h1 := hy3 (Fin.cast hr.symm a)
  have hf : (0 : ℝ) < 2 * (D.R.f : ℝ) := by
    have := finrank_cmField_eq_two_mul D
    have h0 : 0 < Module.finrank ℚ D.host.E := Module.finrank_pos
    have : 0 < 2 * D.R.f := by omega
    exact_mod_cast this
  have hv : 2 * D.host.v = |(discr D.host.E : ℝ)| ^ ((1 : ℝ) / (Module.finrank ℚ D.host.E : ℝ)) := by
    unfold Host.v Host.rdE
    ring
  have hrk : (((D.sp.X 0).rank : ℕ) : ℝ) = (D.R.k : ℝ) := by rw [hr, Ranks.N_zero]
  rw [← hv, hrk, finrank_cmField_eq_two_mul] at h1
  push_cast at h1
  rw [div_le_iff₀ hf]
  calc _ ≤ _ := h1
    _ = _ := by ring
end Formalism.MainNotions.flipTwoThree
