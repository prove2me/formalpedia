-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.exists_short_basis_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:11:32.161615+00:00
-- url     : https://prove2.me/submissions/21f458cf-a73c-4048-8ee3-42c926d66080

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_11.hex_4b.Thm_Formalism_MainNotions_flipTwoThree_dualSub_toIntSubmodule_fg_of_isLattice
import Theorems.hex_ea.hex_c7.Thm_Formalism_MainNotions_flipTwoThree_exists_short_basis_of_dual_lower
import Theorems.hex_10.hex_ee.Thm_Formalism_MainNotions_flipTwoThree_dual_lattice_vector_trace_lower_bound
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank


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
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E]
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (hT : PI.TransferenceMinima) (S : HSpace E)
    (hpos : ∀ (τ : E →+* ℂ) (x : S.V), x ≠ 0 → ∃ c : ℝ, 0 < c ∧ τ (S.hT x x) = (c : ℂ))
    (L : Submodule (𝓞 E) S.V) (hL : Submodule.IsLattice E L) (q : ℕ) (hq0 : q ≠ 0) (hLat : LatT S q L)
    (hrk : 0 < S.rank) :
    ∃ y : Fin S.rank → S.V, (∀ a, y a ∈ L) ∧ LinearIndependent E y ∧
      ∀ a, ((Algebra.trace ℚ E (S.hT (y a) (y a)) : ℚ) : ℝ) ≤
        (finrank ℚ E : ℝ) * (S.rank : ℝ) ^ 2 * (|(discr E : ℝ)| ^ 2 * q) ^ ((1 : ℝ) / (finrank ℚ E : ℝ)) := by
  have hn0 : (0 : ℝ) < (finrank ℚ E : ℝ) := by exact_mod_cast finrank_pos
  have hDpos : 0 < |(discr E : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero E))
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hr0 : 0 < (|(discr E : ℝ)| ^ 2 * q) ^ ((1 : ℝ) / (finrank ℚ E : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hfg : (AddSubgroup.toIntSubmodule L.toAddSubgroup).FG :=
    (dualSub_toIntSubmodule_fg_of_isLattice S L hL).of_le (fun x hx => hLat.1 x hx)
  obtain ⟨y, h1, h2, h3⟩ := exists_short_basis_of_dual_lower hT S hpos L.toAddSubgroup hfg L hL (fun x hx => hx) hrk
    ((finrank ℚ E : ℝ) / (|(discr E : ℝ)| ^ 2 * q) ^ ((1 : ℝ) / (finrank ℚ E : ℝ))) (by positivity)
    (fun x hx hz => dual_lattice_vector_trace_lower_bound S hpos L q hq0 hLat x hx hz)
  refine ⟨y, h1, h2, fun a => (h3 a).trans_eq ?_⟩
  field_simp
end Formalism.MainNotions.flipTwoThree
