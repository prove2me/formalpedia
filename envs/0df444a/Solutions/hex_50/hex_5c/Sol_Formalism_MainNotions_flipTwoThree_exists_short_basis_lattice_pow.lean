-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.exists_short_basis_lattice_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:21:49.24315+00:00
-- url     : https://prove2.me/submissions/b77a588d-fd4e-4e79-b16a-28ea5ba703e2

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_9c.hex_42.Thm_Formalism_MainNotions_flipTwoThree_exists_short_basis_lattice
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
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] (hT : PI.TransferenceMinima) (S : HSpace E)
    (hpos : ∀ (τ : E →+* ℂ) (x : S.V), x ≠ 0 → ∃ c : ℝ, 0 < c ∧ τ (S.hT x x) = (c : ℂ))
    (L : Submodule (𝓞 E) S.V) (hL : Submodule.IsLattice E L) (q T f : ℕ) (hf : finrank ℚ E = 2 * f)
    (hq0 : q ≠ 0) (hqT : q ≤ T ^ (2 * f)) (hLat : LatT S q L) (hrk : 0 < S.rank) :
    ∃ y : Fin S.rank → S.V, (∀ a, y a ∈ L) ∧ LinearIndependent E y ∧
      ∀ a, ((Algebra.trace ℚ E (S.hT (y a) (y a)) : ℚ) : ℝ) / (2 * f) ≤
        (S.rank : ℝ) ^ 2 * T * (|(discr E : ℝ)| ^ ((1 : ℝ) / (finrank ℚ E : ℝ))) ^ 2 := by
  obtain ⟨y, h1, h2, h3⟩ := exists_short_basis_lattice hT S hpos L hL q hq0 hLat hrk
  refine ⟨y, h1, h2, fun a => ?_⟩
  have hN0 : 2 * f ≠ 0 := by
    rw [← hf]
    exact finrank_pos.ne'
  have hNr : (0 : ℝ) < 2 * (f : ℝ) := by
    have : 0 < 2 * f := Nat.pos_of_ne_zero hN0
    exact_mod_cast this
  have hDd0 : 0 ≤ |(discr E : ℝ)| := abs_nonneg _
  have hfr : (finrank ℚ E : ℝ) = ((2 * f : ℕ) : ℝ) := by rw [hf]
  have hle : (|(discr E : ℝ)| ^ 2 * q) ^ ((1 : ℝ) / (finrank ℚ E : ℝ)) ≤
      (|(discr E : ℝ)| ^ ((1 : ℝ) / (finrank ℚ E : ℝ))) ^ 2 * T := by
    have hq' : (q : ℝ) ≤ (T : ℝ) ^ (2 * f) := by exact_mod_cast hqT
    calc (|(discr E : ℝ)| ^ 2 * q) ^ ((1 : ℝ) / (finrank ℚ E : ℝ))
        ≤ (|(discr E : ℝ)| ^ 2 * (T : ℝ) ^ (2 * f)) ^ ((1 : ℝ) / (finrank ℚ E : ℝ)) := by
          apply Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hq' (by positivity))
          positivity
      _ = (|(discr E : ℝ)| ^ 2) ^ ((1 : ℝ) / (finrank ℚ E : ℝ)) *
          ((T : ℝ) ^ (2 * f)) ^ ((1 : ℝ) / (finrank ℚ E : ℝ)) := Real.mul_rpow (by positivity) (by positivity)
      _ = _ := by
          congr 1
          · rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hDd0, ← Real.rpow_mul hDd0, mul_comm]
          · rw [hfr, one_div]
            exact Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hN0
  have h4 := h3 a
  rw [div_le_iff₀ hNr]
  have hfr' : (finrank ℚ E : ℝ) = 2 * (f : ℝ) := by rw [hfr]; push_cast; ring
  calc _ ≤ _ := h4
    _ ≤ (finrank ℚ E : ℝ) * (S.rank : ℝ) ^ 2 *
        ((|(discr E : ℝ)| ^ ((1 : ℝ) / (finrank ℚ E : ℝ))) ^ 2 * T) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by
      generalize (|(discr E : ℝ)| ^ ((1 : ℝ) / (finrank ℚ E : ℝ))) = r
      rw [hfr']
      ring
end Formalism.MainNotions.flipTwoThree
