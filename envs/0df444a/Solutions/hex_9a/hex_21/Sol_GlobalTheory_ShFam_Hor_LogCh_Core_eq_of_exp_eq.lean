-- Prove2me | solution 1 for GlobalTheory.ShFam.Hor.LogCh.Core.eq_of_exp_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:26:22.200222+00:00
-- url     : https://prove2.me/submissions/bbe2f0ea-a862-4b20-9984-dd44ac8b5a8a

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_b6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoisotropicSublatticeOfTorsionCountStatement
import Definitions.hex_d5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstIntegralCoordsLatticeSectionStatement
import Definitions.hex_a4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGlobalHolomorphicLatticeBasisConvexStatement
import Definitions.hex_78.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodsPolyGrowthOfBoundedCoisotropicStatement
import Definitions.hex_1d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAnalyticLocalLatticeBasisStatement
import Definitions.hex_db.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PunctPolydiscUniversalCoverOpenConvexExpAnalyticStatement
import Definitions.hex_35.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackAnalyticStatement
import Definitions.hex_95.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfImHermFormIntegralRealBasisStatement
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatLinearIndependentCoordsOfRealIndependentStatement
import Definitions.hex_e9.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedCombinationOfSpanCoordinateRowsStatement
import Definitions.hex_2d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicLatticeBasisPunctPolydiscCoverP
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.ShFam.Hor.LogCh.Core
theorem _root_.solution (m m' : ℤ) (h : ∀ N : ℕ, 0 < N → Complex.exp (-(2 * Real.pi * Complex.I) * (m : ℂ) / N) =
    Complex.exp (-(2 * Real.pi * Complex.I) * (m' : ℂ) / N)) : m = m' := by
  set N := (m - m').natAbs + 1 with hNdef
  have hN : 0 < N := Nat.succ_pos _
  have h1 := h N hN
  have h2 : Complex.exp (-(2 * Real.pi * Complex.I) * ((m - m' : ℤ) : ℂ) / N) = 1 := by
    rw [show -(2 * Real.pi * Complex.I) * ((m - m' : ℤ) : ℂ) / N =
        -(2 * Real.pi * Complex.I) * (m : ℂ) / N - -(2 * Real.pi * Complex.I) * (m' : ℂ) / N by
          push_cast; ring, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
  have hd : (N:ℤ) ∣ (m - m') := by
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 h2
    have hN' : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have h2' : (2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h3 : (2 * Real.pi * Complex.I) * (((m - m' : ℤ) : ℂ) + j * N) = 0 := by
      have h4 := congrArg (· * (N:ℂ)) hj
      rw [div_mul_cancel₀ _ hN'] at h4
      linear_combination -h4
    rcases mul_eq_zero.1 h3 with h5 | h5
    · exact absurd h5 h2'
    · refine ⟨-j, ?_⟩
      have h6 : ((m - m' : ℤ) : ℂ) = ((N * -j : ℤ) : ℂ) := by push_cast; push_cast at h5; linear_combination h5
      exact_mod_cast h6
  have h7 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simp only [Int.natAbs_natCast]; omega)
  omega
