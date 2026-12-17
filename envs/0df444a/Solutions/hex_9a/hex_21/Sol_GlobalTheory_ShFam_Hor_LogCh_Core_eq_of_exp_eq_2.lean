-- Prove2me | solution 2 for GlobalTheory.ShFam.Hor.LogCh.Core.eq_of_exp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:59:46.852529+00:00
-- url     : https://prove2.me/submissions/80263d3f-96b4-4b08-990d-b0c847403581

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
import Theorems.hex_18.hex_fb.Thm_GlobalTheory_ShFam_Hor_LogCh_Core_dvd_of_exp_eq_one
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
namespace GlobalTheory.ShFam.Hor.LogCh.Core
theorem _root_.solution (m m' : ℤ) (h : ∀ N : ℕ, 0 < N → Complex.exp (-(2 * Real.pi * Complex.I) * (m : ℂ) / N) =
    Complex.exp (-(2 * Real.pi * Complex.I) * (m' : ℂ) / N)) : m = m' := by
  have hN : 0 < (m - m').natAbs + 1 := Nat.succ_pos _
  have h1 := h _ hN
  have h2 : Complex.exp (-(2 * Real.pi * Complex.I) * (((m - m' : ℤ)) : ℂ) / (((m - m').natAbs + 1 : ℕ) : ℂ)) = 1 := by
    have e : -(2 * Real.pi * Complex.I) * (((m - m' : ℤ)) : ℂ) / (((m - m').natAbs + 1 : ℕ) : ℂ) =
        -(2 * Real.pi * Complex.I) * (m : ℂ) / (((m - m').natAbs + 1 : ℕ) : ℂ) -
          -(2 * Real.pi * Complex.I) * (m' : ℂ) / (((m - m').natAbs + 1 : ℕ) : ℂ) := by
      push_cast; ring
    rw [e, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
  have h3 := dvd_of_exp_eq_one _ _ hN h2
  have h4 : m - m' = 0 := Int.eq_zero_of_abs_lt_dvd h3 (by rw [Int.abs_eq_natAbs]; push_cast; omega)
  omega
end GlobalTheory.ShFam.Hor.LogCh.Core
