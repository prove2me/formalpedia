-- Prove2me | solution 1 for PositivityTheory.RgHe.LowestKTypeUnitIntegral.coef_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:54:04.687948+00:00
-- url     : https://prove2.me/submissions/542aaef5-7690-4e47-a46b-f2984ec126b2

import Definitions.hex_1a.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WeightOccurrence_OccSome
import Definitions.hex_71.hex_66.Def_Development_WeilBound_CoreStatements_BranchingTraces_ExistsIntertwiner
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_d8.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_LowestKTypeModels_OfIntegralHolds
import Theorems.hex_62.hex_d4.Thm_CompanionTheory_Lime_T3_analytic_estimates
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_18.hex_70.Thm_PositivityTheory_UnitaryDecomposition_uRep_self
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.LowestKTypeUnitIntegral
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.MainNotions.BridgeCSchur
variable {n : ℕ}
namespace PositivityTheory.RgHe.LowestKTypeUnitIntegral
theorem _root_.solution {ε' : Fin n → Bool} {mu : Fin n → ℝ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {σ : Matrix (Fin n) (Fin n) ℂ → (K →L[ℂ] K)} (h2 : 2 ≤ n) (hc : Formalism.QuantumDeterminants.IsHCParam mu)
    (hσ : IsDS ε' mu σ) (hg : Formalism.QuantumDeterminants.GapAtLeast ε' mu (200 * ((n : ℝ) + 1) ^ 3)) (ν : Measure (UJ ε'))
    [ν.IsHaarMeasure] {w : K} (hw : w ∈ lowKSub ε' mu σ) (hw1 : ‖w‖ = 1) :
    Integrable (fun h : UJ ε' => ⟪w, σ (um h) w⟫_ℂ) ν := by
  obtain ⟨-, hDec, hInt, -⟩ := CompanionTheory.Lime.T3.analytic_estimates
  have h1 := hDec n (n + 1) ε' mu K σ (by omega) (by omega) hc hσ (by push_cast; exact hg) w hw hw1 1 _ le_rfl
  have e1 : σ (um (1 : UJ ε')) w = w := by
    rw [show um (1 : UJ ε') = 1 from rfl, hσ.2.2.1.1.1]; rfl
  rw [e1] at h1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have h2' : (n : ℝ) ^ 2 + 1 ≤ 6 * ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
  exact (hInt n ε' ν inferInstance (by omega) _ _ _ (continuous_const.inner ((uRep_self hσ.2.2.1).cont w)) h2' h1).1
end PositivityTheory.RgHe.LowestKTypeUnitIntegral
