-- Prove2me | solution 1 for PositivityTheory.RgHe.A.Pf.isFd_of_schurK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:13:45.805164+00:00
-- url     : https://prove2.me/submissions/416d0325-6fe8-45ed-a3fd-d9f2940c7b1f

import Definitions.hex_35.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_BigProjP
import Definitions.hex_06.hex_61.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_IntegralGermIndependentOfSystem
import Definitions.hex_64.hex_48.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_UnitaryMatrixCoefficientDecay
import Definitions.hex_c7.hex_9d.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_Imports
import Definitions.hex_a0.hex_da.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_ColSq
import Definitions.hex_f1.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_SchurFiniteDimensionality_IsFdOfSchurK
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta GlobalTheory.SmVec GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods GlobalTheory.CompanionTheory.PairingAnalysis
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.A PositivityTheory.RgHe.A.Pf
namespace PositivityTheory.RgHe.A.Pf
theorem _root_.solution {m : ℕ} {ε : Fin m → Bool} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {σ : Matrix (Fin m) (Fin m) ℂ → (K →L[ℂ] K)} {ν : Measure (UJ ε)} {κ : ℝ} (hK : PositivityTheory.RgHe.SchurK ε σ ν κ) :
    IsFd ν (onU ε σ) κ⁻¹ := by
  refine ⟨inv_pos.mpr hK.1, fun v w v' w' => ?_⟩
  obtain ⟨hi, he⟩ := hK.2 v w v' w'
  refine ⟨hi, ?_⟩
  have e2 : ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ / ((κ⁻¹ : ℝ) : ℂ) = (κ : ℂ) * (⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ) := by
    push_cast; rw [div_inv_eq_mul]; ring
  rw [e2]
  exact he
end PositivityTheory.RgHe.A.Pf
