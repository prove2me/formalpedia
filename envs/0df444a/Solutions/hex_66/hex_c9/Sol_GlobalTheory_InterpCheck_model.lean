-- Prove2me | solution 1 for GlobalTheory.InterpCheck.model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T06:38:53.764894+00:00
-- url     : https://prove2.me/submissions/922066b7-8b6d-4e7d-82bb-b708db305f9c

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_e4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsLtMulOfLt
import Definitions.hex_e0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_KronHolPsiInterpInterpC
import Definitions.hex_99.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumBoundedBelow
import Definitions.hex_56.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsIntegralCc
import Definitions.hex_e1.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_RhGradStatementPfB
import Definitions.hex_ce.hex_9b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_EtaStatementHolds
import Definitions.hex_3f.hex_44.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_SumPnormMonAll
import Theorems.hex_6c.hex_86.Thm_GlobalTheory_InterpCheck_leviL_nonneg
import Theorems.hex_f6.hex_c0.Thm_GlobalTheory_InterpCheck_margins_definite
import Theorems.hex_cf.hex_81.Thm_GlobalTheory_ClosedDiscontinuity_propDisc_closed
import Theorems.hex_aa.hex_3b.Thm_GlobalTheory_ClosedModes_modeHalf_closed
import Theorems.hex_4a.hex_38.Thm_GlobalTheory_InterpolationClosed_interpC
import Theorems.hex_46.hex_72.Thm_GlobalTheory_TwoLines_exists_two
import Theorems.hex_f0.hex_27.Thm_GlobalTheory_TwoLines_not_isIso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ComplexConjugate Matrix
open GlobalTheory GlobalTheory.InterpCheck
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
open GlobalTheory.TwoLines Lines
namespace GlobalTheory.InterpCheck
theorem _root_.solution (h : Module.finrank ℚ E = 4) :
    ∃ (X : Data E 2) (Xa : ArchInM X) (Fl : FlatM X Xa), Fl.δ = 2 ∧ PropDisc X ∧ Margin X Xa ∧ MarginC X Xa ∧
      (∃ C : ℝ, ∀ x ∈ X.dom, Xa.ps0 x ≤ C) ∧ (∀ P, X.IsBddSec Xa.Fp P → P ∈ X.SS Xa.Fp) ∧
      ModeHalfStatement X ∧
      ∃ F ∈ X.SSgt Xa.Fp Xa.c1, ∃ j j', F (Fl.xs j) = 1 ∧ F (Fl.xs j') = 0 := by
  obtain ⟨τ₁, τ₂, hne, hall⟩ := exists_two (defData E) h
  let Xa : ArchInM (defData E) := thetaIn rfl rfl rfl hne hall
  let Fl : FlatM (defData E) Xa := flatIn rfl rfl rfl hne hall
  have hPD : PropDisc (defData E) := ClosedDiscontinuity.propDisc_closed 2 _
  obtain ⟨h1, h2⟩ := margins_definite (defData E) (Or.inr rfl) Xa
  have h3 : ∃ C : ℝ, ∀ x ∈ (defData E).dom, Xa.ps0 x ≤ C := ⟨0, fun _ _ => le_rfl⟩
  have h4 : ∀ P, (defData E).IsBddSec Xa.Fp P → P ∈ (defData E).SS Xa.Fp :=
    fun P hP => ⟨hP, fun ξ hξ => (not_isIso rfl ξ hξ).elim⟩
  have h5 := ClosedModes.modeHalf_closed 2 (defData E)
  obtain ⟨F, hF, hv⟩ := InterpolationClosed.interpC 2 (defData E) Xa Fl hPD h2 (leviL_nonneg _ Xa) h3 h4 h5
    (![1, 0] : Fin 2 → ℂ)
  exact ⟨defData E, Xa, Fl, rfl, hPD, h1, h2, h3, h4, h5, F, hF, (0 : Fin 2), (1 : Fin 2), hv _, hv _⟩
end GlobalTheory.InterpCheck
