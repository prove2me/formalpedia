-- Prove2me | solution 2 for PositivityTheory.CW.DerivativeRepresentation.dS_eq_dRep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:22:15.360664+00:00
-- url     : https://prove2.me/submissions/2e36ebc4-4376-45fb-b771-4b13f08b6af9

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_98.hex_13.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_NilpotentOfPowerTraces
import Definitions.hex_06.hex_61.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_CasimirNonnegative
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.DerivativeRepresentation
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
theorem solution (X : Matrix (Fin n) (Fin n) ℂ) (w : H) : ReciprocityTheory.ChartRestriction.DS.dS σ X w = dRep σ X w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
