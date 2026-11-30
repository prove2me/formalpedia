-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.indep_uF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:53:39.750197+00:00
-- url     : https://prove2.me/submissions/bd27804a-722a-42ac-8a2d-bbf0e227b837

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_2c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsBlockMapDrop
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AlgebraicIndependentLinearForms
import Definitions.hex_25.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquations
import Theorems.hex_0e.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_indep_over_rest
import Theorems.hex_b7.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_indep_of_le
import Theorems.hex_f8.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_indep_eF
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_specF_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Top.FlDeg
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (K : Type)
variable {Ψ N K}
omit [Fintype Ψ] [DecidableEq Ψ]
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
theorem _root_.solution (j : K → FlBlock Ψ N) (k₀ : K) (hle : PhiF j k₀ ≤ restF j k₀) (w : CF Ψ N K) (hw0 : w ≠ 0)
    (hw : w ∈ restF j k₀) : AlgebraicIndependent (PhiF j k₀) (uF j k₀ w) := by
  exact indep_of_le (PhiF j k₀) (restF j k₀) hle _
    (indep_over_rest (eF Ψ N K) indep_eF (specF j k₀) (specF_injective j k₀)) w hw0 hw
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
