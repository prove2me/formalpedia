-- Prove2me | solution 1 for GlobalTheory.Grid.exists_gapCond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:59:38.588232+00:00
-- url     : https://prove2.me/submissions/fd7d01be-f604-4a61-90d9-8833dd0b3b5e

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_fa.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HermitianOrthogonalExtensionData
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Grid
open GlobalTheory.SignedHC
variable {D : D7}
variable (D)
namespace GlobalTheory.Grid
theorem _root_.solution : ∃ γ, GapCond D γ := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun τ : D.what₂.Tau => (bigN D : ℝ) ^ 3 + ((D.R.r : ℝ) + 1) ^ 7 + ((D.R.r : ℝ) + 1) ^ 3 *
    Real.sqrt (((gridOf D 0 0 τ).v 2 - (gridOf D 0 0 τ).v D.R.k : ℤ) : ℝ)).bddAbove
  refine ⟨⌈B⌉₊ + (2 * bigN D ^ 3 + 2 * sLen D + 3) + ⌈48 * ((D.R.r : ℝ) + 1) ^ 2 * Real.sqrt D.R.m⌉₊, fun τ => ?_, by omega, ?_⟩
  · refine ((hB ⟨τ, rfl⟩).trans (Nat.le_ceil B)).trans ?_
    exact_mod_cast (by omega)
  · refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (by omega)
end GlobalTheory.Grid
