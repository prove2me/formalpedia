-- Prove2me | solution 1 for GlobalTheory.UnipMean.iso_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:49:59.767706+00:00
-- url     : https://prove2.me/submissions/192a2684-c068-4ceb-a18a-01f6d897c9de

import Mathlib
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.rat_zero



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean
variable {D : D7} {V W : HSp D} {s : ℕ} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {μ : Measure (Mx D s V.rank)} {𝓐 : Set (Mx D s V.rank)}
namespace GlobalTheory.UnipMean
theorem _root_.solution {C : Matrix (Fin W.rank) (Fin s) D.host.E} (hC : IsIsoFrame W C) : adj (rat C) ⬝ (gA W ⬝ rat C) = 0 := by
  have h : Cᴴ * (W.gram * C) = 0 := by rw [← Matrix.mul_assoc]; exact hC.2.2
  have := congrArg rat h
  rw [rat_mul, rat_mul, rat_zero] at this
  exact this
end GlobalTheory.UnipMean
