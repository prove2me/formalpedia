-- Prove2me | solution 1 for GlobalTheory.UnipMean.gen_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:07:55.989136+00:00
-- url     : https://prove2.me/submissions/1ddcf7bb-ac52-4ff5-8aa7-a0bb9aa0cc46

import Mathlib
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean
variable {D : D7} {V W : HSp D} {s : ℕ} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {μ : Measure (Mx D s V.rank)} {𝓐 : Set (Mx D s V.rank)}
  {C C' : Matrix (Fin W.rank) (Fin s) D.host.E} {L B : Matrix (Fin s) (Fin W.rank) D.host.E}
namespace GlobalTheory.UnipMean
theorem _root_.solution {n : ℕ} {x : Mx D W.rank W.rank} {x' : Mx D W.rank n}
    (r3 : x = rat (C * L) * x + x * rat (C' * B) - rat (C * L) * x * rat (C' * B)) (hq : rat (C' * B) ⬝ x' = 0) :
    x ⬝ x' = rat C ⬝ (rat L ⬝ (x ⬝ x')) := by
  have e1 : x ⬝ x' = (rat (C * L) * x + x * rat (C' * B) - rat (C * L) * x * rat (C' * B)) ⬝ x' := by rw [← r3]
  rw [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc x, hq, Matrix.mul_zero, add_zero, Matrix.mul_assoc (rat (C * L) * x),
    hq, Matrix.mul_zero, sub_zero, Matrix.mul_assoc, rat_mul C L, Matrix.mul_assoc] at e1
  exact e1
end GlobalTheory.UnipMean
