-- Prove2me | solution 1 for GlobalTheory.T.split_coefficient_norm_one_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:41:20.985594+00:00
-- url     : https://prove2.me/submissions/f1d7a117-c501-41b7-b56e-b0cf6c99494b

import Mathlib
import Definitions.hex_5b.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCoefficientNormOneTwist
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_6c.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComponentRationalIdeleStatement
import Definitions.hex_74.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormAtInertPlaceStatement
import Definitions.hex_9e.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCoefficientNormOneTwistStatement
import Theorems.hex_b9.hex_b4.Thm_GlobalTheory_CompanionTheory_FexTheta_SplitNormOne_fL_mul_norm_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (c : HeckeCharacter K) (v : Pl) (L : LM c v),
  L.ok → L.IsSp → ∀ (g : GL (Fin 2) (Qv v)) (ξ : K) (κ : Kˣ), κ ∈ K1 K → ∀ x : (Qv v)ˣ,
    fL L g (ξ * κ) x * cW L κ = fL L g ξ (x * k1 L κ) := by
  first | exact @GlobalTheory.CompanionTheory.FexTheta.SplitNormOne.fL_mul_norm_one | exact GlobalTheory.CompanionTheory.FexTheta.SplitNormOne.fL_mul_norm_one | (intros; apply GlobalTheory.CompanionTheory.FexTheta.SplitNormOne.fL_mul_norm_one <;> assumption)
end _root_.GlobalTheory.T
