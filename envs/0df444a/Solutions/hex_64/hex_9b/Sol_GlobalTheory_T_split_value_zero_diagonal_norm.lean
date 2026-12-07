-- Prove2me | solution 1 for GlobalTheory.T.split_value_zero_diagonal_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:21:59.589731+00:00
-- url     : https://prove2.me/submissions/06010552-d8dc-4e84-9fa7-57717d24b069

import Mathlib
import Definitions.hex_43.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitValueZeroDiagonalNorm
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_6c.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComponentRationalIdeleStatement
import Definitions.hex_29.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionDiagonalStatement
import Definitions.hex_2d.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitValueZeroDiagonalNormStatement
import Theorems.hex_13.hex_0d.Thm_GlobalTheory_CompanionTheory_FexTheta_value_zero_diagonal_norm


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
  L.ok → L.IsSp → ∀ (g : GL (Fin 2) (Qv v)) (κ : Kˣ),
    L.val (dg2 (nv v κ) 1 * g) 0 = c0 L κ * mp (nv v κ) (1 / 2) * L.val g 0 := by
  first | exact @GlobalTheory.CompanionTheory.FexTheta.value_zero_diagonal_norm | exact GlobalTheory.CompanionTheory.FexTheta.value_zero_diagonal_norm | (intros; apply GlobalTheory.CompanionTheory.FexTheta.value_zero_diagonal_norm <;> assumption)
end _root_.GlobalTheory.T
