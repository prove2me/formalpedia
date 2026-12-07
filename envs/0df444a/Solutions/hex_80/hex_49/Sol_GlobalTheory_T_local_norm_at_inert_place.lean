-- Prove2me | solution 1 for GlobalTheory.T.local_norm_at_inert_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:00:33.312652+00:00
-- url     : https://prove2.me/submissions/e07228a2-21f7-4b9f-b8a4-3a7708f7e96f

import Mathlib
import Definitions.hex_fc.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormAtInertPlace
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_74.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormAtInertPlaceStatement
import Theorems.hex_81.hex_21.Thm_GlobalTheory_CompanionTheory_FexTheta_local_norm_eq_of_unique_place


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
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (v : Pl) (w : PlK K) [w.asIdeal.LiesOver v.asIdeal],
  (∀ w' : PlK K, w'.asIdeal.LiesOver v.asIdeal → w' = w) → ∀ ξ : K,
    Algebra.norm (Qv v) (algebraMap K (Kv K w) ξ) = ((Algebra.norm ℚ ξ : ℚ) : Qv v) := by
  first | exact @GlobalTheory.CompanionTheory.FexTheta.local_norm_eq_of_unique_place | exact GlobalTheory.CompanionTheory.FexTheta.local_norm_eq_of_unique_place | (intros; apply GlobalTheory.CompanionTheory.FexTheta.local_norm_eq_of_unique_place <;> assumption)
end _root_.GlobalTheory.T
