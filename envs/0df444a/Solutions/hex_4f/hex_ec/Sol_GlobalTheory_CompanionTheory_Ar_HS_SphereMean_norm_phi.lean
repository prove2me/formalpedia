-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HS.SphereMean.norm_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:56:32.575796+00:00
-- url     : https://prove2.me/submissions/1c9a337d-f0ce-4f86-9c01-890e90090fd8

import Mathlib
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_fb.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanEqMahler
import Theorems.hex_96.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_HS_SphereMean_sum_norm_sq_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.HS NumberField MeasureTheory Matrix GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HS GlobalTheory.CompanionTheory.Ar.HS.SphereMean
open Metric Set
open scoped ENNReal Pointwise
variable {N k : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.HS.SphereMean
theorem _root_.solution (h : HermNorm N) {B C : Matrix (Fin N) (Fin N) ℂ} (h1 : C * B = 1) (h2 : B * C = 1)
    (hU : (h.mat * B)ᴴ * (h.mat * B) = 1) (z : Fin k → EuclideanSpace ℂ (Fin N)) (i : Fin k) :
    h.norm (fun j => phi B C h1 h2 z (i, j)) = ‖z i‖ := by
  have e : (fun j => phi B C h1 h2 z (i, j)) = B *ᵥ (fun a => z i a) := by
    funext j
    rfl
  rw [HermNorm.norm, e, Matrix.mulVec_mulVec, sum_norm_sq_mulVec hU, EuclideanSpace.norm_eq]
end GlobalTheory.CompanionTheory.Ar.HS.SphereMean
