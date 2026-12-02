-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Univ.MemBall.posDef_transpose_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T17:37:37.128433+00:00
-- url     : https://prove2.me/submissions/a93c67a0-80e0-41ee-bcb5-6d19a233fe42

import Mathlib
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
import Definitions.hex_8d.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallDomainIffPosDef
import Theorems.hex_25.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_MemBall_posDef_adjoint_iff
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Univ GlobalTheory.CompanionTheory.Ar.Cusp.Univ.MemBall
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Univ.MemBall
theorem _root_.solution {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (Z : Matrix m n ℂ) :
    (1 - Zᵀᴴ * Zᵀ).PosDef ↔ (1 - Zᴴ * Z).PosDef := by
  rw [posDef_adjoint_iff Z, ← PosDef.transpose_iff (M := 1 - Z * Zᴴ)]
  have : (1 - Z * Zᴴ)ᵀ = 1 - Zᵀᴴ * Zᵀ := by
    rw [transpose_sub, transpose_one, transpose_mul]
    congr 2
  rw [this]
end GlobalTheory.CompanionTheory.Ar.Cusp.Univ.MemBall
