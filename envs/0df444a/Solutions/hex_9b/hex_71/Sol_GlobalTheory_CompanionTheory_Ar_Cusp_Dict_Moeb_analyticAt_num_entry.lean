-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Moeb.analyticAt_num_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T17:33:57.085147+00:00
-- url     : https://prove2.me/submissions/5f7dba2e-7e1a-444a-92a6-b4e710068739

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_85.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallAutomorphismInverseExists
import Definitions.hex_8e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PosSemidefOfIntQuadNonneg
import Definitions.hex_20.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusHolomorphicPotentialChange
import Theorems.hex_d1.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Moeb_analyticAt_lin_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Moeb
variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Moeb
theorem _root_.solution (q : Ψ × Fin j × Fin j' ≃ Fin n) (u : Matrix (Sg j j') (Sg j j') ℂ) (τ : Ψ)
    (t : Fin n → ℂ) (c d) : AnalyticAt ℂ (fun t => num u (ballMat q t τ)ᵀ c d) t :=
  analyticAt_lin_entry q _ _ τ t c d
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Moeb
