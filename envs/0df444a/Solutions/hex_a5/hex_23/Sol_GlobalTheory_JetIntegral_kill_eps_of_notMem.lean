-- Prove2me | solution 1 for GlobalTheory.JetIntegral.kill_eps_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:47:37.648582+00:00
-- url     : https://prove2.me/submissions/0749c116-9ef8-47e7-a40c-9659547c4734

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_35.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidModelSectionJetEvaluation
import Theorems.hex_68.hex_54.Thm_GlobalTheory_JetIntegral_kill_mk
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open GlobalTheory GlobalTheory.JetIntegral
open MvPolynomial
variable {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.JetIntegral
theorem _root_.solution {k i : ℕ} {σ : Fin k → Fin i} (hσ : Function.Injective σ) {a : Fin i}
    (ha : a ∉ Set.range σ) : kill R hσ (eps R a) = 0 := by
  rw [eps, kill_mk, killCompl_X_of_notMem hσ ha, map_zero]
end GlobalTheory.JetIntegral
