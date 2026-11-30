-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveK.Sym.integrable_of_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:06:35.15851+00:00
-- url     : https://prove2.me/submissions/8410ead8-4485-490c-8dd0-4b558c6d0df1

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageDerivativeL1Bound
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_25.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDoubleSum
import Theorems.hex_7e.hex_7b.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_add
import Theorems.hex_c4.hex_36.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_contDiffOn
import Theorems.hex_45.hex_6a.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_smul
import Theorems.hex_83.hex_c5.Thm_GlobalTheory_CompanionTheory_RCalc_differentiableAt_of_smooth
import Theorems.hex_47.hex_10.Thm_GlobalTheory_CompanionTheory_RCalc_isOpen_GLs
import Theorems.hex_86.hex_af.Thm_GlobalTheory_CompanionTheory_WaveSpd_isOpen_GLs
import Theorems.hex_3f.hex_56.Thm_GlobalTheory_CompanionTheory_WaveSpd_val_mem_GLs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveK GlobalTheory.CompanionTheory.WaveK.Sym
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open GlobalTheory.CompanionTheory.RCalc (Rd_add Rd_smul differentiableAt_of_smooth Rd_contDiffOn isOpen_GLs)
open GlobalTheory.CompanionTheory.WaveSpd (val_mem_GLs)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveK.Sym
theorem _root_.solution (hL : LgFacts) {F : Mat n → ℂ} (hc : ContinuousOn F (GLs n)) (hF : Cpt F) :
    Integrable (fun y : G n => F y.val) μ := by
  obtain ⟨R, hR⟩ := hF
  have hc' : Continuous fun y : G n => F y.val :=
    hc.comp_continuous Units.continuous_val val_mem_GLs
  refine hc'.integrable_of_hasCompactSupport (HasCompactSupport.intro ((hL n).2.2.2.2.1 R) ?_)
  intro y hy
  exact hR _ (val_mem_GLs y) (not_le.1 hy)
end GlobalTheory.CompanionTheory.WaveK.Sym
