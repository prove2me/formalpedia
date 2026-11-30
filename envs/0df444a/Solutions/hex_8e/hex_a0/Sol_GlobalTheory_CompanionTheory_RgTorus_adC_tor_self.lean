-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgTorus.adC_tor_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:02:16.085195+00:00
-- url     : https://prove2.me/submissions/e27ce274-a39d-4f4d-99cb-cccbe25d43f3

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_4f.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusRestrictionRepresentation
import Theorems.hex_1f.hex_44.Thm_GlobalTheory_CompanionTheory_RgTorus_tor_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgTorus
open PositivityTheory.RgDs.K
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgTorus
theorem _root_.solution (θ : Fin n → ℝ) (p : Fin n × Fin n) :
    adC (tor θ) p p = Complex.exp (((θ p.1 - θ p.2 : ℝ) : ℂ) * Complex.I) := by
  unfold adC
  rw [tor_inv]
  unfold tor
  rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← Complex.exp_add]
  congr 1
  push_cast
  ring
end GlobalTheory.CompanionTheory.RgTorus
