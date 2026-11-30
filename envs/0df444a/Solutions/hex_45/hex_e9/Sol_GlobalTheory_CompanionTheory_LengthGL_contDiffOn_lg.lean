-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LengthGL.contDiffOn_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:43:27.328759+00:00
-- url     : https://prove2.me/submissions/415aa4c0-672d-4094-b4ae-11eb160c28d2

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Theorems.hex_01.hex_c5.Thm_GlobalTheory_CompanionTheory_LengthGL_lg_eq
import Theorems.hex_de.hex_7c.Thm_GlobalTheory_CompanionTheory_LengthGL_contDiffOn_inv
import Theorems.hex_38.hex_ad.Thm_GlobalTheory_CompanionTheory_LengthGL_contDiff_hs
import Theorems.hex_6b.hex_5c.Thm_GlobalTheory_CompanionTheory_LengthGL_phi_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LengthGL
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LengthGL
theorem _root_.solution : ContDiffOn ℝ ∞ (lg : Mat n → ℝ) (GLs n) := by
  have hΦ : ContDiffOn ℝ ∞ (fun y : Mat n => 1 + (hs y + hs y⁻¹)) (GLs n) :=
    contDiffOn_const.add (contDiff_hs.contDiffOn.add (contDiff_hs.comp_contDiffOn contDiffOn_inv))
  exact (hΦ.log fun y _ => (phi_pos y).ne').congr fun y _ => lg_eq y
end GlobalTheory.CompanionTheory.LengthGL
