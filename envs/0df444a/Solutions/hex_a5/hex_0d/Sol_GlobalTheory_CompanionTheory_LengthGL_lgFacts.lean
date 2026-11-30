-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LengthGL.lgFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:41:56.044501+00:00
-- url     : https://prove2.me/submissions/8b7ad1e6-43d9-4525-a409-d43270cbfb7f

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Theorems.hex_45.hex_e9.Thm_GlobalTheory_CompanionTheory_LengthGL_contDiffOn_lg
import Theorems.hex_b0.hex_4a.Thm_GlobalTheory_CompanionTheory_LengthGL_isCompact_G
import Theorems.hex_47.hex_92.Thm_GlobalTheory_CompanionTheory_LengthGL_isCompact_Mat
import Theorems.hex_0d.hex_39.Thm_GlobalTheory_CompanionTheory_LengthGL_fderiv_lg_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_CompanionTheory_LengthGL_hs_bs
import Theorems.hex_77.hex_09.Thm_GlobalTheory_CompanionTheory_LengthGL_lg_mul_le
import Theorems.hex_73.hex_11.Thm_GlobalTheory_CompanionTheory_LengthGL_lg_inv
import Theorems.hex_92.hex_8e.Thm_GlobalTheory_CompanionTheory_LengthGL_lg_unitary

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
theorem _root_.solution : LgFacts := fun n =>
  ⟨fun x _ y _ => lg_mul_le x y, fun _ hx => lg_inv hx, fun x _ k₁ k₂ => lg_unitary x k₁ k₂,
    contDiffOn_lg, isCompact_G, isCompact_Mat, 2, fun _ hx p => fderiv_lg_le hx (hs_bs p)⟩
end GlobalTheory.CompanionTheory.LengthGL
