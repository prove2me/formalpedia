-- Prove2me | solution 1 for GlobalTheory.T.smooth_vector_fixed_by_small_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:21:34.687376+00:00
-- url     : https://prove2.me/submissions/1ef138dc-5443-4efe-bd2a-38c1a658f334

import Mathlib
import Definitions.hex_a4.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedBySmallBox
import Mathlib
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedBySmallBoxStatement
import Theorems.hex_0f.hex_f1.Thm_GlobalTheory_CompanionTheory_MirFourier_exists_box_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix GlobalTheory.CompanionTheory.MirFourier
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Multiplicative (Fin n → k)) V), IsSmooth ρ → ∀ v : V, ∃ N : ℤ, ∀ x ∈ box k n N, ρ x v = v := by
  first | exact @GlobalTheory.CompanionTheory.MirFourier.exists_box_fixed | exact GlobalTheory.CompanionTheory.MirFourier.exists_box_fixed | (intros; apply GlobalTheory.CompanionTheory.MirFourier.exists_box_fixed <;> assumption)
end _root_.GlobalTheory.T
