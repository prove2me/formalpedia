-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwUnit.theta_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:46:05.946623+00:00
-- url     : https://prove2.me/submissions/c9ec9498-b357-450c-bec5-bd78c760f6f8

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
import Theorems.hex_0b.hex_52.Thm_GlobalTheory_CompanionTheory_IwUnit_theta_val
import Theorems.hex_65.hex_02.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_diagSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {L : Type} [Field L] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwUnit
theorem _root_.solution (σ : L →+* L) {g : GL (Fin n) L} (hg : g ∈ (diagSub : Subgroup (GL (Fin n) L))) :
    theta σ g ∈ (diagSub : Subgroup (GL (Fin n) L)) := by
  have h := mem_diagSub.1 (diagSub.inv_mem hg)
  refine mem_diagSub.2 fun i j hij => ?_
  rw [theta_val]
  show σ _ = 0
  rw [h _ _ (fun e => hij (Fin.rev_injective e).symm), map_zero]
end GlobalTheory.CompanionTheory.IwUnit
