-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.AcycPf.Hg_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:34:00.044284+00:00
-- url     : https://prove2.me/submissions/525b5832-5900-4b3e-ad9f-3a41be75834f

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_40.hex_4f.Def_Development_EtaleCohomology_TateTwists_LeafAcycPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AcycPf
theorem solution {N r : ℕ} (a : SimplexCategory.mk 0 ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk r ⟶ SimplexCategory.mk N) :
    Hg (⟨0, r, a, b⟩ : Pr N) = X 1 r (cone a) b + X 0 (r + 1) v0 (cone b) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
