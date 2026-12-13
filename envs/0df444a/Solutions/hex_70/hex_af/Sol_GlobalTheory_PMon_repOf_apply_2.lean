-- Prove2me | solution 2 for GlobalTheory.PMon.repOf_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:23.769137+00:00
-- url     : https://prove2.me/submissions/01259939-5139-4a89-aec3-9bab5a914871

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_05.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToMatrixRepOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PMon
variable {F G ι : Type} [Field F] [Group G] [Fintype ι] [DecidableEq ι]
theorem solution (ρ₀ : G →* GL ι F) (g : G) (v : ι → F) :
    repOf ρ₀ g v = (ρ₀ g : Matrix ι ι F).mulVec v := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold mulVec; first | rfl | simp_all | ring | omega | grind | aesop)
