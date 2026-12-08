-- Prove2me | solution 3 for Formalism.MainNotions.ownEv_raise
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:07:15.807517+00:00
-- url     : https://prove2.me/submissions/267b2ebb-2318-48ad-8fc7-b633225b960a

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_2b.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FamRaise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
theorem solution {eps : ℝ} (Fm : FamP eps) (y : ℝ) {P : ℝ → ℝ → ∀ x, Fm.Ix x → Prop} :
    Formalism.MainNotions.S.OwnEv (Fm.raise y) P ↔ Formalism.MainNotions.S.OwnEv Fm P := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Formalism.MainNotions.S.OwnEv; try unfold Fm.raise; first | tauto | simp_all | grind | aesop)
