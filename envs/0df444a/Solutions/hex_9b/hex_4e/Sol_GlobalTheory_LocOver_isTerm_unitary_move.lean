-- Prove2me | solution 1 for GlobalTheory.LocOver.isTerm_unitary_move
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:57:56.689275+00:00
-- url     : https://prove2.me/submissions/29e0cc57-1e24-4807-99df-6bce7be7f490

import Mathlib
import Definitions.hex_9f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTermLocalTermMoveOfIsometry
import Definitions.hex_7f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTermUnitaryMoveLocalTerm
import Theorems.hex_b3.hex_55.Thm_GlobalTheory_LocOver_MoveTerm_isTerm_move
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
open GlobalTheory GlobalTheory.LocOver
theorem solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Model F E) {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
    (r : ℕ) (g : V ≃ₗ[E] V) (t : Term V M r) (hg : IsUnitary H g) (ht : H.IsTerm t) :
    H.IsTerm (GlobalTheory.LocOver.move g t) := by
  exact GlobalTheory.LocOver.MoveTerm.isTerm_move H g t hg ht
