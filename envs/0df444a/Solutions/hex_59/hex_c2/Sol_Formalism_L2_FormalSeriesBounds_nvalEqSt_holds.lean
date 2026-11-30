-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.nvalEqSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T17:11:45.853047+00:00
-- url     : https://prove2.me/submissions/80adddc3-edf1-410d-a994-2af071e86393

import Definitions.hex_62.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieDesc
import Definitions.hex_05.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePEmbIntSt
import Definitions.hex_1c.hex_9d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePNvalEqSt
import Theorems.hex_64.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_vV_algebraMap_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.Pj
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : NvalEqSt := by
  intro T C _ V ι hι x
  unfold nval eOf
  have hl : 0 ≤ vV T.V ((V.l : ℕ) : T.Fr) := by
    have h := vV_algebraMap_nonneg T ((V.l : ℕ) : T.V)
    rwa [map_natCast] at h
  by_cases hx : x = 0
  · subst hx
    rw [if_pos rfl, map_zero, AddValuation.map_zero]
    rfl
  · rw [if_neg hx, hι x hx]
    have he : ((vV T.V ((V.l : ℕ) : T.Fr)).toNat : ℝ) = (vV T.V ((V.l : ℕ) : T.Fr) : ℝ) := by
      first
        | exact_mod_cast Int.toNat_of_nonneg hl
        | rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hl]
    rw [he]
    rfl
end Formalism.L2.FormalSeriesBounds
