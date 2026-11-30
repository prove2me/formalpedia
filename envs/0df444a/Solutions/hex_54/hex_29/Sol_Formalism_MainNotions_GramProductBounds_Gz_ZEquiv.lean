-- Prove2me | solution 1 for Formalism.MainNotions.GramProductBounds.Gz_ZEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:55:40.050609+00:00
-- url     : https://prove2.me/submissions/8cf16065-5991-462f-ab58-77d6619920e4

import Definitions.hex_6a.hex_c0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_InertPrimesSquareNormOfGeneral
import Definitions.hex_ea.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductBounds
import Theorems.hex_9a.hex_12.Thm_Formalism_MainNotions_GramProductBounds_absDl_ZEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u u' : D.what₂.Word)
namespace Formalism.MainNotions.GramProductBounds
theorem _root_.solution {Z Z₂ : GramM D} (h : ZEquiv Z Z₂) (T T' : ℝ) (τ : D.what₂.Tau) :
    Cnt.Gz D T T' Z₂ τ = Cnt.Gz D T T' Z τ := by
  unfold Cnt.Gz
  rw [absDl_ZEquiv D h, absDl_ZEquiv D h]
end Formalism.MainNotions.GramProductBounds
