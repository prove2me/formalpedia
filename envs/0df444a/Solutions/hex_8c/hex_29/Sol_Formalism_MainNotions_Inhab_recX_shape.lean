-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.recX_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:50:03.964706+00:00
-- url     : https://prove2.me/submissions/e1cbdacb-5816-4c85-b914-d982aa12718d

import Definitions.hex_26.hex_5f.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraMods
import Definitions.hex_41.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TiesGen
import Definitions.hex_f9.hex_6f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_DivXExample
import Definitions.hex_2e.hex_8e.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraRec
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_33.hex_13.Thm_Formalism_MainNotions_Inhab_LevGapD_shape0
import Theorems.hex_6b.hex_75.Thm_Formalism_MainNotions_Inhab_Shape0_withGatB
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}
variable (D1 : D7) (W : TwGap D1) (large₂ : LevGapD D1) (h0 : ∀ u, Module.finrank ℂ (D1.mem u).A.Mu0 = 0)
  (rOf : D1.what₂.Word → ℕ → ℕ) (eOf : ℕ → ℕ) (B : D1.what₂.Word → ℕ → Set (G.HH D1))
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (S : Shape0 D1) (hV : ∀ i j b k Q ψ, Subsingleton (W.nexp.MtV i j b k Q ψ))
    (hF : ∀ i j b, Subsingleton (W.nexp.Fm i j b)) : Shape (recX D1 W large₂ h0 rOf eOf B) :=
  Shape0.withGatB (D := (large₂.withTw W).recS) h0 rOf eOf B ((large₂.withTw W).shape0 (S.withTw W hV hF))
end Formalism.MainNotions.Inhab
