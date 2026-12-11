-- Prove2me | solution 1 for GlobalTheory.DatTransport.tr_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T21:00:11.887526+00:00
-- url     : https://prove2.me/submissions/93457cd4-495d-4dff-b09c-b8be3216ccc7

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFrames

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DatTransport
variable {D : D7} {X : Fields} (s : Seam D X)
namespace GlobalTheory.DatTransport
theorem _root_.solution {n : ℕ} : Function.Injective (fun (x : Sp X.E n) (i : Fin n) => s.iE (x i)) := by
  intro x y h
  funext i
  exact s.iE.injective (congrFun h i)
end GlobalTheory.DatTransport
