-- Prove2me | solution 1 for Formalism.IndefR.Cx.CxData.heckeC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:35:15.499862+00:00
-- url     : https://prove2.me/submissions/4408e89f-429a-4f10-a9fd-356a5abda0a3

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_PairingConditionOfInverseMatrixIdentity
import Definitions.hex_39.hex_dc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxHecke

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
  (cf : ConvFace Bs)
variable {X cr b cf}
namespace Formalism.IndefR.Cx.CxData
theorem _root_.solution (h2 : X.H2 cr true) (H : X.HeckeRowsC cr true cf) : Nonempty (HeckeRows cf (X.data cr true)) := ⟨heckeRows_of h2 H⟩
end Formalism.IndefR.Cx.CxData
