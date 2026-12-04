-- Prove2me | solution 1 for Formalism.IndefR.Cx.CxData.cutDims
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:24:30.74331+00:00
-- url     : https://prove2.me/submissions/b7cfec31-8011-4b06-bbf5-ae5646b187ca

import Mathlib
import Definitions.hex_92.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsOrth
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_ea.hex_29.Def_Formalism_LocalToGlobal_IndefiniteReal_FinrankISupLeSum
import Theorems.hex_76.hex_95.Thm_Formalism_IndefR_Cx_CxData_finrank_Ep
import Theorems.hex_99.hex_de.Thm_Formalism_IndefR_Cx_CxData_finrank_WpK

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
namespace Formalism.IndefR.Cx.CxData
theorem _root_.solution : X.CutDims cr b := by
  intro hW hp hk he hT h2 _ h3 h5 hr h3w hE hPW hD j p
  show finrank K (X.WpK b j p) = finrank K (X.Ep cr b p)
  rw [X.finrank_WpK cr b hp hk he hT h5 hr h3w hPW j p, hD j p, X.finrank_Ep cr b hW h2 h3 hE p]
end Formalism.IndefR.Cx.CxData
