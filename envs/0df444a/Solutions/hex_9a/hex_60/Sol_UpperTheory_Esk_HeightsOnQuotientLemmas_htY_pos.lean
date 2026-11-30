-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.htY_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:39:56.620215+00:00
-- url     : https://prove2.me/submissions/530ccf34-66dc-4978-bb27-91896552f018

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
import Theorems.hex_42.hex_8e.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_lin_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution (hA : D.Ax) (s : Fin 2 → F) (hs : s ≠ 0) (y : D.Y) : 0 < D.HtY s y :=
  mul_pos (Finset.prod_pos fun v _ => div_pos (abs_pos.2 (y.2 v).2)
    (pow_pos (norm_pos_iff.2 (lin_ne D s hs v (y.2 v))) 2)) (hA.pos s hs _)
end UpperTheory.Esk.HeightsOnQuotientLemmas
