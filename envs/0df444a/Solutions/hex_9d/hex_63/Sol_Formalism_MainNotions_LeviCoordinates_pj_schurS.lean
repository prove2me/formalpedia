-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.pj_schurS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:33:32.863986+00:00
-- url     : https://prove2.me/submissions/46fc77ba-c748-4657-9f39-0e2a31831792

import Definitions.hex_1d.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_LeftTranslateSet
import Definitions.hex_e3.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjTrInnerPure
import Definitions.hex_31.hex_c9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SchurRelationAddSecond
import Definitions.hex_f3.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjDensUpper
import Definitions.hex_d4.hex_39.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OperatorExistsOfUnitaryContinuous
import Theorems.hex_c3.hex_f8.Thm_Formalism_MainNotions_LeviCoordinates_pj_dens
import Theorems.hex_1c.hex_76.Thm_Formalism_MainNotions_LeviCoordinates_pj_fdegAll_pos
import Theorems.hex_45.hex_57.Thm_Formalism_MainNotions_LeviCoordinates_pj_schur_span
import Theorems.hex_31.hex_69.Thm_Formalism_MainNotions_LeviCoordinates_pj_tensRep
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h1 : adm1 D) (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) : SchurS X :=
  pj_dens (muInf X) X.σs (pj_tensRep X hX).2.2.1
    (fun x y => (continuous_const.inner ((pj_tensRep X hX).2.2.2 x)).aestronglyMeasurable)
    (Submodule.span ℂ (Set.range X.tens)) hX.2.1.2.2.1.2.2 (fdegAll X.I X.σ X.w) (pj_fdegAll_pos D h1 X hX)
    (pj_schur_span D h1 X hX)
end Formalism.MainNotions.LeviCoordinates
