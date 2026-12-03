-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.RES_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:31:44.321572+00:00
-- url     : https://prove2.me/submissions/645e0d60-a426-4b4e-b9f1-dc44d41f67d3

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_5d.hex_c7.Thm_Formalism_MainNotions_G_CountingStatementReduction_evalG_congr
import Theorems.hex_af.hex_5b.Thm_Formalism_MainNotions_G_CountingStatementReduction_evalG_map
import Theorems.hex_c8.hex_71.Thm_Formalism_MainNotions_G_CountingStatementReduction_resEv_resMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A]
variable {r : ℕ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (W : Fin (r + 1) → A) (Dm : Matrix (Fin (r + 1)) (Fin (r + 1)) A)
    (hD : IsUnit (aeval (fun x : Fin (r + 1) × Fin (r + 1) => Dm x.1 x.2) (genMat O (r + 1)).det))
    (hM : IsUnit (aeval (fun x : Fin (r + 1 + 1) × Fin (r + 1 + 1) => resMat O r x.1 x.2) (genMat O (r + 1 + 1)).det))
    (h : IsUnit (aeval (fun x : Fin (r + 1 + 1) × Fin (r + 1 + 1) => blk W Dm x.1 x.2) (genMat O (r + 1 + 1)).det))
    (f : GLCoord O (r + 1 + 1)) :
    resEv W Dm hD (evalG (R := O) (resMat O r) hM f) = evalG (R := O) (blk W Dm) h f := by
  rw [evalG_map (resEv W Dm hD) _ hM (by rw [resEv_resMat]; exact h)]
  exact evalG_congr (resEv_resMat W Dm hD) _ _ f
end Formalism.MainNotions.G.CountingStatementReduction
