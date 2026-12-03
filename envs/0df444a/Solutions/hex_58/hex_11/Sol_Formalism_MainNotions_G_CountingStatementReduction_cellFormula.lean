-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.cellFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:07:44.013599+00:00
-- url     : https://prove2.me/submissions/ca55542f-fbb0-456f-8865-b8436ec37768

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_5c.hex_bd.Thm_Formalism_MainNotions_G_CountingStatementReduction_RES_eval
import Theorems.hex_08.hex_9f.Thm_Formalism_MainNotions_G_CountingStatementReduction_bigcell
import Theorems.hex_e0.hex_ff.Thm_Formalism_MainNotions_G_CountingStatementReduction_evalG_genA
import Theorems.hex_e0.hex_2c.Thm_Formalism_MainNotions_G_CountingStatementReduction_cblk_unit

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
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] (r : ℕ) {c : ℤ} {ka : Fin (r + 1) → ℤ}
    {f : GLCoord O (r + 1 + 1)} (hf : f ∈ HB O (r + 1) c ka)
    (hM : IsUnit (aeval (fun x : Fin (r + 1 + 1) × Fin (r + 1 + 1) => resMat O r x.1 x.2) (genMat O (r + 1 + 1)).det)) :
    iotaA O (r + 1) f = ((gam O (r + 1) ^ c : (CA O (r + 1))ˣ) : CA O (r + 1)) *
      resEv (cW O (r + 1)) (cD O (r + 1)) (cD_unit O (r + 1)) (evalG (R := O) (resMat O r) hM f) := by
  rw [RES_eval _ _ _ hM (cblk_unit O (r + 1)), ← evalG_genA]
  exact bigcell hf (genA O (r + 1)) (gam O (r + 1)) (genA_00 O (r + 1)) _ _
end Formalism.MainNotions.G.CountingStatementReduction
