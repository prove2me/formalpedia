-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.residue_matrix_generic_corner_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:28:48.770799+00:00
-- url     : https://prove2.me/submissions/d864f9e5-83bb-4d54-a97d-ede3d645d10c

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_46.hex_62.Thm_Formalism_MainNotions_G_CountingStatementReduction_evaluation_generic_corner_entry
import Theorems.hex_94.hex_db.Thm_Formalism_MainNotions_G_CountingStatementReduction_resMat_eq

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
theorem _root_.solution (O : Type) [CommRing O] (r : ℕ)
    (hM : IsUnit (aeval (fun x : Fin (r + 1 + 1) × Fin (r + 1 + 1) => resMat O r x.1 x.2) (genMat O (r + 1 + 1)).det)) :
    evalG (R := O) (resMat O r) hM (g0r O (r + 1)) = X (Fin.last r) := by
  rw [evaluation_generic_corner_entry, ← Fin.succ_last, resMat_eq, blk_0s]
end Formalism.MainNotions.G.CountingStatementReduction
