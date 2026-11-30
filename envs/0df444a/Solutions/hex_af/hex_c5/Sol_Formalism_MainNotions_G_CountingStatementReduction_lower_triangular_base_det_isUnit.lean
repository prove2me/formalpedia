-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.lower_triangular_base_det_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:23:59.72858+00:00
-- url     : https://prove2.me/submissions/55c99ab1-4ae6-4fb4-a056-82fa72f87692

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_24.hex_47.Thm_Formalism_MainNotions_G_CountingStatementReduction_uB_det
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable (O : Type) [CommRing O] [IsDomain O] (n : ℕ)

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution : IsUnit (B0 O n).det := by
  have h : (B0 O n).det = algebraMap (MvPolynomial (UV n) O) (UA O n) (uB O n).det := (RingHom.map_det _ _).symm
  rw [h, uB_det]
  exact unit_of_dvd O n _ (Dvd.intro _ (uS_eq O n).symm)
end Formalism.MainNotions.G.CountingStatementReduction
