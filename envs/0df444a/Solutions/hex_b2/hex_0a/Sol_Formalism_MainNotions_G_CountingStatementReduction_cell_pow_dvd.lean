-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.cell_pow_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:38:20.519304+00:00
-- url     : https://prove2.me/submissions/7adf905c-8b4b-4fda-b4dc-5617715dce65

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_f8.hex_df.Thm_Formalism_MainNotions_G_CountingStatementReduction_away_pow_dvd
import Theorems.hex_fb.hex_2b.Thm_Formalism_MainNotions_G_CountingStatementReduction_away_prime
import Theorems.hex_8d.hex_15.Thm_Formalism_MainNotions_G_CountingStatementReduction_not_dvd_det
import Theorems.hex_2b.hex_56.Thm_Formalism_MainNotions_G_CountingStatementReduction_not_dvd_corner_variable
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
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (q : MvPolynomial (Fin (n + 1) × Fin (n + 1)) O) (hq : Prime q)
    (hq1 : ¬ IsUnit (evOne O (n + 1) q)) (e : ℕ) (f : GLCoord O (n + 1))
    (h : algebraMap (GLCoord O (n + 1)) (CA O n) (algebraMap _ (GLCoord O (n + 1)) q) ^ e ∣
      algebraMap (GLCoord O (n + 1)) (CA O n) f) :
    algebraMap _ (GLCoord O (n + 1)) q ^ e ∣ f := by
  have hp : Prime (algebraMap (MvPolynomial (Fin (n + 1) × Fin (n + 1)) O) (GLCoord O (n + 1)) q) :=
    away_prime _ q hq (not_dvd_det O (n + 1) q hq1)
  refine away_pow_dvd (g00 O n) _ hp ?_ e f h
  intro hd
  have := away_pow_dvd _ q hq (not_dvd_det O (n + 1) q hq1) 1 (X (0, 0)) (by rw [pow_one]; exact hd)
  rw [pow_one] at this
  exact not_dvd_corner_variable O n q hq1 this
end Formalism.MainNotions.G.CountingStatementReduction
