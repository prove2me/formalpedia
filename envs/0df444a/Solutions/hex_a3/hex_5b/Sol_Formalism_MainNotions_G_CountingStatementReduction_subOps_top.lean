-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.subOps_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:48:19.100276+00:00
-- url     : https://prove2.me/submissions/630867cd-2895-4eed-81e0-a604ae3681c3

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_8d.hex_53.Thm_Formalism_MainNotions_G_CountingStatementReduction_weight_condition_from_integral_form
import Theorems.hex_fa.hex_4e.Thm_Formalism_MainNotions_G_GLWeightTheory_complete_reducibility_of_semisimple
import Theorems.hex_73.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_condition_from_integral_form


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
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K : Type} [Field K] [CharZero K] {N r n : ℕ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Lt : Letters (Fin N)) (S : Set (Fin N)) (φ : Fin n → Fin r)
    (hRep : IsGLRep (subOps K Lt S φ)) : (⨆ mu : Fin n → ℤ, isoSub (subOps K Lt S φ) mu) = ⊤ :=
  complete_reducibility_of_semisimple D (Formalism.MainNotions.G.GLWeightTheory.weight_condition_from_integral_form D) K _ n _ hRep
end Formalism.MainNotions.G.CountingStatementReduction
