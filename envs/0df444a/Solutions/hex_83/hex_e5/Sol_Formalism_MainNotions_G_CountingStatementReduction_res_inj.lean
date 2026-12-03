-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.res_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:45:39.444134+00:00
-- url     : https://prove2.me/submissions/599241c7-1acf-4df2-8c37-ac6d2297f1a1

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_75.hex_c4.Thm_Formalism_MainNotions_G_CountingStatementReduction_CA_inj
import Theorems.hex_58.hex_11.Thm_Formalism_MainNotions_G_CountingStatementReduction_cellFormula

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
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] (r : ℕ) (c : ℤ) (ka : Fin (r + 1) → ℤ)
    (hM : IsUnit (aeval (fun x : Fin (r + 1 + 1) × Fin (r + 1 + 1) => resMat O r x.1 x.2) (genMat O (r + 1 + 1)).det))
    (f : GLCoord O (r + 1 + 1)) (hf : f ∈ HB O (r + 1) c ka) (f' : GLCoord O (r + 1 + 1))
    (hf' : f' ∈ HB O (r + 1) c ka) (h : evalG (R := O) (resMat O r) hM f = evalG (R := O) (resMat O r) hM f') :
    f = f' := by
  apply CA_inj O (r + 1)
  have h1 := cellFormula O r hf hM
  have h2 := cellFormula O r hf' hM
  rw [h] at h1
  exact h1.trans h2.symm
end Formalism.MainNotions.G.CountingStatementReduction
