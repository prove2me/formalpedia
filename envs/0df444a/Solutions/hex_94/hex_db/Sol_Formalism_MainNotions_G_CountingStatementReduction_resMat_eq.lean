-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.resMat_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T09:29:52.777641+00:00
-- url     : https://prove2.me/submissions/f85ac0b5-87ef-4ce9-9858-6597b5255571

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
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

set_option maxHeartbeats 400000 in
theorem solution (O : Type) [CommRing O] (r : ℕ) :
    resMat O r = blk (fun j => (X j : MvPolynomial (Fin (r + 1)) (GLCoord O (r + 1)))) (genD O r) := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [GLCoord, blk, genD, resMat]; done)
  | (simp [GLCoord, blk, genD, resMat] <;> ring)
  | (unfold GLCoord blk genD resMat <;> simp)
  | (simp only [GLCoord, blk, genD, resMat] <;> rfl)
