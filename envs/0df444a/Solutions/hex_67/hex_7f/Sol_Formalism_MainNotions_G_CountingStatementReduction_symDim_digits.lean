-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.symDim_digits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:41:39.196556+00:00
-- url     : https://prove2.me/submissions/9939ff5b-c8ea-49f8-b2ee-f6cba2258d09

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_16.hex_99.Thm_Formalism_MainNotions_G_CountingStatementReduction_card_Ev_digits
import Theorems.hex_8f.hex_09.Thm_Formalism_MainNotions_G_CountingStatementReduction_symDim_eq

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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
open Classical
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (r a P : ℕ) (hP : 0 < P) :
    ∑ ρ ∈ Fintype.piFinset (fun _ : Fin (r + 1) => range P),
      (if (∑ c, ρ c ≤ a ∧ P ∣ a - ∑ c, ρ c) then Formalism.MainNotions.ColumnSystems.symDim (r + 1) (((a - ∑ c, ρ c) / P : ℕ) : ℤ) else 0) =
      Formalism.MainNotions.ColumnSystems.symDim (r + 1) (a : ℤ) := by
  rw [symDim_eq, card_Ev_digits (r + 1) a P hP]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  split_ifs
  · exact symDim_eq r _
  · rfl
end Formalism.MainNotions.G.CountingStatementReduction
