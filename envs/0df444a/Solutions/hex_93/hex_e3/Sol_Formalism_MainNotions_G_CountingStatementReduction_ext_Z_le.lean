-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.ext_Z_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:07:51.138315+00:00
-- url     : https://prove2.me/submissions/8d6718d8-5a0e-4cdc-bead-788abaf0b430

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_8f.hex_3c.Thm_Formalism_MainNotions_G_CountingStatementReduction_ext_word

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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {E : GLOps n K V} (hE : IsGLRep E) (mu : Fin n → ℤ) :
    hwvLoweringSpan E mu ≤ (weightSp E mu ⊓ hwK E) ⊔ (lowIm E ⊓ ⨆ (ν : Fin n → ℤ) (_ : ν ≠ mu), weightSp E ν) := by
  unfold hwvLoweringSpan
  rw [Submodule.span_le]
  rintro x ⟨u, hu, w, hw, rfl⟩
  exact ext_word hE hw hu
end Formalism.MainNotions.G.CountingStatementReduction
