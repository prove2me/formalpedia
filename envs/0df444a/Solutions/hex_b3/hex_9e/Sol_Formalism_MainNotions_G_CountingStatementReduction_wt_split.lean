-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.wt_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:34:59.421202+00:00
-- url     : https://prove2.me/submissions/0b14aac2-11b6-4ca3-ab9b-6377ee6ac8a0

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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {n : ℕ} {E : GLOps n K V} (hE : IsGLRep E) (la : Fin n → ℤ) (x : V) :
    ∃ a ∈ weightSp E la, ∃ b ∈ ⨆ (ν : Fin n → ℤ) (_ : ν ≠ la), weightSp E ν, a + b = x := by
  have : x ∈ weightSp E la ⊔ ⨆ (ν : Fin n → ℤ) (_ : ν ≠ la), weightSp E ν := by
    rw [(wt_isCompl hE la).sup_eq_top]; trivial
  exact Submodule.mem_sup.1 this
end Formalism.MainNotions.G.CountingStatementReduction
