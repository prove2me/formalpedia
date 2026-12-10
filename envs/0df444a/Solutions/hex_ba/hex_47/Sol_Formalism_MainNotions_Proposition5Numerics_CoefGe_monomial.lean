-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.CoefGe.monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:46:44.226977+00:00
-- url     : https://prove2.me/submissions/7653fbea-d3a9-4830-bc6d-8d56ddcc7688

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_10.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ValLeOfVK
import Definitions.hex_e0.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRLinDual
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Theorems.hex_1a.hex_4f.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {σ τ : Type}
namespace Formalism.MainNotions.Proposition5Numerics
namespace CoefGe
theorem _root_.solution (mo : σ →₀ ℕ) {c : KK O} {t : ℝ} (hc : geQ (vK p c) t) :
    CoefGe p (MvPolynomial.monomial mo c) t := by
  intro mo'
  rw [coeff_monomial]
  split_ifs
  · exact hc
  · exact geQ_zero t
end CoefGe
end Formalism.MainNotions.Proposition5Numerics
