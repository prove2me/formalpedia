-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.geQ_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T00:59:30.13172+00:00
-- url     : https://prove2.me/submissions/838da0b6-2cc3-4143-944c-62fc022eb8a4

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_10.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ValLeOfVK
import Definitions.hex_e0.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRLinDual
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Theorems.hex_e9.hex_25.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_add
import Theorems.hex_07.hex_46.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_neg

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
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (x y : KK O) {t : ℝ} (hx : geQ (vK p x) t) (hy : geQ (vK p y) t) : geQ (vK p (x - y)) t := by
  rw [sub_eq_add_neg]; exact geQ_add _ _ hx (geQ_neg _ hy)
end Formalism.MainNotions.Proposition5Numerics
