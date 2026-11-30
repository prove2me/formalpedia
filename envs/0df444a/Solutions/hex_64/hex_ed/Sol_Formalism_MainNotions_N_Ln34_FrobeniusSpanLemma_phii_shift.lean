-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma.phii_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:46:43.006311+00:00
-- url     : https://prove2.me/submissions/332e6133-8cbf-4d65-a23f-ebd7a8bb97eb

import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_20.hex_88.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PhibOLComplete
import Theorems.hex_fb.hex_2c.Thm_Formalism_MainNotions_N_Ln34_FrobeniusSpanLemma_phib_C
import Theorems.hex_9d.hex_48.Thm_Formalism_MainNotions_LiftingTheory_phib_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.LiftingTheory
variable {O : Type} [CommRing O]
namespace Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
theorem _root_.solution (φ : PowerSeries O →ₐ[O] PowerSeries O) (f : PowerSeries O) :
    φ f = PowerSeries.C (PowerSeries.constantCoeff f) +
      φ PowerSeries.X * φ (PowerSeries.mk fun j => PowerSeries.coeff (j + 1) f) := by
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const f]
  rw [map_add, map_mul, phib_C]
  ring
end Formalism.MainNotions.N.Ln34.FrobeniusSpanLemma
