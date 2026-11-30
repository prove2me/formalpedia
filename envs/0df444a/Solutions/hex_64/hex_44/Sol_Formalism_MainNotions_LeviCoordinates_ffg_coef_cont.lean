-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.ffg_coef_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:17:58.533126+00:00
-- url     : https://prove2.me/submissions/9efdac07-9303-4af8-86da-becf555ba36f

import Definitions.hex_be.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfHasInfChar
import Definitions.hex_fc.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfgZeroOfInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable {n : ℕ} {ε : Fin n → Bool}
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) (v w : H) :
    Continuous (coefOn (ε := ε) σ v w) := by
  have hu : Continuous (fun g : Formalism.REAL.UJ ε => umat g) :=
    Units.continuous_val.comp continuous_subtype_val
  have hm : ∀ g : Formalism.REAL.UJ ε, umat g ∈ UJset ε := fun g => g.2
  exact continuous_const.inner ((hσ.2.2 v).comp_continuous hu hm)
end Formalism.MainNotions.LeviCoordinates
