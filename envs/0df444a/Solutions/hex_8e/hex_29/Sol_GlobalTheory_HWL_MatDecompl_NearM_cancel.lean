-- Prove2me | solution 1 for GlobalTheory.HWL.MatDecompl.NearM.cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:43:11.701243+00:00
-- url     : https://prove2.me/submissions/5f279ece-3f90-48a1-9b8b-847dc1f3b709

import Mathlib
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete
import Theorems.hex_81.hex_20.Thm_GlobalTheory_Decompl_Near_cancel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.FrobDescent
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.MatDecompl
variable {E A R : Type} [CommRing E] [CommRing A] [CommRing R] {n : Type} [Fintype n]
  [DecidableEq n] {ι : A →+* R} {p : ℕ} {t : R}
omit [Fintype n] [DecidableEq n]
namespace GlobalTheory.HWL.MatDecompl
namespace NearM
theorem _root_.solution (ht : IsUnit t) {m k : ℕ} {X : Matrix n n R}
    (hX : NearM ι p t (k + m) (t ^ k • X)) : NearM ι p t m X := fun i j => (hX i j).cancel ht
end NearM
end GlobalTheory.HWL.MatDecompl
