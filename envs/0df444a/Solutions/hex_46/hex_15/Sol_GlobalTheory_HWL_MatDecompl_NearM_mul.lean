-- Prove2me | solution 1 for GlobalTheory.HWL.MatDecompl.NearM.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:47:52.290626+00:00
-- url     : https://prove2.me/submissions/804ee90f-9734-434f-9a40-23e3239baf4a

import Mathlib
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_d4.hex_f6.Thm_GlobalTheory_Decompl_Near_mul
import Theorems.hex_4c.hex_1c.Thm_GlobalTheory_Decompl_Near_sum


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
omit [DecidableEq n]
namespace GlobalTheory.HWL.MatDecompl
namespace NearM
theorem _root_.solution {m k : ℕ} {X Y : Matrix n n R} (hX : NearM ι p t m X) (hY : NearM ι p t k Y) :
    NearM ι p t (m + k) (X * Y) := fun i j => by
  rw [Matrix.mul_apply]; exact Near.sum _ fun k _ => (hX i k).mul (hY k j)
end NearM
end GlobalTheory.HWL.MatDecompl
