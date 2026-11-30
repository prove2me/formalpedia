-- Prove2me | solution 1 for GlobalTheory.SepReal.UnitaryMatrixFamily.rep_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:23:44.40841+00:00
-- url     : https://prove2.me/submissions/231b5d59-dfb4-4720-98fc-ebb65b43c83a

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefficientProjection
import Theorems.hex_e3.hex_92.Thm_GlobalTheory_SepReal_UnitaryMatrixFamily_umat_mem
import Theorems.hex_7c.hex_f4.Thm_GlobalTheory_SepReal_UnitaryMatrixFamily_continuous_umat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
noncomputable section
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.UnitaryMatrixFamily
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.SepReal.UnitaryMatrixFamily
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (x : H) : Continuous fun h : UJ ε => σ (umat h) x :=
  (hσ.2.2 x).comp_continuous continuous_umat umat_mem
end GlobalTheory.SepReal.UnitaryMatrixFamily
