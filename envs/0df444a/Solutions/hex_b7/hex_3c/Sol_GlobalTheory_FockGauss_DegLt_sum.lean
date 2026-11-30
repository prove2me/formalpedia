-- Prove2me | solution 1 for GlobalTheory.FockGauss.DegLt.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:58:34.558155+00:00
-- url     : https://prove2.me/submissions/5b3b8897-587b-4995-93ff-187324ea8865

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_14.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockExistsUniqueGaussianVector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc Matrix MvPolynomial Filter Topology
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.FockGauss
variable {σ : Type} [DecidableEq σ] (F : Fock σ)
omit [DecidableEq σ]
namespace GlobalTheory.FockGauss
namespace DegLt
theorem _root_.solution {k : ℕ} {I : Type} [Fintype I] {f : I → MvPolynomial σ ℂ} (h : ∀ i, DegLt k (f i)) :
    DegLt k (∑ i, f i) :=
  fun α hα => by rw [coeff_sum]; exact Finset.sum_eq_zero fun i _ => h i α hα
end DegLt
end GlobalTheory.FockGauss
