-- Prove2me | solution 1 for GlobalTheory.FockGauss.DegLt.X_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:23:29.73932+00:00
-- url     : https://prove2.me/submissions/e91053bc-23a2-40b0-9087-70ec0aecc347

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
namespace GlobalTheory.FockGauss
namespace DegLt
theorem _root_.solution {k : ℕ} {f : MvPolynomial σ ℂ} (h : DegLt k f) (l : σ) : DegLt (k + 1) (X l * f) :=
  fun α hα => by
    rw [coeff_X_mul']
    split_ifs with hl
    · refine h _ ?_
      have e : α - Finsupp.single l 1 + Finsupp.single l 1 = α :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hl)))
      have := congrArg Finsupp.degree e
      rw [map_add, Finsupp.degree_single] at this
      omega
    · rfl
end DegLt
end GlobalTheory.FockGauss
