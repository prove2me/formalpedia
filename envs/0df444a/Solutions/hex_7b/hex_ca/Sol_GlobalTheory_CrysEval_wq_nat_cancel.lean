-- Prove2me | solution 1 for GlobalTheory.CrysEval.wq_nat_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:28:32.586408+00:00
-- url     : https://prove2.me/submissions/a47d39cb-3139-4933-817e-7e8b9ab783ca

import Mathlib
import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_77.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicValNatFactorialBound
import Definitions.hex_b4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomExtDense
import Theorems.hex_34.hex_29.Thm_GlobalTheory_CrysEval_charZero_K
import Theorems.hex_6c.hex_4c.Thm_GlobalTheory_CrysEval_embK_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysEval
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [NormedField K] [Algebra O K] (t : Wq l a →ₐ[ℤ_[l]] O)
include t
namespace GlobalTheory.CrysEval
theorem _root_.solution [NormedAlgebra ℚ_[l] K] {n : ℕ} (hn : n ≠ 0) {x : Wq l a}
    (h : (n : Wq l a) * x = 0) : x = 0 := by
  have := charZero_K (l := l) (K := K)
  refine embK_injective (K := K) t 0 ?_
  have h1 := congrArg (embK K t 0) h
  rw [map_mul, map_natCast, map_zero] at h1
  rw [map_zero]
  exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hn)
end GlobalTheory.CrysEval
