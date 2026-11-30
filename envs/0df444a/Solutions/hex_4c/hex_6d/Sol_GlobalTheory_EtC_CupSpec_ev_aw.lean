-- Prove2me | solution 1 for GlobalTheory.EtC.CupSpec.ev_aw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:46.548133+00:00
-- url     : https://prove2.me/submissions/e9f4c358-60f4-4b7c-a651-e7770519e1b4

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
import Theorems.hex_ca.hex_12.Thm_GlobalTheory_EtC_CupSpec_cl_eq
import Theorems.hex_b9.hex_f0.Thm_GlobalTheory_EtC_CupSpec_pv_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
variable {E : Spc} {U : Scheme.{0}}
variable {I J K : Cx R} (μ : Pair I J K) {n m : ℤ}
namespace GlobalTheory.EtC.CupSpec
theorem _root_.solution {k : ℤ} {hk : n + m = k} {a : Cochain ((chains R).obj E) I n} {b : Cochain ((chains R).obj E) J m}
    {c : Cochain ((chains R).obj E) K k} (hc : μ.IsAW hk a b c) (N : ℕ) (w : ℤ) (h : -(N : ℤ) + k = w) (x : Sx E N U) :
    ev c N w h U x = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal N, sg (m * q.1) • pv μ a b w q.1 q.2 (cl x 0 q.1) (cl x q.1 q.2) := by
  rw [hc N w h U x, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pv_eq μ a b w _ _ _ _ _ _ rfl rfl (by omega), cl_eq x 0 p (by omega), cl_eq x p (N - p) (by omega)]
  rfl
end GlobalTheory.EtC.CupSpec
