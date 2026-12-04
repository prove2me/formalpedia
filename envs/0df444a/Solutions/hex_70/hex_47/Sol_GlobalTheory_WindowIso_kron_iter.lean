-- Prove2me | solution 1 for GlobalTheory.WindowIso.kron_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:37.252737+00:00
-- url     : https://prove2.me/submissions/2bd7ada9-c318-4627-9d92-271075d54e0d

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ef.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrobeniusSemilinearEquationExistsUniqueStatement
import Definitions.hex_e1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoWindowsOfMatrixCongrModTau
import Theorems.hex_7d.hex_93.Thm_GlobalTheory_WindowIso_iter_mat
import Theorems.hex_64.hex_5d.Thm_GlobalTheory_WindowIso_kron_mulVec
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.WindowIso
variable {B : Type} [CommRing B] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.WindowIso
theorem _root_.solution (σ : B →+* B) (M N : Matrix ι ι B) (n : ℕ) (v : ι × ι → B) (x : ι × ι) :
    (fun w : ι × ι → B => (kron M N).mulVec fun j => σ (w j))^[n] v x =
      (lft σ M n * (Matrix.of fun j m => v (j, m)).map σ^[n] * rgt σ N n) x.1 x.2 := by
  rw [← iter_mat]
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have : (fun w : ι × ι → B => (kron M N).mulVec fun j => σ (w j))^[n] v =
        fun y => ((fun Y : Matrix ι ι B => M * Y.map σ * N)^[n] (Matrix.of fun j m => v (j, m))) y.1 y.2 :=
      funext ih
    rw [this, kron_mulVec]
end GlobalTheory.WindowIso
