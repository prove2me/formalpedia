-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridScalarProof.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:21:03.74191+00:00
-- url     : https://prove2.me/submissions/1f766db7-ea0e-4768-b476-336251bf1cb1

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
namespace GlobalTheory.LeviCut.GridScalarProof
theorem _root_.solution (hS : StepScalar) {N K : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} {v : V} {φ : V →ₗ[ℚ] ℚ}
    (he : GlRel N e) {i j : ℕ} (hij : i < j) (hj : j < N) (hv : IsWt N e lam v) (hE : e i j v = 0)
    (hφ : ∀ x, φ (e j i x) = 0) (hl1 : lam j ≤ lam i) (hl2 : lam i ≤ lam j + K) {U : Module.End ℚ V}
    (hU : ∀ k : ℕ, 0 < k → U ((e j i ^ k) v) = 0) :
    φ (rootP (fun c d => adj (e c d)) K i j U v) * (((lam i - lam j + (j : ℤ) - (i : ℤ) : ℤ)) : ℚ) = φ (U v) := by
  have hi : i < N := by omega
  have h1 : e i j * e j i - e j i * e i j = e i i - e j j := by
    have := he i j j i hi hj hj hi
    rw [if_pos rfl, if_pos rfl] at this
    exact this
  have h2 : (e i i - e j j) * e j i - e j i * (e i i - e j j) = -(e j i + e j i) := by
    have a1 := he i i j i hi hi hj hi
    have a2 := he j j j i hj hj hj hi
    rw [if_neg hij.ne, if_pos rfl] at a1
    rw [if_pos rfl, if_neg hij.ne] at a2
    calc (e i i - e j j) * e j i - e j i * (e i i - e j j)
        = (e i i * e j i - e j i * e i i) - (e j j * e j i - e j i * e j j) := by noncomm_ring
      _ = -(e j i + e j i) := by rw [a1, a2]; abel
  have hn : (((lam i - lam j).toNat : ℕ) : ℤ) = lam i - lam j := Int.toNat_of_nonneg (by omega)
  have hnq : (((lam i - lam j).toNat : ℕ) : ℚ) = ((lam i : ℚ) - (lam j : ℚ)) := by
    have : (((lam i - lam j).toNat : ℕ) : ℚ) = ((((lam i - lam j).toNat : ℕ) : ℤ) : ℚ) := by norm_cast
    rw [this, hn]; push_cast; ring
  have hH : (e i i - e j j) v = (((lam i - lam j).toNat : ℕ) : ℚ) • v := by
    rw [LinearMap.sub_apply, hv i hi, hv j hj, ← sub_smul, hnq]
  have hK : (lam i - lam j).toNat ≤ K := by omega
  have key := hS V (e i j) (e j i) (e i i - e j j) U v φ (lam i - lam j).toNat K (j - i - 1) h1 h2 hE hH hK hφ hU
  have hc : (((lam i - lam j).toNat : ℕ) : ℚ) + ((j - i - 1 : ℕ) : ℚ) + 1 =
      (((lam i - lam j + (j : ℤ) - (i : ℤ) : ℤ)) : ℚ) := by
    have : ((((lam i - lam j).toNat : ℕ) : ℤ) + ((j - i - 1 : ℕ) : ℤ) + 1 : ℤ) = lam i - lam j + (j : ℤ) - (i : ℤ) := by
      omega
    exact_mod_cast this
  rw [← hc]
  exact key
end GlobalTheory.LeviCut.GridScalarProof
