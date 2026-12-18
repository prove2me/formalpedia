-- Prove2me | solution 1 for BPQMLDPC.coefficient_uniform_bounds
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:52:09.28675+00:00
-- url     : https://prove2.me/submissions/d26a6f1f-f466-4cd7-bbd1-37e11c19137e

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Theorems.hex_4f.hex_93.Thm_BPQMLDPC_lemma_25

open BPQMLDPC
open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

namespace CoefUnif

/-- A multiplication node maps a symmetric PSC to a symmetric PSC. -/
lemma symPSC_mul {q : ℕ} {ι : Type} [Fintype ι] (ψ : ZMod q → EuclideanSpace ℂ ι)
    (hψ : IsSymPSC ψ) (a : ZMod q) : IsSymPSC (mulState ψ a) := by
  refine ⟨fun u => hψ.1 _, fun i j => ?_⟩
  show gram ψ (a⁻¹ * i) (a⁻¹ * j) = gram ψ (a⁻¹ * 0) (a⁻¹ * (j - i))
  rw [hψ.2 (a⁻¹ * i) (a⁻¹ * j), mul_zero, mul_sub]

/-- A multiplication node maps `M_q` into `M_q`: multiply every heralded component. -/
lemma inMq_mul {q : ℕ} {ι : Type} [Fintype ι] (W : ZMod q → Matrix ι ι ℂ) (hW : InMq W)
    (a : ZMod q) : InMq (mulChan W a) := by
  obtain ⟨κ, X, hκ, hκd, hX, hXd, p, ψ, hmix, V, hV1, hV2, hV3⟩ := hW
  exact ⟨κ, X, hκ, hκd, hX, hXd, p, fun x => mulState (ψ x) a,
    ⟨hmix.1, fun x => symPSC_mul _ (hmix.2 x) a⟩, V, hV1, fun j => hV2 (a⁻¹ * j),
    fun j => hV3 (a⁻¹ * j)⟩

/-- A multiplication node by `a ≠ 0` does not change the channel fidelity. -/
lemma chanFid_mul {q : ℕ} [NeZero q] (hq : q.Prime) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ZMod q → Matrix ι ι ℂ) (a : ZMod q) (ha : a ≠ 0) : chanFid (mulChan W a) = chanFid W := by
  have := Fact.mk hq
  unfold chanFid mulChan
  congr 1
  let e : ZMod q ≃ ZMod q := Equiv.mulLeft₀ a⁻¹ (inv_ne_zero ha)
  have hinner : ∀ u : ZMod q, ∑ u' ∈ Finset.univ.erase u, rootFid (W (a⁻¹ * u)) (W (a⁻¹ * u')) =
      ∑ v' ∈ Finset.univ.erase (a⁻¹ * u), rootFid (W (a⁻¹ * u)) (W v') := by
    intro u
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    congr 1
    exact Equiv.sum_comp e (fun v => rootFid (W (a⁻¹ * u)) (W v))
  rw [Finset.sum_congr rfl (fun u _ => hinner u)]
  exact Equiv.sum_comp e (fun v => ∑ v' ∈ Finset.univ.erase v, rootFid (W v) (W v'))

end CoefUnif

open CoefUnif

/-- arXiv:2609.05857v2, Lemma 25 with Lemma 16 (PDF pp. 10, 23): the d-fold node bounds hold
uniformly in the nonzero multiplication factors: for `W_i ∈ M_q` and `a_i ≠ 0`,
`F(⊛_i W_i^{(a_i)}) ≤ (q − 1)^{d−1} Π_i F(W_i)` and
`1 + (q − 1)F(⊞_i W_i^{(a_i)}) ≤ Π_i (1 + (q − 1)F(W_i))`. -/
theorem solution {q : ℕ} [NeZero q] (hq : q.Prime) (n : ℕ)
    {κ : Fin (n + 1) → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (W : (i : Fin (n + 1)) → ZMod q → Matrix (κ i) (κ i) ℂ) (hW : ∀ i, InMq (W i))
    (a : Fin (n + 1) → ZMod q) (ha : ∀ i, a i ≠ 0) :
    chanFid (bitFold fun i => mulChan (W i) (a i)) ≤ ((q : ℝ) - 1) ^ n * ∏ i, chanFid (W i) ∧
      1 + ((q : ℝ) - 1) * chanFid (checkFold n fun i => mulChan (W i) (a i)) ≤
        ∏ i, (1 + ((q : ℝ) - 1) * chanFid (W i)) := by
  have hW' : ∀ i, InMq (mulChan (W i) (a i)) := fun i => inMq_mul _ (hW i) _
  obtain ⟨h1, h2⟩ := lemma_25 hq n (fun i => mulChan (W i) (a i)) hW'
  have hF : ∀ i, chanFid (mulChan (W i) (a i)) = chanFid (W i) :=
    fun i => chanFid_mul hq _ _ (ha i)
  simp only [hF] at h1 h2
  exact ⟨h1, h2⟩
