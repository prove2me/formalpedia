-- Prove2me | solution 2 for RelDecoding.eq_46
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:12:02.597124+00:00
-- url     : https://prove2.me/submissions/de35a66e-eb9b-4770-ad11-50a52594306f

import Mathlib
import Definitions.hex_11.hex_64.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_0a.hex_58.Def_RelDecoding_markedSpace
import Definitions.hex_30.hex_dd.Def_RelDecoding_relDist

set_option autoImplicit false

open LIDT.MIPStarRE.Quantum RelDecoding

private theorem alg_markedSpace_mono {nA : Type*} [Fintype nA] [DecidableEq nA]
    {s : ℕ} (a : Fin s → Matrix nA nA ℂ) {r t : ℕ} (hrt : r ≤ t) :
    markedSpace a r ≤ markedSpace a t := by
  apply Submodule.span_mono
  rintro x ⟨w, hw, hx⟩
  exact ⟨w, hw.trans hrt, hx⟩

theorem solution {nA nB : Type*} [Fintype nA] [DecidableEq nA]
    [Fintype nB] [DecidableEq nB] {s : ℕ}
    (a : Fin s → Matrix nA nA ℂ) (b : Fin s → Matrix nB nB ℂ)
    (π : genAlg a →⋆ₐ[ℂ] Matrix nB nB ℂ)
    (hπ : ∀ i, π (gen a i) = b i) (t : ℕ) :
    (∀ Y ∈ markedSpace a t,
      normalizedTrace (π Y) = normalizedTrace (Y : Matrix nA nA ℂ)) ↔
      (t : ℕ∞) < relDist a π := by
  constructor
  · intro h
    apply ENat.natCast_add_one_le_iff.mp
    unfold relDist
    refine le_sInf ?_
    rintro x ⟨k, ⟨Y, hY, hne⟩, rfl⟩
    have htk : t < k := by
      by_contra hnot
      have hkt : k ≤ t := Nat.le_of_not_gt hnot
      exact hne (h Y ((alg_markedSpace_mono a hkt) hY))
    exact_mod_cast Nat.succ_le_of_lt htk
  · intro h Y hY
    by_contra hne
    have hle : relDist a π ≤ (t : ℕ∞) := by
      apply sInf_le
      exact ⟨t, ⟨Y, hY, hne⟩, rfl⟩
    exact (not_le_of_gt h) hle
