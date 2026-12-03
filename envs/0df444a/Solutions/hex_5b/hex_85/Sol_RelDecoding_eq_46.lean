-- Prove2me | solution 1 for RelDecoding.eq_46
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:11:02.559804+00:00
-- url     : https://prove2.me/submissions/b141c934-71cf-43b2-923f-28e819ed67ba

import Definitions.hex_11.hex_64.Def_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_0a.hex_58.Def_RelDecoding_markedSpace
import Definitions.hex_30.hex_dd.Def_RelDecoding_relDist

set_option autoImplicit false
open RelDecoding LIDT.MIPStarRE.Quantum

private theorem markedSpace_mono {nA : Type*} [Fintype nA] [DecidableEq nA] {s : ℕ}
    (a : Fin s → Matrix nA nA ℂ) {d e : ℕ} (hde : d ≤ e) :
    markedSpace a d ≤ markedSpace a e := by
  apply Submodule.span_mono
  rintro x ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans hde, rfl⟩

theorem solution {nA nB : Type*} [Fintype nA] [DecidableEq nA] [Fintype nB] [DecidableEq nB]
    {s : ℕ} (a : Fin s → Matrix nA nA ℂ) (b : Fin s → Matrix nB nB ℂ)
    (π : genAlg a →⋆ₐ[ℂ] Matrix nB nB ℂ) (hπ : ∀ i, π (gen a i) = b i) (t : ℕ) :
    (∀ Y ∈ markedSpace a t, normalizedTrace (π Y) = normalizedTrace (Y : Matrix nA nA ℂ)) ↔
      (t : ℕ∞) < relDist a π := by
  constructor
  · intro ht
    unfold relDist
    apply lt_of_lt_of_le (show (t : ℕ∞) < ((t + 1 : ℕ) : ℕ∞) by exact_mod_cast Nat.lt_succ_self t)
    apply le_sInf
    rintro d ⟨k, hk, rfl⟩
    have htk : t < k := by
      by_contra h
      have hkt : k ≤ t := Nat.le_of_not_gt h
      rcases hk with ⟨Y, hY, hne⟩
      exact hne (ht Y (markedSpace_mono a hkt hY))
    exact_mod_cast Nat.succ_le_of_lt htk
  · intro h Y hY
    by_contra he
    have hle : relDist a π ≤ (t : ℕ∞) := sInf_le ⟨t, ⟨Y, hY, he⟩, rfl⟩
    exact not_le_of_gt h hle

#print axioms solution
