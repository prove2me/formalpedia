-- Prove2me | solution 1 for HKOT23.FiniteSampler.padded_gate_alphabet
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:20:03.288298+00:00
-- url     : https://prove2.me/submissions/e0dab8c7-960d-471e-b7c3-c0a57721001b

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

set_option autoImplicit false
set_option linter.all false

open QAlgorithms

theorem solution (J : Type*) [Fintype J] [Nonempty J] (inv : Equiv.Perm J) :
    ∃ (h : ℕ) (emb : J ↪ Qubits h) (perm : Equiv.Perm (Qubits h)),
      2*Fintype.card J ≤ 2^h ∧ 2^h ≤ 4*Fintype.card J ∧
      (∀ j, perm (emb j) = emb (inv j)) ∧
      ∀ w, w ∉ Set.range emb → perm w=w := by
  let c := Fintype.card J
  let h := Nat.clog 2 (2*c)
  have hc : 0 < c := Fintype.card_pos
  have hn : 2*c ≤ 2^h := Nat.le_pow_clog (by decide) _
  have hn' : 2^h ≤ 4*c := by
    by_cases hz : h=0
    · simp [hz]
      omega
    · obtain ⟨k,hk⟩ : ∃ k, h=k+1 := ⟨h-1,by omega⟩
      have hk' : k < Nat.clog 2 (2*c) := by change k < h; omega
      have H := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hk'
      rw [hk,pow_succ]
      omega
  let e : J ⊕ Fin (2^h-c) ≃ Qubits h :=
    ((Fintype.equivFin J).sumCongr (Equiv.refl _)).trans
      (finSumFinEquiv.trans
        ((finCongr (show c+(2^h-c)=2^h by omega)).trans (bitsEquivFin h).symm))
  let emb : J ↪ Qubits h := Function.Embedding.inl.trans e.toEmbedding
  let perm : Equiv.Perm (Qubits h) := (e.symm.trans (inv.sumCongr (Equiv.refl _))).trans e
  refine ⟨h,emb,perm,hn,hn',?_,?_⟩
  · intro j
    change e ((inv.sumCongr (Equiv.refl (Fin (2^h-c)))) (e.symm (e (.inl j)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · intro w hw
    obtain ⟨a,rfl⟩ := e.surjective w
    rcases a with j | j
    · exact False.elim (hw ⟨j,rfl⟩)
    · change e ((inv.sumCongr (Equiv.refl (Fin (2^h-c)))) (e.symm (e (.inr j)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
