-- Prove2me | solution 1 for AgnosticTNS.Aux.PAD.tns_padding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:56:38.739948+00:00
-- url     : https://prove2.me/submissions/41a8b6da-720a-4ecf-ae45-ee8744189abd

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi

open AgnosticTNS

namespace AgnosticTNS.Aux.PADpf

theorem tnState_pad {n d : ℕ} (G : SimpleGraph (Fin n)) (w w' : G.edgeSet → ℕ)
    (h : ∀ e, w e ≤ w' e)
    (φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
      Fin (w ⟨e.1, G.incidenceSet_subset v e.2⟩)) → ℂ) :
    ∃ φ', tnState G w φ = tnState G w' φ' := by
  classical
  let φ' : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
      Fin (w' ⟨e.1, G.incidenceSet_subset v e.2⟩)) → ℂ := fun v i k =>
    if hk : ∀ e : G.incidenceSet v, (k e).val < w ⟨e.1, G.incidenceSet_subset v e.2⟩ then
      φ v i (fun e => ⟨(k e).val, hk e⟩) else 0
  refine ⟨φ', ?_⟩
  funext i
  unfold tnState
  let emb : ((e : G.edgeSet) → Fin (w e)) → ((e : G.edgeSet) → Fin (w' e)) :=
    fun j e => Fin.castLE (h e) (j e)
  have hinj : Function.Injective emb := by
    intro j₁ j₂ hj
    funext e
    have := congrFun hj e
    exact Fin.castLE_injective (h e) this
  apply Fintype.sum_of_injective emb hinj
  · intro j' hj'
    have : ∃ e, w e ≤ (j' e).val := by
      by_contra hne
      push Not at hne
      exact hj' ⟨fun e => ⟨(j' e).val, hne e⟩, by funext e; rfl⟩
    obtain ⟨e, he⟩ := this
    obtain ⟨⟨a, b⟩, hab⟩ := e
    have hmem : s(a, b) ∈ G.incidenceSet a := ⟨hab, Sym2.mem_mk_left a b⟩
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp only [φ']
    rw [dif_neg]
    push Not
    exact ⟨⟨s(a, b), hmem⟩, he⟩
  · intro j
    apply Finset.prod_congr rfl
    intro v _
    simp only [φ', emb]
    rw [dif_pos (fun e => by simp)]
    rfl

end AgnosticTNS.Aux.PADpf

open AgnosticTNS AgnosticTNS.Aux.PADpf in
theorem solution {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) (w w' : G.edgeSet → ℕ) (χ χ' : ℕ) :
    ((∀ e, w e ≤ w' e) → TNS d G w ⊆ TNS d G w') ∧
    ((∀ e, w e ≤ χ) → TNS d G w ⊆ TNSchi d G χ) ∧
    (χ ≤ χ' → TNSchi d G χ ⊆ TNSchi d G χ') := by
  refine ⟨?_, ?_, ?_⟩
  · intro h ψ ⟨⟨φ, hφ⟩, hn⟩
    obtain ⟨φ', h'⟩ := tnState_pad G w w' h φ
    exact ⟨⟨φ', hφ.trans h'⟩, hn⟩
  · intro h ψ hψ
    by_cases hz : ∃ e, w e = 0
    · exfalso
      obtain ⟨⟨φ, hφ⟩, hn⟩ := hψ
      obtain ⟨e, he⟩ := hz
      have hempty : IsEmpty ((e : G.edgeSet) → Fin (w e)) :=
        ⟨fun j => by have := (j e).2; omega⟩
      have h0 : ψ = 0 := by
        rw [hφ]; funext i; unfold tnState; simp
      rw [h0] at hn
      simp at hn
    · push Not at hz
      exact Set.mem_iUnion₂.2 ⟨w, fun e => ⟨Nat.one_le_iff_ne_zero.2 (hz e), h e⟩, hψ⟩
  · intro h ψ hψ
    obtain ⟨w₀, hw₀, hψ⟩ := Set.mem_iUnion₂.1 hψ
    exact Set.mem_iUnion₂.2 ⟨w₀, fun e => ⟨(hw₀ e).1, le_trans (hw₀ e).2 h⟩, hψ⟩
