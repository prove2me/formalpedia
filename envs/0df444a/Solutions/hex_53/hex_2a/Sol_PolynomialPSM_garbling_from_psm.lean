-- Prove2me | solution 1 for PolynomialPSM.garbling_from_psm
-- status  : ACCEPTED   (prove)
-- author  : @Henry Yuen
-- created : 2026-12-10T20:32:40.926758+00:00
-- url     : https://prove2.me/submissions/92ffcdaa-9ba0-4bf2-93af-6513063255d2

import Definitions.hex_7c.hex_e0.Def_PolynomialPSM_Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

namespace PolynomialPSM

private theorem fiberCount_equiv {α β γ : Type} [Fintype α] (f : α → β) (e : β ≃ γ)
    (t : γ) : fiberCount (fun x => e (f x)) t = fiberCount f (e.symm t) := by
  classical
  unfold fiberCount
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact e.eq_symm_apply.symm

private abbrev reindex {ι κ : Type} (p : Protocol ι) (e : κ ≃ ι) : Protocol κ where
  seedBits := p.seedBits
  messageBits i := p.messageBits (e i)
  encode i := p.encode (e i)
  decode t := p.decode (Equiv.piCongrLeft (fun i => Bits (p.messageBits i)) e t)

private theorem reindex_spec {ι κ : Type} [Fintype ι] [Fintype κ] (p : Protocol ι)
    (e : κ ≃ ι) (f : (ι → Bool) → Bool) (hc : p.Correct f) (hp : p.Private f) :
    (reindex p e).Correct (fun x => f (x ∘ e.symm)) ∧
      (reindex p e).Private (fun x => f (x ∘ e.symm)) ∧
      (reindex p e).communication = p.communication := by
  let transport := Equiv.piCongrLeft (fun i => Bits (p.messageBits i)) e
  have htrans (x : κ → Bool) (r : Bits p.seedBits) :
      (reindex p e).transcript x r = transport.symm (p.transcript (x ∘ e.symm) r) := by
    funext i
    simp [Protocol.transcript, reindex, transport, Function.comp_def]
  refine ⟨?_, ?_, e.sum_comp p.messageBits⟩
  · intro x r
    change p.decode (transport ((reindex p e).transcript x r)) = f (x ∘ e.symm)
    rw [htrans x r, Equiv.apply_symm_apply]
    exact hc _ _
  · intro x y heq t
    rw [show (reindex p e).transcript x = _ from funext (htrans x),
      show (reindex p e).transcript y = _ from funext (htrans y)]
    simp only [fiberCount_equiv]
    exact hp _ _ heq _

/-- The description labels and one label per input bit are a reordering of one PSM transcript. -/
theorem polynomialGarbling_of_polynomialPSM : HasPolynomialPSM → HasPolynomialGarbling := by
  rintro ⟨C, degree, h⟩
  refine ⟨2 * C, degree, ?_⟩
  intro s n eval
  let e : Fin s ⊕ Fin n ≃ Fin (s + n) := finSumFinEquiv
  let f (z : Bits (s + n)) := eval (fun i => z (e (.inl i))) (fun i => z (e (.inr i)))
  obtain ⟨base, hc, hp, hcomm, hseed⟩ := h (s + n) f
  let p := reindex base e
  obtain ⟨correct, privateView, pcomm⟩ := reindex_spec base e f hc hp
  let split := Equiv.sumPiEquivProdPi (fun i => Bits (p.messageBits i))
  let q : Garbling s n := {
    seedBits := p.seedBits
    programLabelBits i := p.messageBits (.inl i)
    inputLabelBits i := p.messageBits (.inr i)
    program c r i := p.encode (.inl i) (c i) r
    label i := p.encode (.inr i)
    evaluate a b := p.decode (split.symm (a, b)) }
  have hinput (c : Bits s) (x : Bits n) : f (Sum.elim c x ∘ e.symm) = eval c x := by
    simp [f, Function.comp_def]
  have hview (c : Bits s) (x : Bits n) (r : Bits p.seedBits) :
      q.view c x r = split (p.transcript (Sum.elim c x) r) := rfl
  refine ⟨q, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro c x r
    change p.decode (split.symm (q.view c x r)) = eval c x
    rw [hview, Equiv.symm_apply_apply, correct]
    exact hinput c x
  · intro c x c' x' heq t
    rw [show q.view c x = _ from funext (hview c x),
      show q.view c' x' = _ from funext (hview c' x')]
    simp only [fiberCount_equiv]
    apply privateView
    simpa only [hinput] using heq
  · have hs : (∑ i : Fin s, p.messageBits (.inl i)) + (∑ i : Fin n, p.messageBits (.inr i)) =
        p.communication := by
      simp [Protocol.communication, Fintype.sum_sum_type]
    change (∑ i : Fin s, p.messageBits (.inl i)) + 2 * (∑ i : Fin n, p.messageBits (.inr i)) ≤ _
    rw [mul_assoc]
    calc
      _ ≤ 2 * p.communication := by rw [← hs]; omega
      _ ≤ _ := by rw [show p.communication = base.communication from pcomm]; exact Nat.mul_le_mul_left 2 hcomm
  · change base.seedBits ≤ _
    rw [mul_assoc]
    omega

end PolynomialPSM

theorem solution :
    PolynomialPSM.HasPolynomialPSM → PolynomialPSM.HasPolynomialGarbling :=
  PolynomialPSM.polynomialGarbling_of_polynomialPSM
