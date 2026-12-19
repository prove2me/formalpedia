-- Prove2me | solution 1 for ChoresWMMS.canonical_form_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:09:29.426858+00:00
-- url     : https://prove2.me/submissions/024a3632-61f2-4ffb-a24e-a3be6634a370

import Theorems.hex_5a.hex_07.Thm_ChoresWMMS_instance_equiv_invariance
import Theorems.hex_af.hex_9f.Thm_ChoresWMMS_wmms_rescale_invariance

open Finset ChoresWMMS

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (ρ : ℝ)
    (h : NoAllocationBetterThan I ρ) :
    ∃ (n m : ℕ) (_ : NeZero n) (I' : Instance (Fin n) (Fin m)),
      I'.Valid ∧ I'.Normalized ∧ Antitone I'.w ∧ NoAllocationBetterThan I' ρ := by
  obtain ⟨hwpos, hvnn⟩ := hI
  set n := Fintype.card N with hn
  set m := Fintype.card M with hm
  have hn0 : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e0 : Fin n ≃ N := (Fintype.equivFin N).symm
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun k => -I.w (e0 k))
  have hσ : Monotone ((fun k => -I.w (e0 k)) ∘ σ) := Tuple.monotone_sort _
  let e : Fin n ≃ N := σ.trans e0
  have he : ∀ k, e k = e0 (σ k) := fun k => rfl
  let f : Fin m ≃ M := (Fintype.equivFin M).symm
  set s : ℝ := ∑ i, I.w i with hs
  have hs0 : 0 < s := Finset.sum_pos (fun i _ => hwpos i) univ_nonempty
  let J : Instance (Fin n) (Fin m) := ⟨fun j => I.w (e j), fun j x => I.v (e j) (f x)⟩
  let I' : Instance (Fin n) (Fin m) := ⟨fun j => I.w (e j) / s, fun j x => I.v (e j) (f x)⟩
  have hEq := instance_equiv_invariance I e f
  refine ⟨n, m, hn0, I', ⟨fun j => div_pos (hwpos _) hs0, fun j x => hvnn _ _⟩, ?_, ?_, ?_⟩
  · show ∑ j, I.w (e j) / s = 1
    rw [← Finset.sum_div, Equiv.sum_comp e (fun i => I.w i), div_self hs0.ne']
  · intro a b hab
    have := hσ hab
    simp only [Function.comp] at this
    show I.w (e b) / s ≤ I.w (e a) / s
    rw [he, he]
    exact div_le_div_of_nonneg_right (by linarith) hs0.le
  · intro A β hβ hA
    have hJ : IsApproxWMMS J β A := by
      intro i
      have hr := wmms_rescale_invariance J I' (fun j => hwpos (e j)) s 1 hs0 one_pos
        (fun j => rfl) i (fun x => (div_one _).symm)
      exact (hr.2 β (bundle A i)).mp (hA i)
    exact h _ β hβ ((hEq.2 β A).mp hJ)
