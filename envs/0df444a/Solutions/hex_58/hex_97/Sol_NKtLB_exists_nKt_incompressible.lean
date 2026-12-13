-- Prove2me | solution 1 for NKtLB.exists_nKt_incompressible
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-13T14:21:13.792511+00:00
-- url     : https://prove2.me/submissions/2bb07500-9fef-42ec-8e2a-17901eee58fd

import Mathlib
import Definitions.hex_48.hex_3b.Def_NKtLB_nKt

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

namespace NKtLB

namespace Machine

theorem moveHead_le (m : Move) (h : ℕ) : moveHead m h ≤ h + 1 := by
  cases m <;> simp [moveHead]
  omega

theorem step_roHead_le (M : Machine) (O : Set (List Bool)) (inp : Inputs) (c : Cfg M)
    (i : Fin 4) : (M.step O inp c).roHead i ≤ c.roHead i + 1 := by
  unfold step
  split_ifs <;> first | exact moveHead_le _ _ | simp

theorem step_congr (M : Machine) (O : Set (List Bool)) (inp inp' : Inputs) (c : Cfg M)
    (h : ∀ i, readRO (inp.get i) (c.roHead i) = readRO (inp'.get i) (c.roHead i)) :
    M.step O inp c = M.step O inp' c := by
  unfold step
  simp only [h]

-- Within `w.length` steps the guess head never reaches a cell past `w`.
theorem run_extend (M : Machine) (O : Set (List Bool)) (p y w v r : List Bool) :
    ∀ j ≤ w.length, M.run O ⟨p, y, w, r⟩ j = M.run O ⟨p, y, w ++ v, r⟩ j ∧
      ∀ i, (M.run O ⟨p, y, w, r⟩ j).roHead i ≤ j := by
  intro j
  induction j with
  | zero => intro _; exact ⟨rfl, fun _ => le_refl 0⟩
  | succ j ih =>
    intro hj
    obtain ⟨he, hh⟩ := ih (by omega)
    simp only [run, Function.iterate_succ_apply'] at he hh ⊢
    refine ⟨?_, fun i => (step_roHead_le _ _ _ _ i).trans (by have := hh i; omega)⟩
    rw [← he]
    refine step_congr _ _ _ _ _ fun i => ?_
    fin_cases i <;> simp [Inputs.get, readRO, List.getElem?_append_left (by have := hh 2; omega :
      ((M.step O ⟨p, y, w, r⟩)^[j] M.init).roHead 2 < w.length)]

end Machine

theorem nondet_unique (U : Machine) (O : Set (List Bool)) (ℓ : ℕ∞) (p y r : List Bool)
    {t t' : ℕ} {x x' : List Bool} (h : NondetOutputs U O ℓ p y r t x)
    (h' : NondetOutputs U O ℓ p y r t' x') (htt : t ≤ t') : x = x' := by
  obtain ⟨w, hw, hst, hout⟩ := h.2
  set v := List.replicate (t' - t) false
  have hrun : U.run O ⟨p, y, w ++ v, r⟩ t' = U.run O ⟨p, y, w, r⟩ t := by
    have := (U.run_extend O p y w v r t hw.ge).1
    rw [this, show t' = (t' - t) + t by omega, Machine.run, Function.iterate_add_apply]
    refine Function.iterate_fixed ?_ _
    rw [← Machine.run, ← this]
    unfold Machine.step
    simp [hst]
  have hinj : Function.Injective bitsSym :=
    List.map_injective_iff.mpr fun a b hab => by cases a <;> cases b <;> simp_all [Sym.ofBool]
  rcases (h'.1 (w ++ v) (by simp [v, hw]; omega)).2 with ⟨-, ho⟩ | ⟨-, ho⟩ <;>
    rw [hrun, hout] at ho
  · exact hinj ho
  · obtain _ | ⟨b, _ | _⟩ := x <;> try cases b
    all_goals simp [bitsSym, Sym.ofBool] at ho

end NKtLB

open NKtLB in
theorem solution (U : Machine) (y : List Bool) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ (n : ℕ∞) ≤ nKt U ∅ ⊤ x y [] := by
  by_contra hc
  push Not at hc
  have hp : ∀ x : List.Vector Bool n, ∃ p : List Bool, p.length < n ∧
      ∃ t, NondetOutputs U ∅ ⊤ p y [] t x.1 := by
    intro x
    obtain ⟨p, hp⟩ := iInf_lt_iff.mp (hc x.1 x.2)
    obtain ⟨t, ht⟩ := iInf_lt_iff.mp hp
    obtain ⟨hN, hlt⟩ := iInf_lt_iff.mp ht
    exact ⟨p, by have := ENat.natCast_lt_natCast.mp hlt; omega, t, hN⟩
  choose g hg ht hN using hp
  let f : List.Vector Bool n → Σ L : Fin n, List.Vector Bool L :=
    fun x => ⟨⟨_, hg x⟩, ⟨g x, rfl⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hgab : g a = g b := congrArg (fun s => s.2.1) hab
    apply List.Vector.ext fun i => ?_
    have hN' := hN b
    rw [← hgab] at hN'
    have : a.1 = b.1 := by
      rcases le_total (ht a) (ht b) with h | h
      · exact nondet_unique U ∅ ⊤ (g a) y [] (hN a) hN' h
      · exact (nondet_unique U ∅ ⊤ (g a) y [] hN' (hN a) h).symm
    simp [List.Vector.get, this]
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sigma, card_vector, Fin.sum_univ_eq_sum_range (fun L => Fintype.card
    (List.Vector Bool L)) n] at this
  simp only [card_vector, Fintype.card_bool] at this
  rw [Nat.geomSum_eq le_rfl] at this
  have := Nat.one_le_two_pow (n := n)
  omega
