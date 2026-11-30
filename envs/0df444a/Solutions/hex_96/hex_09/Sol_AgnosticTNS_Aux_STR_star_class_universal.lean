-- Prove2me | solution 1 for AgnosticTNS.Aux.STR.star_class_universal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:05:14.91725+00:00
-- url     : https://prove2.me/submissions/d2d70e9f-5676-4c8e-abea-4930e93ef94b

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi

namespace AgnosticTNS.Aux.STRpf
open AgnosticTNS

variable {n d : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n)

lemma edge_mem (hG : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)) (ℓ : Fin n) (h : ℓ ≠ c) :
    s(c, ℓ) ∈ G.edgeSet := (hG c ℓ).2 ⟨Ne.symm h, Or.inl rfl⟩

lemma inc_c (hG : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)) (ℓ : Fin n) (h : ℓ ≠ c) :
    s(c, ℓ) ∈ G.incidenceSet c := ⟨edge_mem G c hG ℓ h, Sym2.mem_mk_left _ _⟩

lemma inc_l (hG : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)) (ℓ : Fin n) (h : ℓ ≠ c) :
    s(c, ℓ) ∈ G.incidenceSet ℓ := ⟨edge_mem G c hG ℓ h, Sym2.mem_mk_right _ _⟩

/-- The star tensors: the amplitude tensor at the centre, copy tensors at the leaves. -/
noncomputable def phi (hG : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c))
    (ψ : (Fin n → Fin d) → ℂ) (v : Fin n) (a : Fin d) (k : (e : G.incidenceSet v) → Fin d) : ℂ :=
  if h : v = c then
    ψ (fun u => if hu : u = c then a else k ⟨s(c, u), h ▸ inc_c G c hG u hu⟩)
  else if a = k ⟨s(c, v), inc_l G c hG v h⟩ then 1 else 0

/-- The other endpoint of an edge at the centre. -/
noncomputable def other (e : Sym2 (Fin n)) : Fin n := by
  classical
  exact if h : c ∈ e then Sym2.Mem.other h else c

lemma other_mk (ℓ : Fin n) : other c s(c, ℓ) = ℓ := by
  classical
  unfold other
  rw [dif_pos (Sym2.mem_mk_left c ℓ)]
  exact Sym2.congr_right.mp (Sym2.other_spec (Sym2.mem_mk_left c ℓ))

lemma edge_eq (hG : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)) (e : G.edgeSet) :
    other c e.1 ≠ c ∧ e.1 = s(c, other c e.1) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    have h := (hG u v).1 he
    show other c s(u, v) ≠ c ∧ s(u, v) = s(c, other c s(u, v))
    rcases h.2 with rfl | rfl
    · rw [other_mk]; exact ⟨Ne.symm h.1, rfl⟩
    · have ho : other v s(u, v) = u := by rw [Sym2.eq_swap]; exact other_mk v u
      rw [ho]; exact ⟨h.1, Sym2.eq_swap⟩

end AgnosticTNS.Aux.STRpf

open AgnosticTNS AgnosticTNS.Aux.STRpf in
theorem solution {n d : ℕ} (hd : 1 ≤ d) (G : SimpleGraph (Fin n)) (c : Fin n)
    (hG : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c))
    (ψ : (Fin n → Fin d) → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ψ ∈ TNSchi d G d := by
  classical
  simp only [TNSchi, Set.mem_iUnion]
  refine ⟨fun _ => d, fun _ => ⟨hd, le_rfl⟩, ⟨phi G c hG ψ, ?_⟩, hψ⟩
  funext i
  unfold tnState
  set jstar : (e : G.edgeSet) → Fin d := fun e => i (other c e.1) with hjstar
  rw [Finset.sum_eq_single jstar]
  · rw [Finset.prod_eq_single c]
    · simp only [phi]
      congr 1
      funext u
      split_ifs with hu
      · rw [hu]
      · simp only [hjstar, other_mk]
    · intro v _ hv
      simp [phi, hv, hjstar, other_mk]
    · simp
  · intro j _ hj
    obtain ⟨e, he⟩ : ∃ e, j e ≠ jstar e := by
      by_contra h; push Not at h; exact hj (funext h)
    obtain ⟨hℓ, heq⟩ := edge_eq G c hG e
    apply Finset.prod_eq_zero (Finset.mem_univ (other c e.1))
    simp only [phi, dif_neg hℓ]
    rw [if_neg]
    intro h
    apply he
    have : e = ⟨s(c, other c e.1), edge_mem G c hG _ hℓ⟩ := Subtype.ext heq
    rw [this] at ⊢
    simp only [hjstar, other_mk] at h ⊢
    exact h.symm
  · intro h; exact absurd (Finset.mem_univ _) h
