-- Prove2me | solution 1 for ProperEqExtensive.Sec5.twoPlayer_polymatrix
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:35:08.686217+00:00
-- url     : https://prove2.me/submissions/74f3ae40-8acd-43c1-a643-bbcde2b0f588

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Classical

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

lemma list_bilinear {α : Type} {m1 m2 : ℕ} (l : List α) (p : α → ℝ) (g1 : α → Fin m1)
    (g2 : α → Fin m2) (a : Fin m1 → ℝ) (b : Fin m2 → ℝ) :
    ∑ σ, ∑ τ, ((l.filter (fun t => decide (g1 t = σ ∧ g2 t = τ))).map p).sum * a σ * b τ =
      (l.map (fun t => p t * a (g1 t) * b (g2 t))).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have hcons : ∀ q : α → Bool, (((t :: l).filter q).map p).sum =
        (if q t then p t else 0) + ((l.filter q).map p).sum := by
      intro q
      rw [List.filter_cons]
      split <;> simp_all
    simp only [hcons, add_mul, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    rw [Fintype.sum_eq_single (g1 t) (fun σ hσ => Finset.sum_eq_zero (fun τ _ => by
      simp [Ne.symm hσ]))]
    rw [Fintype.sum_eq_single (g2 t) (fun τ hτ => by simp [Ne.symm hτ])]
    simp

lemma poly_of (n : ℕ) (T : Fin n → TFDP) (terms : List (EFGTerm n T)) (i j : Fin n)
    (x : ∀ k : Fin n, Fin (T k).m → ℝ)
    (hprod : ∀ t : EFGTerm n T, ∏ k, x k (t.seq k) = x i (t.seq i) * x j (t.seq j)) :
    (EFG.mk n T terms).U i x = ∑ σ, ∑ τ,
      ((terms.filter (fun t => decide (t.seq i = σ ∧ t.seq j = τ))).map
        (fun t => (t.pay i : ℝ))).sum * x i σ * x j τ := by
  unfold EFG.U
  simp only [hprod]
  rw [list_bilinear terms (fun t => (t.pay i : ℝ)) (fun t => t.seq i) (fun t => t.seq j) (x i) (x j)]
  congr 1
  apply List.map_congr_left
  intro t _
  ring

theorem twoPlayer_polymatrix' (Γ : EFG) (h : Γ.n = 2) : Γ.IsPolymatrix := by
  obtain ⟨n, T, terms⟩ := Γ
  simp only at h
  subst h
  intro i
  refine ⟨fun k σ τ => (((terms.filter (fun t => decide (t.seq i = σ ∧ t.seq k = τ))).map
    (fun t => (t.pay i : ℝ))).sum), fun x _ => ?_⟩
  match i with
  | 0 =>
    rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
    exact poly_of 2 T terms 0 1 x (fun t => by simp [Fin.prod_univ_two])
  | 1 =>
    rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton]
    exact poly_of 2 T terms 1 0 x (fun t => by simp [Fin.prod_univ_two, mul_comm])

end ProperEqExtensive.Sec5

open ProperEqExtensive in
theorem solution (Γ : EFG) (h : Γ.n = 2) : Γ.IsPolymatrix :=
  ProperEqExtensive.Sec5.twoPlayer_polymatrix' Γ h
