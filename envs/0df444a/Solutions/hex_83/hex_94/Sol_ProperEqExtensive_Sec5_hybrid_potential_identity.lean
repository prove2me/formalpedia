-- Prove2me | solution 1 for ProperEqExtensive.Sec5.hybrid_potential_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:03:28.291436+00:00
-- url     : https://prove2.me/submissions/30703079-7dd7-47fb-8011-82173839b961

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_bf.hex_cb.Thm_ProperEqExtensive_Sec5_potential_multilinear
import Theorems.hex_d9.hex_2d.Thm_ProperEqExtensive_Sec21_expUtil_eq_U
import Theorems.hex_aa.hex_c9.Thm_ProperEqExtensive_Sec5_potential_path

namespace ProperEqExtensive.HYB

open ProperEqExtensive

/-- weight vectors on player `j`'s pure plans with total weight `c j`. -/
abbrev W (Γ : EFG) (c : Fin Γ.n → ℝ) (j : Fin Γ.n) : Type :=
  {v : ↥(Γ.toVGame.V j) → ℝ // ∑ s, v s = c j}

/-- the point of a weight vector. -/
noncomputable def E (Γ : EFG) (j : Fin Γ.n) (v : ↥(Γ.toVGame.V j) → ℝ) : Fin (Γ.T j).m → ℝ :=
  ∑ s, v s • (s : Fin (Γ.T j).m → ℝ)

noncomputable def uu (Γ : EFG) (c : Fin Γ.n → ℝ) (k : Fin Γ.n) (s : ∀ j, W Γ c j) : ℝ :=
  Γ.U k (fun j => E Γ j (s j).1)

noncomputable def Ψ (Γ : EFG) (c : Fin Γ.n → ℝ) (Φ : (∀ i, ↥((Γ.T i).pure)) → ℝ)
    (s : ∀ j, W Γ c j) : ℝ :=
  ∑ p : (∀ j, ↥(Γ.toVGame.V j)), (∏ j, (s j).1 (p j)) * Φ p

theorem upd_val (Γ : EFG) (c : Fin Γ.n → ℝ) (s : ∀ j, W Γ c j) (i : Fin Γ.n) (a : W Γ c i) :
    (fun j => (Function.update s i a j).1) = Function.update (fun j => (s j).1) i a.1 := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem upd_cl {α : Type} {β : α → Type} [d : DecidableEq α] (f : ∀ a, β a) (i : α) (v : β i) :
    @Function.update α β (fun a b => Classical.propDecidable (a = b)) f i v =
      @Function.update α β d f i v := by
  congr; exact Subsingleton.elim _ _

theorem upd_val' (Γ : EFG) (c : Fin Γ.n → ℝ) (s : ∀ j, W Γ c j) (i : Fin Γ.n) (a : W Γ c i)
    (j : Fin Γ.n) :
    (Function.update s i a j).1 = Function.update (fun j => (s j).1) i a.1 j := by
  rw [← upd_val]

theorem hpot (Γ : EFG) (c : Fin Γ.n → ℝ) (Φ : (∀ i, ↥((Γ.T i).pure)) → ℝ)
    (hΦ : ∀ (i : Fin Γ.n) (s : ∀ i, ↥((Γ.T i).pure)) (a : ↥((Γ.T i).pure)),
      Γ.toVGame.toNF.u i (Function.update s i a) - Γ.toVGame.toNF.u i s =
        Φ (Function.update s i a) - Φ s)
    (i : Fin Γ.n) (s : ∀ j, W Γ c j) (a : W Γ c i) :
    uu Γ c i (Function.update s i a) - uu Γ c i s =
      Ψ Γ c Φ (Function.update s i a) - Ψ Γ c Φ s := by
  have key := Sec5.potential_multilinear Γ.toVGame.toNF Φ
    (fun i s a => by rw [upd_cl]; exact hΦ i s a) i (fun j => (s j).1) a.1
    (by rw [a.2, (s i).2])
  have e1 : ∀ π : ∀ j, ↥(Γ.toVGame.V j) → ℝ,
      Γ.toVGame.toNF.expUtil i π = Γ.U i (fun j => E Γ j (π j)) := fun π =>
    Sec21.expUtil_eq_U Γ i π
  rw [e1, e1] at key
  simp only [upd_cl] at key
  unfold uu Ψ
  simp only [upd_val']
  convert key using 3
  all_goals (congr 1; apply Subsingleton.elim)

theorem hybrid_potential_identity (Γ : EFG) (hΓ : Γ.IsPotential) (c : Fin Γ.n → ℝ)
    (x x' x0 : Γ.Profile)
    (hx : ∀ j, ∃ w : (Fin (Γ.T j).m → ℝ) → ℝ,
      ∑ s ∈ (Γ.T j).pure, w s = c j ∧ ∀ τ, x j τ = ∑ s ∈ (Γ.T j).pure, w s * s τ)
    (hx' : ∀ j, ∃ w : (Fin (Γ.T j).m → ℝ) → ℝ,
      ∑ s ∈ (Γ.T j).pure, w s = c j ∧ ∀ τ, x' j τ = ∑ s ∈ (Γ.T j).pure, w s * s τ)
    (hx0 : ∀ j, ∃ w : (Fin (Γ.T j).m → ℝ) → ℝ,
      ∑ s ∈ (Γ.T j).pure, w s = c j ∧ ∀ τ, x0 j τ = ∑ s ∈ (Γ.T j).pure, w s * s τ)
    (i : Fin Γ.n) (hne : ∀ j, j ≠ i → x' j = x j) :
    (∑ k : Fin Γ.n, (Γ.U k (fun j => if (j : ℕ) < (k : ℕ) + 1 then x' j else x0 j) -
        Γ.U k (fun j => if (j : ℕ) < (k : ℕ) then x' j else x0 j))) -
      (∑ k : Fin Γ.n, (Γ.U k (fun j => if (j : ℕ) < (k : ℕ) + 1 then x j else x0 j) -
        Γ.U k (fun j => if (j : ℕ) < (k : ℕ) then x j else x0 j))) =
      Γ.U i x' - Γ.U i x := by
  obtain ⟨Φ, hΦ⟩ := hΓ
  -- weights realizing a profile
  have mk : ∀ y : Γ.Profile, (∀ j, ∃ w : (Fin (Γ.T j).m → ℝ) → ℝ,
      ∑ s ∈ (Γ.T j).pure, w s = c j ∧ ∀ τ, y j τ = ∑ s ∈ (Γ.T j).pure, w s * s τ) →
      ∃ s : ∀ j, W Γ c j, ∀ j, E Γ j (s j).1 = y j := by
    intro y hy
    choose w hw1 hw2 using hy
    refine ⟨fun j => ⟨fun p => w j p, ?_⟩, fun j => ?_⟩
    · show ∑ p : ↥((Γ.T j).pure), w j p = c j
      rw [Finset.sum_coe_sort (Γ.T j).pure (w j)]; exact hw1 j
    · funext τ
      rw [hw2 j τ]
      unfold E
      rw [Finset.sum_apply]
      show ∑ p : ↥((Γ.T j).pure), w j p * (p : Fin (Γ.T j).m → ℝ) τ = _
      exact Finset.sum_coe_sort (Γ.T j).pure (fun p => w j p * p τ)
  obtain ⟨s, hs⟩ := mk x hx
  obtain ⟨s', hs'⟩ := mk x' hx'
  obtain ⟨s0, hs0⟩ := mk x0 hx0
  set t := Function.update s i (s' i) with ht
  have htE : ∀ j, E Γ j (t j).1 = x' j := by
    intro j
    by_cases h : j = i
    · subst h; rw [ht, Function.update_self]; exact hs' j
    · rw [ht, Function.update_of_ne h, hs j, hne j h]
  have hyb : ∀ (z : ∀ j, W Γ c j) (y : Γ.Profile), (∀ j, E Γ j (z j).1 = y j) →
      ∀ (k : Fin Γ.n) (r : ℕ), uu Γ c k (fun j => if (j : ℕ) < r then z j else s0 j) =
        Γ.U k (fun j => if (j : ℕ) < r then y j else x0 j) := by
    intro z y hz k r
    unfold uu; congr 1; funext j
    show E Γ j (if (j : ℕ) < r then z j else s0 j).1 = _
    split_ifs
    · exact hz j
    · exact hs0 j
  have P := fun z => Sec5.potential_path (uu Γ c) (Ψ Γ c Φ) (hpot Γ c Φ hΦ) z s0
  have h1 := P t
  have h2 := P s
  simp only [hyb t x' htE, hyb s x hs] at h1 h2
  rw [← h1, ← h2]
  have h3 := hpot Γ c Φ hΦ i s (s' i)
  rw [← ht] at h3
  unfold uu at h3
  rw [show (fun j => E Γ j (t j).1) = x' from funext htE,
    show (fun j => E Γ j (s j).1) = x from funext hs] at h3
  rw [h3]; ring

end ProperEqExtensive.HYB

open ProperEqExtensive in
theorem solution (Γ : EFG) (hΓ : Γ.IsPotential) (c : Fin Γ.n → ℝ)
    (x x' x0 : Γ.Profile)
    (hx : ∀ j, ∃ w : (Fin (Γ.T j).m → ℝ) → ℝ,
      ∑ s ∈ (Γ.T j).pure, w s = c j ∧ ∀ τ, x j τ = ∑ s ∈ (Γ.T j).pure, w s * s τ)
    (hx' : ∀ j, ∃ w : (Fin (Γ.T j).m → ℝ) → ℝ,
      ∑ s ∈ (Γ.T j).pure, w s = c j ∧ ∀ τ, x' j τ = ∑ s ∈ (Γ.T j).pure, w s * s τ)
    (hx0 : ∀ j, ∃ w : (Fin (Γ.T j).m → ℝ) → ℝ,
      ∑ s ∈ (Γ.T j).pure, w s = c j ∧ ∀ τ, x0 j τ = ∑ s ∈ (Γ.T j).pure, w s * s τ)
    (i : Fin Γ.n) (hne : ∀ j, j ≠ i → x' j = x j) :
    (∑ k : Fin Γ.n, (Γ.U k (fun j => if (j : ℕ) < (k : ℕ) + 1 then x' j else x0 j) -
        Γ.U k (fun j => if (j : ℕ) < (k : ℕ) then x' j else x0 j))) -
      (∑ k : Fin Γ.n, (Γ.U k (fun j => if (j : ℕ) < (k : ℕ) + 1 then x j else x0 j) -
        Γ.U k (fun j => if (j : ℕ) < (k : ℕ) then x j else x0 j))) =
      Γ.U i x' - Γ.U i x :=
  ProperEqExtensive.HYB.hybrid_potential_identity Γ hΓ c x x' x0 hx hx' hx0 i hne
