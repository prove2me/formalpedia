-- Prove2me | solution 1 for FourBlockIP.Lemma6.penalized_objective_finite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:25:01.903093+00:00
-- url     : https://prove2.me/submissions/2a27e200-92c4-4389-a45a-42b0517bafdc

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions
namespace FourBlockIP.Lemma6Aux
open FourBlockIP.FPT
theorem esum_ne_bot {ι : Type} (s : Finset ι) (a : ι → EReal) (h : ∀ i, a i ≠ ⊥) :
    ∑ i ∈ s, a i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact EReal.add_ne_bot_iff.mpr ⟨h j, ih⟩
theorem esum_coe {ι : Type} (s : Finset ι) (a : ι → ℝ) :
    ∑ i ∈ s, (a i : EReal) = ((∑ i ∈ s, a i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, EReal.coe_add]
noncomputable def pcoord {m n : ℕ} (l u : Fin n → ℤ) (g : Fin n → ℝ → ℝ) (α : ℝ)
    (j : Fin (n + m)) : ℝ → EReal :=
  if h : j.val < n then
    fun x => if (l ⟨j.val, h⟩ : ℝ) ≤ x ∧ x ≤ (u ⟨j.val, h⟩ : ℝ) then ((g ⟨j.val, h⟩ x : ℝ) : EReal)
      else ⊤
  else fun x => ((α * |x| : ℝ) : EReal)
theorem epi_ind (a b : ℝ) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ Set.univ φ) :
    Convex ℝ {q : ℝ × ℝ | (if a ≤ q.1 ∧ q.1 ≤ b then ((φ q.1 : ℝ) : EReal) else ⊤) ≤ (q.2 : EReal)} := by
  have e : {q : ℝ × ℝ | (if a ≤ q.1 ∧ q.1 ≤ b then ((φ q.1 : ℝ) : EReal) else ⊤) ≤ (q.2 : EReal)} =
      {q : ℝ × ℝ | q.1 ∈ Set.univ ∧ φ q.1 ≤ q.2} ∩ (Prod.fst ⁻¹' Set.Icc a b) := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_univ,
      true_and]
    split_ifs with h
    · simp [h, EReal.coe_le_coe_iff]
    · simp [h]
  rw [e]
  exact hφ.convex_epigraph.inter ((convex_Icc a b).linear_preimage (LinearMap.fst ℝ ℝ ℝ))
theorem epi_abs (α : ℝ) (hα : 0 ≤ α) :
    Convex ℝ {q : ℝ × ℝ | (((α * |q.1| : ℝ)) : EReal) ≤ (q.2 : EReal)} := by
  have hc : ConvexOn ℝ Set.univ (fun x : ℝ => α * |x|) := by
    have := (convexOn_norm (E := ℝ) convex_univ).smul hα
    simpa [smul_eq_mul, Real.norm_eq_abs] using this
  have e : {q : ℝ × ℝ | (((α * |q.1| : ℝ)) : EReal) ≤ (q.2 : EReal)} =
      {q : ℝ × ℝ | q.1 ∈ Set.univ ∧ α * |q.1| ≤ q.2} := by
    ext q; simp only [Set.mem_setOf_eq, Set.mem_univ, true_and, EReal.coe_le_coe_iff]
  rw [e]; exact hc.convex_epigraph
noncomputable def pfbar {m n : ℕ} (l u : Fin n → ℤ) (g : Fin n → ℝ → ℝ)
    (hg : ∀ j, ConvexOn ℝ Set.univ (g j)) (α : ℝ) (hα : 0 < α) : SepConvexExt (n + m) where
  coord := pcoord l u g α
  no_bot := by
    intro j x
    unfold pcoord
    by_cases h : j.val < n
    · rw [dif_pos h]
      split_ifs
      · exact EReal.coe_ne_bot _
      · exact (by decide : (⊤ : EReal) ≠ ⊥)
    · rw [dif_neg h]; exact EReal.coe_ne_bot _
  convex_epi := by
    intro j
    unfold pcoord
    split_ifs with h
    · exact epi_ind _ _ _ (hg _)
    · exact epi_abs α hα.le
theorem augment_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (z : Fin (n + m) → ℤ) (i : Fin m) :
    ∑ j, augment A i j * z j = (∑ j : Fin n, A i j * z (Fin.castAdd m j)) + z (Fin.natAdd n i) := by
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [augment, Fin.val_castAdd, j.isLt]
  · rw [Finset.sum_eq_single i]
    · simp [augment]
    · intro k _ hk
      have : ¬ (n + k.val < n) := by omega
      simp only [augment, Fin.val_natAdd, this, dite_false, Nat.add_sub_cancel_left]
      rw [if_neg (fun h => hk (Fin.ext h))]; simp
    · simp
theorem eval_pfbar {m n : ℕ} (l u : Fin n → ℤ) (g : Fin n → ℝ → ℝ)
    (hg : ∀ j, ConvexOn ℝ Set.univ (g j)) (α : ℝ) (hα : 0 < α) (x : Fin (n + m) → ℝ) :
    (pfbar (m := m) l u g hg α hα).eval x =
      if ∀ j : Fin n, (l j : ℝ) ≤ x (Fin.castAdd m j) ∧ x (Fin.castAdd m j) ≤ (u j : ℝ) then
        (((∑ j : Fin n, g j (x (Fin.castAdd m j))) + α * ∑ i : Fin m, |x (Fin.natAdd n i)| : ℝ) : EReal)
      else ⊤ := by
  unfold SepConvexExt.eval
  rw [Fin.sum_univ_add]
  have h1 : ∀ j : Fin n, (pfbar (m := m) l u g hg α hα).coord (Fin.castAdd m j) (x (Fin.castAdd m j)) =
      if (l j : ℝ) ≤ x (Fin.castAdd m j) ∧ x (Fin.castAdd m j) ≤ (u j : ℝ) then
        ((g j (x (Fin.castAdd m j)) : ℝ) : EReal) else ⊤ := by
    intro j
    simp [pfbar, pcoord, Fin.val_castAdd, j.isLt]
  have h2 : ∀ i : Fin m, (pfbar (m := m) l u g hg α hα).coord (Fin.natAdd n i) (x (Fin.natAdd n i)) =
      ((α * |x (Fin.natAdd n i)| : ℝ) : EReal) := by
    intro i
    have : ¬ (n + i.val < n) := by omega
    simp [pfbar, pcoord, Fin.val_natAdd, this]
  simp only [h1, h2]
  split_ifs with hb
  · rw [Finset.sum_congr rfl fun j _ => if_pos (hb j)]
    rw [esum_coe, esum_coe, ← EReal.coe_add, Finset.mul_sum]
  · push_neg at hb
    obtain ⟨j, hj⟩ := hb
    have htop : ∑ k : Fin n, (if (l k : ℝ) ≤ x (Fin.castAdd m k) ∧ x (Fin.castAdd m k) ≤ (u k : ℝ) then
        ((g k (x (Fin.castAdd m k)) : ℝ) : EReal) else ⊤) = ⊤ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      rw [if_neg (fun h => absurd h.2 (not_le.2 (hj h.1)))]
      apply EReal.top_add_of_ne_bot
      apply esum_ne_bot
      intro k
      split_ifs
      · exact EReal.coe_ne_bot _
      · exact (by decide : (⊤ : EReal) ≠ ⊥)
    rw [htop, esum_coe]
    exact EReal.top_add_coe _
theorem penalized_everywhere_finite {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (l u : Fin n → ℤ)
    (hlu : ∀ j, l j ≤ u j) (g : Fin n → ℝ → ℝ) (hg : ∀ j, ConvexOn ℝ Set.univ (g j))
    (α : ℝ) (hα : 0 < α) :
    EverywhereFinite (augment A) (pfbar (m := m) l u g hg α hα) := by
  classical
  intro b
  set f := pfbar (m := m) l u g hg α hα
  set S : Set EReal := {v | ∃ x : Fin (n + m) → ℤ,
    (fun i => ∑ j, augment A i j * x j) = b + (0 : ℕ) • (0 : Fin m → ℤ) ∧ v = f.eval (castVec x)}
  have hS : valueFn (augment A) f b 0 0 = sInf S := rfl
  set x0 : Fin (n + m) → ℤ := Fin.append l (fun i => b i - ∑ j, A i j * l j)
  have hx0 : (fun i => ∑ j, augment A i j * x0 j) = b + (0 : ℕ) • (0 : Fin m → ℤ) := by
    funext i
    rw [augment_mul]
    simp [x0, Fin.append_left, Fin.append_right]
  have hv0 : ∃ r0 : ℝ, f.eval (castVec x0) = (r0 : EReal) := by
    rw [eval_pfbar, if_pos]
    · exact ⟨_, rfl⟩
    · intro j
      simp [castVec, x0, Fin.append_left, hlu j]
  obtain ⟨r0, hr0⟩ := hv0
  have hne : ∀ j, (Finset.Icc (l j) (u j)).Nonempty := fun j => ⟨l j, by simp [hlu j]⟩
  set L : ℝ := ∑ j, (Finset.Icc (l j) (u j)).inf' (hne j) (fun k => g j k)
  have hL : ∀ v ∈ S, (L : EReal) ≤ v := by
    rintro v ⟨x, -, rfl⟩
    rw [eval_pfbar]
    split_ifs with hb
    · rw [EReal.coe_le_coe_iff]
      have h1 : L ≤ ∑ j : Fin n, g j (castVec x (Fin.castAdd m j)) := by
        apply Finset.sum_le_sum
        intro j _
        have hb' := hb j
        simp only [castVec] at hb' ⊢
        have hmem : x (Fin.castAdd m j) ∈ Finset.Icc (l j) (u j) := by
          rw [Finset.mem_Icc]; exact ⟨by exact_mod_cast hb'.1, by exact_mod_cast hb'.2⟩
        exact Finset.inf'_le (fun k : ℤ => g j k) hmem
      have h2 : 0 ≤ α * ∑ i : Fin m, |castVec x (Fin.natAdd n i)| :=
        mul_nonneg hα.le (Finset.sum_nonneg fun i _ => abs_nonneg _)
      linarith
    · exact le_top
  have hlo : (L : EReal) ≤ sInf S := le_sInf hL
  have hup : sInf S ≤ (r0 : EReal) := sInf_le ⟨x0, hx0, hr0.symm⟩
  have hbot : sInf S ≠ ⊥ := fun h => by rw [h] at hlo; exact EReal.coe_ne_bot L (le_bot_iff.1 hlo)
  have htop : sInf S ≠ ⊤ := fun h => by rw [h] at hup; exact EReal.coe_ne_top r0 (top_le_iff.1 hup)
  exact ⟨(sInf S).toReal, by rw [hS, EReal.coe_toReal htop hbot]⟩
end FourBlockIP.Lemma6Aux
open FourBlockIP.FPT in
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (l u : Fin n → ℤ)
    (hlu : ∀ j, l j ≤ u j) (g : Fin n → ℝ → ℝ) (hg : ∀ j, ConvexOn ℝ Set.univ (g j))
    (α : ℝ) (hα : 0 < α) :
    ∃ fbar : SepConvexExt (n + m),
      (∀ x : Fin (n + m) → ℝ, fbar.eval x =
        if ∀ j : Fin n, (l j : ℝ) ≤ x (Fin.castAdd m j) ∧ x (Fin.castAdd m j) ≤ (u j : ℝ) then
          (((∑ j : Fin n, g j (x (Fin.castAdd m j))) + α * ∑ i : Fin m, |x (Fin.natAdd n i)| : ℝ) : EReal)
        else ⊤) ∧
      EverywhereFinite (augment A) fbar :=
  ⟨_, FourBlockIP.Lemma6Aux.eval_pfbar l u g hg α hα, FourBlockIP.Lemma6Aux.penalized_everywhere_finite A l u hlu g hg α hα⟩
