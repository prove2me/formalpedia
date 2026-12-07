-- Prove2me | solution 1 for NieYangPareto.supporting_iff_omega_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:49:59.435304+00:00
-- url     : https://prove2.me/submissions/8b034ab1-7743-4ce0-91cb-15228b533dd8

import Mathlib
import Definitions.hex_7c.hex_48.Def_NieYangPareto_MOP
import Definitions.hex_51.hex_b0.Def_NieYangPareto_MOP_U
import Definitions.hex_70.hex_fb.Def_NieYangPareto_Programs

open NieYangPareto

theorem solution {n m : ℕ} {E I : Type*} [Finite E] [Finite I]
    (P : MOP n m E I)
    (hm : 0 < m) (v : Fin m → ℝ) (hv : v ∈ P.obj '' P.K) :
    (∃ w : Fin m → ℝ, w ≠ 0 ∧ ∀ u ∈ P.U, w ⬝ᵥ v ≤ w ⬝ᵥ u) ↔ 0 ≤ P.omegaStar v := by
  have hsumsub : ∀ (w a : Fin m → ℝ), ∑ i, w i * (a i - v i) = w ⬝ᵥ a - w ⬝ᵥ v := by
    intro w a
    simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
  constructor
  · rintro ⟨w, hw0, hw⟩
    obtain ⟨x0, hx0, rfl⟩ := hv
    have hnn : ∀ i, 0 ≤ w i := by
      intro i
      have hu : P.obj x0 + Pi.single i 1 ∈ P.U := by
        refine ⟨x0, hx0, fun j => ?_⟩
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      have := hw _ hu
      rw [dotProduct_add] at this
      simpa using this
    have hspos : 0 < ∑ i, w i := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
      exact lt_of_lt_of_le (lt_of_le_of_ne (hnn i) (Ne.symm hi))
        (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i))
    set s := ∑ i, w i
    have hfeas : ((0 : ℝ), s⁻¹ • w) ∈ P.feasible32 (P.obj x0) := by
      refine ⟨?_, fun i => ?_, fun x hx => ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [inv_mul_cancel₀ hspos.ne']; ring
      · exact mul_nonneg (inv_nonneg.mpr hspos.le) (hnn i)
      · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        refine mul_nonneg (inv_nonneg.mpr hspos.le) ?_
        rw [hsumsub]
        exact sub_nonneg.mpr (hw _ ⟨x, hx, fun _ => le_rfl⟩)
    have := le_sSup (Set.mem_image_of_mem (fun p : ℝ × (Fin m → ℝ) => (p.1 : EReal)) hfeas)
    simpa [MOP.omegaStar] using this
  · intro h0
    let F : Set (Fin m → ℝ) :=
      {w | ∑ i, w i = 1} ∩ ⋂ x ∈ P.K, {w | 0 ≤ ∑ i, w i * (P.obj x i - v i)}
    have hFc : IsClosed F := by
      refine (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_biInter fun x _ => isClosed_le continuous_const (by fun_prop))
    let T : ℕ → Set (Fin m → ℝ) := fun k => F ∩ ⋂ i, {w | -(1 / ((k : ℝ) + 1)) ≤ w i}
    have hTc : ∀ k, IsClosed (T k) := fun k =>
      hFc.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
    have hTd : ∀ k, T (k + 1) ⊆ T k := by
      rintro k w ⟨hF, hi⟩
      refine ⟨hF, Set.mem_iInter.mpr fun i => ?_⟩
      have hi' : -(1 / (((k + 1 : ℕ) : ℝ) + 1)) ≤ w i := Set.mem_iInter.mp hi i
      show -(1 / ((k : ℝ) + 1)) ≤ w i
      refine le_trans ?_ hi'
      rw [neg_le_neg_iff]
      push_cast
      gcongr; linarith
    have hTn : ∀ k, (T k).Nonempty := by
      intro k
      have hlt : ((-(1 / ((k : ℝ) + 1)) : ℝ) : EReal) < P.omegaStar v :=
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by
          have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith)) h0
      obtain ⟨_, ⟨p, hp, rfl⟩, hlt'⟩ := lt_sSup_iff.mp hlt
      have hlt'' : -(1 / ((k : ℝ) + 1)) < p.1 := EReal.coe_lt_coe_iff.mp hlt'
      obtain ⟨h1, h2, h3⟩ := hp
      refine ⟨p.2, ⟨⟨show ∑ i, p.2 i = 1 by linarith, Set.mem_iInter₂.mpr h3⟩, Set.mem_iInter.mpr fun i => ?_⟩⟩
      exact (lt_of_lt_of_le hlt'' (h2 i)).le
    have hT0 : IsCompact (T 0) := by
      refine (isCompact_Icc (a := fun _ : Fin m => (-1 : ℝ)) (b := fun _ => (m : ℝ) + 1)).of_isClosed_subset
        (hTc 0) ?_
      rintro w ⟨⟨hs, -⟩, hi⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, CharP.cast_eq_zero, zero_add, div_one] at hi hs
      refine ⟨fun i => hi i, fun i => ?_⟩
      have hsplit := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
      have hrest : -((m : ℝ) - 1) ≤ ∑ j ∈ Finset.univ.erase i, w j := by
        calc -((m : ℝ) - 1) = ∑ j ∈ Finset.univ.erase i, (-1 : ℝ) := by
              simp [Finset.card_erase_of_mem]
              rw [Nat.cast_sub (by omega)]; push_cast; ring
          _ ≤ _ := Finset.sum_le_sum fun j _ => hi j
      show w i ≤ (m : ℝ) + 1
      linarith
    obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hTd hTn
      hT0 hTc
    have hwT := Set.mem_iInter.mp hw
    obtain ⟨⟨hs, hK⟩, -⟩ := hwT 0
    have hnn : ∀ i, 0 ≤ w i := by
      intro i
      by_contra hneg
      push Not at hneg
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.mpr hneg)
      have := Set.mem_iInter.mp (hwT k).2 i
      simp only [Set.mem_ofPred_eq] at this
      linarith
    refine ⟨w, fun h => by simp [h] at hs, fun u ⟨x, hx, hxu⟩ => ?_⟩
    have h1 : 0 ≤ ∑ i, w i * (P.obj x i - v i) := Set.mem_iInter₂.mp hK x hx
    rw [hsumsub] at h1
    have h2 : w ⬝ᵥ P.obj x ≤ w ⬝ᵥ u :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxu i) (hnn i)
    linarith
