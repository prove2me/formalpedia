-- Prove2me | solution 1 for HiddenIntSDP.OracleBound.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:15:32.156878+00:00
-- url     : https://prove2.me/submissions/394225bc-078f-4b86-9d29-994be734709d

import Definitions.hex_4e.hex_75.Def_HiddenIntSDP_OracleBound_Proof

open HiddenIntSDP.OracleBound

namespace HiddenIntSDPAux

theorem split {k : ℕ} (f : Fin k → ℝ) (c : Fin k) :
    ∑ a, f a = f c + ∑ a ∈ Finset.univ.filter (fun a => a ≠ c), f a := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a = c), Finset.filter_eq',
    if_pos (Finset.mem_univ c), Finset.sum_singleton]

theorem zero_one_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h01 : ∀ a ∈ s, f a = 0 ∨ f a = 1)
    (hle : ∑ a ∈ s, f a ≤ 1) : ∑ a ∈ s, f a = 0 ∨ ∑ a ∈ s, f a = 1 := by
  by_cases h : ∀ a ∈ s, f a = 0
  · exact Or.inl (Finset.sum_eq_zero h)
  · push Not at h
    obtain ⟨a, ha, hne⟩ := h
    have h1 : f a = 1 := (h01 a ha).resolve_left hne
    have hnn : ∀ b ∈ s, 0 ≤ f b := by
      intro b hb
      rcases h01 b hb with h | h <;> rw [h] <;> norm_num
    have := Finset.single_le_sum hnn ha
    exact Or.inr (by linarith)

theorem hc {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) (a : Fin k) :
    ‖hbar mu sig g j - mu a‖ ^ 2 = ‖hbar mu sig g j - mu (sig j)‖ ^ 2 +
      -8 * beta mu sig g j a := by
  have e1 : hbar mu sig g j - mu a = (mu (sig j) - mu a) + (4 : ℝ) • g j := by
    unfold hbar kappa
    rw [show (2 * (1 / 8 : ℝ))⁻¹ = 4 by norm_num]
    abel
  have e2 : hbar mu sig g j - mu (sig j) = (4 : ℝ) • g j := by
    unfold hbar kappa
    rw [show (2 * (1 / 8 : ℝ))⁻¹ = 4 by norm_num]
    abel
  rw [e1, e2, norm_add_sq_real, inner_smul_right]
  unfold beta kappa
  rw [inner_sub_left, inner_sub_left]
  ring

theorem assign_facts {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (F : Matrix (Fin n) (Fin k) ℝ)
    (hF : IsAssignment F) :
    (1 / 2 : ℝ) * l1 (F - Fstar sig) =
        ∑ j, ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), F j a ∧
      eta mu sig g F - eta mu sig g (Fstar sig) = -8 * ipObj mu sig g F := by
  classical
  have hdiag : ∀ j, F j (sig j) = 1 - ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), F j a := by
    intro j
    have := hF.2 j
    rw [split (F j) (sig j)] at this
    linarith
  have h01 : ∀ j a, 0 ≤ F j a := by
    intro j a
    rcases hF.1 j a with h | h <;> rw [h] <;> norm_num
  constructor
  · unfold l1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hS : 0 ≤ ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), F j a :=
      Finset.sum_nonneg fun a _ => h01 j a
    have a1 : |(F - Fstar sig) j (sig j)| =
        ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), F j a := by
      show |F j (sig j) - (if sig j = sig j then (1 : ℝ) else 0)| = _
      rw [if_pos rfl, hdiag j, show ∀ S : ℝ, 1 - S - 1 = -S from fun S => by ring, abs_neg,
        abs_of_nonneg hS]
    have a2 : ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), |(F - Fstar sig) j a| =
        ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), F j a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      show |F j a - (if sig j = a then (1 : ℝ) else 0)| = _
      rw [if_neg (fun e => (Finset.mem_filter.mp ha).2 e.symm), sub_zero, abs_of_nonneg (h01 j a)]
    have s := split (fun a => |(F - Fstar sig) j a|) (sig j)
    beta_reduce at s
    rw [s, a1, a2]
    ring
  · unfold eta ipObj
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have s1 := split (fun a => ‖hbar mu sig g j - mu a‖ ^ 2 * F j a) (sig j)
    beta_reduce at s1
    have s2 : ∑ a, ‖hbar mu sig g j - mu a‖ ^ 2 * Fstar sig j a =
        ‖hbar mu sig g j - mu (sig j)‖ ^ 2 := by
      unfold Fstar
      simp
    have t : ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j),
        ‖hbar mu sig g j - mu a‖ ^ 2 * F j a =
        ‖hbar mu sig g j - mu (sig j)‖ ^ 2 *
          ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), F j a +
        -8 * ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), beta mu sig g j a * F j a := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hc mu sig g j a]
      ring
    rw [s1, s2, t, hdiag j]
    ring

end HiddenIntSDPAux

theorem solution {n k d : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (mu : Fin k → EuclideanSpace ℝ (Fin d))
    (sig : Fin n → Fin k) (hbal : Balanced n k sig) (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    IP1 mu sig g = oracleErr mu sig g := by
  classical
  open HiddenIntSDPAux in
  unfold IP1 oracleErr
  congr 1
  ext v
  constructor
  · rintro ⟨X, hX, hobj, rfl⟩
    obtain ⟨F, hFdef⟩ : ∃ F : Matrix (Fin n) (Fin k) ℝ, F = fun j a =>
        if a = sig j then 1 - ∑ b ∈ Finset.univ.filter (fun b => b ≠ sig j), X j b else X j a :=
      ⟨_, rfl⟩
    have hFX : ∀ j a, a ≠ sig j → F j a = X j a := by
      intro j a h
      rw [hFdef]
      exact if_neg h
    have hFd : ∀ j, F j (sig j) = 1 - ∑ b ∈ Finset.univ.filter (fun b => b ≠ sig j), X j b := by
      intro j
      rw [hFdef]
      exact if_pos rfl
    have hsumeq : ∀ j, ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), F j a =
        ∑ a ∈ Finset.univ.filter (fun a => a ≠ sig j), X j a := fun j =>
      Finset.sum_congr rfl fun a ha => hFX j a (Finset.mem_filter.mp ha).2
    have hFa : IsAssignment F := by
      refine ⟨fun j a => ?_, fun j => ?_⟩
      · by_cases h : a = sig j
        · rw [h, hFd]
          rcases zero_one_sum _ (fun b => X j b)
            (fun b hb => hX.1 j b (Finset.mem_filter.mp hb).2) (hX.2 j) with h0 | h1
          · right; rw [h0]; ring
          · left; rw [h1]; ring
        · rw [hFX j a h]
          exact hX.1 j a h
      · rw [split (F j) (sig j), hsumeq, hFd]
        ring
    obtain ⟨f1, f2⟩ := assign_facts mu sig g F hFa
    have hobjeq : ipObj mu sig g F = ipObj mu sig g X := by
      unfold ipObj
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a ha => by
        rw [hFX j a (Finset.mem_filter.mp ha).2]
    refine ⟨F, hFa, ?_, ?_⟩
    · rw [hobjeq] at f2
      linarith
    · rw [f1]
      exact Finset.sum_congr rfl fun j _ => (hsumeq j).symm
  · rintro ⟨F, hF, hle, rfl⟩
    obtain ⟨f1, f2⟩ := assign_facts mu sig g F hF
    refine ⟨F, ⟨fun j a _ => hF.1 j a, fun j => ?_⟩, by linarith, f1⟩
    have h1 := hF.2 j
    rw [split (F j) (sig j)] at h1
    have h0 : 0 ≤ F j (sig j) := by
      rcases hF.1 j (sig j) with h | h <;> rw [h] <;> norm_num
    linarith
