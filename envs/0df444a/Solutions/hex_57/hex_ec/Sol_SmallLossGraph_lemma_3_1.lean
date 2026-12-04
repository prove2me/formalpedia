-- Prove2me | solution 1 for SmallLossGraph.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T05:22:41.355656+00:00
-- url     : https://prove2.me/submissions/0b02e6fa-045f-4ff0-ad08-de0490801d43

import Mathlib
import Definitions.hex_dc.hex_fb.Def_SmallLossGraph_Protocol
import Definitions.hex_7b.hex_15.Def_SmallLossGraph_Freezing

open scoped BigOperators

namespace SL31Aux

open SmallLossGraph

theorem c33 {d : ℕ} (G : SimpleGraph (Fin d)) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (γ : ℝ) (hγ : 0 < γ) :
    ∑ i ∈ propFrozen G p γ (γ / 3), p i ≤ 3 * ∑ i ∈ frozen0 G p γ, p i := by
  classical
  obtain ⟨γ', hγ'⟩ : ∃ γ' : ℝ, γ' = γ / 3 := ⟨_, rfl⟩
  rw [← hγ']
  have hγ'0 : 0 < γ' := by rw [hγ']; linarith
  have hUs : ∀ n, frozenBefore G p γ γ' (n + 2) = frozenBefore G p γ γ' (n + 1) ∪ propStep G p γ' (frozenBefore G p γ γ' (n + 1)) := fun n => rfl
  have hmono : Monotone (frozenBefore G p γ γ') := by
    apply monotone_nat_of_le_succ
    intro n
    rcases n with _ | n
    · intro x hx
      exact absurd (show x ∈ (∅ : Finset (Fin d)) from hx) (by simp)
    · intro x hx
      have h2 : x ∈ frozenBefore G p γ γ' (n + 2) := by
        rw [hUs n]
        exact Finset.mem_union_left _ hx
      exact h2
  have hsub : ∀ a b : ℕ, a ≤ b → ∀ x, x ∈ frozenBefore G p γ γ' (a) → x ∈ frozenBefore G p γ γ' (b) := fun a b hab x hx => hmono hab hx
  have hPex : ∀ i, i ∈ propFrozen G p γ γ' → ∃ m, i ∈ propStep G p γ' (frozenBefore G p γ γ' (m + 1)) := by
    intro i hi
    obtain ⟨k, hk1, hk⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact ⟨m, hk⟩
  choose! k hk using hPex
  have hps : ∀ (V : Finset (Fin d)) (i : Fin d), i ∈ propStep G p γ' V →
      i ∉ V ∧ ∑ j ∈ closedNbhd G i \ V, p j < γ' := fun V i h => (Finset.mem_filter.mp h).2
  have hF0 : ∀ j, j ∈ frozen0 G p γ ↔ ∑ i ∈ closedNbhd G j, p i < γ := fun j =>
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have nbs : ∀ i j, j ∈ closedNbhd G i → i ∈ closedNbhd G j := by
    intro i j h
    rcases (Finset.mem_filter.mp h).2 with h1 | h1
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h1.symm⟩
  have key1 : ∀ i ∈ propFrozen G p γ γ', 2 * γ' * p i ≤
      ∑ j ∈ (closedNbhd G i).filter (fun j => j ∈ frozenBefore G p γ γ' (k i + 1)), p i * p j := by
    intro i hi
    obtain ⟨hnot, hlt⟩ := hps _ i (hk i hi)
    have hi0 : i ∉ frozen0 G p γ := fun h => hnot (hsub 1 (k i + 1) (by omega) i h)
    have hge : γ ≤ ∑ j ∈ closedNbhd G i, p j := not_lt.mp (fun h => hi0 ((hF0 i).mpr h))
    have hsplit := Finset.sum_filter_add_sum_filter_not (closedNbhd G i)
      (fun j => j ∈ frozenBefore G p γ γ' (k i + 1)) p
    have hout : (∑ j ∈ (closedNbhd G i).filter (fun j => ¬ j ∈ frozenBefore G p γ γ' (k i + 1)), p j) ≤
        ∑ j ∈ closedNbhd G i \ frozenBefore G p γ γ' (k i + 1), p j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_sdiff.mpr (Finset.mem_filter.mp hj)) (fun j _ _ => hp j)
    rw [← Finset.mul_sum]
    have h2 : 2 * γ' ≤ ∑ j ∈ (closedNbhd G i).filter (fun j => j ∈ frozenBefore G p γ γ' (k i + 1)), p j := by
      linarith
    linarith [mul_le_mul_of_nonneg_right h2 (hp i)]
  obtain ⟨SP, hSP⟩ : ∃ SP : ℝ, SP = ∑ i ∈ propFrozen G p γ γ', p i := ⟨_, rfl⟩
  obtain ⟨SF, hSF⟩ : ∃ SF : ℝ, SF = ∑ i ∈ frozen0 G p γ, p i := ⟨_, rfl⟩
  have stepA : 2 * γ' * SP ≤ ∑ i ∈ propFrozen G p γ γ',
      ∑ j ∈ (closedNbhd G i).filter (fun j => j ∈ frozenBefore G p γ γ' (k i + 1)), p i * p j := by
    rw [hSP, Finset.mul_sum]
    exact Finset.sum_le_sum key1
  have swap : (∑ i ∈ propFrozen G p γ γ',
      ∑ j ∈ (closedNbhd G i).filter (fun j => j ∈ frozenBefore G p γ γ' (k i + 1)), p i * p j) =
      ∑ j ∈ (Finset.univ : Finset (Fin d)), ∑ i ∈ (propFrozen G p γ γ').filter
        (fun i => j ∈ closedNbhd G i ∧ j ∈ frozenBefore G p γ γ' (k i + 1)), p i * p j := by
    apply Finset.sum_comm'
    intro i j
    simp only [Finset.mem_filter, Finset.mem_univ, and_true]
  have hb : ∀ j : Fin d, (∑ i ∈ (propFrozen G p γ γ').filter
        (fun i => j ∈ closedNbhd G i ∧ j ∈ frozenBefore G p γ γ' (k i + 1)), p i * p j) ≤
      (if j ∈ frozen0 G p γ then γ * p j else 0) +
        (if j ∈ propFrozen G p γ γ' then γ' * p j else 0) := by
    intro j
    rw [← Finset.sum_mul]
    have h4 : 0 ≤ (if j ∈ propFrozen G p γ γ' then γ' * p j else 0) := by
      split_ifs
      · exact mul_nonneg hγ'0.le (hp j)
      · exact le_refl _
    by_cases hj0 : j ∈ frozen0 G p γ
    · rw [if_pos hj0]
      have h1 : (∑ i ∈ (propFrozen G p γ γ').filter
          (fun i => j ∈ closedNbhd G i ∧ j ∈ frozenBefore G p γ γ' (k i + 1)), p i) ≤
          ∑ i ∈ closedNbhd G j, p i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => nbs i j (Finset.mem_filter.mp hi).2.1) (fun i _ _ => hp i)
      have h2 := (hF0 j).mp hj0
      have h3 := mul_le_mul_of_nonneg_right (show (∑ i ∈ (propFrozen G p γ γ').filter
          (fun i => j ∈ closedNbhd G i ∧ j ∈ frozenBefore G p γ γ' (k i + 1)), p i) ≤ γ by linarith) (hp j)
      linarith
    · rw [if_neg hj0, zero_add]
      by_cases hfro : ∃ n, j ∈ frozenBefore G p γ γ' (n)
      · obtain ⟨n, hn_eq⟩ : ∃ n, Nat.find hfro = n := ⟨_, rfl⟩
        have hn := Nat.find_spec hfro
        rw [hn_eq] at hn
        rcases n with _ | _ | m
        · exact absurd (show j ∈ (∅ : Finset (Fin d)) from hn) (by simp)
        · exact absurd (show j ∈ frozen0 G p γ from hn) hj0
        · have hn' : j ∈ frozenBefore G p γ γ' (m + 1) ∪ propStep G p γ' (frozenBefore G p γ γ' (m + 1)) := hn
          rcases Finset.mem_union.mp hn' with h | h
          · exfalso
            have := Nat.find_min' hfro h
            omega
          · have jP : j ∈ propFrozen G p γ γ' :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, m + 1, by omega, h⟩
            obtain ⟨_, hlt⟩ := hps _ j h
            rw [if_pos jP]
            have sub : (∑ i ∈ (propFrozen G p γ γ').filter
                (fun i => j ∈ closedNbhd G i ∧ j ∈ frozenBefore G p γ γ' (k i + 1)), p i) ≤
                ∑ i ∈ closedNbhd G j \ frozenBefore G p γ γ' (m + 1), p i := by
              apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hp i)
              intro i hi
              obtain ⟨hiP, hjN, hjU⟩ := Finset.mem_filter.mp hi
              have hle := Nat.find_min' hfro hjU
              rw [hn_eq] at hle
              have hiU := (hps _ i (hk i hiP)).1
              exact Finset.mem_sdiff.mpr ⟨nbs i j hjN,
                fun hc => hiU (hsub (m + 1) (k i + 1) (by omega) i hc)⟩
            exact mul_le_mul_of_nonneg_right (by linarith) (hp j)
      · have hz : (∑ i ∈ (propFrozen G p γ γ').filter
            (fun i => j ∈ closedNbhd G i ∧ j ∈ frozenBefore G p γ γ' (k i + 1)), p i) = 0 :=
          Finset.sum_eq_zero (fun i hi => absurd ⟨_, (Finset.mem_filter.mp hi).2.2⟩ hfro)
        rw [hz, zero_mul]
        exact h4
  have hsumb : (∑ j ∈ (Finset.univ : Finset (Fin d)),
      ((if j ∈ frozen0 G p γ then γ * p j else 0) +
        (if j ∈ propFrozen G p γ γ' then γ' * p j else 0))) = γ * SF + γ' * SP := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.univ_inter, ← Finset.mul_sum, ← Finset.mul_sum, hSF, hSP]
  have tot : 2 * γ' * SP ≤ γ * SF + γ' * SP := by
    rw [← hsumb]
    refine stepA.trans ?_
    rw [swap]
    exact Finset.sum_le_sum (fun j _ => hb j)
  rw [← hSP, ← hSF]
  rw [hγ'] at tot
  by_contra h
  push_neg at h
  nlinarith [mul_pos hγ (sub_pos.mpr h)]

end SL31Aux

open SmallLossGraph

theorem solution {d : ℕ} (G : SimpleGraph (Fin d)) (α : ℕ) (hα : IndepBound G α)
    (p : Fin d → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (ε' : ℝ) (hε' : 0 < ε') :
    ∑ i ∈ frozen G p (gamma ε' α) (gammaPrime ε' α), p i ≤ ε' ∧
      (ε' < 1 → ∀ i, i ∉ frozen G p (gamma ε' α) (gammaPrime ε' α) →
        sampling G p (gamma ε' α) (gammaPrime ε' α) i ≤ p i / (1 - ε')) := by
  classical
  by_cases hα0 : α = 0
  · have hemp : ∀ i : Fin d, False := by
      intro i
      have h := hα {i} (by
        intro x hx y hy hxy
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
        exact absurd (hx.trans hy.symm) hxy)
      rw [Finset.card_singleton] at h
      omega
    exact ⟨by rw [Finset.sum_eq_zero (fun i _ => (hemp i).elim)]; exact hε'.le,
      fun _ i _ => (hemp i).elim⟩
  · have hαpos : (0 : ℝ) < α := by exact_mod_cast Nat.pos_of_ne_zero hα0
    obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = gamma ε' α := ⟨_, rfl⟩
    have hγ : 0 < γ := by rw [hγdef]; unfold gamma; positivity
    have hgp : gammaPrime ε' α = γ / 3 := by rw [hγdef]; rfl
    rw [hgp, ← hγdef]
    have hαγ : (α : ℝ) * γ = ε' / 4 := by rw [hγdef]; unfold gamma; field_simp
    have c := SL31Aux.c33 G p hp0 γ hγ
    have hF0 : ∀ j, j ∈ frozen0 G p γ ↔ ∑ i ∈ closedNbhd G j, p i < γ := fun j =>
      ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    have hF0mass : ∑ i ∈ frozen0 G p γ, p i ≤ α * γ := by
      obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
        ((frozen0 G p γ).powerset.filter (fun s : Finset (Fin d) => G.IsIndepSet (s : Set (Fin d)))) Finset.card
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by intro x hx; simp at hx⟩⟩
      obtain ⟨hIsub0, hIind⟩ := Finset.mem_filter.mp hI
      have hIsub := Finset.mem_powerset.mp hIsub0
      have hcov : ∀ j, j ∈ frozen0 G p γ → ∃ i, i ∈ I ∧ j ∈ closedNbhd G i := by
        intro j hj
        by_contra hno
        push_neg at hno
        have hjI : j ∉ I := fun h =>
          hno j h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
        have hadj : ∀ i ∈ I, ¬ G.Adj i j := fun i hi h =>
          hno i hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
        have hins : insert j I ∈
            (frozen0 G p γ).powerset.filter (fun s : Finset (Fin d) => G.IsIndepSet (s : Set (Fin d))) := by
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.insert_subset hj hIsub), ?_⟩
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with hx | hx <;> rcases hy with hy | hy
          · exact absurd (hx.trans hy.symm) hxy
          · rw [hx]; exact fun h => hadj y hy h.symm
          · rw [hy]; exact hadj x hx
          · exact hIind (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy
        have h1 := hmax _ hins
        have hc : (insert j I).card = I.card + 1 := by simp [hjI]
        omega
      choose! f hf using hcov
      calc ∑ j ∈ frozen0 G p γ, p j
          = ∑ i ∈ I, ∑ j ∈ (frozen0 G p γ).filter (fun j => f j = i), p j :=
            (Finset.sum_fiberwise_of_maps_to (fun j hj => (hf j hj).1) _).symm
        _ ≤ ∑ i ∈ I, γ := by
            apply Finset.sum_le_sum
            intro i hi
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hp0 j))
              ((hF0 i).mp (hIsub hi)).le
            intro j hj
            obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
            rw [← hj2]
            exact (hf j hj1).2
        _ = (I.card : ℝ) * γ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ α * γ := mul_le_mul_of_nonneg_right (by exact_mod_cast hα I hIind) hγ.le
    have hfr : ∑ i ∈ frozen G p γ (γ / 3), p i ≤
        (∑ i ∈ frozen0 G p γ, p i) + ∑ i ∈ propFrozen G p γ (γ / 3), p i := by
      have h1 : ∑ i ∈ frozen G p γ (γ / 3), p i ≤
          ∑ i ∈ frozen0 G p γ ∪ propFrozen G p γ (γ / 3), p i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hp0 i)
        intro i hi
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hi).2
        rcases k with _ | k
        · exact Finset.mem_union_left _ (show i ∈ frozen0 G p γ from hk)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + 1, by omega, hk⟩)
      have hui : (∑ i ∈ frozen0 G p γ ∪ propFrozen G p γ (γ / 3), p i) +
          ∑ i ∈ frozen0 G p γ ∩ propFrozen G p γ (γ / 3), p i =
          (∑ i ∈ frozen0 G p γ, p i) + ∑ i ∈ propFrozen G p γ (γ / 3), p i :=
        Finset.sum_union_inter
      have h0 : 0 ≤ ∑ i ∈ frozen0 G p γ ∩ propFrozen G p γ (γ / 3), p i :=
        Finset.sum_nonneg (fun i _ => hp0 i)
      linarith
    have hS : ∑ i ∈ frozen G p γ (γ / 3), p i ≤ ε' := by linarith
    refine ⟨hS, ?_⟩
    intro h1 i hi
    unfold sampling
    have hpos : ¬ (1 - ∑ j ∈ frozen G p γ (γ / 3), p j ≤ 0) := by linarith
    rw [if_neg hpos, if_neg hi]
    exact div_le_div_of_nonneg_left (hp0 i) (by linarith) (by linarith)
