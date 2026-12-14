-- Prove2me | solution 1 for RenyiGapFreeGirth.display_68_69
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:43:04.338669+00:00
-- url     : https://prove2.me/submissions/90b0f34f-0e29-4926-bf3e-074f31d42b4d

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel

open Matrix
open scoped ComplexOrder

open RenyiGapFreeGirth

namespace P2M_8715dada

theorem majorized_of_perm_avg {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]
    (x y : α → ℝ) (π : β → Equiv.Perm α)
    (hx : ∀ i, x i = (Fintype.card β : ℝ)⁻¹ * ∑ m, y (π m i)) : Majorized x y := by
  have hN : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hsum : ∀ s : Finset α, ∑ i ∈ s, x i =
      (Fintype.card β : ℝ)⁻¹ * ∑ m, ∑ i ∈ s, y (π m i) := by
    intro s
    simp_rw [hx, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  have hbdd : ∀ j, BddAbove ((fun s : Finset α => ∑ i ∈ s, y i) '' {s | s.card = j}) := fun j =>
    (Set.toFinite _).bddAbove
  refine ⟨fun j hj => ?_, ?_⟩
  · unfold topSum
    obtain ⟨s0, -, hs0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α))
      (by simpa using hj)
    apply csSup_le (Set.Nonempty.image _ ⟨s0, hs0⟩)
    rintro _ ⟨s, hs, rfl⟩
    simp only
    rw [hsum]
    have hle : ∀ m, ∑ i ∈ s, y (π m i) ≤
        sSup ((fun s : Finset α => ∑ i ∈ s, y i) '' {s | s.card = j}) := by
      intro m
      apply le_csSup (hbdd j)
      refine ⟨s.map (π m).toEmbedding, by simpa using hs, ?_⟩
      simp [Finset.sum_map]
    calc (Fintype.card β : ℝ)⁻¹ * ∑ m, ∑ i ∈ s, y (π m i)
        ≤ (Fintype.card β : ℝ)⁻¹ * ∑ _m : β,
            sSup ((fun s : Finset α => ∑ i ∈ s, y i) '' {s | s.card = j}) := by
          gcongr with m; exact hle m
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  · rw [hsum Finset.univ]
    rw [Finset.sum_congr rfl (fun m _ => Equiv.sum_comp (π m) y)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

def tau (a b n : ℕ) : ℕ :=
  if 1 ≤ n ∧ n ≤ a then n + (a + b) else if a + b + 1 ≤ n ∧ n ≤ 2 * a + b then n - (a + b) else n

theorem tau_invol (a b n : ℕ) : tau a b (tau a b n) = n := by
  unfold tau; split_ifs <;> omega

theorem tau_lt (a b N n : ℕ) (hN : 2 * a + b < N) (hn : n < N) : tau a b n < N := by
  unfold tau; split_ifs <;> omega

/-- The involution of `Fin N` swapping `i ↔ i + (a+b)` for `1 ≤ i ≤ a`. -/
def sig (a b N : ℕ) (hN : 2 * a + b < N) : Equiv.Perm (Fin N) :=
  Function.Involutive.toPerm (fun i => ⟨tau a b i.val, tau_lt a b N i.val hN i.isLt⟩)
    (fun i => Fin.ext (tau_invol a b i.val))

theorem sig_val (a b N : ℕ) (hN : 2 * a + b < N) (i : Fin N) :
    (sig a b N hN i).val = tau a b i.val := rfl

theorem pointwise (K : ℝ) (a b M n : ℕ) (hM : 2 * a + b = M) :
    (if n = 0 then 1 / K else if n ≤ M then 1 / K ^ 2 else 0) =
      (1 / 2 : ℝ) * ((if n = 0 then 1 / K else if n ≤ a then 2 / K ^ 2
          else if n ≤ a + b then 1 / K ^ 2 else 0) +
        (if tau a b n = 0 then 1 / K else if tau a b n ≤ a then 2 / K ^ 2
          else if tau a b n ≤ a + b then 1 / K ^ 2 else 0)) := by
  unfold tau
  split_ifs <;> first | omega | ring

theorem sum2 (A B : ℝ) (a N : ℕ) (hN : a + 1 ≤ N) :
    ∑ i ∈ Finset.range N, (if i = 0 then A else if i ≤ a then B else 0) = A + a * B := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range m,
      (if a + 1 + x = 0 then A else if a + 1 + x ≤ a then B else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (by omega), if_neg (by omega)]
  rw [h0, add_zero, Finset.sum_range_succ']
  have h1 : ∑ x ∈ Finset.range a,
      (if x + 1 = 0 then A else if x + 1 ≤ a then B else 0) = a * B := by
    rw [Finset.sum_congr rfl (g := fun _ => B)]
    · simp
    · intro x hx
      rw [Finset.mem_range] at hx
      rw [if_neg (by omega), if_pos (by omega)]
  rw [h1]
  simp
  ring

end P2M_8715dada

open P2M_8715dada in
theorem solution (k γ : ℕ) (hk : 1 ≤ k) (hγ : 2 ≤ γ) :
    Majorized (wProf k γ) (vProf k γ) ∧
    (∀ r : ℕ, 1 ≤ r → Majorized (vecPow (wProf k γ) r) (vecPow (vProf k γ) r)) ∧
    (∀ u : ℝ, 0 ≤ u →
      renyiVec ((2 + u : ℝ) : WithTop ℝ) (wProf k γ) =
        2 * Real.log (Kof k γ)
          - Real.log ((Kof k γ : ℝ) ^ u + 1 - 1 / (Kof k γ)) / (1 + u)) := by
  have hs : 2 * γ * k ≤ 4 * γ * k ^ 2 := by
    have h1 : k ≤ 2 * k ^ 2 := by nlinarith
    calc 2 * γ * k ≤ 2 * γ * (2 * k ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 4 * γ * k ^ 2 := by ring
  have hKK : Kof k γ ≤ Kof k γ * Kof k γ := Nat.le_mul_self _
  have hkey : 2 * (2 * (γ - 1) * γ * k ^ 2) + (4 * γ * k ^ 2 - 2 * γ * k)
      = Kof k γ * Kof k γ - Kof k γ := by
    have hKK' := hKK
    rw [Kof] at hKK' ⊢
    zify [(by omega : 1 ≤ γ), hs, hKK']
    ring
  have hKpos : 0 < Kof k γ := by
    unfold Kof; have : 0 < γ := by omega
    positivity
  have hN : 2 * (2 * (γ - 1) * γ * k ^ 2) + (4 * γ * k ^ 2 - 2 * γ * k)
      < Kof k γ * Kof k γ := by rw [hkey]; omega
  set σ := sig (2 * (γ - 1) * γ * k ^ 2) (4 * γ * k ^ 2 - 2 * γ * k) (Kof k γ * Kof k γ) hN
    with hσ
  have hw : ∀ i, wProf k γ i = (1/2 : ℝ) * (vProf k γ i + vProf k γ (σ i)) := by
    intro i
    exact pointwise _ _ _ _ i.val hkey
  refine ⟨?_, ?_, ?_⟩
  · apply majorized_of_perm_avg (β := Bool) _ _ (fun m => cond m σ (Equiv.refl _))
    intro i
    rw [hw i, Fintype.sum_bool]
    simp
    ring
  · intro r hr
    apply majorized_of_perm_avg (β := Fin r → Bool) _ _
      (fun S => Equiv.piCongrRight (fun j => cond (S j) σ (Equiv.refl _)))
    intro f
    have hcard : (Fintype.card (Fin r → Bool) : ℝ) = 2 ^ r := by simp
    rw [hcard]
    simp only [vecPow]
    have h1 : ∀ j : Fin r, wProf k γ (f j) =
        (1/2 : ℝ) * ∑ t : Bool, vProf k γ (cond t σ (Equiv.refl _) (f j)) := by
      intro j; rw [hw, Fintype.sum_bool]; simp; ring
    rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib, Fintype.prod_sum]
    simp [Equiv.piCongrRight_apply]
  · intro u hu
    show (if (2 + u : ℝ) = 1 then ∑ i, Real.negMulLog (wProf k γ i)
      else (1 - (2 + u : ℝ))⁻¹ * Real.log (∑ i, wProf k γ i ^ (2 + u : ℝ))) = _
    rw [if_neg (by linarith)]
    set K : ℝ := (Kof k γ : ℝ) with hKdef
    have hK4 : (4 : ℝ) ≤ K := by
      have : 4 ≤ Kof k γ := by
        unfold Kof
        calc 4 = 2 * 2 * 1 := by norm_num
          _ ≤ 2 * γ * k := Nat.mul_le_mul (Nat.mul_le_mul_left _ hγ) hk
      rw [hKdef]; exact_mod_cast this
    have hKpos : 0 < K := by linarith
    have h2u : (2 + u : ℝ) ≠ 0 := by linarith
    have hterm : ∀ i : Fin (Kof k γ * Kof k γ), wProf k γ i ^ (2 + u : ℝ) =
        (fun n : ℕ => if n = 0 then (1 / K) ^ (2 + u : ℝ)
          else if n ≤ Kof k γ * Kof k γ - Kof k γ then (1 / K ^ 2) ^ (2 + u : ℝ) else 0) i.val := by
      intro i
      simp only [wProf]
      split_ifs <;> first | rfl | simp [Real.zero_rpow h2u]
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => if n = 0 then (1 / K) ^ (2 + u : ℝ)
          else if n ≤ Kof k γ * Kof k γ - Kof k γ then (1 / K ^ 2) ^ (2 + u : ℝ) else 0)
          (Kof k γ * Kof k γ)]
    rw [sum2 _ _ _ _ (by omega)]
    have hcast : ((Kof k γ * Kof k γ - Kof k γ : ℕ) : ℝ) = K ^ 2 - K := by
      rw [Nat.cast_sub hKK]; push_cast; ring
    rw [hcast]
    have hE : (1 / K) ^ (2 + u : ℝ) = (K ^ 2 * K ^ u)⁻¹ := by
      rw [one_div, Real.inv_rpow hKpos.le, Real.rpow_add hKpos, Real.rpow_two]
    have hE2 : (1 / K ^ 2) ^ (2 + u : ℝ) = (1 / K) ^ (2 + u : ℝ) * (1 / K) ^ (2 + u : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
    rw [hE2, hE]
    have ht : 0 < K ^ u := Real.rpow_pos_of_pos hKpos u
    set t : ℝ := K ^ u with htdef
    have hX : 0 < t + 1 - 1 / K := by
      have : 1 / K ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hKpos (by norm_num)]; linarith
      linarith
    have hsum : (K ^ 2 * t)⁻¹ + (K ^ 2 - K) * ((K ^ 2 * t)⁻¹ * (K ^ 2 * t)⁻¹)
        = (t + 1 - 1 / K) / (K ^ 2 * t ^ 2) := by
      field_simp
      ring
    rw [hsum, Real.log_div hX.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, htdef, Real.log_rpow hKpos u]
    have h1u : (1 + u : ℝ) ≠ 0 := by linarith
    have h3 : (1 - (2 + u) : ℝ) = -(1 + u) := by ring
    rw [h3]
    field_simp
    ring
