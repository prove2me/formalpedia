-- Prove2me | solution 1 for StretchDepth.sampling_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:30:44.075218+00:00
-- url     : https://prove2.me/submissions/e9f91ab8-0410-4c1e-ad75-e348b0cc181f

import Definitions.hex_71.hex_40.Def_StretchDepth_PartialAssign

open StretchDepth

theorem solution {n N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : PartialAssign n N) :
    restrWeight p ρ = probGS p fun G S => freeOn G S = ρ := by
  classical
  have hN : (2 : ℝ) ^ N ≠ 0 := by positivity
  have hcard : (Fintype.card (Bits N) : ℝ) = 2 ^ N := by simp
  -- the weight of `(G, S)` factors over inputs `w` as `f S w (G w)`
  set f : Finset (Bits n) → Bits n → Bits N → ℝ := fun S w z =>
    (if w ∈ S then p else 1 - p) *
      (if (if w ∈ S then (none : Option (Bits N)) else some z) = ρ w then 1 else 0) / 2 ^ N
    with hf
  have hterm : ∀ G S, setWeight p S * (if freeOn G S = ρ then (1 : ℝ) else 0) /
      2 ^ (N * 2 ^ n) = ∏ w, f S w (G w) := by
    intro G S
    have hfun : (freeOn G S = ρ) ↔ ∀ w, (if w ∈ S then none else some (G w)) = ρ w := by
      rw [funext_iff]; rfl
    have hind : (if freeOn G S = ρ then (1 : ℝ) else 0) =
        ∏ w, (if (if w ∈ S then (none : Option (Bits N)) else some (G w)) = ρ w then 1 else 0) := by
      rw [Finset.prod_ite_zero, Finset.prod_const_one]
      simp only [hfun, Finset.mem_univ, true_imp_iff]
    have hpow : (2 : ℝ) ^ (N * 2 ^ n) = ∏ _w : Bits n, (2 : ℝ) ^ N := by
      rw [Finset.prod_const, Finset.card_univ]
      simp [pow_mul]
    rw [hind, hpow, setWeight, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  have hinner : ∀ S w, ∑ z, f S w z =
      if w ∈ S then (if ρ w = none then p else 0)
      else (if ρ w = none then 0 else (1 - p) / 2 ^ N) := by
    intro S w
    by_cases hw : w ∈ S
    · simp only [hf, hw, if_true]
      by_cases hr : ρ w = none
      · simp [hr, Finset.sum_const, Finset.card_univ]
        field_simp
      · have : ¬ (none = ρ w) := fun h => hr h.symm
        simp [this, hr]
    · simp only [hf, hw, if_false]
      cases hr : ρ w with
      | none => simp
      | some z0 =>
        rw [Finset.sum_eq_single z0]
        · simp
        · intro b _ hb; simp [hb]
        · simp
  have hR : (probGS p fun G S => freeOn G S = ρ) = ∑ G : Bits n → Bits N, ∑ S : Finset (Bits n), ∏ w, f S w (G w) := by
    unfold probGS avgGS
    refine Finset.sum_congr rfl fun G _ => Finset.sum_congr rfl fun S _ => ?_
    rw [← hterm]
    simp only []
    congr
  rw [hR]
  rw [Finset.sum_comm]
  simp_rw [← Fintype.prod_sum, hinner]
  rw [restrWeight]
  have key := Fintype.prod_add (fun w => if ρ w = none then p else (0 : ℝ))
    (fun w => if ρ w = none then (0 : ℝ) else (1 - p) / 2 ^ N)
  have hl : ∀ w, ((if ρ w = none then p else (0 : ℝ)) +
      (if ρ w = none then (0 : ℝ) else (1 - p) / 2 ^ N)) =
      (if ρ w = none then p else (1 - p) / 2 ^ N) := by
    intro w; split_ifs <;> simp
  simp_rw [hl] at key
  rw [key]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.prod_mul_prod_compl S]
  congr 1 <;> refine Finset.prod_congr rfl fun w hw => ?_ <;> simp_all [Finset.mem_compl]
