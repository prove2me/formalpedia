-- Prove2me | solution 2 for LefebvreVariations.kissing_number_three_lower
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T21:55:14.42064+00:00
-- url     : https://prove2.me/submissions/23398096-691c-4d40-a099-04de370918d5

import Mathlib
import Definitions.hex_77.hex_0a.Def_KissingNumber
open KissingNumber
open scoped InnerProductSpace

noncomputable def ι {d : ℕ} (N : ℕ) (v : Fin d → ℤ) : Ambient d :=
  (Real.sqrt N)⁻¹ • (WithLp.toLp 2 (fun i => (v i : ℝ)))

lemma ι_inner {d : ℕ} (N : ℕ) (hN : 0 < N) (v w : Fin d → ℤ) :
    ⟪ι N v, ι N w⟫_ℝ = ((∑ i, v i * w i : ℤ) : ℝ) / N := by
  have hs : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  simp only [ι, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv, ← hs]; ring

lemma ι_norm {d : ℕ} (N : ℕ) (hN : 0 < N) (v : Fin d → ℤ) (hv : ∑ i, v i * v i = N) :
    ‖ι N v‖ = 1 := by
  have h := ι_inner N hN v v
  rw [hv, real_inner_self_eq_norm_sq] at h
  push_cast at h
  rw [div_self (by exact_mod_cast hN.ne')] at h
  have := norm_nonneg (ι N v)
  nlinarith [sq_nonneg (‖ι N v‖ - 1)]

lemma ι_inj {d : ℕ} (N : ℕ) (hN : 0 < N) : Function.Injective (ι (d := d) N) := by
  intro v w h
  have hc : (Real.sqrt N)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hN))
  simp only [ι] at h
  have h2 := smul_right_injective _ hc h
  funext i
  have := congrArg (fun x : Ambient d => x i) h2
  simp at this
  exact_mod_cast this

theorem kiss_of (d N : ℕ) (hN : 0 < N) (S : List (Fin d → ℤ))
    (hnorm : ∀ v ∈ S, ∑ i, v i * v i = N)
    (hinner : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → 2 * ∑ i, v i * w i ≤ N)
    (hnodup : S.Nodup) : (S.length : ℕ∞) ≤ kissingNumber d := by
  classical
  let C : KissingConfig d :=
    { points := (S.map (ι N)).toFinset
      unit_norm := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        exact ι_norm N hN v (hnorm v hv)
      inner_le := by
        intro x hx y hy hxy
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        rw [ι_inner N hN, div_le_iff₀ (by exact_mod_cast hN)]
        have := hinner v hv w hw (fun h => hxy (by rw [h]))
        have : (2 : ℝ) * ((∑ i, v i * w i : ℤ) : ℝ) ≤ N := by exact_mod_cast this
        linarith }
  have hcard : C.points.card = S.length := by
    show (S.map (ι N)).toFinset.card = S.length
    rw [List.toFinset_card_of_nodup (hnodup.map (ι_inj N hN)), List.length_map]
  rw [← hcard]
  exact le_iSup (fun C : KissingConfig d => (C.points.card : ℕ∞)) C

/-- vectors with exactly two nonzero entries `±a` -/
def twoNZ (d : ℕ) (a : ℤ) : List (Fin d → ℤ) :=
  (List.finRange d).flatMap fun i => (List.finRange d).flatMap fun j =>
    if i < j then [a, -a].flatMap fun s => [a, -a].map fun t =>
      fun k => if k = i then s else if k = j then t else 0
    else []

lemma S_len : (twoNZ 3 1).length = 12 := by decide +kernel

theorem solution : (12 : ℕ∞) ≤ kissingNumber 3 := by
  have h := kiss_of 3 2 (by norm_num) (twoNZ 3 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [S_len] at h
  exact_mod_cast h
