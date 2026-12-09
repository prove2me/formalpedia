-- Prove2me | solution 1 for Noba2021.Bridges.discountedMeshError
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:21:55.515399+00:00
-- url     : https://prove2.me/submissions/ec2b7c06-22aa-4920-87d7-71701847c9dd

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (q C : ℝ) (hq : 0 ≤ q) (hC : 0 ≤ C) (T : ℝ≥0)
    (e : ℝ → ℝ) (he : ∀ t, 0 ≤ e t)
    (ht : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0)) :
    let δ (n : ℕ) := (T:ℝ)/((n:ℝ)+1)
    let E (n : ℕ) := δ n*e (δ n)+C*(Real.exp (q*δ n)-(1+q*δ n))
    (∀ n, 0 ≤ E n) ∧ Tendsto (fun n : ℕ => ((n:ℝ)+1)*E n) atTop (𝓝 0) := by
  dsimp only
  let δ (n : ℕ) := (T:ℝ)/((n:ℝ)+1)
  let R (t : ℝ) := Real.exp (q*t)-(1+q*t)
  have hD (n : ℕ) : 0 ≤ δ n := by unfold δ; positivity
  have hR (t : ℝ) : 0 ≤ R t := by unfold R; linarith [Real.add_one_le_exp (q*t)]
  refine ⟨fun n => add_nonneg (mul_nonneg (hD n) (he _)) (mul_nonneg hC (hR _)),?_⟩
  by_cases hT : T=0
  · subst T; simp [δ]
  have hδp (n : ℕ) : 0 < δ n :=
    div_pos (by exact_mod_cast (pos_iff_ne_zero.mpr hT : 0 < T)) (by positivity)
  have hd : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,mul_zero,div_eq_mul_inv,one_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T:ℝ)
  have hd' : Tendsto δ atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd,Eventually.of_forall hδp⟩
  have hR₀ : R 0=0 := by simp [R]
  have hR' : HasDerivAt R 0 0 := by
    have H := (hasDerivAt_id (0:ℝ)).const_mul q
    have H₁ := (Real.hasDerivAt_exp (q*0)).comp 0 H
    have H₂ := H.const_add 1
    change HasDerivAt ((fun x : ℝ => Real.exp (q*x)) - fun x => 1+q*x) 0 0
    simpa [Function.comp_def] using H₁.sub H₂
  have Hr : Tendsto (fun t => R t/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [hR₀,zero_add,sub_zero,div_eq_mul_inv,smul_eq_mul,mul_comm] using hR'.tendsto_slope_zero_right
  have hAll := ((ht.comp hd').add ((Hr.comp hd').const_mul C)).const_mul (T:ℝ)
  have hEq (n : ℕ) : ((n:ℝ)+1)*(δ n*e (δ n)+C*R (δ n)) =
      (T:ℝ)*(e (δ n)+C*(R (δ n)/δ n)) := by
    have hmul : ((n:ℝ)+1)*δ n = T := by
      unfold δ; field_simp
    calc
      _ = ((n:ℝ)+1)*δ n * (e (δ n)+C*(R (δ n)/δ n)) := by
        field_simp [(hδp n).ne'] <;> ring
      _ = _ := by rw [hmul]
  simpa only [mul_zero,add_zero,Function.comp_def,← hEq,R] using hAll
