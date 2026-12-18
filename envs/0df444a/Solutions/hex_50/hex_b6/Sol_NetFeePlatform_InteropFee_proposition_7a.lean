-- Prove2me | solution 1 for NetFeePlatform.InteropFee.proposition_7a
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:09:23.215064+00:00
-- url     : https://prove2.me/submissions/eaefa74d-93dd-42fa-8e25-b45199df82af

import Mathlib
import Definitions.hex_0b.hex_50.Def_NetFeePlatform_InteropFee_Symmetric

open NetFeePlatform.Competition NetFeePlatform.InteropFee

theorem solution {J : ℕ} (hJ : 2 ≤ J) (w c γ lam τ : ℝ) (hw : 0 ≤ w)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ht : NetFeePlatform.Competition.IsEquilibrium w c γ lam (fun _ : Fin J => τ)) :
    τ = c + 1 / (1 - nSym w J τ) - (2 + lam * ((J : ℝ) - 1 - phiSym w J τ)) * γ * nSym w J τ := by
  set j : Fin J := ⟨0, by omega⟩
  set e := Real.exp (-τ) with he
  have hepos : 0 < e := Real.exp_pos _
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  set A := ((J : ℝ) - 1) * e with hA
  have hApos : 0 < A := by positivity
  have hcard : ((Finset.univ.erase j).card : ℝ) = (J : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega)]
    simp
  let u : ℝ → Fin J → ℝ := fun s => Function.update (fun _ => τ) j s
  have hsum : ∀ s, ∑ k, Real.exp (-u s k) = Real.exp (-s) + A := by
    intro s
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have : ∀ k ∈ Finset.univ.erase j, Real.exp (-u s k) = e := by
      intro k hk
      simp [u, Function.update_of_ne (Finset.ne_of_mem_erase hk), he]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hcard]
    simp [u, hA]
  set N : ℝ → ℝ := fun s => Real.exp (-s) / (w + (Real.exp (-s) + A)) with hN
  set O : ℝ → ℝ := fun s => A / (w + (Real.exp (-s) + A)) with hO
  have hD : ∀ s, 0 < w + (Real.exp (-s) + A) := fun s => by
    have := Real.exp_pos (-s); linarith
  have hprof : ∀ s, profit w c γ lam (u s) j = (s + γ * N s + lam * γ * O s - c) * N s := by
    intro s
    unfold profit
    have hdj : demand w (u s) j = N s := by
      simp only [demand, hsum, hN]; simp [u]
    have hdo : ∑ k ∈ Finset.univ.erase j, demand w (u s) k = O s := by
      have : ∀ k ∈ Finset.univ.erase j, demand w (u s) k = e / (w + (Real.exp (-s) + A)) := by
        intro k hk
        simp only [demand, hsum]
        simp [u, Function.update_of_ne (Finset.ne_of_mem_erase hk), he]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hcard, hO]
      simp only [hA]; field_simp
    rw [hdj, hdo]; simp [u]
  -- local maximum at τ
  have hmax : IsLocalMax (fun s => (s + γ * N s + lam * γ * O s - c) * N s) τ := by
    refine Filter.Eventually.of_forall (fun s => ?_)
    have h1 := ht j s
    have h3 : u τ = fun _ => τ := by simp [u]
    show (s + γ * N s + lam * γ * O s - c) * N s ≤ (τ + γ * N τ + lam * γ * O τ - c) * N τ
    rw [← hprof s, ← hprof τ, h3]
    exact h1
  -- derivatives
  have dE : ∀ s, HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-s)) s := fun s => by
    simpa using (hasDerivAt_neg s).exp
  have dD : ∀ s, HasDerivAt (fun s => w + (Real.exp (-s) + A)) (-Real.exp (-s)) s := fun s => by
    simpa using ((dE s).add_const A).const_add w
  have dN : HasDerivAt N ((-e * (w + (e + A)) - e * (-e)) / (w + (e + A)) ^ 2) τ := by
    exact (dE τ).div (dD τ) (hD τ).ne'
  have dO : HasDerivAt O ((0 * (w + (e + A)) - A * (-e)) / (w + (e + A)) ^ 2) τ := by
    exact (hasDerivAt_const τ A).div (dD τ) (hD τ).ne'
  have dF := ((((hasDerivAt_id τ).add (dN.const_mul γ)).add (dO.const_mul (lam * γ))).sub_const
    c).mul dN
  have h0 := hmax.hasDerivAt_eq_zero dF
  -- simplify
  set D := w + (e + A) with hDdef
  have hDpos : 0 < D := hD τ
  have hNt : N τ = e / D := rfl
  have hOt : O τ = A / D := rfl
  simp only [Pi.add_apply, id] at h0
  rw [hNt, hOt] at h0
  have hn : nSym w J τ = e / D := by
    unfold nSym; rw [← he, hDdef, hA]; congr 1; ring
  have hphi : phiSym w J τ = ((J : ℝ) - 1) * (e / D) / (1 - e / D) := by
    unfold phiSym; rw [hn]
  rw [hphi, hn]
  have hDe : D - e = w + A := by rw [hDdef]; ring
  have hDe' : 0 < D - e := by rw [hDe]; linarith
  have hDne : D ≠ 0 := hDpos.ne'
  have hDene : D - e ≠ 0 := hDe'.ne'
  have hX : D ^ 2 - γ * e * (D - e) + lam * γ * A * e
      - (D - e) * (τ * D + γ * e + lam * γ * A - c * D) = 0 := by
    have h0' : e * ((D ^ 2 - γ * e * (D - e) + lam * γ * A * e
      - (D - e) * (τ * D + γ * e + lam * γ * A - c * D)) / D ^ 3) = 0 := by
      rw [← h0]; field_simp; ring
    rcases mul_eq_zero.1 h0' with h | h
    · exact absurd h hepos.ne'
    · rcases div_eq_zero_iff.1 h with h | h
      · exact h
      · exact absurd h (pow_ne_zero 3 hDne)
  have key : c + 1 / (1 - e / D) - (2 + lam * ((J : ℝ) - 1 - ((J : ℝ) - 1) * (e / D) / (1 - e / D)))
      * γ * (e / D) - τ = (D ^ 2 - γ * e * (D - e) + lam * γ * A * e
      - (D - e) * (τ * D + γ * e + lam * γ * A - c * D)) / (D * (D - e)) := by
    have h1n : 1 - e / D = (D - e) / D := by field_simp
    rw [h1n, hA]
    field_simp
    ring
  rw [hX, zero_div] at key
  linarith
