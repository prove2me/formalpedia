-- Prove2me | solution 1 for SharedBregman20261210.forced_interior_contact
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-19T16:40:24.569356+00:00
-- url     : https://prove2.me/submissions/5abf3c38-04a4-4e4f-8059-a9e910f5d2bd

import Definitions.hex_a0.hex_2d.Def_SharedBregman20261210_Curvature
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open SharedBregman20261210

private lemma den_pos {c s : ℝ} (hc : c ≤ 1) (hs : s ∈ domain) : 0 < 1 - c * s := by
  exact sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_left hs.1 hc) hs.2)

private lemma curv_pos (A : Mixture) {s : ℝ} (hs : s ∈ domain) : 0 < A.curvature s := by
  unfold Mixture.curvature
  apply Finset.sum_pos
  · exact fun j _ => div_pos (A.mass_pos j) (den_pos (A.scale_lt_one j).le hs)
  · exact ⟨⟨0, A.nonempty⟩, Finset.mem_univ _⟩

private lemma harm_deriv (p c u : ℝ) (hd : 0 < 1 - c * u) :
    HasDerivAt (harmonic p c) (p * c / (1 - c * u)^2) u := by
  have hd' := ((hasDerivAt_id' u).const_mul c).const_sub (1 : ℝ)
  simpa using! (hasDerivAt_const u p).fun_div hd' hd.ne'

private lemma curv_deriv (A : Mixture) {u : ℝ} (hu : u ∈ domain) :
    HasDerivAt A.curvature (A.slope u) u := by
  unfold Mixture.curvature Mixture.slope
  exact HasDerivAt.fun_sum (A := fun j => harmonic (A.mass j) (A.scale j))
    (fun j _ => harm_deriv _ _ _ (den_pos (A.scale_lt_one j).le hu))

private lemma tangency_parameters (p c u M S : ℝ) (hp : 0 < p) (hd : 0 < 1 - c * u)
    (hm : harmonic p c u = M) (hs : p * c / (1 - c * u)^2 = S) :
    (p, c) = (tangentHeight M S u, tangentScale M S u) := by
  have hden : M + u * S = p / (1 - c * u)^2 := by
    rw [← hm, ← hs, harmonic]
    field_simp
    ring
  unfold tangentHeight tangentScale
  rw [hden, ← hm, ← hs, harmonic]
  apply Prod.ext <;> dsimp <;> field_simp

theorem solution
    (lower upper : Mixture) (penalty u : ℝ) (hpenalty : 0 < penalty)
    (ho : envelopesOrdered lower upper)
    (hu : worstInterior (mixtureSpread lower upper penalty) u)
    (p c : ℝ)
    (hv : validSingleScale lower.curvature upper.curvature (entropyPenalty penalty)
      (mixtureSpread lower upper penalty u) p c) :
    (p, c) = tangentParameters lower upper u := by
  obtain ⟨hp, _, hc, hr⟩ := hv
  let B := entropyPenalty penalty
  let V := harmonic p c
  let R := mixtureSpread lower upper penalty u
  have hud : u ∈ domain := ⟨hu.1.1.le, hu.1.2⟩
  have hb (s : ℝ) (hs : s ∈ domain) : 0 < B s := div_pos hpenalty (sub_pos.mpr hs.2)
  have hden : 0 < upper.curvature u + lower.curvature u + 2 * B u := by
    linarith only [curv_pos lower hud, curv_pos upper hud, hb u hud]
  have hratio : R * (upper.curvature u + lower.curvature u + 2 * B u) =
      upper.curvature u - lower.curvature u := div_mul_cancel₀ _ hden.ne'
  have hR : 0 ≤ R := div_nonneg (sub_nonneg.mpr (ho u hud)) hden.le
  have hR1 : R < 1 := (div_lt_one hden).mpr (by
    linarith only [curv_pos lower hud, hb u hud])
  have bounds (s : ℝ) (hs : s ∈ domain) :
      V s - lower.curvature s ≤ R * (V s + B s) ∧
      upper.curvature s - V s ≤ R * (V s + B s) := by
    have hz : 0 < V s + B s := add_pos (div_pos hp (den_pos hc hs)) (hb s hs)
    exact ⟨(le_abs_self _).trans ((div_le_iff₀ hz).mp (hr s hs).1),
      (le_abs_self _).trans (by rw [abs_sub_comm]; exact (div_le_iff₀ hz).mp (hr s hs).2)⟩
  obtain ⟨hl, hh⟩ := bounds u hud
  have hm : V u = SharedBregman20261210.midpoint lower.curvature upper.curvature u := by
    unfold SharedBregman20261210.midpoint
    apply le_antisymm
    · apply le_of_mul_le_mul_left _ (sub_pos.mpr hR1)
      linarith only [hratio, hl]
    · apply le_of_mul_le_mul_left _ (show 0 < 1 + R by linarith only [hR])
      linarith only [hratio, hh]
  have he : V u - lower.curvature u = R * (V u + B u) ∧
      upper.curvature u - V u = R * (V u + B u) := by
    rw [hm, SharedBregman20261210.midpoint]
    constructor <;> linarith only [hratio]
  have dV := harm_deriv p c u (den_pos hc hud)
  have dB : HasDerivAt B (penalty * 1 / (1 - 1 * u)^2) u := by
    have eq : B = harmonic penalty 1 := by
      funext x
      simp [B, entropyPenalty, harmonic]
    rw [eq]
    exact harm_deriv penalty 1 u (den_pos le_rfl hud)
  have dR := (dV.add dB).const_mul R
  have loMin : IsLocalMin (fun s => R * (V s + B s) - (V s - lower.curvature s)) u := by
    filter_upwards [Ioo_mem_nhds hu.1.1 hu.1.2] with s hs
    change R * (V u + B u) - (V u - lower.curvature u) ≤ _
    rw [he.1, sub_self]
    exact sub_nonneg.mpr (bounds s ⟨hs.1.le, hs.2⟩).1
  have hiMin : IsLocalMin (fun s => R * (V s + B s) - (upper.curvature s - V s)) u := by
    filter_upwards [Ioo_mem_nhds hu.1.1 hu.1.2] with s hs
    change R * (V u + B u) - (upper.curvature u - V u) ≤ _
    rw [he.2, sub_self]
    exact sub_nonneg.mpr (bounds s ⟨hs.1.le, hs.2⟩).2
  have dlo := loMin.hasDerivAt_eq_zero (dR.sub (dV.sub (curv_deriv lower hud)))
  have dhi := hiMin.hasDerivAt_eq_zero (dR.sub ((curv_deriv upper hud).sub dV))
  apply tangency_parameters p c u _ _ hp (den_pos hc hud) hm
  unfold SharedBregman20261210.midpoint
  linarith only [dlo, dhi]
