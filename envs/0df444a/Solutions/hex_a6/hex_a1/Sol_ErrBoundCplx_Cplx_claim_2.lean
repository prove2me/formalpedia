-- Prove2me | solution 1 for ErrBoundCplx.Cplx.claim_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:53.686619+00:00
-- url     : https://prove2.me/submissions/1eacaa21-dd88-4115-90ae-45077e121009

import Mathlib
import Definitions.hex_5e.hex_ae.Def_NonconvexSplitting_ADMMKL_KLProperty
import Definitions.hex_92.hex_27.Def_ErrBoundCplx_Cplx_WorstCase

open NonconvexSplitting.ADMMKL ErrBoundCplx.Cplx
open Filter Topology

theorem solution (φ ψ : ℝ → ℝ) (rbar r0 : ℝ) (ℓ : NNReal) (hS : ProfileSetting φ ψ rbar r0 ℓ)
    (lam0 lam1 β0 β1 : ℕ → ℝ) (hlam0 : ∀ k, 0 < lam0 k) (hlam1 : ∀ k, 0 < lam1 k)
    (hlam : ∀ k, lam1 k ≤ lam0 k)
    (hβ0 : ∀ k, IsResolventPoint ψ (φ r0) (lam0 k) (β0 k) (β0 (k + 1)))
    (hβ1 : ∀ k, IsResolventPoint ψ (φ r0) (lam1 k) (β1 k) (β1 (k + 1)))
    (hinit : β0 0 = β1 0) (hinit_mem : β0 0 ∈ Set.Ioc 0 (φ r0)) :
    ∀ k, β0 k ≤ β1 k := by
  obtain ⟨⟨hc, hconc, _, hz, _, hpos⟩, hr, hrbar, hinv, hdiff, _, _, hd0⟩ := hS
  have hmono : StrictMonoOn φ (Set.Ico 0 rbar) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 rbar) hc (by rwa [interior_Ico])
  have hsub : Set.Icc 0 r0 ⊆ Set.Ico 0 rbar :=
    fun _ hs => ⟨hs.1, hs.2.trans_lt hrbar⟩
  have hright : ∀ x ∈ Set.Icc 0 (φ r0), ψ x ∈ Set.Ico 0 rbar ∧ φ (ψ x) = x := by
    have hcover := intermediate_value_Icc hr.le (hc.mono hsub)
    rw [hz] at hcover
    intro x hx
    obtain ⟨s, hs, rfl⟩ := hcover hx
    rw [hinv s hs]
    exact ⟨hsub hs, rfl⟩
  have hconv : ConvexOn ℝ (Set.Icc 0 (φ r0)) ψ := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    obtain ⟨hx', ex⟩ := hright x hx
    obtain ⟨hy', ey⟩ := hright y hy
    obtain ⟨hz', ez⟩ := hright _ (convex_Icc _ _ hx hy ha hb hab)
    apply (hmono.le_iff_le hz' (hconc.1 hx' hy' ha hb hab)).mp
    rw [ez]
    simpa only [ex, ey] using hconc.2 hx' hy' ha hb hab
  have hprime : MonotoneOn (psiPrime ψ (φ r0)) (Set.Icc 0 (φ r0)) :=
    hconv.monotoneOn_derivWithin hdiff
  have hzero : (0 : ℝ) ∈ Set.Icc 0 (φ r0) :=
    ⟨le_rfl, hinit_mem.1.le.trans hinit_mem.2⟩
  intro k
  induction k with
  | zero => exact hinit.le
  | succ k ih =>
    obtain ⟨hx, ex⟩ := hβ0 k
    obtain ⟨hy, ey⟩ := hβ1 k
    by_contra! hlt
    have hnonneg : 0 ≤ psiPrime ψ (φ r0) (β1 (k + 1)) :=
      hd0 ▸ hprime hzero hy hy.1
    apply (not_lt_of_ge ih)
    rw [← ey, ← ex]
    exact add_lt_add_of_lt_of_le hlt
      (mul_le_mul (hlam k) (hprime hy hx hlt.le) hnonneg (hlam0 k).le)
