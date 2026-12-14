-- Prove2me | solution 1 for ErrBoundCplx.Cplx.claim_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:43.494045+00:00
-- url     : https://prove2.me/submissions/bcaa64e0-dabb-4102-9b55-daf70ceacab2

import Mathlib
import Definitions.hex_5e.hex_ae.Def_NonconvexSplitting_ADMMKL_KLProperty
import Definitions.hex_92.hex_27.Def_ErrBoundCplx_Cplx_WorstCase

open NonconvexSplitting.ADMMKL ErrBoundCplx.Cplx

theorem solution (φ ψ : ℝ → ℝ) (rbar r0 : ℝ) (ℓ : NNReal) (hS : ProfileSetting φ ψ rbar r0 ℓ)
    (lam0 lam1 γ δ0 δ1 : ℝ) (hlam1 : 0 < lam1) (hlam : lam1 < lam0) (hγ : 0 < γ)
    (hδ0 : IsResolventPoint ψ (φ r0) lam0 γ δ0) (hδ1 : IsResolventPoint ψ (φ r0) lam1 γ δ1) :
    δ0 < δ1 := by
  obtain ⟨⟨hcont, hconc, _, hzero, _, hpos⟩, hr, hrbar, hleft, hdiff, _, _, hd0⟩ := hS
  obtain ⟨hmem0, heq0⟩ := hδ0
  obtain ⟨hmem1, heq1⟩ := hδ1
  have hsub : Set.Icc 0 r0 ⊆ Set.Ico 0 rbar := fun _ hs =>
    ⟨hs.1, hs.2.trans_lt hrbar⟩
  have hmono : StrictMonoOn φ (Set.Ico 0 rbar) := by
    apply strictMonoOn_of_deriv_pos hconc.1 hcont
    rw [interior_Ico]
    exact hpos
  have hinv : ∀ x ∈ Set.Icc 0 (φ r0), ψ x ∈ Set.Ico 0 rbar ∧ φ (ψ x) = x := by
    intro x hx
    have himage := intermediate_value_Icc hr.le (hcont.mono hsub)
    rw [hzero] at himage
    obtain ⟨s, hs, rfl⟩ := himage hx
    rw [hleft s hs]
    exact ⟨hsub hs, rfl⟩
  have hconv : ConvexOn ℝ (Set.Icc 0 (φ r0)) ψ := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    obtain ⟨hs, hs'⟩ := hinv x hx
    obtain ⟨ht, ht'⟩ := hinv y hy
    obtain ⟨hu, hu'⟩ := hinv _ (convex_Icc (𝕜 := ℝ) _ _ hx hy ha hb hab)
    apply (hmono.le_iff_le hu (hconc.1 hs ht ha hb hab)).mp
    rw [hu']
    simpa only [hs', ht'] using hconc.2 hs ht ha hb hab
  have hδpos : 0 < δ1 := by
    rcases hmem1.1.eq_or_lt with h | h
    · rw [← h, hd0, mul_zero, add_zero] at heq1
      exact (hγ.ne heq1).elim
    exact h
  have hz : (0 : ℝ) ∈ Set.Icc 0 (φ r0) := ⟨le_rfl, hδpos.le.trans hmem1.2⟩
  have hprime : 0 < psiPrime ψ (φ r0) δ1 := by
    have hlt : ψ 0 < ψ δ1 := by
      apply (hmono.lt_iff_lt (hinv 0 hz).1 (hinv δ1 hmem1).1).mp
      rwa [(hinv 0 hz).2, (hinv δ1 hmem1).2]
    refine lt_of_lt_of_le ?_ (hconv.slope_le_derivWithin hz hmem1 hδpos (hdiff δ1 hmem1))
    rw [slope_def_field]
    exact div_pos (sub_pos.mpr hlt) (sub_pos.mpr hδpos)
  by_contra! hrev
  have hle : psiPrime ψ (φ r0) δ1 ≤ psiPrime ψ (φ r0) δ0 :=
    hconv.monotoneOn_derivWithin hdiff hmem1 hmem0 hrev
  exact (lt_irrefl γ) (calc
    γ = δ1 + lam1 * psiPrime ψ (φ r0) δ1 := heq1.symm
    _ < δ0 + lam0 * psiPrime ψ (φ r0) δ0 :=
      add_lt_add_of_le_of_lt hrev ((mul_lt_mul_of_pos_right hlam hprime).trans_le
        (mul_le_mul_of_nonneg_left hle (hlam1.trans hlam).le))
    _ = γ := heq0)
