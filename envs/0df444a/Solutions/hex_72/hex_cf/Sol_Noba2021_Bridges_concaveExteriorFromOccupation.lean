-- Prove2me | solution 1 for Noba2021.Bridges.concaveExteriorFromOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:39:21.850508+00:00
-- url     : https://prove2.me/submissions/5d92c54d-be0d-486e-a6c8-e3174ac8ff8c

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (a : ℝ) (hg : ConcaveOn ℝ (Ici a) g) (ha : 0 ≤ g a)
    (κ : ℝ → Measure ℝ)
    (hs : ∀ b > a, κ b (Icc a b)ᶜ = 0)
    (hp : ∀ b > a, 0 < κ b (Icc ((a+b)/2) b))
    (hI : ∀ b > a, Integrable g (κ b))
    (h : ∀ b > a, (∫ y, g y ∂κ b) ≤ 0) :
    ∀ x > a, g x ≤ 0 := by
  intro b hb
  by_contra! hgb
  have H (y : ℝ) (hy : y ∈ Icc a b) :
      (y-a)/(b-a)*g b ≤ g y := by
    let l := (b-y)/(b-a)
    let r := (y-a)/(b-a)
    have hd : 0 < b-a := sub_pos.mpr hb
    have hl : 0 ≤ l := div_nonneg (sub_nonneg.mpr hy.2) hd.le
    have ht : 0 ≤ r := div_nonneg (sub_nonneg.mpr hy.1) hd.le
    have hsum : l+r=1 := by dsimp [l,r]; field_simp [hd.ne'] <;> ring
    have he : l*a+r*b=y := by dsimp [l,r]; field_simp [hd.ne'] <;> ring
    have hh := hg.2 (self_mem_Ici (a:=a)) (mem_Ici.mpr hb.le) hl ht hsum
    change l*g a+r*g b ≤ g (l*a+r*b) at hh
    rw [he] at hh
    exact (le_add_of_nonneg_left (mul_nonneg hl ha)).trans hh
  have hnon (y : ℝ) (hy : y ∈ Icc a b) : 0 ≤ g y :=
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hb.le)) hgb.le).trans (H y hy)
  have he : ∀ᵐ y ∂κ b, y ∈ Icc a b := ae_iff.mpr (hs b hb)
  have hna : 0 ≤ᵐ[κ b] g := he.mono (fun y hy => hnon y hy)
  have hb' : Icc ((a+b)/2) b ⊆ Function.support g := by
    intro y hy
    have hmid : a < y := (show a < (a+b)/2 by linarith).trans_le hy.1
    have hpos : 0 < (y-a)/(b-a)*g b :=
      mul_pos (div_pos (sub_pos.mpr hmid) (sub_pos.mpr hb)) hgb
    exact (hpos.trans_le (H y ⟨hmid.le,hy.2⟩)).ne'
  have hp' : 0 < κ b (Function.support g) := (hp b hb).trans_le (measure_mono hb')
  exact (not_lt_of_ge (h b hb)) ((integral_pos_iff_support_of_nonneg_ae hna (hI b hb)).mpr hp')
