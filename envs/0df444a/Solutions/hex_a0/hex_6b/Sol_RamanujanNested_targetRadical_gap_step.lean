-- Prove2me | solution 1 for RamanujanNested.targetRadical_gap_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:59:54.955179+00:00
-- url     : https://prove2.me/submissions/8cc0870f-9789-4756-86c1-5ddce3a111ba

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Mathlib
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Theorems.hex_c4.hex_73.Thm_RamanujanNested_rStar_targetCoeff
public import Theorems.hex_2b.hex_58.Thm_RamanujanNested_targetCoeff_nonneg
public import Theorems.hex_07.hex_f6.Thm_RamanujanNested_targetRadical_bounded
public import Theorems.hex_ba.hex_d7.Thm_RamanujanNested_rStar_sq
public import Theorems.hex_bc.hex_36.Thm_RamanujanNested_rollUp_succ


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T) (hTt : T ≤ t) (d : ℕ) :
    t - rollUp (fun _ => targetCoeff t) T (d + 1) ≤
      (targetCoeff t / t) * (t - rollUp (fun _ => targetCoeff t) T d) := by
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  set A := targetCoeff t with hA_def
  have hA_nonneg : 0 ≤ A := targetCoeff_nonneg ht
  have hStar : rStar A = t := rStar_targetCoeff ht
  obtain ⟨hV_ge, hV_le⟩ := targetRadical_bounded ht hT0 hTt d
  set V := rollUp (fun _ => A) T d with hVdef
  set V' := rollUp (fun _ => A) T (d + 1) with hV'def
  have hstep : V' = Real.sqrt (1 + A * V) := by rw [hV'def, rollUp_succ]
  have hV'_nonneg : 0 ≤ V' := hstep ▸ Real.sqrt_nonneg _
  have hV'sq : V' ^ 2 = 1 + A * V := by
    rw [hstep]; exact Real.sq_sqrt (by nlinarith [mul_nonneg hA_nonneg hV_ge])
  have hRsq : t ^ 2 = 1 + A * t := by
    have := rStar_sq A; rwa [hStar] at this
  have hconj : (t - V') * (t + V') = A * (t - V) := by
    have hexp : (t - V') * (t + V') = t ^ 2 - V' ^ 2 := by ring
    rw [hexp, hV'sq, hRsq]; ring
  have hsum_pos : 0 < t + V' := by linarith
  have he_nonneg : 0 ≤ t - V := by linarith [hV_le]
  have hnum_nonneg : 0 ≤ A * (t - V) := mul_nonneg hA_nonneg he_nonneg
  have hkey : t - V' = A * (t - V) / (t + V') := by
    rw [eq_div_iff (ne_of_gt hsum_pos)]; linarith [hconj]
  rw [hkey]
  have hstep2 : A * (t - V) / (t + V') ≤ A * (t - V) / t := by
    rw [div_le_div_iff₀ hsum_pos htpos]
    nlinarith [mul_nonneg hnum_nonneg hV'_nonneg]
  have heq : A * (t - V) / t = (A / t) * (t - V) := by ring
  linarith [hstep2, heq]
end RamanujanNested
