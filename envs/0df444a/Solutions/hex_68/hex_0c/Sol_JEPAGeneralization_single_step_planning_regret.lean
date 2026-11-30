-- Prove2me | solution 1 for JEPAGeneralization.single_step_planning_regret
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T16:42:19.801369+00:00
-- url     : https://prove2.me/submissions/9d88e509-2f63-45f6-81e0-bf2f13090825

import Mathlib
import Definitions.hex_c3.hex_6b.Def_JEPAGeneralization_Basic

open Finset

namespace JEPAGeneralization

theorem _root_.solution {X A : Type*} [Fintype X] [Fintype A] [Nonempty A] {k : ℕ}
    (pX : X → ℝ) (w : X → X → A → ℝ) (hw : IsCoOccurrence pX w)
    (ρ : X → X → ℝ) (hρ : IsPairDist ρ)
    (hgoal : ∀ a a' : A, ∑ x0, ∑ xg, ρ x0 xg * nextMarg w a xg = ∑ x0, ∑ xg, ρ x0 xg * nextMarg w a' xg)
    (f : X → Fin k → ℝ) (g : (Fin k → ℝ) → A → Fin k → ℝ) (hfg : ∀ a, IsNormalized f g a)
    (aT : X → X → A) (haT : ∀ x0 xg a, planLoss1 f g (aT x0 xg) x0 xg ≤ planLoss1 f g a x0 xg)
    (aS : X → X → A) (haS : ∀ x0 xg a, value1 pX w a x0 xg ≤ value1 pX w (aS x0 xg) x0 xg) :
    expRegret1 pX w ρ aT ≤
      2 * cZero pX w ρ * (⨆ a, Real.sqrt (sJepaRisk pX w f g a)) +
        ∑ x0, ∑ xg, ρ x0 xg * ((nextMarg w (aS x0 xg) xg - nextMarg w (aT x0 xg) xg) *
          dot (g (f x0) (aS x0 xg)) (f xg)) := by
  classical
  let R := ⨆ a, Real.sqrt (sJepaRisk pX w f g a)
  let C := fun x y => Real.sqrt ((⨆ a, nextMarg w a y) / pX x)
  have err (x y : X) (a : A) :
      |value1 pX w a x y - nextMarg w a y * dot (g (f x) a) (f y)| ≤ C x y * R := by
    let B := normCoOcc pX w a - (predMat pX f g a).transpose * encMat w f a
    have hs : B x y ^ 2 ≤ frobSq B := by
      apply le_trans (Finset.single_le_sum (f := fun j => B x j ^ 2) (fun j _ => sq_nonneg _) (mem_univ y))
      exact Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (B i j)) (mem_univ x)
    have hb : |B x y| ≤ R := (Real.le_sqrt_of_sq_le (by simpa [sJepaRisk, B] using hs)).trans
      (le_ciSup (Set.finite_range (fun b : A => Real.sqrt (sJepaRisk pX w f g b))).bddAbove a)
    have hp := hw.2.2.1 x
    have hq : 0 < nextMarg w a y := hw.2.2.2.2 y a
    have hp' := Real.sqrt_pos.2 hp
    have hq' := Real.sqrt_pos.2 hq
    have he : value1 pX w a x y - nextMarg w a y * dot (g (f x) a) (f y) =
        (Real.sqrt (nextMarg w a y) / Real.sqrt (pX x)) * B x y := by
      have hent : ((predMat pX f g a).transpose * encMat w f a) x y =
          (Real.sqrt (pX x) * Real.sqrt (nextMarg w a y)) * dot (g (f x) a) (f y) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, predMat, encMat, dot, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      dsimp only [B, Matrix.sub_apply]
      rw [hent]
      simp only [value1, normCoOcc, coOccMat, Real.sqrt_mul hp.le]
      set u := Real.sqrt (pX x)
      set v := Real.sqrt (nextMarg w a y)
      have hu : u ^ 2 = pX x := Real.sq_sqrt hp.le
      have hv : v ^ 2 = nextMarg w a y := Real.sq_sqrt hq.le
      rw [← hu, ← hv]
      field_simp [ne_of_gt hp', ne_of_gt hq'] <;> ring
    rw [he, abs_mul, abs_of_nonneg (div_nonneg hq'.le hp'.le)]
    apply mul_le_mul _ hb (abs_nonneg _) _
    · rw [← Real.sqrt_div hq.le]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (le_ciSup (Set.finite_range (fun b : A => nextMarg w b y)).bddAbove a) hp.le)
    · exact Real.sqrt_nonneg _
  have loss (a : A) (x y : X) : planLoss1 f g a x y = 2 - 2 * dot (g (f x) a) (f y) := by
    have sub (u v : Fin k → ℝ) : sqNorm (u-v) = sqNorm u + sqNorm v - 2 * dot u v := by
      unfold sqNorm dot
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [planLoss1, sub, (hfg a x).2, (hfg a y).1]
    ring
  unfold expRegret1 cZero
  rw [mul_comm (2 : ℝ) (∑ _, _)]
  change _ ≤ ((∑ x, ∑ y, ρ x y * C x y) * 2) * R + _
  simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  let s := aS x y
  let t := aT x y
  have hh := haT x y s
  rw [loss, loss] at hh
  have hd : dot (g (f x) s) (f y) ≤ dot (g (f x) t) (f y) := by dsimp [t]; linarith
  have e1 := (abs_le.mp (err x y s)).2
  have e2 := (abs_le.mp (err x y t)).1
  have hn : 0 ≤ nextMarg w t y := (hw.2.2.2.2 y t).le
  have pt : value1 pX w s x y - value1 pX w t x y ≤
      2 * C x y * R + (nextMarg w s y - nextMarg w t y) * dot (g (f x) s) (f y) := by
    nlinarith [mul_le_mul_of_nonneg_left hd hn]
  unfold regret1
  rw [show (⨆ a, value1 pX w a x y) = value1 pX w s x y from
    le_antisymm (ciSup_le (haS x y)) (le_ciSup (Set.finite_range (fun b : A => value1 pX w b x y)).bddAbove s)]
  exact (mul_le_mul_of_nonneg_left pt (hρ.1 x y)).trans_eq (by ring)

end JEPAGeneralization
