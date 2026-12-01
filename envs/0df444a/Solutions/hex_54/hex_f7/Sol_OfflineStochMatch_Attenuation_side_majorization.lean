-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_majorization
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:21:09.370076+00:00
-- url     : https://prove2.me/submissions/96ac3212-a345-4362-b453-e1046b91d0f5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting
import Definitions.hex_4a.hex_dc.Def_OfflineStochMatch_Attenuation_SideProb
import Theorems.hex_7b.hex_f2.Thm_OfflineStochMatch_Attenuation_sideProb_scale
import Theorems.hex_0b.hex_83.Thm_OfflineStochMatch_Attenuation_side_int_one
import Theorems.hex_ce.hex_64.Thm_OfflineStochMatch_Attenuation_sideProb_eq_sum

open OfflineStochMatch.Attenuation MeasureTheory

theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : LPFeasible G p t y)
    (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (e : E) (r : V) (hr : r ∈ G.ends e)
    (n : ℕ) (hn : 2 ≤ n) (htn : t r = n) (Z : ℝ) (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1) :
    ∫ x in (0 : ℝ)..Z, Real.exp (-(x * (1 - p e * y e))) *
        ∑ k ∈ Finset.range n,
          Real.exp (-(x * ((n : ℝ) - 1))) * (x * ((n : ℝ) - 1)) ^ k / (k.factorial : ℝ)
      ≤ ∫ x in (0 : ℝ)..Z, sideProb G p t y aT e r x := by
  rcases hZ0.eq_or_lt with hZ | hZ
  · subst hZ; simp
  have hy01 := hy.1
  set w := p e * y e with hw
  have hpe := hp e; have hye := hy01 e
  have hw0 : 0 ≤ w := mul_nonneg hpe.1 hye.1
  have hw1 : w ≤ y e := by nlinarith
  have hmem : e ∈ incident G r := by simp [incident, hr]
  -- LP budgets on E(r)
  have hsumz : ∑ f ∈ otherIncident G e r, p f * y f ≤ 1 - w := by
    have hLP := hy.2.1 r
    have : ∑ f ∈ incident G r, y f * p f =
        y e * p e + ∑ f ∈ otherIncident G e r, p f * y f := by
      unfold otherIncident
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1; apply Finset.sum_congr rfl; intro f _; ring
    rw [this] at hLP; rw [hw]; linarith
  have hsumy : ∑ f ∈ otherIncident G e r, y f ≤ (n : ℝ) - w := by
    have hLP := hy.2.2 r n htn
    have : ∑ f ∈ incident G r, y f = y e + ∑ f ∈ otherIncident G e r, y f := by
      unfold otherIncident
      rw [← Finset.add_sum_erase _ _ hmem]
    rw [this] at hLP; linarith
  -- the scaled LP vector
  have hyZ : ∀ f, 0 ≤ Z * y f ∧ Z * y f ≤ 1 := fun f =>
    ⟨mul_nonneg hZ.le (hy01 f).1, by nlinarith [(hy01 f).1, (hy01 f).2]⟩
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have key := side_int_one G p (fun f => Z * y f) t aT hp hyZ haT e r n hn htn
    (Z * (1 - w)) (Z * ((n : ℝ) - 1)) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    (by
      have : ∑ f ∈ otherIncident G e r, p f * (Z * y f) =
          Z * ∑ f ∈ otherIncident G e r, p f * y f := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro f _; ring
      rw [this]; exact mul_le_mul_of_nonneg_left hsumz hZ.le)
    (by
      rw [← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left hsumy hZ.le
      nlinarith)
  -- continuity of the side probability
  have hcont : ∀ y' : E → ℝ, Continuous (fun x => sideProb G p t y' aT e r x) := by
    intro y'
    have heq : (fun x => sideProb G p t y' aT e r x) = fun x =>
        ∑ F ∈ (otherIncident G e r).powerset.filter (fun F => (F.card : ℕ∞) + 1 ≤ t r),
          (∏ f ∈ F, x * y' f * attProb aT p y' f * (1 - p f)) *
            ∏ f ∈ otherIncident G e r \ F, (1 - x * y' f * attProb aT p y' f) := by
      funext x; exact sideProb_eq_sum G p t y' aT e r x
    rw [heq]; fun_prop
  -- change of variables x = Z u
  have hZne : Z ≠ 0 := hZ.ne'
  have cov : ∀ g : ℝ → ℝ, ∫ x in (0 : ℝ)..Z, g x = Z * ∫ u in (0 : ℝ)..1, g (Z * u) := by
    intro g
    rw [intervalIntegral.integral_comp_mul_left g hZne, mul_zero, mul_one, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hZne, one_mul]
  rw [cov, cov]
  apply mul_le_mul_of_nonneg_left _ hZ.le
  have hL : (∫ u in (0 : ℝ)..1, Real.exp (-(Z * u * (1 - w))) *
        ∑ k ∈ Finset.range n,
          Real.exp (-(Z * u * ((n : ℝ) - 1))) * (Z * u * ((n : ℝ) - 1)) ^ k / (k.factorial : ℝ)) =
      ∫ x in (0 : ℝ)..1, Real.exp (-(x * (Z * (1 - w)))) *
        ∑ k ∈ Finset.range n,
          Real.exp (-(x * (Z * ((n : ℝ) - 1)))) * (x * (Z * ((n : ℝ) - 1))) ^ k /
            (k.factorial : ℝ) := by
    apply intervalIntegral.integral_congr
    intro u _
    simp only
    have h1 : Z * u * (1 - w) = u * (Z * (1 - w)) := by ring
    have h2 : Z * u * ((n : ℝ) - 1) = u * (Z * ((n : ℝ) - 1)) := by ring
    rw [h1, h2]
  rw [hL]
  refine le_trans key ?_
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (hcont _).intervalIntegrable _ _
  · exact ((hcont y).comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  · intro u hu
    exact sideProb_scale G p y t aT hp hy01 haT e r Z u hZ.le hZ1 hu.1 hu.2
