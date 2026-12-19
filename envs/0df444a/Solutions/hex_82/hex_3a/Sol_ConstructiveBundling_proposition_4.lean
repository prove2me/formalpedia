-- Prove2me | solution 1 for ConstructiveBundling.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:59:02.340096+00:00
-- url     : https://prove2.me/submissions/609484e9-d692-4b66-a85c-f8fd661e4d92

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_db.hex_14.Def_ConstructiveBundling_Applications

open ConstructiveBundling

variable {n : ℕ} {L H : ℝ} {f : ℝ → ℝ} {v : Bundle n → ℝ → ℝ}

private lemma affineMono {g : ℝ → ℝ} {s : Set ℝ} (hg : MonotonicOn g s)
    (a c : ℝ) : MonotonicOn (fun t => a * g t + c) s := by
  rcases hg with h | h <;> rcases le_total 0 a with ha | ha
  · exact Or.inl fun _ hx _ hy hxy => add_le_add_left (mul_le_mul_of_nonneg_left (h hx hy hxy) ha) _
  · exact Or.inr fun _ hx _ hy hxy => add_le_add_left (mul_le_mul_of_nonpos_left (h hx hy hxy) ha) _
  · exact Or.inr fun _ hx _ hy hxy => add_le_add_left (mul_le_mul_of_nonneg_left (h hx hy hxy) ha) _
  · exact Or.inl fun _ hx _ hy hxy => add_le_add_left (mul_le_mul_of_nonpos_left (h hx hy hxy) ha) _

private lemma viaIndex {x y A B : ℝ → ℝ} {s : Set ℝ} (hg : MonotonicOn x s)
    {a b c d : ℝ} (ha : ∀ t ∈ s, A t = a * x t + b + y t)
    (hb : ∀ t ∈ s, B t = c * x t + d + y t) : MonotonicOn (fun t => A t - B t) s := by
  have H := affineMono hg (a - c) (b - d)
  have h : ∀ t ∈ s, A t - B t = (a - c) * x t + (b - d) := by
    intro t ht
    rw [ha t ht, hb t ht]; ring
  rcases H with H | H
  · left
    intro u hu w hw huw
    dsimp only
    rw [h u hu, h w hw]
    exact H hu hw huw
  · right
    intro u hu w hw huw
    dsimp only
    rw [h u hu, h w hw]
    exact H hu hw huw

private lemma lotIndex {x y : ℝ → ℝ} {g k : Bundle n → ℝ}
    (h : ∀ b, ∀ t ∈ typeSpace L H, virtualValue L H f v b t = g b * x t + k b + y t)
    (a : Bundle n → ℝ) (ha : a ∈ stdSimplex ℝ (Bundle n)) :
    ∀ t ∈ typeSpace L H, lotteryVirtualValue L H f v a t =
      (∑ b, a b * g b) * x t + (∑ b, a b * k b) + y t := by
  intro t ht
  calc
    _ = ∑ b, a b * (g b * x t + k b + y t) := by
      exact Finset.sum_congr rfl fun b _ => by rw [h b t ht]
    _ = _ := by
      simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, ha.2, one_mul]

private lemma mdIndex {x y : ℝ → ℝ} {g k : Bundle n → ℝ}
    (hx : MonotonicOn x (typeSpace L H))
    (h : ∀ b, ∀ t ∈ typeSpace L H, virtualValue L H f v b t = g b * x t + k b + y t) :
    Assumption3 L H f v := by
  intro a ha d hd
  exact viaIndex hx (lotIndex h a ha) (lotIndex h d hd)

theorem solution {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v)
    (g1 g2 : (Bundle n → ℝ) → ℝ) (x y : ℝ → ℝ) (hq : IsQualityIndex tlo thi v g1 g2 x y)
    (hg1 : HasExpectedUtilityProperty g1) (hg2 : HasExpectedUtilityProperty g2)
    (hxd : DifferentiableOn ℝ x (typeSpace tlo thi))
    (hx : MonotonicOn
      (fun t => x t - (1 - cdf tlo f t) / f t * derivWithin x (typeSpace tlo thi) t) (typeSpace tlo thi)) :
    Assumption3 tlo thi f v := by
  let g := fun b => g1 (pointMass b) - g1 (pointMass ∅)
  let k := fun b => g2 (pointMass b) - g2 (pointMass ∅)
  have he : ∀ b, ∀ t ∈ typeSpace tlo thi, v b t = g b * x t + k b := by
    intro b t ht
    dsimp only [g, k]
    linarith only [hq b t ht, hq ∅ t ht, hS.2.1.1 t ht]
  refine mdIndex (g := g) (k := k) (y := fun _ => 0) hx ?_
  intro b t ht
  have hd : HasDerivWithinAt (v b) (g b * derivWithin x (typeSpace tlo thi) t)
      (typeSpace tlo thi) t := by
    exact (((hxd t ht).hasDerivWithinAt.const_mul (g b)).add_const (k b)).congr_of_mem (he b) ht
  rw [virtualValue, hd.derivWithin (uniqueDiffOn_Icc hS.1.1 t ht), he b t ht]
  ring
