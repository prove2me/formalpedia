-- Prove2me | solution 1 for ConstructiveBundling.proposition_13
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:59:01.392624+00:00
-- url     : https://prove2.me/submissions/34efec17-ff29-477a-b99e-ad7ddd3659cb

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions

open ConstructiveBundling

variable {n : ℕ} {L H : ℝ} {f : ℝ → ℝ} {v : Bundle n → ℝ → ℝ}

private lemma pm (b : Bundle n) : pointMass b ∈ stdSimplex ℝ (Bundle n) := by
  constructor
  · intro i
    simp only [pointMass]
    split <;> norm_num
  · simp [pointMass]

@[simp] private lemma pmV (b : Bundle n) (t : ℝ) :
    lotteryVirtualValue L H f v (pointMass b) t = virtualValue L H f v b t := by
  simp [lotteryVirtualValue, pointMass]

private lemma mixV (a d : Bundle n → ℝ) (p q t : ℝ) :
    lotteryVirtualValue L H f v (p • a + q • d) t =
      p * lotteryVirtualValue L H f v a t + q * lotteryVirtualValue L H f v d t := by
  simp [lotteryVirtualValue, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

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
    (h : ∀ b : Bundle n, ∀ a ∈ stdSimplex ℝ (Bundle n),
      MonotonicOn (fun t => virtualValue tlo thi f v b t - lotteryVirtualValue tlo thi f v a t) (typeSpace tlo thi)) :
    Assumption3 tlo thi f v := by
  let F := virtualValue tlo thi f v
  let D := fun b => F b thi - F b tlo
  have hne : (Finset.univ : Finset (Bundle n)).Nonempty := Finset.univ_nonempty
  obtain ⟨u, _, hu⟩ := Finset.univ.exists_min_image D hne
  obtain ⟨w, _, hw⟩ := Finset.univ.exists_max_image D hne
  let X := fun t => F w t - F u t
  have hx : MonotonicOn X (typeSpace tlo thi) := by
    simpa only [pmV] using h w _ (pm u)
  have hp : ∀ b, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ D b = p * D w + (1 - p) * D u := by
    intro b
    have h1 := hu b (Finset.mem_univ _)
    have h2 := hw b (Finset.mem_univ _)
    rcases (h1.trans h2).eq_or_lt with he | he
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    have hpos := sub_pos.mpr he
    refine ⟨(D b - D u) / (D w - D u), div_nonneg (sub_nonneg.mpr h1) hpos.le,
      (div_le_one hpos).mpr (by linarith), ?_⟩
    field_simp; ring
  choose p hp0 hp1 he using hp
  refine mdIndex (y := F u) (g := p) (k := fun b => F b tlo - p b * X tlo - F u tlo) hx ?_
  intro b t ht
  have hm := h b _ (convex_stdSimplex ℝ _ (pm w) (pm u) (hp0 b) (sub_nonneg.mpr (hp1 b))
    (show p b + (1 - p b) = 1 by ring))
  simp only [mixV, pmV] at hm
  let G := fun s => F b s - (p b * F w s + (1 - p b) * F u s)
  have hends : G thi = G tlo := by
    have hb := he b
    dsimp only [D] at hb
    dsimp only [G]
    linarith
  have hl : tlo ∈ typeSpace tlo thi := Set.left_mem_Icc.mpr hS.1.1.le
  have hh : thi ∈ typeSpace tlo thi := Set.right_mem_Icc.mpr hS.1.1.le
  change MonotonicOn G _ at hm
  have heq : G t = G tlo := by
    rcases hm with hm | hm
    · exact le_antisymm ((hm ht hh ht.2).trans hends.le) (hm hl ht ht.1)
    · exact le_antisymm (hm hl ht ht.1) (hends.ge.trans (hm ht hh ht.2))
  change F b t = _
  dsimp only [G, X] at heq ⊢
  linarith
