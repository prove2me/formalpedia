-- Prove2me | solution 1 for ConeL2G.fact_5_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:54:02.83659+00:00
-- url     : https://prove2.me/submissions/a596113f-ec2c-4804-a1b4-9bd5e86885d8

import Mathlib
import Definitions.hex_ce.hex_d0.Def_ConeL2G_properColorings
import Definitions.hex_97.hex_16.Def_ConeL2G_avail
import Definitions.hex_67.hex_f2.Def_ConeL2G_projPi

open Finset ConeL2G

section

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {K : ℕ} {L : V → Finset (Fin K)} {x : V → Fin K}

private lemma current_available (hx : x ∈ properColorings H L) (i : V) :
    x i ∈ avail H L i x := by
  obtain ⟨hl, he⟩ := (mem_filter.mp hx).2
  refine mem_sdiff.mpr ⟨hl i, ?_⟩
  intro hi
  obtain ⟨j, hj, hji⟩ := mem_image.mp hi
  exact he i j (H.mem_neighborFinset i j |>.mp hj) hji.symm

private lemma avail_update (H : SimpleGraph V) [DecidableRel H.Adj]
    (L : V → Finset (Fin K)) (x : V → Fin K) (i : V) (a : Fin K) :
    avail H L i (Function.update x i a) = avail H L i x := by
  unfold avail
  congr 1
  apply image_congr
  intro j hj
  exact Function.update_of_ne (H.mem_neighborFinset i j |>.mp hj).ne.symm a x

private lemma proper_update_iff (hx : x ∈ properColorings H L) (i : V) (a : Fin K) :
    Function.update x i a ∈ properColorings H L ↔ a ∈ avail H L i x := by
  constructor
  · intro hy
    simpa only [avail_update, Function.update_self] using current_available hy i
  intro ha
  obtain ⟨hl, he⟩ := (mem_filter.mp hx).2
  obtain ⟨hal, han⟩ := mem_sdiff.mp ha
  have hne : ∀ j, H.Adj i j → a ≠ x j := by
    intro j hij h
    exact han (mem_image.mpr ⟨j, (H.mem_neighborFinset i j).mpr hij, h.symm⟩)
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simpa using hal
    · rw [Function.update_of_ne hj]
      exact hl j
  · intro j k hjk
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, Function.update_of_ne hjk.ne.symm]
      exact hne k hjk
    rw [Function.update_of_ne hj]
    by_cases hk : k = i
    · subst k
      rw [Function.update_self]
      exact (hne j hjk.symm).symm
    rw [Function.update_of_ne hk]
    exact he j k hjk

private lemma heatBath_average (hx : x ∈ properColorings H L) (i : V)
    (f : (V → Fin K) → ℝ) :
    SpinGirth5.heatBath (unifMass H L) i f x =
      (1 / ((avail H L i x).card : ℝ)) * ∑ a ∈ avail H L i x, f (Function.update x i a) := by
  have fiber : univ.filter (fun y : V → Fin K => ∀ w ∈ univ.erase i, y w = x w) =
      univ.image (fun a : Fin K => Function.update x i a) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase, and_true]
    constructor
    · intro hy
      refine ⟨y i, ?_⟩
      funext j
      by_cases hj : j = i
      · subst j
        exact Function.update_self _ _ _
      rw [Function.update_of_ne hj, hy j hj]
    · rintro ⟨a, rfl⟩ j hj
      exact Function.update_of_ne hj a x
  have inj : Function.Injective (fun a : Fin K => Function.update x i a) := by
    intro a b hab
    simpa using congrFun hab i
  have hcard : 0 < (properColorings H L).card := card_pos.mpr ⟨x, hx⟩
  have hw : (1 / ((properColorings H L).card : ℝ)) ≠ 0 := by positivity
  unfold SpinGirth5.heatBath SpinGirth5.condExp
  rw [fiber, sum_image inj.injOn, sum_image inj.injOn]
  simp only [unifMass, proper_update_iff hx, ite_mul, zero_mul, ← sum_filter,
    filter_mem_eq_inter, univ_inter]
  rw [← mul_sum, sum_const, nsmul_eq_mul, mul_comm ((avail H L i x).card : ℝ),
    mul_div_mul_left _ _ hw]
  rw [one_div, div_eq_mul_inv, mul_comm]

end

private lemma projection_algebra (m b s : ℝ) (hm : 0 < m) :
    let p := 1 / (m + 1)
    let d := Real.sqrt (p * (1 - p))
    1 / m * s - p * (b + s) =
      -p / d * (p * (b * ((1 - p) / d) + s * (-p / d))) := by
  intro p d
  have hp : 0 < p := by unfold p; positivity
  have hp' : 0 < 1 - p := by
    unfold p
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hd : d * d = p * (1 - p) := Real.mul_self_sqrt (by positivity)
  rw [← mul_div_assoc b, ← mul_div_assoc s, ← add_div, ← mul_div_assoc p,
    div_mul_div_comm, hd]
  field_simp
  unfold p
  field_simp
  ring

theorem solution {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {K : ℕ} (L : V → Finset (Fin K)) (h : (V → Fin K) → ℝ) (c : Fin K) (x : V → Fin K)
    (hx : x ∈ properColorings H L) (hxc : ∀ j : V, x j ≠ c) (i : V) :
    (1 / (((avail H L i x).erase c).card : ℝ)) *
          ∑ a ∈ (avail H L i x).erase c, h (Function.update x i a) -
        (1 / ((avail H L i x).card : ℝ)) * ∑ a ∈ avail H L i x, h (Function.update x i a) =
      projPi H L i c h x := by
  by_cases hc : c ∈ avail H L i x
  · let A := avail H L i x
    let p := pMarg H L i x
    let d := Real.sqrt (p * (1 - p))
    let f := fun a : Fin K => h (Function.update x i a)
    have hm : 0 < ((A.erase c).card : ℝ) := by
      exact_mod_cast card_pos.mpr ⟨x i, mem_erase.mpr ⟨hxc i, current_available hx i⟩⟩
    have hcard : (A.card : ℝ) = ((A.erase c).card : ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hc).symm
    have ex : eVec H L i c x = -p / d := by
      simp only [eVec, if_pos hc, if_neg (hxc i), zero_sub, d, p]
    have ec : eVec H L i c (Function.update x i c) = (1 - p) / d := by
      simp only [eVec, pMarg, avail_update, if_pos hc, Function.update_self, if_true, d, p]
    have rest : (∑ a ∈ A.erase c, f a * eVec H L i c (Function.update x i a)) =
        (∑ a ∈ A.erase c, f a) * (-p / d) := by
      rw [sum_mul]
      refine sum_congr rfl fun a ha => ?_
      simp only [eVec, pMarg, avail_update, if_pos hc, Function.update_self,
        if_neg (mem_erase.mp ha).1, zero_sub, d, p]
    rw [projPi, if_pos hc, ex, heatBath_average hx,
      ← add_sum_erase A f hc,
      ← add_sum_erase A (fun a => f a * eVec H L i c (Function.update x i a)) hc, ec, rest]
    change 1 / ((A.erase c).card : ℝ) * (∑ a ∈ A.erase c, f a) -
        p * (f c + ∑ a ∈ A.erase c, f a) =
      -p / d * (p * (f c * ((1 - p) / d) + (∑ a ∈ A.erase c, f a) * (-p / d)))
    have hpm : p = 1 / (((A.erase c).card : ℝ) + 1) := by
      rw [← hcard]
      rfl
    unfold d
    rw [hpm]
    exact projection_algebra _ _ _ hm
  · rw [projPi, if_neg hc, erase_eq_of_notMem hc, sub_self]
