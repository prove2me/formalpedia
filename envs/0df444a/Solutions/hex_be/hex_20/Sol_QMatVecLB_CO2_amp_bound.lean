-- Prove2me | solution 1 for QMatVecLB.CO2.amp_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:51:58.807686+00:00
-- url     : https://prove2.me/submissions/8d7cd059-3484-4d94-bd3a-5fa7c9e87e8c

import Mathlib
import Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix
set_option autoImplicit false
namespace QMatVecLB.CO2.AMP
open QMatVecLB.CO2
theorem decPsi_nonneg (V : ℝ) : 0 ≤ decPsi V := by
  unfold decPsi; split_ifs <;> positivity
theorem decPsi_le_one (V : ℝ) : decPsi V ≤ 1 := by
  unfold decPsi; split_ifs with h
  · rw [Real.exp_le_one_iff]; have : 0 < 1 / (2 * V) := by positivity
    linarith
  · norm_num
theorem sq_le_exp (u : ℝ) (hu : 0 ≤ u) : u ^ 2 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [sq_nonneg (u - 1), sq_nonneg u, mul_nonneg hu (sq_nonneg (u - 1))]
theorem deriv_bound (v : ℝ) (hv : 0 < v) :
    Real.exp (-(1 / (2 * v))) * (1 / (2 * v ^ 2)) ≤ 2 := by
  set u := 1 / (2 * v) with hu
  have hu0 : 0 ≤ u := by positivity
  have hv' : 1 / (2 * v ^ 2) = 2 * u ^ 2 := by rw [hu]; field_simp
  rw [hv']
  have h1 := sq_le_exp u hu0
  have h2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-u) := Real.exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le]
theorem hasDeriv_g (v : ℝ) (hv : 0 < v) :
    HasDerivAt (fun x : ℝ => Real.exp (-(1 / (2 * x))))
      (Real.exp (-(1 / (2 * v))) * (1 / (2 * v ^ 2))) v := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 v := by
    simpa using (hasDerivAt_id v).const_mul 2
  have h2 : HasDerivAt (fun x : ℝ => (2 * x)⁻¹) (-(2) / (2 * v) ^ 2) v :=
    h1.inv (by positivity)
  have h3 := (h2.neg).exp
  convert h3 using 1
  · ext x; simp [one_div]
  · rw [show ((-fun x : ℝ => (2 * x)⁻¹) v) = -(1 / (2 * v)) by simp [one_div]]
    field_simp
theorem g_lip (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    Real.exp (-(1 / (2 * y))) - Real.exp (-(1 / (2 * x))) ≤ 2 * (y - x) := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => Real.exp (-(1 / (2 * x))))
    (fun v => Real.exp (-(1 / (2 * v))) * (1 / (2 * v ^ 2))) hxy
    (by
      apply ContinuousOn.rexp; apply ContinuousOn.neg
      apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro z hz; have : 0 < z := lt_of_lt_of_le hx hz.1
      positivity)
    (fun v hv => hasDeriv_g v (lt_trans hx hv.1))
  have hb := deriv_bound c (lt_trans hx hc.1)
  rw [hcd] at hb
  have hyx : 0 < y - x := by linarith
  rwa [div_le_iff₀ hyx] at hb
theorem g_mono (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    Real.exp (-(1 / (2 * x))) ≤ Real.exp (-(1 / (2 * y))) := by
  apply Real.exp_le_exp.mpr
  have : 1 / (2 * y) ≤ 1 / (2 * x) := by
    apply one_div_le_one_div_of_le (by positivity); linarith
  linarith
theorem g_le (y : ℝ) (hy : 0 < y) : Real.exp (-(1 / (2 * y))) ≤ 2 * y := by
  set u := 1 / (2 * y) with hu
  have hu0 : 0 < u := by positivity
  have h2y : 2 * y = 1 / u := by rw [hu]; field_simp
  rw [h2y, le_div_iff₀ hu0]
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-u)).le]
theorem decPsi_mono_lip (x y : ℝ) (hxy : x ≤ y) :
    0 ≤ decPsi y - decPsi x ∧ decPsi y - decPsi x ≤ 2 * (y - x) := by
  unfold decPsi
  by_cases hx : 0 < x
  · have hy : 0 < y := lt_of_lt_of_le hx hxy
    rw [if_pos hx, if_pos hy]
    refine ⟨by linarith [g_mono x y hx hxy], ?_⟩
    rcases eq_or_lt_of_le hxy with h | h
    · subst h; simp
    · exact g_lip x y hx h
  · rw [if_neg hx]
    by_cases hy : 0 < y
    · rw [if_pos hy]
      refine ⟨by have := Real.exp_pos (-(1 / (2 * y))); linarith, ?_⟩
      have := g_le y hy
      push Not at hx; linarith
    · rw [if_neg hy]; simp; linarith
theorem decPsi_lip (x y : ℝ) : |decPsi x - decPsi y| ≤ 2 * |x - y| := by
  rcases le_total x y with h | h
  · obtain ⟨h1, h2⟩ := decPsi_mono_lip x y h
    rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (by linarith)]; exact h2
  · obtain ⟨h1, h2⟩ := decPsi_mono_lip y x h
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]; exact h2
open Finset
theorem median_close {r : ℕ} (v : Fin r → ℝ) (V₀ δ : ℝ)
    (h : r < 2 * (univ.filter (fun l => |v l - V₀| ≤ δ)).card) : |medianVal v - V₀| ≤ δ := by
  set G := univ.filter (fun l => |v l - V₀| ≤ δ) with hG
  set S : Set ℝ := {x | ∃ k, v k = x ∧ r < 2 * (univ.filter (fun l => v l ≤ x)).card} with hS
  have hmed : medianVal v = sInf S := rfl
  have hGne : G.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨k0, hk0G, hmax⟩ := G.exists_max_image v hGne
  have hgS : v k0 ∈ S := by
    refine ⟨k0, rfl, ?_⟩
    have : G ⊆ univ.filter (fun l => v l ≤ v k0) := by
      intro l hl; simp only [mem_filter, mem_univ, true_and]; exact hmax l hl
    have := Finset.card_le_card this
    omega
  have hfin : S.Finite :=
    (Set.finite_range v).subset (fun x ⟨k, hk, _⟩ => ⟨k, hk⟩)
  have hmem : sInf S ∈ S := Set.Nonempty.csInf_mem ⟨_, hgS⟩ hfin
  have hle : sInf S ≤ v k0 := csInf_le hfin.bddBelow hgS
  have hk0 : |v k0 - V₀| ≤ δ := (mem_filter.mp hk0G).2
  rw [hmed]
  obtain ⟨k, hk, hcard⟩ := hmem
  have hlow : V₀ - δ ≤ sInf S := by
    by_contra hcon
    push Not at hcon
    have hdisj : Disjoint (univ.filter (fun l => v l ≤ sInf S)) G := by
      rw [Finset.disjoint_left]
      intro l hl hlG
      have h1 := (mem_filter.mp hl).2
      have h2 := (mem_filter.mp hlG).2
      have := (abs_le.mp h2).1
      linarith
    have hu := Finset.card_union_of_disjoint hdisj
    have hle2 := Finset.card_le_univ (univ.filter (fun l => v l ≤ sInf S) ∪ G)
    simp only [Fintype.card_fin] at hle2
    omega
  have := abs_le.mp hk0
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem prod_sum_pow {Z : Type} [Fintype Z] (r : ℕ) (f : Z → ℝ) :
    ∑ z : Fin r → Z, ∏ l, f (z l) = (∑ z, f z) ^ r := by
  rw [← Fin.prod_const, Fintype.prod_sum]
theorem chernoff {Z : Type} [Fintype Z] (r : ℕ) (p : Z → ℝ) (succ : Z → Prop)
    [DecidablePred succ] (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1)
    (hsucc : (2 / 3 : ℝ) ≤ ∑ z, if succ z then p z else 0) :
    ∑ z : Fin r → Z, (∏ l, p (z l)) *
      (if r ≤ 2 * (univ.filter (fun l => ¬ succ (z l))).card then (1 : ℝ) else 0) ≤
      (19 / 20 : ℝ) ^ r := by
  set c : Z → ℝ := fun z => if succ z then 1 else 9 / 4 with hc
  have hc0 : ∀ z, 0 ≤ c z := fun z => by simp only [hc]; split_ifs <;> norm_num
  have hprodc : ∀ z : Fin r → Z,
      ∏ l, c (z l) = (9 / 4 : ℝ) ^ (univ.filter (fun l => ¬ succ (z l))).card := by
    intro z
    simp only [hc]
    rw [Finset.prod_ite]
    simp [div_pow]
  have hpt : ∀ z : Fin r → Z,
      (∏ l, p (z l)) * (if r ≤ 2 * (univ.filter (fun l => ¬ succ (z l))).card then (1 : ℝ) else 0)
        ≤ (2 / 3 : ℝ) ^ r * ∏ l, (p (z l) * c (z l)) := by
    intro z
    rw [Finset.prod_mul_distrib, hprodc]
    have hP : 0 ≤ ∏ l, p (z l) := Finset.prod_nonneg (fun l _ => hp _)
    set F := (univ.filter (fun l => ¬ succ (z l))).card
    split_ifs with hF
    · have h1 : (3 / 2 : ℝ) ^ r ≤ (9 / 4 : ℝ) ^ F := by
        calc (3 / 2 : ℝ) ^ r ≤ (3 / 2 : ℝ) ^ (2 * F) := pow_le_pow_right₀ (by norm_num) hF
          _ = (9 / 4 : ℝ) ^ F := by rw [pow_mul]; norm_num
      have h2 : (2 / 3 : ℝ) ^ r * (3 / 2 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
      have h3 : 1 ≤ (2 / 3 : ℝ) ^ r * (9 / 4 : ℝ) ^ F := by
        calc (1 : ℝ) = (2 / 3 : ℝ) ^ r * (3 / 2 : ℝ) ^ r := h2.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      nlinarith
    · rw [mul_zero]; positivity
  calc _ ≤ ∑ z : Fin r → Z, (2 / 3 : ℝ) ^ r * ∏ l, (p (z l) * c (z l)) :=
        Finset.sum_le_sum (fun z _ => hpt z)
    _ = (2 / 3 : ℝ) ^ r * (∑ z, p z * c z) ^ r := by
        rw [← Finset.mul_sum, prod_sum_pow r (fun z => p z * c z)]
    _ ≤ (2 / 3 : ℝ) ^ r * (17 / 12 : ℝ) ^ r := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (Finset.sum_nonneg (fun z _ => mul_nonneg (hp z) (hc0 z)))
        have : ∀ z, p z * c z = p z + 5 / 4 * (p z - if succ z then p z else 0) := by
          intro z; simp only [hc]; split_ifs <;> ring
        simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
        linarith
    _ = (17 / 18 : ℝ) ^ r := by rw [← mul_pow]; norm_num
    _ ≤ (19 / 20 : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
end QMatVecLB.CO2.AMP
namespace QMatVecLB.CO2.AMP
open QMatVecLB.CO2 Finset
theorem amp_bound_main {Z : Type} [Fintype Z] (r : ℕ) (p val : Z → ℝ) (succ : Z → Prop)
    [DecidablePred succ] (V₀ δ : ℝ) (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1)
    (hsucc : (2 / 3 : ℝ) ≤ ∑ z, if succ z then p z else 0)
    (hval : ∀ z, succ z → |val z - V₀| ≤ δ) :
    |ampStat r p val - decPsi V₀| ≤ 2 * δ + (19 / 20 : ℝ) ^ r := by
  have hδ : 0 ≤ δ := by
    by_contra hneg
    push Not at hneg
    have : ∀ z, (if succ z then p z else 0) = 0 := by
      intro z; split_ifs with hz
      · exact absurd (lt_of_le_of_lt (abs_nonneg _) (lt_of_le_of_lt (hval z hz) hneg)) (lt_irrefl 0)
      · rfl
    simp only [this, Finset.sum_const_zero] at hsucc
    norm_num at hsucc
  set w : (Fin r → Z) → ℝ := fun z => ∏ l, p (z l) with hw
  have hw0 : ∀ z, 0 ≤ w z := fun z => Finset.prod_nonneg (fun l _ => hp _)
  have hw1 : ∑ z, w z = 1 := by rw [hw, prod_sum_pow, hsum, one_pow]
  set ind : (Fin r → Z) → ℝ := fun z =>
    if r ≤ 2 * (univ.filter (fun l => ¬ succ (z l))).card then (1 : ℝ) else 0 with hind
  have hpt : ∀ z : Fin r → Z,
      |decPsi (medianVal (fun l => val (z l))) - decPsi V₀| ≤ 2 * δ + ind z := by
    intro z
    simp only [hind]
    split_ifs with hF
    · have h1 := decPsi_nonneg (medianVal (fun l => val (z l)))
      have h2 := decPsi_le_one (medianVal (fun l => val (z l)))
      have h3 := decPsi_nonneg V₀
      have h4 := decPsi_le_one V₀
      rw [abs_le]; constructor <;> linarith
    · push Not at hF
      have hcnt := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
        (fun l => succ (z l))
      simp only [Finset.card_univ, Fintype.card_fin] at hcnt
      have hsub : univ.filter (fun l => succ (z l)) ⊆
          univ.filter (fun l => |val (z l) - V₀| ≤ δ) := by
        intro l hl
        simp only [mem_filter, mem_univ, true_and] at hl ⊢
        exact hval _ hl
      have hcs := Finset.card_le_card hsub
      have hmc := median_close (fun l => val (z l)) V₀ δ (by omega)
      calc _ ≤ 2 * |medianVal (fun l => val (z l)) - V₀| := decPsi_lip _ _
        _ ≤ 2 * δ := by linarith
        _ = 2 * δ + 0 := by ring
  have hdiff : ampStat r p val - decPsi V₀ =
      ∑ z, w z * (decPsi (medianVal (fun l => val (z l))) - decPsi V₀) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    rfl
  rw [hdiff]
  calc _ ≤ ∑ z, |w z * (decPsi (medianVal (fun l => val (z l))) - decPsi V₀)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z, w z * |decPsi (medianVal (fun l => val (z l))) - decPsi V₀| := by
        congr 1; ext z; rw [abs_mul, abs_of_nonneg (hw0 z)]
    _ ≤ ∑ z, w z * (2 * δ + ind z) :=
        Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hpt z) (hw0 z))
    _ = 2 * δ * ∑ z, w z + ∑ z, w z * ind z := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1; ext z; ring
    _ ≤ 2 * δ + (19 / 20 : ℝ) ^ r := by
        rw [hw1, mul_one]
        have := chernoff r p succ hp hsum hsucc
        linarith
end QMatVecLB.CO2.AMP
open QMatVecLB.CO2 in
theorem solution {Z : Type} [Fintype Z] (r : ℕ) (p val : Z → ℝ) (succ : Z → Prop)
    [DecidablePred succ] (V₀ δ : ℝ) (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1)
    (hsucc : (2 / 3 : ℝ) ≤ ∑ z, if succ z then p z else 0)
    (hval : ∀ z, succ z → |val z - V₀| ≤ δ) :
    |ampStat r p val - decPsi V₀| ≤ 2 * δ + (19 / 20 : ℝ) ^ r :=
  QMatVecLB.CO2.AMP.amp_bound_main r p val succ V₀ δ hp hsum hsucc hval
