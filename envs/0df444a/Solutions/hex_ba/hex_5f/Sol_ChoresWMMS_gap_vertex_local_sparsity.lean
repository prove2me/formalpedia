-- Prove2me | solution 1 for ChoresWMMS.gap_vertex_local_sparsity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:47:17.469992+00:00
-- url     : https://prove2.me/submissions/dda0f4ee-846d-44f5-8ed5-88f7ba8e0ed7

import Mathlib

open Finset

namespace ChoresWMMS.GVL

variable {n m : ℕ}

/-- Extension by zero from a finite set of positions. -/
noncomputable def E (S : Finset (Fin n × Fin m)) :
    ({p // p ∈ S} → ℝ) →ₗ[ℝ] (Fin n → Fin m → ℝ) where
  toFun d := fun i j => if h : (i, j) ∈ S then d ⟨(i, j), h⟩ else 0
  map_add' a b := by
    funext i j
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- Column sums over `J` and weighted row sums over `I`. -/
noncomputable def R (v : Fin n → Fin m → ℝ) (I : Finset (Fin n)) (J : Finset (Fin m)) :
    (Fin n → Fin m → ℝ) →ₗ[ℝ] ({j // j ∈ J} → ℝ) × ({i // i ∈ I} → ℝ) where
  toFun y := (fun j => ∑ i, y i j.1, fun i => ∑ j, v i.1 j * y i.1 j)
  map_add' a b := by
    ext j
    · simp [Finset.sum_add_distrib]
    · simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    ext j
    · simp [Finset.mul_sum]
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_mk, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)

end ChoresWMMS.GVL

open ChoresWMMS.GVL

theorem solution {n m : ℕ} (v : Fin n → Fin m → ℝ) (T : Fin n → ℝ) (elig : Fin n → Fin m → Prop)
    (x : Fin n → Fin m → ℝ)
    (hx : x ∈ Set.extremePoints ℝ
      {y : Fin n → Fin m → ℝ | (∀ i j, 0 ≤ y i j) ∧ (∀ i j, ¬ elig i j → y i j = 0) ∧
        (∀ j, ∑ i, y i j = 1) ∧ (∀ i, ∑ j, v i j * y i j ≤ T i)}) :
    ∀ (I : Finset (Fin n)) (J : Finset (Fin m)),
      (Finset.univ.filter (fun p : Fin n × Fin m => p.1 ∈ I ∧ p.2 ∈ J ∧ x p.1 p.2 ≠ 0)).card ≤
        I.card + J.card := by
  intro I J
  classical
  set P := {y : Fin n → Fin m → ℝ | (∀ i j, 0 ≤ y i j) ∧ (∀ i j, ¬ elig i j → y i j = 0) ∧
        (∀ j, ∑ i, y i j = 1) ∧ (∀ i, ∑ j, v i j * y i j ≤ T i)} with hP
  rw [mem_extremePoints] at hx
  obtain ⟨hxP, hext⟩ := hx
  obtain ⟨hx0, hxe, hxr, hxl⟩ := hxP
  set S := Finset.univ.filter (fun p : Fin n × Fin m => p.1 ∈ I ∧ p.2 ∈ J ∧ x p.1 p.2 ≠ 0) with hS
  by_contra hcard
  push Not at hcard
  set L := (R v I J).comp (E S) with hL
  have hdim : Module.finrank ℝ (({j // j ∈ J} → ℝ) × ({i // i ∈ I} → ℝ)) <
      Module.finrank ℝ ({p // p ∈ S} → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card]
    rw [Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := L) hdim
  obtain ⟨d, hdk, hd0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker] at hdk
  set e := E S d with he
  have heS : ∀ i j, (i, j) ∉ S → e i j = 0 := by
    intro i j h; simp only [he, E, LinearMap.coe_mk, AddHom.coe_mk, dif_neg h]
  have hene : e ≠ 0 := by
    intro h0
    apply hd0
    funext p
    have := congrFun (congrFun h0 p.1.1) p.1.2
    simp only [he, E, LinearMap.coe_mk, AddHom.coe_mk, dif_pos p.2, Pi.zero_apply] at this
    simpa using this
  have hcol : ∀ j, ∑ i, e i j = 0 := fun j => by
    by_cases hj : j ∈ J
    · have := congrArg Prod.fst hdk
      exact congrFun this ⟨j, hj⟩
    · exact Finset.sum_eq_zero (fun i _ => heS i j (by
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]; tauto))
  have hrow : ∀ i, ∑ j, v i j * e i j = 0 := fun i => by
    by_cases hi : i ∈ I
    · have := congrArg Prod.snd hdk
      exact congrFun this ⟨i, hi⟩
    · exact Finset.sum_eq_zero (fun j _ => by
        rw [heS i j (by simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]; tauto),
          mul_zero])
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos]; omega
  set ε := S.inf' hSne (fun p => x p.1 p.2 / (|e p.1 p.2| + 1)) with hε
  have hxpos : ∀ p ∈ S, 0 < x p.1 p.2 := by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).2.2.2
    exact lt_of_le_of_ne (hx0 _ _) (Ne.symm h1)
  have hεpos : 0 < ε := by
    rw [hε, Finset.lt_inf'_iff]
    intro p hp
    exact div_pos (hxpos p hp) (by positivity)
  have hbound : ∀ i j, ε * |e i j| ≤ x i j := by
    intro i j
    by_cases h : (i, j) ∈ S
    · have hle : ε ≤ x i j / (|e i j| + 1) := Finset.inf'_le _ h
      have hxij := hxpos _ h
      have h2 : ε * |e i j| ≤ x i j / (|e i j| + 1) * |e i j| :=
        mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      have h3 : x i j / (|e i j| + 1) * |e i j| ≤ x i j := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg (e i j)]
      linarith
    · rw [heS i j h, abs_zero, mul_zero]; exact hx0 i j
  have hmem : ∀ s : ℝ, |s| ≤ ε → x + s • e ∈ P := by
    intro s hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := hbound i j
      have h2 : |s * e i j| ≤ ε * |e i j| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      have h3 := neg_abs_le (s * e i j)
      linarith
    · intro i j hij
      have hx' := hxe i j hij
      have hnot : (i, j) ∉ S := by
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
        exact fun _ _ => hx'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx', heS i j hnot, mul_zero, add_zero]
    · intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hcol j, hxr j, mul_zero, add_zero]
    · intro i
      have : ∑ j, v i j * (x + s • e) i j = ∑ j, v i j * x i j + s * ∑ j, v i j * e i j := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [this, hrow i, mul_zero, add_zero]
      exact hxl i
  have h1 := hmem (-ε) (by rw [abs_neg, abs_of_pos hεpos])
  have h2 := hmem ε (by rw [abs_of_pos hεpos])
  have hseg : x ∈ openSegment ℝ (x + (-ε) • e) (x + ε • e) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have := (hext _ h1 _ h2 hseg).2
  apply hene
  funext i j
  have hij := congrFun (congrFun this i) j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hij
  have : ε * e i j = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · simpa using h
