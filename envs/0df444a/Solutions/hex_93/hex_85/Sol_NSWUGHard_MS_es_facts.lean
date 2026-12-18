-- Prove2me | solution 1 for NSWUGHard.MS.es_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:58:52.916267+00:00
-- url     : https://prove2.me/submissions/7291e8bc-c8d5-47c2-bd8f-6a7b83dd3ea7

import Mathlib
import Definitions.hex_b9.hex_e8.Def_NSWUGHard_MS
import Definitions.hex_96.hex_94.Def_NSWUGHard_Influence

noncomputable section
open Classical

namespace NSWUGHard.MS.EsFacts_pf
open NSWUGHard NSWUGHard.MS Finset

variable {q R : ℕ}

theorem Npos (q : ℕ) : (0 : ℝ) < (q : ℝ) + 1 := by positivity

theorem sum_const_fin (q : ℕ) (c : ℝ) : ∑ _t : Fin (q + 1), c = ((q : ℝ) + 1) * c := by
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_dl_mul (s : Fin (q + 1)) (g : Fin (q + 1) → ℝ) :
    ∑ t, (if s = t then (1 : ℝ) else 0) * g t = g s := by simp

theorem sum_mul_dl (u : Fin (q + 1)) (g : Fin (q + 1) → ℝ) :
    ∑ t, g t * (if t = u then (1 : ℝ) else 0) = g u := by simp

/-- product kernels compose coordinatewise -/
theorem comp_prod (κ μ' : Fin R → Fin (q + 1) → Fin (q + 1) → ℝ) (y w : Cube q R) :
    ∑ z : Cube q R, (∏ i, κ i (y i) (z i)) * (∏ i, μ' i (z i) (w i)) =
      ∏ i, ∑ t, κ i (y i) t * μ' i t (w i) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

theorem prod_ite_mem (S : Finset (Fin R)) (u v : Fin R → ℝ) :
    (∏ i, if i ∈ S then u i else v i) = (∏ i ∈ S, u i) * ∏ i ∈ Sᶜ, v i := by
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext i; simp
  · congr 1; ext i; simp

theorem sum_prod_ite (u v : Fin R → ℝ) :
    ∑ S : Finset (Fin R), (∏ i, if i ∈ S then u i else v i) = ∏ i, (u i + v i) := by
  rw [Fintype.prod_add]
  exact Finset.sum_congr rfl fun S _ => prod_ite_mem S u v

/-- the ES kernel at coordinate `i` -/
def kk (S : Finset (Fin R)) (i : Fin R) (s t : Fin (q + 1)) : ℝ :=
  if i ∈ S then (((q : ℝ) + 1) * (if s = t then 1 else 0) - 1) / ((q : ℝ) + 1)
  else 1 / ((q : ℝ) + 1)

/-- per-coordinate kernel algebra -/
theorem kk_comp (S T : Finset (Fin R)) (i : Fin R) (s u : Fin (q + 1)) :
    ∑ t, kk S i s t * kk T i t u = if (i ∈ S ↔ i ∈ T) then kk S i s u else 0 := by
  have hN := (Npos q).ne'
  unfold kk
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp only [hS, hT, if_true, if_false,
    iff_true, iff_false, not_true]
  · -- b ∘ b = b
    have : ∀ t : Fin (q + 1), ((((q : ℝ) + 1) * (if s = t then 1 else 0) - 1) / ((q : ℝ) + 1)) *
        ((((q : ℝ) + 1) * (if t = u then 1 else 0) - 1) / ((q : ℝ) + 1)) =
        (if s = t then (1 : ℝ) else 0) * (if t = u then 1 else 0)
          - (if s = t then (1 : ℝ) else 0) * (1 / ((q : ℝ) + 1))
          - (1 / ((q : ℝ) + 1)) * (if t = u then 1 else 0) + 1 / ((q : ℝ) + 1) ^ 2 := by
      intro t; field_simp; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_dl_mul, sum_mul_dl,
      sum_const_fin]
    field_simp; ring
  · -- b ∘ a = 0
    rw [← Finset.sum_mul]
    have : ∑ t : Fin (q + 1), (((q : ℝ) + 1) * (if s = t then 1 else 0) - 1) / ((q : ℝ) + 1) = 0 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    rw [this, zero_mul]
  · -- a ∘ b = 0
    rw [← Finset.mul_sum]
    have : ∑ t : Fin (q + 1), (((q : ℝ) + 1) * (if t = u then 1 else 0) - 1) / ((q : ℝ) + 1) = 0 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    rw [this, mul_zero]
  · -- a ∘ a = a
    rw [sum_const_fin]; field_simp


theorem condExp_kernel (f : Cube q R → ℝ) (T : Finset (Fin R)) (y : Cube q R) :
    condExp f T y = ∑ z : Cube q R,
      (∏ i, if i ∈ T then (if y i = z i then (1 : ℝ) else 0) else 1 / ((q : ℝ) + 1)) * f z := by
  have hN := (Npos q).ne'
  set c' : Fin R → Fin (q + 1) → Fin (q + 1) → ℝ :=
    fun i s t => if i ∈ T then (if s = t then 1 else 0) else 1 with hc'
  have h1 : ∀ z : Cube q R, (∏ i, c' i (y i) (z i)) =
      if (∀ i ∈ T, z i = y i) then 1 else 0 := by
    intro z
    have : ∀ i, c' i (y i) (z i) = if (i ∈ T → y i = z i) then 1 else 0 := by
      intro i; simp only [hc']; by_cases h : i ∈ T <;> simp [h]
    simp only [this]
    rw [Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h i hi; exact (h i (Finset.mem_univ _) hi).symm
    · intro h i _ hi; exact (h i hi).symm
  have hnum : (∑ x ∈ Finset.univ.filter (fun x : Cube q R => ∀ i ∈ T, x i = y i), f x) =
      ∑ z : Cube q R, (∏ i, c' i (y i) (z i)) * f z := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [h1 z]; split_ifs <;> simp
  have hden : (((Finset.univ.filter (fun x : Cube q R => ∀ i ∈ T, x i = y i)).card : ℕ) : ℝ) =
      ∏ i : Fin R, (if i ∈ T then (1 : ℝ) else ((q : ℝ) + 1)) := by
    rw [Finset.card_filter, Nat.cast_sum]
    have : ∀ z : Cube q R, (((if (∀ i ∈ T, z i = y i) then 1 else 0 : ℕ)) : ℝ) =
        (∏ i, c' i (y i) (z i)) * 1 := by
      intro z; rw [h1 z, mul_one]; split_ifs <;> simp
    simp only [this, mul_one]
    have hpu := Finset.prod_univ_sum (fun _ => (Finset.univ : Finset (Fin (q + 1))))
      (fun i t => c' i (y i) t)
    rw [Fintype.piFinset_univ] at hpu
    rw [← hpu]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hc']
    by_cases h : i ∈ T
    · simp [h]
    · simp [h, sum_const_fin]
  unfold condExp
  rw [hnum, hden, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_div_right_comm, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [hc']
  by_cases h : i ∈ T <;> simp [h]

theorem mobius (S : Finset (Fin R)) (y z : Cube q R) :
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
      (∏ i, if i ∈ T then (if y i = z i then (1 : ℝ) else 0) else 1 / ((q : ℝ) + 1)) =
    ∏ i, kk S i (y i) (z i) := by
  have hN := (Npos q).ne'
  set dl : Fin R → ℝ := fun i => if y i = z i then 1 else 0 with hdl
  have hk : ∀ i, kk S i (y i) (z i) = if i ∈ S then dl i + (-(1 / ((q : ℝ) + 1))) else 1 / ((q : ℝ) + 1) := by
    intro i
    by_cases h1 : i ∈ S <;> by_cases h2 : y i = z i <;> simp [h1, h2, hdl, kk] <;> field_simp <;> ring
  simp only [hk]
  rw [prod_ite_mem, Finset.prod_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.mem_powerset] at hT
  rw [prod_ite_mem, Finset.prod_const, Finset.prod_const, Finset.prod_const]
  have hcT : (Tᶜ).card = R - T.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hcS : (Sᶜ).card = R - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hsd : (S \ T).card = S.card - T.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT]
  have hle1 : T.card ≤ S.card := Finset.card_le_card hT
  have hle2 : S.card ≤ R := by
    calc S.card ≤ (Finset.univ : Finset (Fin R)).card := Finset.card_le_univ _
      _ = R := by simp
  rw [hcT, hcS, hsd, neg_pow]
  have : (1 / ((q : ℝ) + 1)) ^ (R - T.card) =
      (1 / ((q : ℝ) + 1)) ^ (S.card - T.card) * (1 / ((q : ℝ) + 1)) ^ (R - S.card) := by
    rw [← pow_add]; congr 1; omega
  rw [this]; ring

theorem es_kernel (f : Cube q R → ℝ) (S : Finset (Fin R)) (y : Cube q R) :
    esComp f S y = ∑ z : Cube q R, (∏ i, kk S i (y i) (z i)) * f z := by
  unfold esComp
  simp only [condExp_kernel, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← mobius S y z, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T _ => ?_
  ring


/-- the full ES kernel -/
def K (S : Finset (Fin R)) (y z : Cube q R) : ℝ := ∏ i, kk S i (y i) (z i)

theorem kk_symm (S : Finset (Fin R)) (i : Fin R) (s t : Fin (q + 1)) : kk S i s t = kk S i t s := by
  unfold kk; simp only [eq_comm]

theorem K_symm (S : Finset (Fin R)) (y z : Cube q R) : K S y z = K S z y := by
  unfold K; exact Finset.prod_congr rfl fun i _ => kk_symm S i _ _

theorem K_comp (S T : Finset (Fin R)) (y w : Cube q R) :
    ∑ z : Cube q R, K S y z * K T z w = if S = T then K S y w else 0 := by
  unfold K
  rw [comp_prod]
  simp only [kk_comp]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra hc; push Not at hc; exact h (Finset.ext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem esK (f : Cube q R → ℝ) (S : Finset (Fin R)) (y : Cube q R) :
    esComp f S y = ∑ z : Cube q R, K S y z * f z := es_kernel f S y

theorem es_sum (f : Cube q R → ℝ) (y : Cube q R) : ∑ S : Finset (Fin R), esComp f S y = f y := by
  have hN := (Npos q).ne'
  simp only [esK, K]
  rw [Finset.sum_comm]
  have : ∀ z : Cube q R, ∑ S : Finset (Fin R), (∏ i, kk S i (y i) (z i)) * f z =
      (if y = z then 1 else 0) * f z := by
    intro z
    rw [← Finset.sum_mul]
    congr 1
    have := sum_prod_ite (R := R)
      (fun i => (((q : ℝ) + 1) * (if y i = z i then 1 else 0) - 1) / ((q : ℝ) + 1))
      (fun _ => 1 / ((q : ℝ) + 1))
    simp only [kk]
    rw [this]
    have h2 : ∀ i, (((q : ℝ) + 1) * (if y i = z i then 1 else 0) - 1) / ((q : ℝ) + 1) +
        1 / ((q : ℝ) + 1) = if y i = z i then 1 else 0 := by
      intro i; field_simp; ring
    simp only [h2]
    rw [Finset.prod_boole]
    congr 1
    apply propext; constructor
    · intro h; funext i; exact h i (Finset.mem_univ _)
    · intro h i _; rw [h]
  simp only [this]
  simp

theorem es_orth (f g : Cube q R → ℝ) (S T : Finset (Fin R)) (hST : S ≠ T) :
    ∑ y : Cube q R, esComp f S y * esComp g T y = 0 := by
  simp only [esK, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun w _ => ?_
  have : ∀ a b : Cube q R, ∑ y : Cube q R, K S y a * f a * (K T y b * g b) =
      (∑ y : Cube q R, K S a y * K T y b) * (f a * g b) := by
    intro a b
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [K_symm S y a]; ring
  rw [this, K_comp, if_neg hST, zero_mul]

theorem es_idem (f : Cube q R → ℝ) (S T : Finset (Fin R)) :
    esComp (esComp f S) T = if T = S then esComp f S else fun _ => 0 := by
  funext y
  simp only [esK, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ w : Cube q R, ∑ z : Cube q R, K T y z * (K S z w * f w) =
      (∑ z : Cube q R, K T y z * K S z w) * f w := by
    intro w; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => ?_; ring
  simp only [this, K_comp]
  split_ifs with h
  · subst h; simp [esK]
  · simp

theorem es_junta (f : Cube q R → ℝ) (S : Finset (Fin R)) : IsJunta S (esComp f S) := by
  intro y y' h
  simp only [esK, K]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold kk
  by_cases hi : i ∈ S
  · simp [hi, h i hi]
  · simp [hi]

theorem sum_kk (S : Finset (Fin R)) (i : Fin R) (s : Fin (q + 1)) :
    ∑ t, kk S i s t = if i ∈ S then 0 else 1 := by
  have hN := (Npos q).ne'
  unfold kk
  by_cases hi : i ∈ S
  · simp only [hi, if_true]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
  · simp only [hi, if_false]; rw [sum_const_fin]; field_simp

theorem es_noise (γ : ℝ) (f : Cube q R → ℝ) (S : Finset (Fin R)) :
    esComp (noiseSmooth γ f) S = fun y => (1 - γ) ^ S.card * esComp f S y := by
  have hN := (Npos q).ne'
  funext y
  simp only [esK, noiseSmooth, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 : ∑ z : Cube q R, K S y z *
      ((∏ i, ((1 - γ) * (if z i = w i then 1 else 0) + γ / ((q : ℝ) + 1))) * f w) =
      (∑ z : Cube q R, K S y z *
        (∏ i, ((1 - γ) * (if z i = w i then 1 else 0) + γ / ((q : ℝ) + 1)))) * f w := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => ?_; ring
  rw [h1]
  unfold K
  rw [comp_prod (μ' := fun i s t => (1 - γ) * (if s = t then 1 else 0) + γ / ((q : ℝ) + 1))]
  have h2 : ∀ i, ∑ t, kk S i (y i) t * ((1 - γ) * (if t = w i then 1 else 0) + γ / ((q : ℝ) + 1)) =
      (if i ∈ S then (1 - γ) else 1) * kk S i (y i) (w i) := by
    intro i
    have : ∀ t, kk S i (y i) t * ((1 - γ) * (if t = w i then 1 else 0) + γ / ((q : ℝ) + 1)) =
        (1 - γ) * (kk S i (y i) t * (if t = w i then 1 else 0)) + γ / ((q : ℝ) + 1) * kk S i (y i) t := by
      intro t; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, sum_mul_dl, sum_kk]
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, if_false]; unfold kk; simp only [hi, if_false]; field_simp; ring
  simp only [h2]
  rw [Finset.prod_mul_distrib, prod_ite_mem]
  simp only [Finset.prod_const, one_pow, mul_one]
  ring


theorem sum_update (i : Fin R) (f : Cube q R → ℝ) (y : Cube q R) :
    ∑ z : Cube q R, (if (∀ j, j ≠ i → y j = z j) then f z else 0) =
      ∑ t : Fin (q + 1), f (Function.update y i t) := by
  have : ∀ t : Fin (q + 1), f (Function.update y i t) =
      ∑ z : Cube q R, if z = Function.update y i t then f z else 0 := by
    intro t; rw [Finset.sum_ite_eq']; simp
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hc : ∀ j, j ≠ i → y j = z j
  · rw [if_pos hc]
    have hiff : ∀ t, (z = Function.update y i t) ↔ t = z i := by
      intro t; constructor
      · intro h; rw [h]; simp
      · intro h; funext j; by_cases hj : j = i
        · subst hj; simp [h]
        · rw [Function.update_of_ne hj]; exact (hc j hj).symm
    simp only [hiff]
    rw [Finset.sum_ite_eq']; simp
  · rw [if_neg hc]
    symm
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [if_neg]
    intro h; apply hc; intro j hj; rw [h, Function.update_of_ne hj]

theorem es_avg (i : Fin R) (f : Cube q R → ℝ) (y : Cube q R) :
    avgAt i f y = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin R) => i ∉ S), esComp f S y := by
  have hN := (Npos q).ne'
  rw [Finset.sum_filter]
  simp only [esK]
  have : ∀ S : Finset (Fin R), (if i ∉ S then ∑ z : Cube q R, K S y z * f z else 0) =
      ∑ z : Cube q R, (if i ∉ S then K S y z else 0) * f z := by
    intro S; split_ifs <;> simp
  simp only [this]
  rw [Finset.sum_comm]
  have h2 : ∀ z : Cube q R, ∑ S : Finset (Fin R), (if i ∉ S then K S y z else 0) * f z =
      (1 / ((q : ℝ) + 1)) * ((if (∀ j, j ≠ i → y j = z j) then 1 else 0) * f z) := by
    intro z
    rw [← Finset.sum_mul]
    have hS : ∀ S : Finset (Fin R), (if i ∉ S then K S y z else 0) =
        ∏ j, if j ∈ S then (if j = i then 0 else
          (((q : ℝ) + 1) * (if y j = z j then 1 else 0) - 1) / ((q : ℝ) + 1)) else 1 / ((q : ℝ) + 1) := by
      intro S
      by_cases hiS : i ∈ S
      · rw [if_neg (not_not.mpr hiS)]
        symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiS])
      · rw [if_pos hiS]; unfold K
        refine Finset.prod_congr rfl fun j _ => ?_
        unfold kk
        by_cases hj : j ∈ S
        · have : j ≠ i := fun h => hiS (h ▸ hj)
          simp [hj, this]
        · simp [hj]
    simp only [hS]
    rw [sum_prod_ite]
    have h3 : ∀ j, (if j = i then (0 : ℝ) else
          (((q : ℝ) + 1) * (if y j = z j then 1 else 0) - 1) / ((q : ℝ) + 1)) + 1 / ((q : ℝ) + 1) =
        (if j = i then 1 / ((q : ℝ) + 1) else 1) * (if (j ≠ i → y j = z j) then 1 else 0) := by
      intro j
      by_cases hj : j = i
      · simp [hj]
      · by_cases hy : y j = z j <;> simp [hj, hy] <;> field_simp <;> ring
    simp only [h3]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_boole]
    simp only [Finset.mem_univ, if_true, true_implies]
    ring
  simp only [h2]
  rw [← Finset.mul_sum]
  have h4 : ∀ z : Cube q R, (if (∀ j, j ≠ i → y j = z j) then (1 : ℝ) else 0) * f z =
      if (∀ j, j ≠ i → y j = z j) then f z else 0 := by
    intro z; split_ifs <;> simp
  simp only [h4, sum_update]
  unfold avgAt; ring

theorem es_add (f g : Cube q R → ℝ) (S : Finset (Fin R)) :
    esComp (fun y => f y + g y) S = fun y => esComp f S y + esComp g S y := by
  funext y; simp only [esK, mul_add, Finset.sum_add_distrib]

theorem es_smul (c : ℝ) (f : Cube q R → ℝ) (S : Finset (Fin R)) :
    esComp (fun y => c * f y) S = fun y => c * esComp f S y := by
  funext y; simp only [esK, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_; ring

theorem es_finsum {ι : Type} (s : Finset ι) (g : ι → Cube q R → ℝ) (S : Finset (Fin R)) (y : Cube q R) :
    esComp (fun x => ∑ T ∈ s, g T x) S y = ∑ T ∈ s, esComp (g T) S y := by
  simp only [esK, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem es_lowDeg (f : Cube q R → ℝ) (d : ℕ) (S : Finset (Fin R)) (y : Cube q R) :
    esComp (lowDegPart f d) S y = if S.card ≤ d then esComp f S y else 0 := by
  unfold lowDegPart
  rw [es_finsum]
  simp only [es_idem]
  have : ∀ T : Finset (Fin R), (if S = T then esComp f T else fun _ => (0 : ℝ)) y =
      if S = T then esComp f T y else 0 := by
    intro T; split_ifs <;> rfl
  simp only [this]
  rw [Finset.sum_ite_eq]
  simp

theorem es_degInf (f : Cube q R → ℝ) (d : ℕ) (i : Fin R) :
    degInfluence f d i = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin R) => i ∈ S ∧ S.card ≤ d),
      cubeExp (fun y => esComp f S y ^ 2) := by
  unfold degInfluence influence
  simp only [es_lowDeg]
  rw [← Finset.filter_filter, Finset.sum_filter (p := fun S : Finset (Fin R) => S.card ≤ d)]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs
  · rfl
  · simp [cubeExp]

theorem es_parseval (f : Cube q R → ℝ) :
    cubeExp (fun y => f y ^ 2) = ∑ S : Finset (Fin R), cubeExp (fun y => esComp f S y ^ 2) := by
  unfold cubeExp
  rw [← Finset.sum_div]
  congr 1
  have : ∀ y : Cube q R, f y ^ 2 = ∑ S : Finset (Fin R), ∑ T : Finset (Fin R), esComp f S y * esComp f T y := by
    intro y; rw [← es_sum f y, sq, Finset.sum_mul_sum]
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single S]
  · refine Finset.sum_congr rfl fun y _ => ?_; ring
  · intro T _ hT; exact es_orth f f S T (Ne.symm hT)
  · simp

end NSWUGHard.MS.EsFacts_pf

open NSWUGHard NSWUGHard.MS NSWUGHard.MS.EsFacts_pf in
theorem solution (q R : ℕ) :
    (∀ (f : Cube q R → ℝ) (S : Finset (Fin R)) (y : Cube q R),
      esComp f S y = ∑ z : Cube q R, (∏ i : Fin R,
        if i ∈ S then (((q : ℝ) + 1) * (if y i = z i then 1 else 0) - 1) / ((q : ℝ) + 1)
        else 1 / ((q : ℝ) + 1)) * f z) ∧
    (∀ (f : Cube q R → ℝ) (y : Cube q R), ∑ S : Finset (Fin R), esComp f S y = f y) ∧
    (∀ (f g : Cube q R → ℝ) (S T : Finset (Fin R)), S ≠ T →
      ∑ y : Cube q R, esComp f S y * esComp g T y = 0) ∧
    (∀ (f : Cube q R → ℝ) (S T : Finset (Fin R)),
      esComp (esComp f S) T = if T = S then esComp f S else fun _ => 0) ∧
    (∀ (f : Cube q R → ℝ) (S : Finset (Fin R)), IsJunta S (esComp f S)) ∧
    (∀ (γ : ℝ) (f : Cube q R → ℝ) (S : Finset (Fin R)),
      esComp (noiseSmooth γ f) S = fun y => (1 - γ) ^ S.card * esComp f S y) ∧
    (∀ (i : Fin R) (f : Cube q R → ℝ) (y : Cube q R),
      avgAt i f y = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin R) => i ∉ S), esComp f S y) ∧
    (∀ (f : Cube q R → ℝ) (d : ℕ) (i : Fin R),
      degInfluence f d i = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin R) => i ∈ S ∧ S.card ≤ d),
        cubeExp (fun y => esComp f S y ^ 2)) ∧
    (∀ (f : Cube q R → ℝ),
      cubeExp (fun y => f y ^ 2) = ∑ S : Finset (Fin R), cubeExp (fun y => esComp f S y ^ 2)) ∧
    (∀ (f g : Cube q R → ℝ) (S : Finset (Fin R)),
      esComp (fun y => f y + g y) S = fun y => esComp f S y + esComp g S y) ∧
    (∀ (c : ℝ) (f : Cube q R → ℝ) (S : Finset (Fin R)),
      esComp (fun y => c * f y) S = fun y => c * esComp f S y) :=
  ⟨fun f S y => es_kernel f S y, es_sum, es_orth, es_idem, es_junta, es_noise, es_avg, es_degInf,
    es_parseval, es_add, es_smul⟩
