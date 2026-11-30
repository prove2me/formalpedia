-- Prove2me | solution 1 for PermutationStreams.Parity.communication_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:28:40.685805+00:00
-- url     : https://prove2.me/submissions/6faec7ae-e697-4121-969a-7f208e813589

import Theorems.hex_51.hex_6f.Thm_PermutationStreams_Parity_sign_correlation
import Definitions.hex_94.hex_c5.Def_PermutationStreams_Parity_Protocols

open PermutationStreams.Parity

namespace PSCLB

abbrev V (m : ℕ) := Fin m → Fin 3

/-- expectation of a function of the three projections under `mu6^{⊗m}` -/
noncomputable def Ex (m : ℕ) (g : V m → V m → V m → ℂ) : ℂ :=
  prodExpect mu6 m (fun w => g (fun i => (w i).1) (fun i => (w i).2.1) (fun i => (w i).2.2))

lemma Ex_add (m : ℕ) (g h : V m → V m → V m → ℂ) :
    Ex m (fun x y z => g x y z + h x y z) = Ex m g + Ex m h := by
  simp only [Ex, prodExpect, mul_add, Finset.sum_add_distrib]

lemma Ex_eq_zero (m : ℕ) (g : V m → V m → V m → ℂ)
    (hg : ∀ x y z, Promised m x y z → g x y z = 0) : Ex m g = 0 := by
  unfold Ex prodExpect
  refine Finset.sum_eq_zero fun w _ => ?_
  dsimp only
  by_cases h : ∀ i, IsPermTriple (w i)
  · rw [hg _ _ _ (fun i => h i), mul_zero]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have : ∏ j, mu6 (w j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [mu6, hi])
    rw [this]; simp

lemma Ex_congr (m : ℕ) (g h : V m → V m → V m → ℂ)
    (hg : ∀ x y z, Promised m x y z → g x y z = h x y z) : Ex m g = Ex m h := by
  have := Ex_add m (fun x y z => g x y z - h x y z) h
  simp only [sub_add_cancel] at this
  rw [this, Ex_eq_zero m _ (fun x y z hp => by rw [hg x y z hp, sub_self]), zero_add]

lemma mu6_nonneg (t : Fin 3 × Fin 3 × Fin 3) : 0 ≤ mu6 t := by
  unfold mu6; split_ifs <;> norm_num

lemma mu6_sum : ∑ t, mu6 t = 1 := by
  unfold mu6
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have : (Finset.univ.filter (fun t : Fin 3 × Fin 3 × Fin 3 => IsPermTriple t)).card = 6 := by
    decide
  rw [this]; norm_num

lemma prodExpect_one (m : ℕ) : prodExpect mu6 m (fun _ => 1) = 1 := by
  unfold prodExpect
  simp only [mul_one]
  rw [← Complex.ofReal_sum, ← Fintype.sum_pow, mu6_sum]
  simp

/-- lower bound for real parts on promised inputs -/
lemma Ex_re_ge (m : ℕ) (g : V m → V m → V m → ℂ) (c : ℝ)
    (hg : ∀ x y z, Promised m x y z → c ≤ (g x y z).re) : c ≤ (Ex m g).re := by
  have h1 : (Ex m g).re = ∑ w : Fin m → Fin 3 × Fin 3 × Fin 3, (∏ i, mu6 (w i)) *
      (g (fun i => (w i).1) (fun i => (w i).2.1) (fun i => (w i).2.2)).re := by
    simp [Ex, prodExpect, Complex.re_sum, ← Complex.ofReal_prod, Complex.re_ofReal_mul]
  have h2 : c = ∑ w : Fin m → Fin 3 × Fin 3 × Fin 3, (∏ i, mu6 (w i)) * c := by
    rw [← Finset.sum_mul, ← Fintype.sum_pow, mu6_sum]; simp
  rw [h1, h2]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases h : ∀ i, IsPermTriple (w i)
  · exact mul_le_mul_of_nonneg_left (hg _ _ _ (fun i => h i))
      (Finset.prod_nonneg fun i _ => mu6_nonneg _)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have : ∏ j, mu6 (w j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [mu6, hi])
    rw [this]; simp

lemma unit_mul (u v : ℤˣ) :
    ((u : ℤ) : ℂ) * ((v : ℤ) : ℂ) = 1 - 2 * (if v = u then 0 else 1) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    norm_num

lemma unit_norm (u : ℤˣ) : ‖((u : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- rectangle bound for a deterministic protocol tree, by induction on the tree -/
lemma rect (α : ℝ) (hα : SignCorrelationBound α) (m : ℕ) (hm : 1 ≤ m) :
    ∀ (t : Protocol3 (V m) (V m) (V m) ℤˣ) (L : ℕ) (F G H : V m → ℂ),
      (∀ x, ‖F x‖ ≤ 1) → (∀ y, ‖G y‖ ≤ 1) → (∀ z, ‖H z‖ ≤ 1) →
      (∀ x y z, Promised m x y z → F x ≠ 0 → G y ≠ 0 → H z ≠ 0 → t.cost x y z ≤ L) →
      ‖Ex m (fun x y z => ((fm m x y z : ℤ) : ℂ) * F x * G y * H z * ((t.run x y z : ℤ) : ℂ))‖
        ≤ 2 ^ L * (2 : ℝ) ^ (-(α * m)) := by
  intro t
  induction t with
  | leaf o =>
    intro L F G H hF hG hH _
    have hF' : ∀ x, ‖((o : ℤ) : ℂ) * F x‖ ≤ 1 := fun x => by rw [norm_mul, unit_norm, one_mul]; exact hF x
    have := hα m hm (fun x => ((o : ℤ) : ℂ) * F x) G H hF' hG hH
    have e : Ex m (fun x y z => ((fm m x y z : ℤ) : ℂ) * F x * G y * H z *
        (((Protocol3.leaf o : Protocol3 (V m) (V m) (V m) ℤˣ).run x y z : ℤ) : ℂ)) =
        prodExpect mu6 m (fun w =>
        (((fm m (fun i => (w i).1) (fun i => (w i).2.1) (fun i => (w i).2.2) : ℤˣ) : ℤ) : ℂ) *
        (((o : ℤ) : ℂ) * F (fun i => (w i).1)) * G (fun i => (w i).2.1) *
          H (fun i => (w i).2.2)) := by
      simp only [Ex, Protocol3.run]
      congr 1; funext w; ring
    rw [e]
    refine this.trans ?_
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  | alice b t0 t1 ih0 ih1 =>
    intro L F G H hF hG hH hc
    rcases L with _ | L
    · rw [Ex_eq_zero]
      · simp only [norm_zero]; positivity
      intro x y z hp
      by_cases hx : F x = 0
      · simp [hx]
      by_cases hy : G y = 0
      · simp [hy]
      by_cases hz : H z = 0
      · simp [hz]
      have := hc x y z hp hx hy hz
      simp [Protocol3.cost] at this
    · set F1 : V m → ℂ := fun x => if b x then F x else 0
      set F0 : V m → ℂ := fun x => if b x then 0 else F x
      have hF1 : ∀ x, ‖F1 x‖ ≤ 1 := fun x => by simp only [F1]; split_ifs <;> simp [hF x]
      have hF0 : ∀ x, ‖F0 x‖ ≤ 1 := fun x => by simp only [F0]; split_ifs <;> simp [hF x]
      have e : Ex m (fun x y z => ((fm m x y z : ℤ) : ℂ) * F x * G y * H z *
          (((Protocol3.alice b t0 t1).run x y z : ℤ) : ℂ)) =
          Ex m (fun x y z => ((fm m x y z : ℤ) : ℂ) * F1 x * G y * H z * ((t1.run x y z : ℤ) : ℂ))
          + Ex m (fun x y z => ((fm m x y z : ℤ) : ℂ) * F0 x * G y * H z *
              ((t0.run x y z : ℤ) : ℂ)) := by
        rw [← Ex_add]
        congr 1; funext x y z
        simp only [Protocol3.run, F1, F0]
        split_ifs <;> ring
      rw [e]
      have h1 := ih1 L F1 G H hF1 hG hH (fun x y z hp hx hy hz => by
        have hbx : b x = true := by by_contra h; simp [F1, h] at hx
        have hFx : F x ≠ 0 := by simpa [F1, hbx] using hx
        have := hc x y z hp hFx hy hz
        simp [Protocol3.cost, hbx] at this; omega)
      have h0 := ih0 L F0 G H hF0 hG hH (fun x y z hp hx hy hz => by
        have hbx : b x = false := by by_contra h; simp [F0, h] at hx
        have hFx : F x ≠ 0 := by simpa [F0, hbx] using hx
        have := hc x y z hp hFx hy hz
        simp [Protocol3.cost, hbx] at this; omega)
      refine (norm_add_le _ _).trans ?_
      rw [pow_succ]
      linarith
  | bob b t0 t1 ih0 ih1 =>
    intro L F G H hF hG hH hc
    rcases L with _ | L
    · rw [Ex_eq_zero]
      · simp only [norm_zero]; positivity
      intro x y z hp
      by_cases hx : F x = 0
      · simp [hx]
      by_cases hy : G y = 0
      · simp [hy]
      by_cases hz : H z = 0
      · simp [hz]
      have := hc x y z hp hx hy hz
      simp [Protocol3.cost] at this
    · set G1 : V m → ℂ := fun y => if b y then G y else 0
      set G0 : V m → ℂ := fun y => if b y then 0 else G y
      have hG1 : ∀ y, ‖G1 y‖ ≤ 1 := fun y => by simp only [G1]; split_ifs <;> simp [hG y]
      have hG0 : ∀ y, ‖G0 y‖ ≤ 1 := fun y => by simp only [G0]; split_ifs <;> simp [hG y]
      have e : Ex m (fun x y z => ((fm m x y z : ℤ) : ℂ) * F x * G y * H z *
          (((Protocol3.bob b t0 t1).run x y z : ℤ) : ℂ)) =
          Ex m (fun x y z => ((fm m x y z : ℤ) : ℂ) * F x * G1 y * H z * ((t1.run x y z : ℤ) : ℂ))
          + Ex m (fun x y z => ((fm m x y z : ℤ) : ℂ) * F x * G0 y * H z *
              ((t0.run x y z : ℤ) : ℂ)) := by
        rw [← Ex_add]
        congr 1; funext x y z
        simp only [Protocol3.run, G1, G0]
        split_ifs <;> ring
      rw [e]
      have h1 := ih1 L F G1 H hF hG1 hH (fun x y z hp hx hy hz => by
        have hby : b y = true := by by_contra h; simp [G1, h] at hy
        have hGy : G y ≠ 0 := by simpa [G1, hby] using hy
        have := hc x y z hp hx hGy hz
        simp [Protocol3.cost, hby] at this; omega)
      have h0 := ih0 L F G0 H hF hG0 hH (fun x y z hp hx hy hz => by
        have hby : b y = false := by by_contra h; simp [G0, h] at hy
        have hGy : G y ≠ 0 := by simpa [G0, hby] using hy
        have := hc x y z hp hx hGy hz
        simp [Protocol3.cost, hby] at this; omega)
      refine (norm_add_le _ _).trans ?_
      rw [pow_succ]
      linarith
  | charlie b t0 t1 ih0 ih1 =>
    intro L F G H hF hG hH hc
    rcases L with _ | L
    · rw [Ex_eq_zero]
      · simp only [norm_zero]; positivity
      intro x y z hp
      by_cases hx : F x = 0
      · simp [hx]
      by_cases hy : G y = 0
      · simp [hy]
      by_cases hz : H z = 0
      · simp [hz]
      have := hc x y z hp hx hy hz
      simp [Protocol3.cost] at this
    · set H1 : V m → ℂ := fun z => if b z then H z else 0
      set H0 : V m → ℂ := fun z => if b z then 0 else H z
      have hH1 : ∀ z, ‖H1 z‖ ≤ 1 := fun z => by simp only [H1]; split_ifs <;> simp [hH z]
      have hH0 : ∀ z, ‖H0 z‖ ≤ 1 := fun z => by simp only [H0]; split_ifs <;> simp [hH z]
      have e : Ex m (fun x y z => ((fm m x y z : ℤ) : ℂ) * F x * G y * H z *
          (((Protocol3.charlie b t0 t1).run x y z : ℤ) : ℂ)) =
          Ex m (fun x y z => ((fm m x y z : ℤ) : ℂ) * F x * G y * H1 z * ((t1.run x y z : ℤ) : ℂ))
          + Ex m (fun x y z => ((fm m x y z : ℤ) : ℂ) * F x * G y * H0 z *
              ((t0.run x y z : ℤ) : ℂ)) := by
        rw [← Ex_add]
        congr 1; funext x y z
        simp only [Protocol3.run, H1, H0]
        split_ifs <;> ring
      rw [e]
      have h1 := ih1 L F G H1 hF hG hH1 (fun x y z hp hx hy hz => by
        have hbz : b z = true := by by_contra h; simp [H1, h] at hz
        have hHz : H z ≠ 0 := by simpa [H1, hbz] using hz
        have := hc x y z hp hx hy hHz
        simp [Protocol3.cost, hbz] at this; omega)
      have h0 := ih0 L F G H0 hF hG hH0 (fun x y z hp hx hy hz => by
        have hbz : b z = false := by by_contra h; simp [H0, h] at hz
        have hHz : H z ≠ 0 := by simpa [H0, hbz] using hz
        have := hc x y z hp hx hy hHz
        simp [Protocol3.cost, hbz] at this; omega)
      refine (norm_add_le _ _).trans ?_
      rw [pow_succ]
      linarith

end PSCLB

open PSCLB

theorem solution :
    (∃ α : ℝ, 0 < α ∧ SignCorrelationBound α) ∧
    ∀ α : ℝ, SignCorrelationBound α →
      ∀ (m : ℕ) (δ : ℝ), δ < 1 / 2 →
      ∀ {Ω : Type} [Fintype Ω]
        (P : PublicCoinProtocol3 Ω (Fin m → Fin 3) (Fin m → Fin 3) (Fin m → Fin 3) ℤˣ)
        (L : ℕ),
        (∀ ω x y z, Promised m x y z → (P.tree ω).cost x y z ≤ L) →
        (∀ x y z, Promised m x y z → P.errorProb x y z (fm m x y z) ≤ δ) →
        α * m + Real.logb 2 (1 - 2 * δ) ≤ L := by
  refine ⟨sign_correlation, ?_⟩
  intro α hα m δ hδ Ω _ P L hcost herr
  -- δ ≥ 0, from any promised input
  have herr0 : ∀ x y z, 0 ≤ P.errorProb x y z (fm m x y z) := fun x y z =>
    Finset.sum_nonneg fun ω _ => mul_nonneg (P.weight_nonneg ω) (by split_ifs <;> norm_num)
  have hpos : 0 < 1 - 2 * δ := by linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- m = 0
    have hp : Promised 0 Fin.elim0 Fin.elim0 Fin.elim0 := fun i => i.elim0
    have h0 := (herr0 _ _ _).trans (herr _ _ _ hp)
    have : Real.logb 2 (1 - 2 * δ) ≤ 0 :=
      Real.logb_nonpos (by norm_num) hpos.le (by linarith)
    simp only [Nat.cast_zero, mul_zero, zero_add]
    exact this.trans (Nat.cast_nonneg L)
  · -- main case
    have hbound : ∀ ω, ‖Ex m (fun x y z => ((fm m x y z : ℤ) : ℂ) * 1 * 1 * 1 *
        (((P.tree ω).run x y z : ℤ) : ℂ))‖ ≤ 2 ^ L * (2 : ℝ) ^ (-(α * m)) := fun ω =>
      rect α hα m hm (P.tree ω) L (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
        (fun x y z hp _ _ _ => hcost ω x y z hp)
    -- average over coins
    set A : ℂ := ∑ ω, (P.weight ω : ℂ) * Ex m (fun x y z => ((fm m x y z : ℤ) : ℂ) * 1 * 1 * 1 *
        (((P.tree ω).run x y z : ℤ) : ℂ)) with hA
    have hA' : A = Ex m (fun x y z => ∑ ω, (P.weight ω : ℂ) *
        (((fm m x y z : ℤ) : ℂ) * (((P.tree ω).run x y z : ℤ) : ℂ))) := by
      simp only [hA, Ex, prodExpect, Finset.mul_sum, mul_one]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun ω _ => ?_
      ring
    have hre : 1 - 2 * δ ≤ A.re := by
      rw [hA']
      apply Ex_re_ge
      intro x y z hp
      have e : (∑ ω, (P.weight ω : ℂ) * (((fm m x y z : ℤ) : ℂ) *
          (((P.tree ω).run x y z : ℤ) : ℂ))).re = 1 - 2 * P.errorProb x y z (fm m x y z) := by
        simp only [unit_mul, PublicCoinProtocol3.errorProb]
        rw [Complex.re_sum]
        have : ∀ ω, ((P.weight ω : ℂ) * (1 - 2 * (if (P.tree ω).run x y z = fm m x y z then 0 else 1
            : ℂ))).re = P.weight ω - 2 * (P.weight ω *
              (if (P.tree ω).run x y z = fm m x y z then 0 else 1)) := by
          intro ω; split_ifs <;> simp <;> ring
        simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, P.weight_sum]
      rw [e]; linarith [herr x y z hp]
    have hnorm : ‖A‖ ≤ 2 ^ L * (2 : ℝ) ^ (-(α * m)) := by
      rw [hA]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ ω, ‖(P.weight ω : ℂ) * Ex m _‖ ≤ ∑ ω, P.weight ω * (2 ^ L * (2 : ℝ) ^ (-(α * m))) := by
            refine Finset.sum_le_sum fun ω _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (P.weight_nonneg ω)]
            exact mul_le_mul_of_nonneg_left (hbound ω) (P.weight_nonneg ω)
        _ = _ := by rw [← Finset.sum_mul, P.weight_sum, one_mul]
    have hmain : 1 - 2 * δ ≤ (2 : ℝ) ^ ((L : ℝ) - α * m) := by
      have := hre.trans ((Complex.re_le_norm A).trans hnorm)
      rwa [Real.rpow_sub (by norm_num), Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg
        (by norm_num)]
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hmain
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
    linarith
