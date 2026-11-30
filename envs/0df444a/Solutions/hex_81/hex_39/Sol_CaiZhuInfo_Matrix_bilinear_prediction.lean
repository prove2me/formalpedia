-- Prove2me | solution 1 for CaiZhuInfo.Matrix.bilinear_prediction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:03:50.12345+00:00
-- url     : https://prove2.me/submissions/e11441f2-5fe3-47a0-bf3d-865c7cb712bf

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct
import Theorems.hex_79.hex_47.Thm_CaiZhuInfo_Matrix_any_decoder_prediction
import Theorems.hex_f7.hex_55.Thm_CaiZhuInfo_Matrix_exact_prediction

open MeasureTheory
open scoped Classical ENNReal

namespace CZ_PRED
open CaiZhuInfo.Matrix

theorem mass_nonneg {A : Type} (p : PMF A) (a : A) : 0 ≤ mass p a := ENNReal.toReal_nonneg

theorem sum_mass {A : Type} [Fintype A] (p : PMF A) : ∑ a, mass p a = 1 := by
  unfold mass
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a)]
  have h := PMF.tsum_coe p
  rw [tsum_fintype] at h
  rw [h, ENNReal.toReal_one]

theorem mass_map {A B : Type} [Fintype A] (p : PMF A) (g : A → B) (b : B) :
    mass (p.map g) b = ∑ a, if g a = b then mass p a else 0 := by
  unfold mass
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp [p.apply_ne_top])]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : g a = b
  · simp [h]
  · rw [if_neg (Ne.symm h), if_neg h]; simp

theorem mass_uniform {A : Type} [Fintype A] [Nonempty A] (a : A) :
    mass (uniformLaw A) a = 1 / (Fintype.card A : ℝ) := by
  unfold mass uniformLaw
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Gibbs core: `Σ p (log r - log p) ≤ Σ r - 1`. -/
theorem gibbs_core {A : Type} [Fintype A] (p r : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (hr : ∀ a, 0 ≤ r a) (hpos : ∀ a, p a ≠ 0 → 0 < r a) :
    ∑ a, p a * (Real.log (r a) - Real.log (p a)) ≤ ∑ a, r a - 1 := by
  have key : ∀ a, p a * (Real.log (r a) - Real.log (p a)) ≤ r a - p a := by
    intro a
    rcases (hp a).eq_or_lt with h0 | h0
    · rw [← h0]; simp [hr a]
    · have hra := hpos a h0.ne'
      have := Real.log_le_sub_one_of_pos (div_pos hra h0)
      rw [Real.log_div hra.ne' h0.ne'] at this
      calc p a * (Real.log (r a) - Real.log (p a)) ≤ p a * (r a / p a - 1) :=
            mul_le_mul_of_nonneg_left this h0.le
        _ = r a - p a := by field_simp
  calc ∑ a, p a * (Real.log (r a) - Real.log (p a)) ≤ ∑ a, (r a - p a) :=
        Finset.sum_le_sum fun a _ => key a
    _ = ∑ a, r a - 1 := by rw [Finset.sum_sub_distrib, hp1]

/-- Entropy is at most log of the size of a set containing the support. -/
theorem entropy_le_log_card {A : Type} [Fintype A] (p : PMF A) (S : Finset A)
    (hS : ∀ a, mass p a ≠ 0 → a ∈ S) :
    finiteEntropy p ≤ logTwo (S.card : ℝ) := by
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sum_mass p
    have h0 : ∀ a, mass p a = 0 := fun a => by
      by_contra ha; have := hS a ha; simp [h] at this
    simp [h0] at this
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have g := gibbs_core (mass p) (fun a => if a ∈ S then 1 / (S.card : ℝ) else 0)
    (mass_nonneg p) (sum_mass p) (fun a => by split_ifs <;> positivity)
    (fun a ha => by rw [if_pos (hS a ha)]; positivity)
  have hsum : ∑ a, (if a ∈ S then 1 / (S.card : ℝ) else 0) = 1 := by
    rw [← Finset.sum_filter]; simp; field_simp
  rw [hsum, sub_self] at g
  have expand : ∀ a, mass p a * (Real.log (if a ∈ S then 1 / (S.card : ℝ) else 0) -
      Real.log (mass p a)) = - mass p a * Real.log (S.card : ℝ) - mass p a * Real.log (mass p a) := by
    intro a
    by_cases ha : mass p a = 0
    · simp [ha]
    · rw [if_pos (hS a ha), one_div, Real.log_inv]; ring
  simp only [expand] at g
  have g2 : -∑ a, mass p a * Real.log (mass p a) ≤ Real.log (S.card : ℝ) := by
    have e1 : ∑ a, (-mass p a * Real.log (S.card : ℝ) - mass p a * Real.log (mass p a)) =
        -Real.log (S.card : ℝ) - ∑ a, mass p a * Real.log (mass p a) := by
      rw [Finset.sum_sub_distrib]
      have : ∑ a, -mass p a * Real.log (S.card : ℝ) = -Real.log (S.card : ℝ) := by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib, sum_mass p]; ring
      rw [this]
    rw [e1] at g; linarith
  unfold finiteEntropy FuchsVdGraaf.entropy logTwo
  simp only [Real.logb]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : -∑ x, mass p x * (Real.log (mass p x) / Real.log 2) =
      (-∑ x, mass p x * Real.log (mass p x)) / Real.log 2 := by
    rw [neg_div, Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun x _ => ?_; ring
  rw [this]
  exact div_le_div_of_nonneg_right g2 hl2.le

theorem mean_eq {A : Type} [Fintype A] (p : PMF A) (f : A → ℝ) :
    mean p f = ∑ a, mass p a * f a := rfl

theorem ivm_eq {F : Type} [Field F] [Fintype F] {m : ℕ} (p : PMF (Vec F m)) (y : Vec F m) (a : F) :
    innerValueMass p y a = ∑ x, if innerProduct x y = a then mass p x else 0 := by
  unfold innerValueMass; rw [mass_map]

theorem err_eq {F : Type} [Field F] [Fintype F] {m : ℕ} (p q : PMF (Vec F m)) (w : Vec F m → F) :
    mean p (fun x => mean q (fun y => if innerProduct x y = w y then 0 else 1)) =
      ∑ y, mass q y * (1 - innerValueMass p y (w y)) := by
  simp only [mean_eq, ivm_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_sub, mul_one]
  rw [show mass q y - mass q y * ∑ x, (if innerProduct x y = w y then mass p x else 0) =
      ∑ x, (mass q y * mass p x - mass q y * (if innerProduct x y = w y then mass p x else 0)) from by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_mass, mul_one]]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

theorem err_eq' {F : Type} [Field F] [Fintype F] {m : ℕ} (p q : PMF (Vec F m)) (w : Vec F m → F) :
    predictionError p q innerProduct w =
      ∑ y, mass q y * (1 - innerValueMass p y (w y)) := by
  rw [← err_eq]; unfold predictionError
  congr 1; funext x; congr 1; funext y
  by_cases h : innerProduct x y = w y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem ivm_le_max {F : Type} [Field F] [Fintype F] {m : ℕ} (p : PMF (Vec F m)) (y : Vec F m) (a : F) :
    innerValueMass p y a ≤ (Finset.univ.image (innerValueMass p y)).max' (by simp) :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))

theorem card_gt_one (F : Type) [Field F] [Fintype F] : (1 : ℝ) < (Fintype.card F : ℝ) := by
  exact_mod_cast Fintype.one_lt_card

/-- `E_Y ρ ≥ 1 - q/(q-1) η` for any decoder. -/
theorem adv_ge {F : Type} [Field F] [Fintype F] {m : ℕ} (p q : PMF (Vec F m)) (z : Vec F m → F) :
    1 - (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) * predictionError p q innerProduct z ≤
      mean q (predictionAdvantage p) := by
  rw [err_eq', mean_eq]
  have hq := card_gt_one F
  set c : ℝ := (Fintype.card F : ℝ)
  have hc : 0 < c - 1 := by linarith
  have e1 : 1 - c / (c - 1) * ∑ y, mass q y * (1 - innerValueMass p y (z y)) =
      ∑ y, mass q y * ((c * innerValueMass p y (z y) - 1) / (c - 1)) := by
    have e2 : ∀ y, mass q y * ((c * innerValueMass p y (z y) - 1) / (c - 1)) =
        mass q y - c / (c - 1) * (mass q y * (1 - innerValueMass p y (z y))) := by
      intro y; field_simp; ring
    rw [Finset.sum_congr rfl fun y _ => e2 y, Finset.sum_sub_distrib, sum_mass, Finset.mul_sum]
  rw [e1]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (mass_nonneg q y)
  unfold predictionAdvantage
  apply div_le_div_of_nonneg_right _ hc.le
  have := ivm_le_max p y (z y)
  nlinarith


theorem logTwo_pow_card (F : Type) [Fintype F] (k : ℕ) :
    logTwo ((Fintype.card F : ℝ) ^ k) = k * logTwo (Fintype.card F) := by
  unfold logTwo; rw [Real.logb_pow]

theorem card_vec (F : Type) [Fintype F] (m : ℕ) :
    (Fintype.card (Vec F m) : ℝ) = (Fintype.card F : ℝ) ^ m := by
  simp [Vec, Fintype.card_fun]

theorem card_submodule_eq {F : Type} [Field F] [Fintype F] {m : ℕ} (K : Submodule F (Vec F m)) :
    ((Finset.univ.filter fun y : Vec F m => y ∈ K).card : ℝ) =
      (Fintype.card F : ℝ) ^ Module.finrank F K := by
  have h1 : (Finset.univ.filter fun y : Vec F m => y ∈ K).card = Fintype.card K := by
    rw [Fintype.card_subtype]
  have h2 := Module.card_eq_pow_finrank (K := F) (V := K)
  rw [h1, h2]; push_cast; rfl

theorem exact_core {F : Type} [Field F] [Fintype F]
    (m : ℕ) (p q : PMF (Vec F m)) (z : Vec F m → F)
    (hz : ∀ x y, mass p x ≠ 0 → mass q y ≠ 0 → z y = innerProduct x y) :
    (m : ℝ) * logTwo (Fintype.card F) ≤ uniformDivergence p + uniformDivergence q := by
  obtain ⟨x0, hx0⟩ : ∃ x0, mass p x0 ≠ 0 := by
    by_contra h; push Not at h
    have := sum_mass p; simp [h] at this
  let W : Submodule F (Vec F m) := Submodule.span F {v | ∃ x, mass p x ≠ 0 ∧ v = x - x0}
  let ℓ : Vec F m → Vec F m →ₗ[F] F := fun y =>
    { toFun := fun x => innerProduct x y
      map_add' := fun a b => by simp [innerProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [innerProduct, Finset.mul_sum, mul_assoc] }
  have hW : ∀ y, mass q y ≠ 0 → W ≤ LinearMap.ker (ℓ y) := by
    intro y hy
    rw [Submodule.span_le]
    rintro v ⟨x, hx, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
    show innerProduct x y - innerProduct x0 y = 0
    rw [← hz x y hx hy, ← hz x0 y hx0 hy, sub_self]
  set r := Module.finrank F W
  let b := Module.finBasis F W
  let M : Matrix (Fin r) (Fin m) F := fun i => (b i : Vec F m)
  have hli : LinearIndependent F M.row := by
    have := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    exact this
  have hrank : M.rank = r := by rw [hli.rank_matrix, Fintype.card_fin]
  let K := LinearMap.ker M.mulVecLin
  have hK : Module.finrank F K = m - r := by
    show Module.finrank F (LinearMap.ker M.mulVecLin) = m - r
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have h3 : Module.finrank F (Fin m → F) = m := by simp
    have h2 : Module.finrank F (LinearMap.range M.mulVecLin) = r := hrank
    omega
  have hrm : r ≤ m := by
    have := Submodule.finrank_le W
    simpa [r, Module.finrank_fintype_fun_eq_card] using this
  have hqK : ∀ y, mass q y ≠ 0 → y ∈ K := by
    intro y hy
    simp only [K, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    have hb : (b i : Vec F m) ∈ LinearMap.ker (ℓ y) := hW y hy (b i).2
    rw [LinearMap.mem_ker] at hb
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have : ℓ y (b i) = ∑ j, (b i : Vec F m) j * y j := rfl
    rw [← hb, this]
  have hHq : finiteEntropy q ≤ logTwo ((Fintype.card F : ℝ) ^ (m - r)) := by
    have := entropy_le_log_card q (Finset.univ.filter fun y => y ∈ K)
      (fun y hy => by simpa using hqK y hy)
    rwa [card_submodule_eq K, hK] at this
  have hHp : finiteEntropy p ≤ logTwo ((Fintype.card F : ℝ) ^ r) := by
    have := entropy_le_log_card p ((Finset.univ.filter fun v => v ∈ W).image (fun v => v + x0))
      (fun x hx => by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x - x0, Submodule.subset_span ⟨x, hx, rfl⟩, by abel⟩)
    rwa [Finset.card_image_of_injective _ (add_left_injective x0), card_submodule_eq W] at this
  unfold uniformDivergence
  rw [card_vec, logTwo_pow_card] at *
  rw [Nat.cast_sub hrm] at hHq
  nlinarith


theorem mean_map {A B : Type} [Fintype A] [Fintype B] (q : PMF A) (g : A → B) (G : B → ℝ) :
    mean (q.map g) G = mean q (fun y => G (g y)) := by
  simp only [mean_eq, mass_map, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (g y)]
  · simp
  · intro b _ hb; rw [if_neg (Ne.symm hb)]; simp
  · simp

theorem dpi {F : Type} [Field F] [Fintype F] {a r : ℕ} (f : Vec F a →ₗ[F] Vec F r)
    (hk : Module.finrank F (LinearMap.ker f) = a - r) (hra : r ≤ a) (p : PMF (Vec F a)) :
    uniformDivergence (p.map f) ≤ uniformDivergence p := by
  set p' := p.map f
  set Kc : ℝ := (Fintype.card F : ℝ) ^ (a - r)
  have hq := card_gt_one F
  have hKc : 0 < Kc := by positivity
  have hcardK : ((Finset.univ.filter fun x : Vec F a => x ∈ LinearMap.ker f).card : ℝ) = Kc := by
    rw [card_submodule_eq, hk]
  have hfib : ∀ v, ((Finset.univ.filter fun x : Vec F a => f x = v).card : ℝ) ≤ Kc := by
    intro v
    rw [← hcardK]
    by_cases hv : ∃ x1, f x1 = v
    · obtain ⟨x1, rfl⟩ := hv
      exact_mod_cast Finset.card_le_card_of_injOn (fun x => x - x1)
        (fun x hx => by simp at hx ⊢; simp [hx])
        (fun x _ y _ h => by simpa using h)
    · push Not at hv
      have : (Finset.univ.filter fun x : Vec F a => f x = v) = ∅ := by
        ext x; simp [hv x]
      rw [this]; simp
  have hpos : ∀ x, mass p x ≠ 0 → 0 < mass p' (f x) := by
    intro x hx
    have h1 : mass p x ≤ mass p' (f x) := by
      rw [mass_map]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun x' _ => ?_) (Finset.mem_univ x))
      · simp
      · split_ifs <;> simp [mass_nonneg]
    exact lt_of_lt_of_le (lt_of_le_of_ne (mass_nonneg p x) (Ne.symm hx)) h1
  have gc := gibbs_core (mass p) (fun x => mass p' (f x) / Kc) (mass_nonneg p) (sum_mass p)
    (fun x => div_nonneg (mass_nonneg _ _) hKc.le) (fun x hx => div_pos (hpos x hx) hKc)
  have hsr : ∑ x, mass p' (f x) / Kc ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hKc]
    rw [← Finset.sum_fiberwise Finset.univ (fun x => f x) (fun x => mass p' (f x))]
    calc ∑ v, ∑ x ∈ Finset.univ.filter (fun x => f x = v), mass p' (f x)
        = ∑ v, ((Finset.univ.filter fun x : Vec F a => f x = v).card : ℝ) * mass p' v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]]
          simp
      _ ≤ ∑ v, Kc * mass p' v :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hfib v) (mass_nonneg _ _)
      _ = Kc := by rw [← Finset.mul_sum, sum_mass, mul_one]
  have hlog : ∀ x, mass p x * (Real.log (mass p' (f x) / Kc) - Real.log (mass p x)) =
      mass p x * Real.log (mass p' (f x)) - mass p x * Real.log Kc -
        mass p x * Real.log (mass p x) := by
    intro x
    by_cases hx : mass p x = 0
    · simp [hx]
    · rw [Real.log_div (hpos x hx).ne' hKc.ne']; ring
  simp only [hlog, Finset.sum_sub_distrib] at gc
  rw [← Finset.sum_mul, sum_mass, one_mul] at gc
  have hmm : ∑ x, mass p x * Real.log (mass p' (f x)) = ∑ v, mass p' v * Real.log (mass p' v) := by
    have := mean_map p f (fun v => Real.log (mass p' v))
    simp only [mean_eq] at this
    exact this.symm
  rw [hmm] at gc
  have hlogK : Real.log Kc = (a - r : ℕ) * Real.log (Fintype.card F) := by
    simp [Kc, Real.log_pow]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold uniformDivergence finiteEntropy FuchsVdGraaf.entropy
  rw [card_vec, card_vec, logTwo_pow_card, logTwo_pow_card]
  unfold logTwo
  simp only [Real.logb]
  have e1 : ∀ (P : Vec F a → ℝ), -∑ x, P x * (Real.log (P x) / Real.log 2) =
      (-∑ x, P x * Real.log (P x)) / Real.log 2 := by
    intro P; rw [neg_div, Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun x _ => ?_; ring
  have e2 : ∀ (P : Vec F r → ℝ), -∑ x, P x * (Real.log (P x) / Real.log 2) =
      (-∑ x, P x * Real.log (P x)) / Real.log 2 := by
    intro P; rw [neg_div, Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun x _ => ?_; ring
  rw [e1, e2]
  rw [Nat.cast_sub hra] at hlogK
  have key : (r : ℝ) * Real.log (Fintype.card F) + ∑ v, mass p' v * Real.log (mass p' v) ≤
      (a : ℝ) * Real.log (Fintype.card F) + ∑ x, mass p x * Real.log (mass p x) := by
    rw [hlogK] at gc
    have : ∑ x, mass p' (f x) / Kc - 1 ≤ 0 := by linarith
    linarith
  rw [mul_div_assoc', mul_div_assoc', div_sub_div_same, div_sub_div_same,
    div_le_div_iff_of_pos_right hl2]
  linarith


theorem err_gen {F : Type} [Field F] [Fintype F] {A B : Type} [Fintype A] [Fintype B]
    (p : PMF A) (q : PMF B) (target : A → B → F) (z : B → F) :
    predictionError p q target z =
      ∑ y, mass q y * (1 - ∑ x, if target x y = z y then mass p x else 0) := by
  unfold predictionError
  simp only [mean_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_sub, mul_one]
  rw [show mass q y - mass q y * ∑ x, (if target x y = z y then mass p x else 0) =
      ∑ x, (mass q y * mass p x - mass q y * (if target x y = z y then mass p x else 0)) from by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_mass, mul_one]]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : target x y = z y
  · rw [if_pos h.symm, if_pos h]; ring
  · rw [if_neg (Ne.symm h), if_neg h]; ring

theorem predErr_nonneg {F : Type} [Field F] [Fintype F] {A B : Type} [Fintype A] [Fintype B]
    (p : PMF A) (q : PMF B) (target : A → B → F) (z : B → F) :
    0 ≤ predictionError p q target z := by
  unfold predictionError
  simp only [mean_eq]
  refine Finset.sum_nonneg fun x _ => mul_nonneg (mass_nonneg p x) ?_
  refine Finset.sum_nonneg fun y _ => mul_nonneg (mass_nonneg q y) ?_
  split_ifs <;> norm_num

theorem ivm_map {F : Type} [Field F] [Fintype F] {n r : ℕ} (p : PMF (Vec F n)) (g : Vec F n → Vec F r)
    (w : Vec F r) (a : F) :
    innerValueMass (p.map g) w a = ∑ x, if innerProduct (g x) w = a then mass p x else 0 := by
  rw [ivm_eq]
  have h1 : ∀ (P : PMF (Vec F r)), (∑ v, if innerProduct v w = a then mass P v else 0) =
      mean P (fun v => if innerProduct v w = a then 1 else 0) := by
    intro P; rw [mean_eq]; refine Finset.sum_congr rfl fun v _ => ?_; split_ifs <;> simp
  rw [h1, mean_map, mean_eq]
  refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp

end CZ_PRED

open CaiZhuInfo.Matrix in
theorem solution {F : Type} [Field F] [Fintype F]
    {n m : ℕ} (A : Mat F n m) (hr : 0 < A.rank)
    (p : PMF (Vec F n)) (q : PMF (Vec F m)) (z : Vec F m → F) :
    let η := predictionError p q (bilinearForm A) z
    ((A.rank : ℝ) * logTwo (Fintype.card F) *
      (1 - (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) * η) - c₀ ≤
        uniformDivergence p + uniformDivergence q) ∧
    (η = 0 → (A.rank : ℝ) * logTwo (Fintype.card F) ≤
      uniformDivergence p + uniformDivergence q) := by
  intro η
  set r := A.rank with hrdef
  let S := LinearMap.range A.mulVecLin
  have hS : Module.finrank F S = r := rfl
  let b := (Module.finBasis F S).reindex (finCongr hS)
  let fR : Vec F m →ₗ[F] Vec F r := b.equivFun.toLinearMap ∘ₗ A.mulVecLin.rangeRestrict
  let M : Matrix (Fin r) (Fin n) F := fun k => (b k : Fin n → F)
  let fL : Vec F n →ₗ[F] Vec F r := M.mulVecLin
  -- identity
  have hid : ∀ x y, bilinearForm A x y = innerProduct (fL x) (fR y) := by
    intro x y
    have hsum := b.sum_equivFun (A.mulVecLin.rangeRestrict y)
    have hAy : A.mulVec y = ∑ k, fR y k • (b k : Fin n → F) := by
      have := congrArg (fun u : S => (u : Fin n → F)) hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    have hB : bilinearForm A x y = ∑ i, x i * (A.mulVec y) i := by
      unfold bilinearForm
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    have hfL : ∀ k, fL x k = ∑ i, (b k : Fin n → F) i * x i := fun k => rfl
    rw [hB, hAy]
    unfold innerProduct
    simp only [hfL, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_; ring
  -- kernel dimensions
  have hrn : r ≤ n := by
    have := Submodule.finrank_le S
    simpa [hS, Module.finrank_fintype_fun_eq_card] using this
  have hrm : r ≤ m := by
    have := Matrix.rank_le_width A
    simpa using this
  have hkR : Module.finrank F (LinearMap.ker fR) = m - r := by
    have hsurj : Function.Surjective fR := by
      intro v
      obtain ⟨u, hu⟩ := A.mulVecLin.surjective_rangeRestrict (b.equivFun.symm v)
      exact ⟨u, by
        show b.equivFun (A.mulVecLin.rangeRestrict u) = v
        rw [hu]; exact b.equivFun.apply_symm_apply v⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker fR
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h1
    have h3 : Module.finrank F (Fin m → F) = m := by simp
    have h4 : Module.finrank F (Vec F r) = r := by simp
    rw [h4] at h1
    change r + Module.finrank F (LinearMap.ker fR) = Module.finrank F (Fin m → F) at h1
    omega
  have hkL : Module.finrank F (LinearMap.ker fL) = n - r := by
    have hli : LinearIndependent F M.row := by
      have := ((Module.finBasis F S).reindex (finCongr hS)).linearIndependent.map' S.subtype
        (Submodule.ker_subtype S)
      exact this
    have hrank : M.rank = r := by rw [hli.rank_matrix, Fintype.card_fin]
    have h1 := LinearMap.finrank_range_add_finrank_ker fL
    have h2 : Module.finrank F (LinearMap.range fL) = r := hrank
    have h3 : Module.finrank F (Fin n → F) = n := by simp
    change Module.finrank F (LinearMap.range fL) + Module.finrank F (LinearMap.ker fL) =
      Module.finrank F (Fin n → F) at h1
    omega
  -- projected laws and decoder
  let p' : PMF (Vec F r) := p.map fL
  let q' : PMF (Vec F r) := q.map fR
  have hmax : ∀ v : Vec F r, ∃ a, ∀ a', innerValueMass p' v a' ≤ innerValueMass p' v a := by
    intro v
    obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (innerValueMass p' v) Finset.univ_nonempty
    exact ⟨a, fun a' => ha a' (Finset.mem_univ a')⟩
  choose z' hz' using hmax
  have hη' : predictionError p' q' innerProduct z' ≤ η := by
    rw [CZ_PRED.err_eq']
    show _ ≤ predictionError p q (bilinearForm A) z
    rw [CZ_PRED.err_gen]
    have h1 : ∑ v, mass q' v * (1 - innerValueMass p' v (z' v)) =
        mean q (fun y => 1 - innerValueMass p' (fR y) (z' (fR y))) := by
      rw [← CZ_PRED.mean_map q fR (fun v => 1 - innerValueMass p' v (z' v)), CZ_PRED.mean_eq]
    rw [h1, CZ_PRED.mean_eq]
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (CZ_PRED.mass_nonneg q y)
    have h2 : (∑ x, if bilinearForm A x y = z y then mass p x else 0) =
        innerValueMass p' (fR y) (z y) := by
      rw [CZ_PRED.ivm_map]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hid]
    rw [h2]
    linarith [hz' (fR y) (z y)]
  have hrpos : 0 < r := hr
  have hDp : uniformDivergence p' ≤ uniformDivergence p := CZ_PRED.dpi fL hkL hrn p
  have hDq : uniformDivergence q' ≤ uniformDivergence q := CZ_PRED.dpi fR hkR hrm q
  have hL : 0 ≤ (r : ℝ) * logTwo (Fintype.card F) := by
    apply mul_nonneg (by positivity)
    unfold logTwo
    exact Real.logb_nonneg (by norm_num) (CZ_PRED.card_gt_one F).le
  have hc : 0 ≤ (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) := by
    have := CZ_PRED.card_gt_one F
    exact div_nonneg (by linarith) (by linarith)
  refine ⟨?_, ?_⟩
  · have h := any_decoder_prediction r hrpos p' q' z'
    have : (r : ℝ) * logTwo (Fintype.card F) *
        (1 - (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) * η) ≤
        (r : ℝ) * logTwo (Fintype.card F) *
        (1 - (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) *
          predictionError p' q' innerProduct z') := by
      apply mul_le_mul_of_nonneg_left _ hL
      nlinarith
    linarith
  · intro h0
    have h0' : predictionError p' q' innerProduct z' = 0 :=
      le_antisymm (h0 ▸ hη') (CZ_PRED.predErr_nonneg _ _ _ _)
    have h := exact_prediction r hrpos p' q' z' h0'
    linarith
