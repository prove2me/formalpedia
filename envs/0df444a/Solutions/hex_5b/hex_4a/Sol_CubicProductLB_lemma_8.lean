-- Prove2me | solution 1 for CubicProductLB.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:13:28.788859+00:00
-- url     : https://prove2.me/submissions/d9f6cf3e-a552-4982-8145-430fd8f85059

import Mathlib
import Definitions.hex_95.hex_c1.Def_CubicProductLB_cubeAvg

section
namespace Q662.Dev.L8
open CubicProductLB

noncomputable abbrev chi : AddChar (ZMod 3) ℂ := ZMod.stdAddChar

theorem chi_norm (t : ZMod 3) : ‖chi t‖ = 1 := AddChar.norm_apply _ _

theorem chi_sum : chi 1 + chi (-1) = -1 := by
  have h : ∑ t : ZMod 3, chi t = 0 := by
    apply AddChar.sum_eq_zero_of_ne_one
    have := ZMod.isPrimitive_stdAddChar 3 (one_ne_zero)
    simpa using this
  have h2 : ∑ t : ZMod 3, chi t = chi 0 + chi 1 + chi 2 := by
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} from by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have h3 : (-1 : ZMod 3) = 2 := by decide
  rw [h3]
  rw [h2, AddChar.map_zero_eq_one] at h
  linear_combination h

theorem pair_norm (u : ZMod 3) :
    ‖chi u + chi (-u)‖ ^ 2 = if u = 0 then 4 else 1 := by
  by_cases hu : u = 0
  · subst hu; simp; norm_num
  · rw [if_neg hu]
    have : chi u + chi (-u) = -1 := by
      have : u = 1 ∨ u = 2 := by revert hu; revert u; decide
      rcases this with rfl | rfl
      · exact chi_sum
      · have h3 : (-2 : ZMod 3) = 1 := by decide
        rw [h3, add_comm]; exact chi_sum
    rw [this]; simp

def sgn {r : ℕ} (z : Fin r → Bool) : Fin r → ZMod 3 := CubicProductLB.signPt z

theorem sgn_inj {r : ℕ} : Function.Injective (sgn (r := r)) := by
  intro z w h
  funext i
  have := congrFun h i
  simp only [sgn, CubicProductLB.signPt] at this
  by_cases a : z i <;> by_cases b : w i <;> simp [a, b] at this ⊢ <;> revert this <;> decide

theorem chi_sum_prod {ι : Type*} (s : Finset ι) (f : ι → ZMod 3) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem char_sum {r : ℕ} (u : Fin r → ZMod 3) :
    ∑ z : Fin r → Bool, chi (∑ i, sgn z i * u i) = ∏ i, (chi (u i) + chi (-u i)) := by
  have h1 : ∀ z : Fin r → Bool, chi (∑ i, sgn z i * u i) = ∏ i, chi (sgn z i * u i) := fun z =>
    chi_sum_prod _ _
  simp_rw [h1]
  have := Finset.prod_univ_sum (fun _ : Fin r => (Finset.univ : Finset Bool))
    (fun i b => chi ((if b then (-1 : ZMod 3) else 1) * u i))
  rw [Fintype.piFinset_univ] at this
  have h2 : ∀ i, ∑ b : Bool, chi ((if b then (-1 : ZMod 3) else 1) * u i) = chi (u i) + chi (-u i) := by
    intro i; simp [add_comm]
  simp_rw [h2] at this
  refine Eq.trans (Finset.sum_congr rfl fun z _ => Finset.prod_congr rfl fun i _ => ?_) this.symm
  simp only [sgn, CubicProductLB.signPt]

theorem char_sum_sq {r : ℕ} (u : Fin r → ZMod 3) :
    ‖∑ z : Fin r → Bool, chi (∑ i, sgn z i * u i)‖ ^ 2 = ∏ i, (if u i = 0 then (4 : ℝ) else 1) := by
  rw [char_sum, norm_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => pair_norm _


theorem sum_H4 (r : ℕ) :
    ∑ u : Fin r → ZMod 3, ∏ i, (if u i = 0 then (4 : ℝ) else 1) = 6 ^ r := by
  have := Finset.prod_univ_sum (fun _ : Fin r => (Finset.univ : Finset (ZMod 3)))
    (fun _ t => if t = 0 then (4 : ℝ) else 1)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  have h : ∑ t : ZMod 3, (if t = 0 then (4 : ℝ) else 1) = 6 := by
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} from by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have h2 : (2 : ZMod 3) ≠ 0 := by decide
    have h1 : (1 : ZMod 3) ≠ 0 := by decide
    simp only [if_true, h1, h2, if_false]
    norm_num
  simp [h]

def dot {r : ℕ} (x v : Fin r → ZMod 3) : ZMod 3 := ∑ i, x i * v i

theorem inner_bound {r : ℕ} (A : Matrix (Fin r) (Fin r) (ZMod 3)) (hA : IsUnit A.det)
    (w : Fin r → Bool) :
    ∑ w' : Fin r → Bool, (‖∑ z : Fin r → Bool,
        chi (dot (sgn z) (A.mulVec (sgn w - sgn w')))‖) ^ 2 ≤ 6 ^ r := by
  have hinj : Function.Injective fun w' : Fin r → Bool => A.mulVec (sgn w - sgn w') := by
    intro a b h
    have h1 : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det A).mpr hA)
    have := h1 h
    apply sgn_inj
    simpa using this
  have hk : ∀ w' : Fin r → Bool, (‖∑ z : Fin r → Bool,
        chi (dot (sgn z) (A.mulVec (sgn w - sgn w')))‖) ^ 2 =
      ∏ i, (if (A.mulVec (sgn w - sgn w')) i = 0 then (4 : ℝ) else 1) := fun w' =>
    char_sum_sq (A.mulVec (sgn w - sgn w'))
  simp_rw [hk]
  rw [← sum_H4]
  rw [← Finset.sum_image (f := fun u : Fin r → ZMod 3 => ∏ i, (if u i = 0 then (4 : ℝ) else 1))
    (s := Finset.univ) (g := fun w' : Fin r → Bool => A.mulVec (sgn w - sgn w'))
    (fun a _ b _ h => hinj h)]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro u _ _
  exact Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num


theorem B_bound {r : ℕ} (A : Matrix (Fin r) (Fin r) (ZMod 3)) (hA : IsUnit A.det)
    (U V : (Fin r → ZMod 3) → ZMod 3) :
    ‖∑ z : Fin r → Bool, ∑ w : Fin r → Bool,
      chi (U (sgn z) + V (sgn w) + dot (sgn z) (A.mulVec (sgn w)))‖ ^ 4 ≤ 2 ^ (5 * r) * 6 ^ r := by
  set N : ℝ := 2 ^ r with hN
  have hN0 : 0 < N := by positivity
  have hcard : (Finset.univ : Finset (Fin r → Bool)).card = 2 ^ r := by simp
  have hcardR : ((Finset.univ : Finset (Fin r → Bool)).card : ℝ) = N := by rw [hcard]; simp [hN]
  set G : (Fin r → Bool) → ℂ := fun z => ∑ w : Fin r → Bool,
    chi (V (sgn w) + dot (sgn z) (A.mulVec (sgn w))) with hG
  have hphi : ∀ z, ∑ w : Fin r → Bool, chi (U (sgn z) + V (sgn w) + dot (sgn z) (A.mulVec (sgn w)))
      = chi (U (sgn z)) * G z := by
    intro z
    rw [hG]; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  have hA1 : ‖∑ z : Fin r → Bool, ∑ w : Fin r → Bool,
      chi (U (sgn z) + V (sgn w) + dot (sgn z) (A.mulVec (sgn w)))‖ ≤ ∑ z, ‖G z‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun z _ => ?_
    rw [hphi, norm_mul, chi_norm, one_mul]
  have hA2 : (∑ z, ‖G z‖) ^ 2 ≤ N * ∑ z, ‖G z‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r → Bool)))
      (f := fun z => ‖G z‖)
    rwa [hcardR] at this
  set T : ℝ := ∑ z, ‖G z‖ ^ 2 with hT
  -- T as a complex double sum
  have hTc : (T : ℂ) = ∑ w : Fin r → Bool, ∑ w' : Fin r → Bool,
      chi (V (sgn w) - V (sgn w')) *
        ∑ z : Fin r → Bool, chi (dot (sgn z) (A.mulVec (sgn w - sgn w'))) := by
    have h1 : ∀ z, ((‖G z‖ ^ 2 : ℝ) : ℂ) = ∑ w : Fin r → Bool, ∑ w' : Fin r → Bool,
        chi (V (sgn w) - V (sgn w')) * chi (dot (sgn z) (A.mulVec (sgn w - sgn w'))) := by
      intro z
      rw [show ((‖G z‖ ^ 2 : ℝ) : ℂ) = G z * (starRingEnd ℂ) (G z) from by
        rw [Complex.mul_conj']; push_cast; ring, hG]
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      simp only [dot, Matrix.mulVec_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hT, Complex.ofReal_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [Finset.mul_sum]
  set k : (Fin r → Bool) → (Fin r → Bool) → ℝ := fun w w' =>
    ‖∑ z : Fin r → Bool, chi (dot (sgn z) (A.mulVec (sgn w - sgn w')))‖ with hk
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun z _ => by positivity
  have hTle : T ≤ ∑ w, ∑ w', k w w' := by
    have : ‖(T : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_of_nonneg hT0]
    rw [← this, hTc]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w' _ => ?_)
    rw [norm_mul, chi_norm, one_mul]
  have hC1 : (∑ w, ∑ w', k w w') ^ 2 ≤ N * ∑ w, (∑ w', k w w') ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r → Bool)))
      (f := fun w => ∑ w', k w w')
    rwa [hcardR] at this
  have hC2 : ∀ w, (∑ w', k w w') ^ 2 ≤ N * 6 ^ r := by
    intro w
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r → Bool)))
      (f := fun w' => k w w')
    rw [hcardR] at this
    refine this.trans (mul_le_mul_of_nonneg_left (inner_bound A hA w) hN0.le)
  have hC3 : (∑ w, ∑ w', k w w') ^ 2 ≤ N * (N * (N * 6 ^ r)) := by
    refine hC1.trans (mul_le_mul_of_nonneg_left ?_ hN0.le)
    calc ∑ w, (∑ w', k w w') ^ 2 ≤ ∑ _w : Fin r → Bool, N * 6 ^ r := Finset.sum_le_sum fun w _ => hC2 w
      _ = N * (N * 6 ^ r) := by simp [hcard, hN]
  have hT2 : T ^ 2 ≤ N * (N * (N * 6 ^ r)) :=
    (pow_le_pow_left₀ hT0 hTle 2).trans hC3
  set Bn := ‖∑ z : Fin r → Bool, ∑ w : Fin r → Bool,
      chi (U (sgn z) + V (sgn w) + dot (sgn z) (A.mulVec (sgn w)))‖ with hBn
  have hB0 : 0 ≤ Bn := norm_nonneg _
  have hB2 : Bn ^ 2 ≤ N * T := (pow_le_pow_left₀ hB0 hA1 2).trans hA2
  have : Bn ^ 4 ≤ (N * T) ^ 2 := by
    calc Bn ^ 4 = (Bn ^ 2) ^ 2 := by ring
      _ ≤ (N * T) ^ 2 := pow_le_pow_left₀ (by positivity) hB2 2
  calc Bn ^ 4 ≤ (N * T) ^ 2 := this
    _ = N ^ 2 * T ^ 2 := by ring
    _ ≤ N ^ 2 * (N * (N * (N * 6 ^ r))) := by
        exact mul_le_mul_of_nonneg_left (hT2.trans (by nlinarith [pow_pos hN0 3, pow_nonneg (by norm_num : (0:ℝ) ≤ 6) r])) (by positivity)
    _ = 2 ^ (5 * r) * 6 ^ r := by rw [hN]; ring

theorem chk_lemma_8 (r : ℕ) (A : Matrix (Fin r) (Fin r) (ZMod 3)) (hA : IsUnit A.det)
    (U V : (Fin r → ZMod 3) → ZMod 3) :
    ‖cubeAvg r fun x => cubeAvg r fun y =>
        ZMod.stdAddChar (U x + V y + ∑ i, x i * (A.mulVec y) i)‖ ^ 4 ≤ (3 / 4 : ℝ) ^ r := by
  have hb := B_bound A hA U V
  have e : cubeAvg r (fun x => cubeAvg r fun y =>
        ZMod.stdAddChar (U x + V y + ∑ i, x i * (A.mulVec y) i)) =
      ((2 : ℂ) ^ r)⁻¹ * (((2 : ℂ) ^ r)⁻¹ * ∑ z : Fin r → Bool, ∑ w : Fin r → Bool,
      chi (U (sgn z) + V (sgn w) + dot (sgn z) (A.mulVec (sgn w)))) := by
    unfold cubeAvg
    rw [Finset.mul_sum, Finset.mul_sum]
    simp only [mul_assoc, Finset.mul_sum]
    rfl
  rw [e]
  set Bn := ‖∑ z : Fin r → Bool, ∑ w : Fin r → Bool,
      chi (U (sgn z) + V (sgn w) + dot (sgn z) (A.mulVec (sgn w)))‖ with hBn
  have hn : ‖((2 : ℂ) ^ r)⁻¹ * (((2 : ℂ) ^ r)⁻¹ * ∑ z : Fin r → Bool, ∑ w : Fin r → Bool,
      chi (U (sgn z) + V (sgn w) + dot (sgn z) (A.mulVec (sgn w))))‖ = ((2 : ℝ) ^ r)⁻¹ * (((2 : ℝ) ^ r)⁻¹ * Bn) := by
    simp [norm_mul, hBn]
  rw [hn]
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  have : (((2 : ℝ) ^ r)⁻¹ * (((2 : ℝ) ^ r)⁻¹ * Bn)) ^ 4 = Bn ^ 4 / (2 ^ r) ^ 8 := by
    field_simp
  rw [this, div_le_iff₀ (by positivity)]
  calc Bn ^ 4 ≤ 2 ^ (5 * r) * 6 ^ r := hb
    _ = (3 / 4 : ℝ) ^ r * (2 ^ r) ^ 8 := by
      have h6 : (6 : ℝ) ^ r = 2 ^ r * 3 ^ r := by rw [← mul_pow]; norm_num
      have h4 : (3 / 4 : ℝ) ^ r = 3 ^ r / (2 ^ r) ^ 2 := by
        rw [div_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
      rw [h6, h4]
      field_simp
      ring

end Q662.Dev.L8
end

theorem solution : type_of% @Q662.Dev.L8.chk_lemma_8 := @Q662.Dev.L8.chk_lemma_8
