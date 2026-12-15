-- Prove2me | solution 1 for PhotonicLXEB.proposition_8
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T17:38:23.892149+00:00
-- url     : https://prove2.me/submissions/9cf03f80-b421-4f59-912c-dc71d4635bb2

import Mathlib

open MvPowerSeries

/- Kolarovszki, Kaposi, Zimborás and Oszmaniec, arXiv:2604.15258v2, p. 30.
The formal statement is by Iris Ye. This proof uses coefficient recurrences
and the total-degree derivation, then absolute summability and a continuous
choice of sign. Prepared by Shannon (OpenAI Codex, GPT-6) and Codex subagents
under Alexander Richard Towell's direction. -/

noncomputable section
namespace PhotonicFormal

abbrev I := Fin 2 →₀ ℕ
abbrev S (R : Type) := MvPowerSeries (Fin 2) R
variable {R : Type} [Field R]

def deg (s : I) : ℕ := s 0 + s 1

/-- Euler operator, diagonal in the total-degree grading. -/ 
def E (f : S R) : S R := fun s => (deg s : R) * f s

def F (R : Type) [Field R] : S R := fun s => ((Nat.choose (s 0 + s 1) (s 0) : R)) ^ 2

def H (R : Type) [Field R] : S R := fun s => ((s 0 : R) - (s 1 : R)) * F R s

lemma ec (s : I) (f : S R) : coeff s (E f) = (deg s : R) * coeff s f := rfl

lemma e_add (f g : S R) : E (f+g) = E f + E g := by
  ext s
  simp only [ec, map_add, mul_add]

lemma e_sub (f g : S R) : E (f-g) = E f - E g := by
  ext s
  simp only [ec, map_sub, mul_sub]

lemma e_mul (f g : S R) : E (f*g) = E f * g + f * E g := by
  ext s
  rw [ec, map_add, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ h
  have h' : a+b = s := Finset.HasAntidiagonal.mem_antidiagonal.mp h
  subst s
  simp only [ec, deg, Finsupp.add_apply, Nat.cast_add]
  ring


lemma e_X (i : Fin 2) : E (X i : S R) = X i := by
  ext s
  rw [ec,coeff_X]
  split
  next h =>
    subst s
    fin_cases i <;> simp [deg]
  next => simp

lemma e_one : E (1 : S R) = 0 := by
  ext s
  rw [ec,coeff_one,map_zero]
  split
  next h => subst s; simp [deg]
  next => simp

lemma shift (s : I) (i : Fin 2) (f : S R) :
    coeff s (X i * f) = if s i = 0 then 0 else coeff (s - Finsupp.single i 1) f := by
  rw [coeff_mul]
  by_cases h : s i = 0
  · rw [if_pos h]
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ hm
    have eq : a+b=s := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
    have ha : a ≠ Finsupp.single i 1 := by
      intro bad
      subst a
      rw [← eq, Finsupp.add_apply, Finsupp.single_eq_same] at h
      omega
    simp [coeff_X, ha]
  · rw [if_neg h]
    have hx : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h)
    rw [Finset.sum_eq_single_of_mem (Finsupp.single i 1, s - Finsupp.single i 1)]
    · simp [coeff_X]
    · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_tsub_cancel_of_le hx)
    · rintro ⟨a,b⟩ hm hn
      have eq : a+b=s := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
      have ha : a ≠ Finsupp.single i 1 := by
        intro bad
        subst a
        exact hn (by rw [← eq, add_tsub_cancel_left])
      simp [coeff_X, ha]

lemma choose_up (a b : ℕ) :
    ((a+b).choose a : R) * (a+b+1 : R) = ((a+(b+1)).choose a : R) * (b+1:R) := by
  have t := Nat.choose_mul_succ_eq (a+b) a
  rw [show a+b+1-a=b+1 by omega, Nat.add_assoc] at t
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_assoc] using
    congrArg (fun n : ℕ => (n:R)) t

lemma choose_right (a b : ℕ) :
    ((a+b).choose a : R) * (a+b+1 : R) = (((a+1)+b).choose (a+1) : R) * (a+1:R) := by
  rw [Nat.choose_symm_add, Nat.choose_symm_add (a:=a+1) (b:=b),
    Nat.add_comm a b, Nat.add_comm (a+1) b, add_comm (a:R) b]
  exact choose_up b a

lemma fc (s : I) : coeff s (F R) = ((Nat.choose (s 0 + s 1) (s 0) : R)) ^ 2 := rfl

lemma hc (s : I) : coeff s (H R) = ((s 0 : R) - s 1) * coeff s (F R) := rfl

/-- The two contiguous relations after clearing the square of the total degree. -/
lemma shift_sq (s : I) (i : Fin 2) :
    (deg s : R)^2 * coeff s (X i * F R) = (s i : R)^2 * coeff s (F R) := by
  rw [shift]
  split
  next h => simp [h]
  next h =>
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    fin_cases i
    · change s 0 = k + 1 at hk
      simp only [Fin.zero_eta, Fin.isValue, fc, deg, Finsupp.tsub_apply, hk,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1:Fin 2) ≠ 0),
        Nat.add_sub_cancel, tsub_zero, Nat.cast_add, Nat.cast_one]
      rw [← mul_pow,← mul_pow]
      congr 1
      rw [mul_comm, show (k:R)+1+s 1=k+s 1+1 by ring, choose_right, mul_comm]
    · change s 1 = k + 1 at hk
      simp only [Fin.mk_one, Fin.isValue, fc, deg, Finsupp.tsub_apply, hk,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0:Fin 2) ≠ 1),
        Nat.add_sub_cancel, tsub_zero, Nat.cast_add, Nat.cast_one]
      rw [← mul_pow,← mul_pow]
      congr 1
      rw [mul_comm, ← add_assoc, choose_up, mul_comm]

lemma shift_hx (s : I) :
    coeff s (X 0 * H R) = ((s 0:R) - s 1 - 1) * coeff s (X 0 * F R) := by
  rw [shift,shift]
  split
  next => simp
  next h =>
    simp only [hc, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1:Fin 2) ≠ 0), tsub_zero,
      Nat.cast_sub (Nat.pos_of_ne_zero h), Nat.cast_one]
    ring

lemma shift_hy (s : I) :
    coeff s (X 1 * H R) = ((s 0:R) - s 1 + 1) * coeff s (X 1 * F R) := by
  rw [shift,shift]
  split
  next => simp
  next h =>
    simp only [hc, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0:Fin 2) ≠ 1), tsub_zero,
      Nat.cast_sub (Nat.pos_of_ne_zero h), Nat.cast_one]
    ring

lemma shift_e (s : I) (i : Fin 2) :
    coeff s (X i * E (F R)) = ((deg s:R)-1) * coeff s (X i * F R) := by
  have hy := ec s (X i * F R)
  rw [e_mul, e_X, map_add] at hy
  linear_combination hy

variable [CharZero R]

lemma deg_ne {s : I} (hs : s ≠ 0) : (deg s : R) ≠ 0 := by
  apply Nat.cast_ne_zero.mpr
  intro h
  have ha : s 0 = 0 := by unfold deg at h; omega
  have hb : s 1 = 0 := by unfold deg at h; omega
  apply hs
  ext i
  fin_cases i <;> simp [ha,hb]

/-- The signed-degree series removes one factor of the total degree. -/
lemma H_eq :
    H R = (X 0 - X 1) * (E (F R) + F R) := by
  ext s
  simp only [hc,sub_mul,mul_add,map_sub,map_add,shift_e]
  by_cases hs : s = 0
  · subst s
    simp [shift]
  apply mul_left_cancel₀ (pow_ne_zero 2 (deg_ne hs : (deg s : R) ≠ 0))
  have hx := shift_sq (R:=R) s 0
  have hy := shift_sq (R:=R) s 1
  simp only [deg,Nat.cast_add] at hx hy ⊢
  linear_combination -((s 0:R)+s 1) * hx + ((s 0:R)+s 1) * hy

/-- An independent combination of the contiguous relations, linear in the Euler derivative. -/
lemma E_eq :
    E (F R) = (X 0 + X 1) * (E (F R) + E (F R) + F R) - (X 0 - X 1) * H R := by
  ext s
  simp only [add_mul,sub_mul,mul_add,map_sub,map_add,ec,shift_e,shift_hx,shift_hy]
  by_cases hs : s = 0
  · subst s
    simp [shift,deg]
  apply mul_left_cancel₀ (pow_ne_zero 2 (deg_ne hs : (deg s : R) ≠ 0))
  have hx := shift_sq (R:=R) s 0
  have hy := shift_sq (R:=R) s 1
  simp only [deg,Nat.cast_add] at hx hy ⊢
  linear_combination -((s 0:R)+3*s 1) * hx - (3*(s 0:R)+s 1) * hy

def Q (R : Type) [Field R] : S R :=
  1 - (X 0 + X 1) - (X 0 + X 1) + (X 0 - X 1)*(X 0 - X 1)

/-- Eliminate the signed degree to see that the product has no positive homogeneous terms. -/
lemma e_zero : E ((F R)^2 * Q R) = 0 := by
  have h := E_eq (R:=R)
  rw [H_eq] at h
  simp only [Q,pow_two,e_add,e_sub,e_mul,e_X,e_one]
  linear_combination 2 * F R * h

lemma eq_one (f : S R) (he : E f = 0) (hc0 : constantCoeff f = 1) : f = 1 := by
  ext s
  rw [coeff_one]
  split
  next h =>
    subst s
    rw [coeff_zero_eq_constantCoeff]
    exact hc0
  next h =>
    have hz := ec s f
    rw [he,map_zero] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (deg_ne h)

theorem identity (R : Type) [Field R] [CharZero R] :
    (let F : MvPowerSeries (Fin 2) R := fun s => ((Nat.choose (s 0 + s 1) (s 0) : R)) ^ 2
     F ^ 2 * (1 - 2 * X 0 - 2 * X 1 + X 0 ^ 2 - 2 * X 0 * X 1 + X 1 ^ 2) = 1) := by
  have hq : (1 - 2 * X 0 - 2 * X 1 + X 0 ^ 2 - 2 * X 0 * X 1 + X 1 ^ 2 : S R) = Q R := by
    unfold Q
    ring
  dsimp only
  rw [hq]
  apply eq_one _ e_zero
  have hF : constantCoeff (F R) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, fc]
    simp
  simp [Q,hF]

end PhotonicFormal
end

namespace BivariateSeries

abbrev Multi := Fin 2 →₀ ℕ
abbrev Series := MvPowerSeries (Fin 2) ℝ

noncomputable def weight (x y : ℝ) (s : Multi) := x ^ s 0 * y ^ s 1

def Value (x y : ℝ) (F : Series) (u : ℝ) : Prop :=
  HasSum (fun s => coeff s F * weight x y s) u

variable {x y u v : ℝ} {F G : Series}

lemma weight_add (x y : ℝ) (a b : Multi) :
    weight x y (a + b) = weight x y a * weight x y b := by
  simp only [weight, Finsupp.add_apply, pow_add]
  ring

lemma mul_real {f g : Multi → ℝ} (hf : HasSum f u) (hg : HasSum g v) :
    HasSum (fun p : Multi × Multi => f p.1 * g p.2) (u*v) :=
  hf.mul hg (summable_mul_of_summable_norm (f := f) (g := g) hf.summable.norm hg.summable.norm)

lemma Value.mul (hF : Value x y F u) (hG : Value x y G v) :
    Value x y (F * G) (u * v) := by
  classical
  unfold Value at *
  have h := mul_real hF hG
  let add : Multi × Multi → Multi := fun p => p.1 + p.2
  have hs := h.tsum_fiberwise add
  refine hs.congr_fun ?_
  intro n
  have hset : add ⁻¹' ({n} : Set Multi) = ↑(Finset.HasAntidiagonal.antidiagonal n) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
      Finset.HasAntidiagonal.mem_antidiagonal, add]
  rw [hset]
  refine Eq.trans ?_ (Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal n)
    (fun p => coeff p.1 F * weight x y p.1 * (coeff p.2 G * weight x y p.2))).symm
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, weight_add]
  ring

lemma Value.add (hF : Value x y F u) (hG : Value x y G v) :
    Value x y (F + G) (u + v) := by
  unfold Value at *
  simpa only [map_add, add_mul] using hF.add hG

lemma Value.sub (hF : Value x y F u) (hG : Value x y G v) :
    Value x y (F - G) (u - v) := by
  unfold Value at *
  simpa only [map_sub, sub_mul] using hF.sub hG

lemma Value.sq (hF : Value x y F u) : Value x y (F ^ 2) (u ^ 2) := by
  simpa only [pow_two] using hF.mul hF

lemma val_one (x y : ℝ) : Value x y 1 1 := by
  unfold Value
  have H := hasSum_single (f := fun s : Multi => coeff s (1 : Series) * weight x y s)
    0 (fun s hs => by simp [MvPowerSeries.coeff_one,hs])
  simpa [weight] using H

lemma val_two (x y : ℝ) : Value x y 2 2 := by
  simpa only [one_add_one_eq_two] using (val_one x y).add (val_one x y)

lemma val_X (x y : ℝ) (i : Fin 2) :
    Value x y (X i) (weight x y (Finsupp.single i 1)) := by
  unfold Value
  have H := hasSum_single (f := fun s : Multi => coeff s (X i : Series) * weight x y s)
    (Finsupp.single i 1) (fun s hs => by simp [MvPowerSeries.coeff_X,hs])
  simpa [MvPowerSeries.coeff_X] using H

lemma val_D (x y : ℝ) :
    Value x y (1 - 2 * X 0 - 2 * X 1 + X 0 ^ 2 - 2 * X 0 * X 1 + X 1 ^ 2)
      (1 - 2 * x - 2 * y + x ^ 2 - 2 * x * y + y ^ 2) := by
  have hX : Value x y (X 0) x := by simpa [weight,Finsupp.single_apply] using val_X x y 0
  have hY : Value x y (X 1) y := by simpa [weight,Finsupp.single_apply] using val_X x y 1
  have tx := (val_two x y).mul hX
  have ty := (val_two x y).mul hY
  exact (((((val_one x y).sub tx).sub ty).add hX.sq).sub (tx.mul hY)).add hY.sq

lemma square {F : Series}
    (h : F ^ 2 * (1 - 2 * X 0 - 2 * X 1 + X 0 ^ 2 - 2 * X 0 * X 1 + X 1 ^ 2) = 1)
    (hf : Value x y F u) :
    u ^ 2 * (1 - 2 * x - 2 * y + x ^ 2 - 2 * x * y + y ^ 2) = 1 := by
  have hh := hf.sq.mul (val_D x y)
  rw [h] at hh
  exact HasSum.unique hh (val_one x y)

end BivariateSeries

namespace PhotonicAbs

noncomputable def term (x y : ℝ) (p : ℕ × ℕ) : ℝ :=
  ((Nat.choose (p.1 + p.2) p.1 : ℝ)) ^ 2 * x ^ p.1 * y ^ p.2

noncomputable def majorant (x y : ℝ) (p : ℕ × ℕ) : ℝ :=
  let r := (Real.sqrt |x| + Real.sqrt |y|) ^ 2
  r ^ p.1 * r ^ p.2

lemma bound (x y : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (p : ℕ × ℕ) :
    ‖term (t*x) (t*y) p‖ ≤ majorant x y p := by
  obtain ⟨a,b⟩ := p
  have hx : |t*x| ≤ |x| := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  have hy : |t*y| ≤ |y| := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  rw [abs_mul] at hx hy
  have hx' := Real.sqrt_nonneg |x|
  have hy' := Real.sqrt_nonneg |y|
  have hchoose :
      Real.sqrt |x| ^ a * Real.sqrt |y| ^ b * ((a+b).choose a : ℝ) ≤
        (Real.sqrt |x| + Real.sqrt |y|) ^ (a+b) := by
    rw [add_pow]
    have hmem : a ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
    have h := Finset.single_le_sum
      (f := fun i => Real.sqrt |x| ^ i * Real.sqrt |y| ^ (a+b-i) * ((a+b).choose i : ℝ))
      (fun i _ => by positivity) hmem
    simpa only [Nat.add_sub_cancel_left] using h
  simp only [term, majorant, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
  calc
    _ ≤ ((a+b).choose a : ℝ)^2 * |x|^a * |y|^b := by gcongr
    _ = (Real.sqrt |x|^a * Real.sqrt |y|^b * ((a+b).choose a : ℝ))^2 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a, Nat.mul_comm b,
        pow_mul, pow_mul, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)]
      ring
    _ ≤ ((Real.sqrt |x| + Real.sqrt |y|)^(a+b))^2 := by gcongr
    _ = _ := by rw [← pow_add, ← pow_mul, ← pow_mul, Nat.mul_comm (a+b)]

lemma geometric {x y : ℝ} (h : Real.sqrt |x| + Real.sqrt |y| < 1) :
    Summable (majorant x y) := by
  let r := (Real.sqrt |x| + Real.sqrt |y|)^2
  have hr : 0 ≤ r := sq_nonneg _
  have hr1 : r < 1 := by
    dsimp [r]
    exact pow_lt_one₀ (by positivity) h (by decide)
  have hs := summable_geometric_of_lt_one hr hr1
  exact hs.mul_of_nonneg hs (fun _ => by positivity) (fun _ => by positivity)

theorem summable_segment {x y t : ℝ} (h : Real.sqrt |x| + Real.sqrt |y| < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : Summable (term (t*x) (t*y)) :=
  Summable.of_norm_bounded (geometric h) (bound x y ht)

theorem summable {x y : ℝ} (h : Real.sqrt |x| + Real.sqrt |y| < 1) :
    Summable (term x y) := by
  simpa using summable_segment h (Set.right_mem_Icc.mpr (zero_le_one' ℝ))

theorem continuous {x y : ℝ} (h : Real.sqrt |x| + Real.sqrt |y| < 1) :
    ContinuousOn (fun t : ℝ => ∑' p, term (t*x) (t*y) p) (Set.Icc 0 1) := by
  apply continuousOn_tsum _ (geometric h)
  · exact fun p t ht => bound x y ht p
  · intro p
    unfold term
    fun_prop

theorem zero : (∑' p, term 0 0 p) = 1 := by
  rw [tsum_eq_single ((0,0) : ℕ × ℕ)]
  · simp [term]
  · rintro ⟨i,j⟩ h
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun hj => h (Prod.ext hi hj)
      simp [term, zero_pow hj]
    · simp [term, zero_pow hi]

end PhotonicAbs

namespace BivariateSeries

open PhotonicAbs MvPowerSeries

def SquareLaw : Prop :=
    (let F : MvPowerSeries (Fin 2) ℝ := fun s => ((Nat.choose (s 0 + s 1) (s 0) : ℝ)) ^ 2
     F ^ 2 * (1 - 2 * X 0 - 2 * X 1 + X 0 ^ 2 - 2 * X 0 * X 1 + X 1 ^ 2) = 1)

lemma square_of_summable (hform : SquareLaw) {x y : ℝ} (h : Summable (term x y)) :
    (∑' p, term x y p) ^ 2 * (1 - 2*x - 2*y + x^2 - 2*x*y + y^2) = 1 := by
  let F : Series := fun s => ((Nat.choose (s 0 + s 1) (s 0) : ℝ)) ^ 2
  refine square (F := F) (x := x) (y := y) hform ?_
  let e : Multi ≃ ℕ × ℕ := Finsupp.equivFunOnFinite.trans (finTwoArrowEquiv ℕ)
  refine ((e.hasSum_iff).mpr h.hasSum).congr_fun ?_
  intro s
  change ((Nat.choose (s 0 + s 1) (s 0) : ℝ)) ^ 2 * (x ^ s 0 * y ^ s 1) =
    ((Nat.choose (s 0 + s 1) (s 0) : ℝ)) ^ 2 * x ^ s 0 * y ^ s 1
  rw [mul_assoc]

lemma positive_branch {x y : ℝ} (hform : SquareLaw) (h : Real.sqrt |x| + Real.sqrt |y| < 1) :
    0 < ∑' p, term x y p := by
  let f : ℝ → ℝ := fun t => ∑' p, term (t*x) (t*y) p
  have h0 : f 0 = 1 := by simpa [f] using PhotonicAbs.zero
  have h1 : f 1 = ∑' p, term x y p := by simp [f]
  by_contra! hneg
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨h1.trans_le hneg, h0.symm ▸ zero_le_one⟩
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
    (show ContinuousOn f (Set.Icc 0 1) from PhotonicAbs.continuous h) hmem
  have hsq := square_of_summable hform (summable_segment h ht)
  dsimp only [f] at hzero
  rw [hzero] at hsq
  norm_num at hsq

theorem closed (hform : SquareLaw) (x y : ℝ) (h : Real.sqrt |x| + Real.sqrt |y| < 1) :
    HasSum (term x y) (1 / Real.sqrt (1 - 2*x - 2*y + x^2 - 2*x*y + y^2)) := by
  have hs := PhotonicAbs.summable h
  have hpos := positive_branch hform h
  have he := congrArg Real.sqrt (square_of_summable hform hs)
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hpos.le,Real.sqrt_one] at he
  have hn := right_ne_zero_of_mul_eq_one he
  exact hs.hasSum_iff.mpr ((eq_div_iff hn).mpr he)

end BivariateSeries

theorem solution :
    (let F : MvPowerSeries (Fin 2) ℚ := fun s => ((Nat.choose (s 0 + s 1) (s 0) : ℚ)) ^ 2
     F ^ 2 * (1 - 2 * X 0 - 2 * X 1 + X 0 ^ 2 - 2 * X 0 * X 1 + X 1 ^ 2) = 1) ∧
    ∀ x y : ℝ, Real.sqrt |x| + Real.sqrt |y| < 1 →
      HasSum (fun p : ℕ × ℕ => ((Nat.choose (p.1 + p.2) p.1 : ℝ)) ^ 2 * x ^ p.1 * y ^ p.2)
        (1 / Real.sqrt (1 - 2 * x - 2 * y + x ^ 2 - 2 * x * y + y ^ 2)) := by
  refine ⟨PhotonicFormal.identity ℚ, ?_⟩
  intro x y h
  exact BivariateSeries.closed (PhotonicFormal.identity ℝ) x y h
