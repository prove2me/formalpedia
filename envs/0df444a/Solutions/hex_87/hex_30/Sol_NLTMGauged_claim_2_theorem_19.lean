-- Prove2me | solution 1 for NLTMGauged.claim_2_theorem_19
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:23:43.293483+00:00
-- url     : https://prove2.me/submissions/ed515555-6301-42fd-b155-3bea492c03a4

import Mathlib
import Definitions.hex_f4.hex_b2.Def_NLTMGauged_SyndromeSectors
import Definitions.hex_33.hex_5d.Def_NLTMGauged_Repair

open Matrix
open scoped ComplexOrder

namespace NLTMGauged.Aux19

open NLTMGauged

/-- `e^{2πik/3}`. -/
noncomputable def ph (k : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / 3)

theorem ph_add (k l : ℤ) : ph (k + l) = ph k * ph l := by
  unfold ph
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ph_zero : ph 0 = 1 := by simp [ph]

theorem ph_ne_zero (k : ℤ) : ph k ≠ 0 := Complex.exp_ne_zero _

theorem ph_three_mul (m : ℤ) : ph (3 * m) = 1 := by
  unfold ph
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((3 * m : ℤ) : ℂ) / 3 = (m : ℂ) * (2 * Real.pi * Complex.I)
    by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

theorem ph_modEq {k l : ℤ} (h : k ≡ l [ZMOD 3]) : ph k = ph l := by
  obtain ⟨m, hm⟩ := (Int.modEq_iff_dvd.mp h.symm)
  have : k = l + 3 * m := by linarith
  rw [this, ph_add, ph_three_mul, mul_one]

theorem ph_eq_one_iff (k : ℤ) : ph k = 1 ↔ (3 : ℤ) ∣ k := by
  constructor
  · intro h
    unfold ph at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have h2 : (k : ℂ) = 3 * m := by
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h1 : (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) = (2 * Real.pi * Complex.I) * (3 * m) := by
        linear_combination 3 * hm
      exact mul_left_cancel₀ hpi h1
    have h3 : k = 3 * m := by exact_mod_cast h2
    exact ⟨m, h3⟩
  · rintro ⟨m, rfl⟩
    exact ph_three_mul m

section Weyl

variable {n : ℕ}

/-- Entries of a qutrit Weyl operator. -/
theorem weyl_apply (a b : Fin n → ℤ) (x y : Fin n → Fin 3) :
    weyl (fun _ : Fin n => 3) a b x y =
      if ∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + a v [ZMOD 3] then
        ph (∑ v, b v * ((y v : ℕ) : ℤ)) else 0 := by
  unfold weyl ph
  simp only [Matrix.of_apply]
  congr 1
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]

/-- Reduction of an integer into `Fin 3`. -/
def c3 (k : ℤ) : Fin 3 := ⟨(k % 3).toNat, by omega⟩

theorem c3_modEq (k : ℤ) : (((c3 k : ℕ)) : ℤ) ≡ k [ZMOD 3] := by
  unfold c3
  simp only
  have h0 : 0 ≤ k % 3 := Int.emod_nonneg _ (by norm_num)
  rw [Int.toNat_of_nonneg h0]
  exact Int.mod_modEq k 3

theorem c3_unique {z : Fin 3} {k : ℤ} (h : ((z : ℕ) : ℤ) ≡ k [ZMOD 3]) : z = c3 k := by
  have h1 := (c3_modEq k).trans h.symm
  have hz : (z : ℕ) < 3 := z.isLt
  have hc : ((c3 k : Fin 3) : ℕ) < 3 := (c3 k).isLt
  unfold Int.ModEq at h1
  apply Fin.ext
  omega

theorem fin3_eq_of_modEq {z w : Fin 3} (h : ((z : ℕ) : ℤ) ≡ ((w : ℕ) : ℤ) [ZMOD 3]) : z = w := by
  have hz : (z : ℕ) < 3 := z.isLt
  have hw : (w : ℕ) < 3 := w.isLt
  unfold Int.ModEq at h
  apply Fin.ext
  omega

/-- Entries of `W(a,b) X(h)`. -/
theorem weyl_mul_X_apply (a b h : Fin n → ℤ) (x y : Fin n → Fin 3) :
    (weyl (fun _ : Fin n => 3) a b * weyl (fun _ : Fin n => 3) h 0) x y =
      if ∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + h v + a v [ZMOD 3] then
        ph (∑ v, b v * (((y v : ℕ) : ℤ) + h v)) else 0 := by
  set z1 : Fin n → Fin 3 := fun v => c3 ((y v : ℕ) + h v) with hz1
  have hz1m : ∀ v, ((z1 v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + h v [ZMOD 3] := fun v => c3_modEq _
  rw [Matrix.mul_apply, Finset.sum_eq_single z1]
  · rw [weyl_apply h 0 z1 y, if_pos hz1m]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, ph_zero, mul_one]
    rw [weyl_apply]
    have hiff : (∀ v, ((x v : ℕ) : ℤ) ≡ ((z1 v : ℕ) : ℤ) + a v [ZMOD 3]) ↔
        (∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + h v + a v [ZMOD 3]) := by
      constructor
      · intro hx v; exact (hx v).trans (Int.ModEq.add_right _ (hz1m v))
      · intro hx v; exact (hx v).trans (Int.ModEq.add_right _ (hz1m v).symm)
    by_cases hc : ∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + h v + a v [ZMOD 3]
    · rw [if_pos (hiff.mpr hc), if_pos hc]
      apply ph_modEq
      apply Int.ModEq.sum
      intro v _
      exact Int.ModEq.mul_left _ (hz1m v)
    · rw [if_neg (fun h' => hc (hiff.mp h')), if_neg hc]
  · intro z _ hz
    rw [weyl_apply h 0 z y, if_neg, mul_zero]
    intro hzy
    exact hz (funext fun v => c3_unique (hzy v))
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- Entries of `X(h) W(a,b)`. -/
theorem X_mul_weyl_apply (a b h : Fin n → ℤ) (x y : Fin n → Fin 3) :
    (weyl (fun _ : Fin n => 3) h 0 * weyl (fun _ : Fin n => 3) a b) x y =
      if ∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + h v + a v [ZMOD 3] then
        ph (∑ v, b v * ((y v : ℕ) : ℤ)) else 0 := by
  set z0 : Fin n → Fin 3 := fun v => c3 ((x v : ℕ) - h v) with hz0
  have hz0m : ∀ v, ((z0 v : ℕ) : ℤ) ≡ ((x v : ℕ) : ℤ) - h v [ZMOD 3] := fun v => c3_modEq _
  rw [Matrix.mul_apply, Finset.sum_eq_single z0]
  · have hx0 : ∀ v, ((x v : ℕ) : ℤ) ≡ ((z0 v : ℕ) : ℤ) + h v [ZMOD 3] := by
      intro v
      have := Int.ModEq.add_right (h v) (hz0m v).symm
      calc ((x v : ℕ) : ℤ) = ((x v : ℕ) : ℤ) - h v + h v := by ring
        _ ≡ ((z0 v : ℕ) : ℤ) + h v [ZMOD 3] := this
    rw [weyl_apply h 0 x z0, if_pos hx0]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, ph_zero, one_mul]
    rw [weyl_apply]
    have hiff : (∀ v, ((z0 v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + a v [ZMOD 3]) ↔
        (∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + h v + a v [ZMOD 3]) := by
      constructor
      · intro hz v
        have := Int.ModEq.add_right (h v) ((hz0m v).symm.trans (hz v))
        calc ((x v : ℕ) : ℤ) = ((x v : ℕ) : ℤ) - h v + h v := by ring
          _ ≡ ((y v : ℕ) : ℤ) + a v + h v [ZMOD 3] := this
          _ = ((y v : ℕ) : ℤ) + h v + a v := by ring
      · intro hx v
        have := (hz0m v).trans (Int.ModEq.sub_right (h v) (hx v))
        calc ((z0 v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + h v + a v - h v [ZMOD 3] := this
          _ = ((y v : ℕ) : ℤ) + a v := by ring
    by_cases hc : ∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + h v + a v [ZMOD 3]
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (fun h' => hc (hiff.mp h')), if_neg hc]
  · intro z _ hz
    rw [weyl_apply h 0 x z, if_neg, zero_mul]
    intro hxz
    apply hz
    funext v
    apply c3_unique
    have := Int.ModEq.sub_right (h v) (hxz v)
    calc ((z v : ℕ) : ℤ) = ((z v : ℕ) : ℤ) + h v - h v := by ring
      _ ≡ ((x v : ℕ) : ℤ) - h v [ZMOD 3] := this.symm
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- `W(a,b) X(h) = ω^{b·h} X(h) W(a,b)`. -/
theorem weyl_X_comm (a b h : Fin n → ℤ) :
    weyl (fun _ : Fin n => 3) a b * weyl (fun _ : Fin n => 3) h 0 =
      ph (∑ v, b v * h v) • (weyl (fun _ : Fin n => 3) h 0 * weyl (fun _ : Fin n => 3) a b) := by
  ext x y
  rw [Matrix.smul_apply, weyl_mul_X_apply, X_mul_weyl_apply, smul_eq_mul]
  split_ifs
  · rw [← ph_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring
  · simp

theorem Z_mul_weyl_apply (a b k : Fin n → ℤ) (x y : Fin n → Fin 3) :
    (weyl (fun _ : Fin n => 3) 0 k * weyl (fun _ : Fin n => 3) a b) x y =
      ph (∑ v, k v * ((x v : ℕ) : ℤ)) * weyl (fun _ : Fin n => 3) a b x y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [weyl_apply 0 k x x, if_pos (fun v => by simp)]
  · intro z _ hz
    rw [weyl_apply 0 k x z, if_neg, zero_mul]
    intro hxz
    apply hz
    funext v
    exact (fin3_eq_of_modEq (by simpa using hxz v)).symm
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem weyl_mul_Z_apply (a b k : Fin n → ℤ) (x y : Fin n → Fin 3) :
    (weyl (fun _ : Fin n => 3) a b * weyl (fun _ : Fin n => 3) 0 k) x y =
      weyl (fun _ : Fin n => 3) a b x y * ph (∑ v, k v * ((y v : ℕ) : ℤ)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [weyl_apply 0 k y y, if_pos (fun v => by simp)]
  · intro z _ hz
    rw [weyl_apply 0 k z y, if_neg, mul_zero]
    intro hzy
    apply hz
    funext v
    exact fin3_eq_of_modEq (by simpa using hzy v)
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- `Z(k) W(a,b) = ω^{k·a} W(a,b) Z(k)`. -/
theorem weyl_Z_comm (a b k : Fin n → ℤ) :
    weyl (fun _ : Fin n => 3) 0 k * weyl (fun _ : Fin n => 3) a b =
      ph (∑ v, k v * a v) • (weyl (fun _ : Fin n => 3) a b * weyl (fun _ : Fin n => 3) 0 k) := by
  ext x y
  rw [Matrix.smul_apply, Z_mul_weyl_apply, weyl_mul_Z_apply, smul_eq_mul, weyl_apply]
  split_ifs with hc
  · have hkx : ph (∑ v, k v * ((x v : ℕ) : ℤ)) =
        ph (∑ v, k v * a v) * ph (∑ v, k v * ((y v : ℕ) : ℤ)) := by
      rw [← ph_add]
      apply ph_modEq
      rw [← Finset.sum_add_distrib]
      apply Int.ModEq.sum
      intro v _
      have := Int.ModEq.mul_left (k v) (hc v)
      calc k v * ((x v : ℕ) : ℤ) ≡ k v * (((y v : ℕ) : ℤ) + a v) [ZMOD 3] := this
        _ = k v * a v + k v * ((y v : ℕ) : ℤ) := by ring
    rw [hkx]
    ring
  · simp

theorem weyl_apply_shift (a b : Fin n → ℤ) (y : Fin n → Fin 3) :
    weyl (fun _ : Fin n => 3) a b (fun v => c3 ((y v : ℕ) + a v)) y ≠ 0 := by
  rw [weyl_apply, if_pos (fun v => c3_modEq _)]
  exact ph_ne_zero _

theorem X_mul_weyl_ne_zero (a b h : Fin n → ℤ) :
    weyl (fun _ : Fin n => 3) h 0 * weyl (fun _ : Fin n => 3) a b ≠ 0 := by
  intro h0
  have := congrFun (congrFun h0 (fun v => c3 (((0 : Fin 3) : ℕ) + h v + a v))) (fun _ => 0)
  rw [X_mul_weyl_apply, if_pos (fun v => c3_modEq _)] at this
  exact ph_ne_zero _ this

theorem weyl_mul_Z_ne_zero (a b k : Fin n → ℤ) :
    weyl (fun _ : Fin n => 3) a b * weyl (fun _ : Fin n => 3) 0 k ≠ 0 := by
  intro h0
  have := congrFun (congrFun h0 (fun v => c3 (((0 : Fin 3) : ℕ) + a v))) (fun _ => 0)
  rw [weyl_mul_Z_apply, Matrix.zero_apply] at this
  exact mul_ne_zero (weyl_apply_shift a b _) (ph_ne_zero _) this

/-- Commutation with an `X`-type operator. -/
theorem X_comm_iff (a b h : Fin n → ℤ) (c : ℂ) (hc : c ≠ 0) :
    weyl (fun _ : Fin n => 3) h 0 * (c • weyl (fun _ : Fin n => 3) a b) =
        (c • weyl (fun _ : Fin n => 3) a b) * weyl (fun _ : Fin n => 3) h 0 ↔
      (3 : ℤ) ∣ ∑ v, b v * h v := by
  rw [Matrix.mul_smul, Matrix.smul_mul, weyl_X_comm, smul_smul]
  rw [← ph_eq_one_iff]
  constructor
  · intro heq
    by_contra hne
    have h2 : (c * ph (∑ v, b v * h v) - c) • (weyl (fun _ : Fin n => 3) h 0 *
        weyl (fun _ : Fin n => 3) a b) = 0 := by
      rw [sub_smul, ← heq, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · apply hne
      have : c * (ph (∑ v, b v * h v) - 1) = 0 := by rw [mul_sub, mul_one]; exact h3
      rcases mul_eq_zero.mp this with h4 | h4
      · exact absurd h4 hc
      · exact sub_eq_zero.mp h4
    · exact X_mul_weyl_ne_zero a b h h3
  · intro h1
    rw [h1, mul_one]

/-- Commutation with a `Z`-type operator. -/
theorem Z_comm_iff (a b k : Fin n → ℤ) (c : ℂ) (hc : c ≠ 0) :
    weyl (fun _ : Fin n => 3) 0 k * (c • weyl (fun _ : Fin n => 3) a b) =
        (c • weyl (fun _ : Fin n => 3) a b) * weyl (fun _ : Fin n => 3) 0 k ↔
      (3 : ℤ) ∣ ∑ v, k v * a v := by
  rw [Matrix.mul_smul, Matrix.smul_mul, weyl_Z_comm, smul_smul]
  rw [← ph_eq_one_iff]
  constructor
  · intro heq
    by_contra hne
    have h2 : (c * ph (∑ v, k v * a v) - c) • (weyl (fun _ : Fin n => 3) a b *
        weyl (fun _ : Fin n => 3) 0 k) = 0 := by
      rw [sub_smul, heq, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · apply hne
      have : c * (ph (∑ v, k v * a v) - 1) = 0 := by rw [mul_sub, mul_one]; exact h3
      rcases mul_eq_zero.mp this with h4 | h4
      · exact absurd h4 hc
      · exact sub_eq_zero.mp h4
    · exact weyl_mul_Z_ne_zero a b k h3
  · intro h1
    rw [h1, mul_one]

end Weyl

section Path

variable {n : ℕ}

theorem ph_conj (k : ℤ) : star (ph k) = ph (-k) := by
  unfold ph
  rw [show star (Complex.exp (2 * Real.pi * Complex.I * k / 3)) =
    (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * k / 3)) from rfl, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  push_cast
  ring

theorem zmod_eq_iff (k l : ℤ) : (k : ZMod 3) = (l : ZMod 3) ↔ k ≡ l [ZMOD 3] :=
  ZMod.intCast_eq_intCast_iff' k l 3 |>.trans (by unfold Int.ModEq; rfl)

/-- Entries of `W(a,b) W(a',b')†`. -/
theorem weyl_mul_conj_apply (a b a' b' : Fin n → ℤ) (x y : Fin n → Fin 3) :
    (weyl (fun _ : Fin n => 3) a b * (weyl (fun _ : Fin n => 3) a' b')ᴴ) x y =
      weyl (fun _ : Fin n => 3) a b x (fun v => c3 ((y v : ℕ) - a' v)) *
        star (ph (∑ v, b' v * (((c3 ((y v : ℕ) - a' v)) : ℕ) : ℤ))) := by
  set z2 : Fin n → Fin 3 := fun v => c3 ((y v : ℕ) - a' v) with hz2
  have hz2m : ∀ v, ((z2 v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) - a' v [ZMOD 3] := fun v => c3_modEq _
  rw [Matrix.mul_apply, Finset.sum_eq_single z2]
  · rw [Matrix.conjTranspose_apply, weyl_apply a' b' y z2, if_pos]
    intro v
    have := Int.ModEq.add_right (a' v) (hz2m v).symm
    calc ((y v : ℕ) : ℤ) = ((y v : ℕ) : ℤ) - a' v + a' v := by ring
      _ ≡ ((z2 v : ℕ) : ℤ) + a' v [ZMOD 3] := this
  · intro z _ hz
    rw [Matrix.conjTranspose_apply, weyl_apply a' b' y z, if_neg, star_zero, mul_zero]
    intro hyz
    apply hz
    funext v
    apply c3_unique
    have := Int.ModEq.sub_right (a' v) (hyz v)
    calc ((z v : ℕ) : ℤ) = ((z v : ℕ) : ℤ) + a' v - a' v := by ring
      _ ≡ ((y v : ℕ) : ℤ) - a' v [ZMOD 3] := this.symm
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem supported_zero {M : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ} {R : Finset (Fin n)}
    (h : SupportedOn (d := fun _ : Fin n => 3) M R) (x y : Fin n → Fin 3) (v : Fin n)
    (hv : v ∉ R) (hxy : x v ≠ y v) : M x y = 0 := by
  obtain ⟨A, rfl⟩ := h
  simp only [embedOp, Matrix.of_apply]
  rw [if_neg]
  intro hc
  exact hxy (hc v hv)

theorem supported_eq {M : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ} {R : Finset (Fin n)}
    (h : SupportedOn (d := fun _ : Fin n => 3) M R) (x y x' y' : Fin n → Fin 3)
    (hx : ∀ w ∈ R, x w = x' w) (hy : ∀ w ∈ R, y w = y' w)
    (h1 : ∀ w, w ∉ R → x w = y w) (h2 : ∀ w, w ∉ R → x' w = y' w) : M x y = M x' y' := by
  obtain ⟨A, rfl⟩ := h
  simp only [embedOp, Matrix.of_apply]
  rw [if_pos h1, if_pos h2]
  congr 1
  · funext ⟨w, hw⟩; exact hx w hw
  · funext ⟨w, hw⟩; exact hy w hw

/-- A one-site step of a path moves the `X`- and `Z`-parts in at most its support. -/
theorem step_support (a b a' b' : Fin n → ℤ) (c c' : ℂ) (hc : c ≠ 0) (hc' : c' ≠ 0) (v : Fin n)
    (hv : v ∉ opSupport (d := fun _ : Fin n => 3)
      ((c • weyl (fun _ : Fin n => 3) a b) * (c' • weyl (fun _ : Fin n => 3) a' b')ᴴ)) :
    (a v : ZMod 3) = (a' v : ZMod 3) ∧ (b v : ZMod 3) = (b' v : ZMod 3) := by
  classical
  set M := (c • weyl (fun _ : Fin n => 3) a b) * (c' • weyl (fun _ : Fin n => 3) a' b')ᴴ with hM
  have hsupp : SupportedOn (d := fun _ : Fin n => 3) M (Finset.univ.erase v) := by
    by_contra hns
    apply hv
    simp only [opSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hns
  have hvR : v ∉ Finset.univ.erase v := Finset.notMem_erase v _
  have hMe : ∀ x y, M x y = c * star c' * (weyl (fun _ : Fin n => 3) a b * (weyl (fun _ : Fin n => 3) a' b')ᴴ) x y := by
    intro x y
    rw [hM, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.smul_apply, smul_eq_mul]
  -- the `X`-part
  have ha : (a v : ZMod 3) = (a' v : ZMod 3) := by
    by_contra hne
    set y : Fin n → Fin 3 := fun _ => 0 with hy
    set z2 : Fin n → Fin 3 := fun w => c3 ((y w : ℕ) - a' w) with hz2
    set x : Fin n → Fin 3 := fun w => c3 ((z2 w : ℕ) + a w) with hx
    have hxv : x v ≠ y v := by
      intro heq
      apply hne
      rw [zmod_eq_iff]
      have h1 : ((x v : ℕ) : ℤ) ≡ ((z2 v : ℕ) : ℤ) + a v [ZMOD 3] := c3_modEq _
      have h2 : ((z2 v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) - a' v [ZMOD 3] := c3_modEq _
      rw [heq] at h1
      have h3 := h1.trans (Int.ModEq.add_right _ h2)
      simp only [hy, Fin.val_zero, Nat.cast_zero, zero_sub] at h3
      have := Int.ModEq.add_right (a' v) h3
      calc a v = -a' v + a v + a' v := by ring
        _ ≡ 0 + a' v [ZMOD 3] := this.symm
        _ = a' v := by ring
    have h0 := supported_zero hsupp x y v hvR hxv
    rw [hMe, weyl_mul_conj_apply] at h0
    have hW : weyl (fun _ : Fin n => 3) a b x z2 ≠ 0 := weyl_apply_shift a b z2
    have hs : star c' ≠ 0 := star_ne_zero.mpr hc'
    exact mul_ne_zero (mul_ne_zero hc hs) (mul_ne_zero hW (star_ne_zero.mpr (ph_ne_zero _))) h0
  refine ⟨ha, ?_⟩
  by_contra hne
  have hav : a v ≡ a' v [ZMOD 3] := (zmod_eq_iff _ _).mp ha
  set y1 : Fin n → Fin 3 := fun _ => 0 with hy1
  set y2 : Fin n → Fin 3 := Function.update y1 v 1 with hy2
  set z1 : Fin n → Fin 3 := fun w => c3 ((y1 w : ℕ) - a' w) with hz1
  set z2 : Fin n → Fin 3 := fun w => c3 ((y2 w : ℕ) - a' w) with hz2
  set x1 : Fin n → Fin 3 := fun w => c3 ((z1 w : ℕ) + a w) with hx1
  set x2 : Fin n → Fin 3 := fun w => c3 ((z2 w : ℕ) + a w) with hx2
  have hzw : ∀ w, w ≠ v → z1 w = z2 w := by
    intro w hw
    simp only [hz1, hz2, hy2, Function.update_of_ne hw]
  have hxw : ∀ w, w ≠ v → x1 w = x2 w := by
    intro w hw
    simp only [hx1, hx2, hzw w hw]
  have hx1v : x1 v = y1 v := by
    apply fin3_eq_of_modEq
    have h1 : ((x1 v : ℕ) : ℤ) ≡ ((z1 v : ℕ) : ℤ) + a v [ZMOD 3] := c3_modEq _
    have h2 : ((z1 v : ℕ) : ℤ) ≡ ((y1 v : ℕ) : ℤ) - a' v [ZMOD 3] := c3_modEq _
    have := h1.trans (Int.ModEq.add_right _ h2) |>.trans (Int.ModEq.add_left _ hav)
    calc ((x1 v : ℕ) : ℤ) ≡ ((y1 v : ℕ) : ℤ) - a' v + a' v [ZMOD 3] := this
      _ = ((y1 v : ℕ) : ℤ) := by ring
  have hx2v : x2 v = y2 v := by
    apply fin3_eq_of_modEq
    have h1 : ((x2 v : ℕ) : ℤ) ≡ ((z2 v : ℕ) : ℤ) + a v [ZMOD 3] := c3_modEq _
    have h2 : ((z2 v : ℕ) : ℤ) ≡ ((y2 v : ℕ) : ℤ) - a' v [ZMOD 3] := c3_modEq _
    have := h1.trans (Int.ModEq.add_right _ h2) |>.trans (Int.ModEq.add_left _ hav)
    calc ((x2 v : ℕ) : ℤ) ≡ ((y2 v : ℕ) : ℤ) - a' v + a' v [ZMOD 3] := this
      _ = ((y2 v : ℕ) : ℤ) := by ring
  have heq := supported_eq hsupp x1 y1 x2 y2
    (fun w hw => hxw w (Finset.ne_of_mem_erase hw))
    (fun w hw => by simp only [hy2, Function.update_of_ne (Finset.ne_of_mem_erase hw)])
    (fun w hw => by
      have : w = v := by by_contra h; exact hw (Finset.mem_erase.mpr ⟨h, Finset.mem_univ w⟩)
      subst this; exact hx1v)
    (fun w hw => by
      have : w = v := by by_contra h; exact hw (Finset.mem_erase.mpr ⟨h, Finset.mem_univ w⟩)
      subst this; exact hx2v)
  rw [hMe, hMe, weyl_mul_conj_apply, weyl_mul_conj_apply] at heq
  -- both Weyl entries are pure phases
  have hW1 : weyl (fun _ : Fin n => 3) a b x1 z1 = ph (∑ w, b w * ((z1 w : ℕ) : ℤ)) := by
    rw [weyl_apply, if_pos (fun w => c3_modEq _)]
  have hW2 : weyl (fun _ : Fin n => 3) a b x2 z2 = ph (∑ w, b w * ((z2 w : ℕ) : ℤ)) := by
    rw [weyl_apply, if_pos (fun w => c3_modEq _)]
  rw [show (fun w => c3 (((y1 w : ℕ) : ℤ) - a' w)) = z1 from rfl,
    show (fun w => c3 (((y2 w : ℕ) : ℤ) - a' w)) = z2 from rfl, hW1, hW2, ph_conj, ph_conj] at heq
  -- the sums differ by the `v`-term
  have hz2v : ((z2 v : ℕ) : ℤ) ≡ ((z1 v : ℕ) : ℤ) + 1 [ZMOD 3] := by
    have h1 : ((z2 v : ℕ) : ℤ) ≡ ((y2 v : ℕ) : ℤ) - a' v [ZMOD 3] := c3_modEq _
    have h2 : ((z1 v : ℕ) : ℤ) ≡ ((y1 v : ℕ) : ℤ) - a' v [ZMOD 3] := c3_modEq _
    have hy2v : y2 v = 1 := by simp [hy2]
    have hy1v : y1 v = 0 := rfl
    rw [hy2v] at h1
    rw [hy1v] at h2
    have := Int.ModEq.add_right 1 h2.symm
    calc ((z2 v : ℕ) : ℤ) ≡ (((1 : Fin 3) : ℕ) : ℤ) - a' v [ZMOD 3] := h1
      _ = (((0 : Fin 3) : ℕ) : ℤ) - a' v + 1 := by simp; ring
      _ ≡ ((z1 v : ℕ) : ℤ) + 1 [ZMOD 3] := this
  have hsum : ∀ β : Fin n → ℤ, ∑ w, β w * ((z2 w : ℕ) : ℤ) ≡ ∑ w, β w * ((z1 w : ℕ) : ℤ) + β v [ZMOD 3] := by
    intro β
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have he : ∑ w ∈ Finset.univ.erase v, β w * ((z2 w : ℕ) : ℤ) =
        ∑ w ∈ Finset.univ.erase v, β w * ((z1 w : ℕ) : ℤ) :=
      Finset.sum_congr rfl (fun w hw => by rw [hzw w (Finset.ne_of_mem_erase hw)])
    rw [he]
    have := Int.ModEq.mul_left (β v) hz2v
    calc β v * ((z2 v : ℕ) : ℤ) + ∑ w ∈ Finset.univ.erase v, β w * ((z1 w : ℕ) : ℤ) ≡
        β v * (((z1 v : ℕ) : ℤ) + 1) + ∑ w ∈ Finset.univ.erase v, β w * ((z1 w : ℕ) : ℤ) [ZMOD 3] :=
          Int.ModEq.add_right _ this
      _ = _ := by ring
  rw [ph_modEq (hsum b), ph_modEq (Int.ModEq.neg (hsum b'))] at heq
  rw [show -(∑ w, b' w * ((z1 w : ℕ) : ℤ) + b' v) = -(∑ w, b' w * ((z1 w : ℕ) : ℤ)) + -b' v by ring,
    ph_add, ph_add] at heq
  have hne0 : c * star c' * ph (∑ w, b w * ((z1 w : ℕ) : ℤ)) * ph (-∑ w, b' w * ((z1 w : ℕ) : ℤ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hc (star_ne_zero.mpr hc')) (ph_ne_zero _)) (ph_ne_zero _)
  have h1 : ph (b v) * ph (-b' v) = 1 := by
    have : c * star c' * ph (∑ w, b w * ((z1 w : ℕ) : ℤ)) * ph (-∑ w, b' w * ((z1 w : ℕ) : ℤ)) * 1 =
        c * star c' * ph (∑ w, b w * ((z1 w : ℕ) : ℤ)) * ph (-∑ w, b' w * ((z1 w : ℕ) : ℤ)) *
          (ph (b v) * ph (-b' v)) := by
      rw [mul_one]
      linear_combination heq
    exact (mul_left_cancel₀ hne0 this).symm
  rw [← ph_add, ph_eq_one_iff] at h1
  apply hne
  rw [zmod_eq_iff]
  obtain ⟨m, hm⟩ := h1
  exact (Int.modEq_iff_dvd.mpr ⟨-m, by linarith⟩)

end Path

section Prod

variable {n : ℕ}

/-- `W(a,b) W(a',b') = ω^{b·a'} W(a+a', b+b')`. -/
theorem weyl_mul_weyl (a b a' b' : Fin n → ℤ) :
    weyl (fun _ : Fin n => 3) a b * weyl (fun _ : Fin n => 3) a' b' =
      ph (∑ v, b v * a' v) • weyl (fun _ : Fin n => 3) (a + a') (b + b') := by
  ext x y
  set z1 : Fin n → Fin 3 := fun v => c3 ((y v : ℕ) + a' v) with hz1
  have hz1m : ∀ v, ((z1 v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + a' v [ZMOD 3] := fun v => c3_modEq _
  rw [Matrix.mul_apply, Finset.sum_eq_single z1, Matrix.smul_apply, smul_eq_mul]
  · rw [weyl_apply a' b' z1 y, if_pos hz1m, weyl_apply, weyl_apply]
    have hiff : (∀ v, ((x v : ℕ) : ℤ) ≡ ((z1 v : ℕ) : ℤ) + a v [ZMOD 3]) ↔
        (∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + (a + a') v [ZMOD 3]) := by
      constructor
      · intro hx v
        have := (hx v).trans (Int.ModEq.add_right _ (hz1m v))
        calc ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + a' v + a v [ZMOD 3] := this
          _ = ((y v : ℕ) : ℤ) + (a + a') v := by simp only [Pi.add_apply]; ring
      · intro hx v
        have := (hx v).trans (by
          show ((y v : ℕ) : ℤ) + (a + a') v ≡ ((y v : ℕ) : ℤ) + a' v + a v [ZMOD 3]
          simp only [Pi.add_apply]; ring_nf; rfl)
        exact this.trans (Int.ModEq.add_right _ (hz1m v).symm)
    by_cases hc : ∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + (a + a') v [ZMOD 3]
    · rw [if_pos (hiff.mpr hc), if_pos hc, ← ph_add, ← ph_add]
      apply ph_modEq
      have h1 : ∑ v, b v * ((z1 v : ℕ) : ℤ) ≡ ∑ v, b v * (((y v : ℕ) : ℤ) + a' v) [ZMOD 3] :=
        Int.ModEq.sum (fun v _ => Int.ModEq.mul_left _ (hz1m v))
      have h2 : ∑ v, b v * (((y v : ℕ) : ℤ) + a' v) + ∑ v, b' v * ((y v : ℕ) : ℤ) =
          ∑ v, b v * a' v + ∑ v, (b + b') v * ((y v : ℕ) : ℤ) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        simp only [Pi.add_apply]
        ring
      rw [← h2]
      exact Int.ModEq.add_right _ h1
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
      simp
  · intro z _ hz
    rw [weyl_apply a' b' z y, if_neg, mul_zero]
    intro hzy
    exact hz (funext fun v => c3_unique (hzy v))
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem ph_mul_neg (k : ℤ) : ph k * ph (-k) = 1 := by
  rw [← ph_add, add_neg_cancel, ph_zero]

/-- Weyl operators are unitary. -/
theorem weyl_unitary (a b : Fin n → ℤ) :
    weyl (fun _ : Fin n => 3) a b * (weyl (fun _ : Fin n => 3) a b)ᴴ = 1 := by
  ext x y
  rw [weyl_mul_conj_apply, weyl_apply, Matrix.one_apply]
  set z2 : Fin n → Fin 3 := fun v => c3 ((y v : ℕ) - a v) with hz2
  have hz2m : ∀ v, ((z2 v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) - a v [ZMOD 3] := fun v => c3_modEq _
  have hiff : (∀ v, ((x v : ℕ) : ℤ) ≡ ((z2 v : ℕ) : ℤ) + a v [ZMOD 3]) ↔ x = y := by
    constructor
    · intro hx
      funext v
      apply fin3_eq_of_modEq
      have := (hx v).trans (Int.ModEq.add_right _ (hz2m v))
      calc ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) - a v + a v [ZMOD 3] := this
        _ = ((y v : ℕ) : ℤ) := by ring
    · intro hxy v
      subst hxy
      have := Int.ModEq.add_right (a v) (hz2m v).symm
      calc ((x v : ℕ) : ℤ) = ((x v : ℕ) : ℤ) - a v + a v := by ring
        _ ≡ ((z2 v : ℕ) : ℤ) + a v [ZMOD 3] := this
  by_cases hxy : x = y
  · rw [if_pos (hiff.mpr hxy), if_pos hxy, ph_conj, ph_mul_neg]
  · rw [if_neg (fun h => hxy (hiff.mp h)), if_neg hxy, zero_mul]

/-- The commutation phase of two Weyl operators. -/
theorem weyl_comm (a b a' b' : Fin n → ℤ) :
    weyl (fun _ : Fin n => 3) a b * weyl (fun _ : Fin n => 3) a' b' =
      ph (∑ v, b v * a' v - ∑ v, b' v * a v) •
        (weyl (fun _ : Fin n => 3) a' b' * weyl (fun _ : Fin n => 3) a b) := by
  rw [weyl_mul_weyl, weyl_mul_weyl, smul_smul, ← ph_add, add_comm a' a, add_comm b' b]
  congr 2
  ring

end Prod


section Extra

variable {n : ℕ}

theorem weyl_ne_zero (a b : Fin n → ℤ) : weyl (fun _ : Fin n => 3) a b ≠ 0 := by
  intro h
  have := congrFun (congrFun h (fun v => c3 ((((0 : Fin 3) : ℕ) : ℤ) + a v))) (fun _ => 0)
  exact weyl_apply_shift a b _ this

theorem weyl_zero_zero : weyl (fun _ : Fin n => 3) 0 0 = 1 := by
  ext x y
  rw [weyl_apply, Matrix.one_apply]
  simp only [Pi.zero_apply, add_zero, zero_mul, Finset.sum_const_zero, ph_zero]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro hc
    exact h (funext fun v => fin3_eq_of_modEq (hc v))

/-- Outside its support, a generalized Pauli has trivial exponents. -/
theorem exps_zero_off_support (a b : Fin n → ℤ) (c : ℂ) (hc : c ≠ 0) (v : Fin n)
    (hv : v ∉ opSupport (d := fun _ : Fin n => 3) (c • weyl (fun _ : Fin n => 3) a b)) :
    (a v : ZMod 3) = 0 ∧ (b v : ZMod 3) = 0 := by
  have h := step_support a b 0 0 c 1 hc one_ne_zero v (by
    rw [weyl_zero_zero, one_smul, Matrix.conjTranspose_one, Matrix.mul_one]
    exact hv)
  simpa using h

/-- A constructor for supports. -/
theorem supported_of (M : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) (R : Finset (Fin n))
    (h1 : ∀ x y, (∃ u, u ∉ R ∧ x u ≠ y u) → M x y = 0)
    (h2 : ∀ x y x' y', (∀ u ∈ R, x u = x' u) → (∀ u ∈ R, y u = y' u) →
      (∀ u, u ∉ R → x u = y u) → (∀ u, u ∉ R → x' u = y' u) → M x y = M x' y') :
    SupportedOn (d := fun _ : Fin n => 3) M R := by
  let ext : (∀ u : R, Fin ((fun _ : Fin n => 3) u)) → Fin n → Fin 3 :=
    fun a u => if h : u ∈ R then a ⟨u, h⟩ else 0
  refine ⟨fun a b => M (ext a) (ext b), ?_⟩
  ext x y
  simp only [embedOp, Matrix.of_apply]
  split_ifs with h
  · apply h2
    · intro u hu; simp [ext, hu]
    · intro u hu; simp [ext, hu]
    · exact h
    · intro u hu; simp [ext, hu]
  · push_neg at h
    obtain ⟨u, hu, hne⟩ := h
    exact h1 x y ⟨u, hu, hne⟩

theorem weyl_congr {a a' b b' : Fin n → ℤ} (ha : ∀ v, a v ≡ a' v [ZMOD 3])
    (hb : ∀ v, b v ≡ b' v [ZMOD 3]) :
    weyl (fun _ : Fin n => 3) a b = weyl (fun _ : Fin n => 3) a' b' := by
  ext x y
  rw [weyl_apply, weyl_apply]
  have hiff : (∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + a v [ZMOD 3]) ↔
      (∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + a' v [ZMOD 3]) :=
    ⟨fun h v => (h v).trans (Int.ModEq.add_left _ (ha v)),
     fun h v => (h v).trans (Int.ModEq.add_left _ (ha v).symm)⟩
  by_cases hc : ∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + a v [ZMOD 3]
  · rw [if_pos hc, if_pos (hiff.mp hc)]
    apply ph_modEq
    exact Int.ModEq.sum (fun v _ => Int.ModEq.mul_right _ (hb v))
  · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]

end Extra

section Emb

variable {n : ℕ}

/-- Decoding on a set of sites. -/
def decU (U : Finset (Fin n)) (x : Fin n × Fin 2 → Fin 2) : Fin n → Fin 3 :=
  fun v => if v ∈ U then dec (x (v, 0), x (v, 1)) else 0

open scoped Classical in
/-- The embedding `J_U M J_U† ⊗ I`. -/
noncomputable def emb (U : Finset (Fin n)) (M : QtOp n) : PairOp n :=
  Matrix.of fun x y =>
    if (∀ v, v ∉ U → x (v, 0) = y (v, 0) ∧ x (v, 1) = y (v, 1)) ∧
        (∀ v ∈ U, ¬ IsIllegal x v ∧ ¬ IsIllegal y v) then
      M (decU U x) (decU U y)
    else 0

theorem embedTerm_eq (h : QtOp n) :
    embedTerm h = emb (opSupport (d := fun _ : Fin n => 3) h) h := by
  classical
  ext x y
  simp only [embedTerm, emb, Matrix.of_apply]
  rfl

theorem dec_enc (a : Fin 3) : dec (enc a) = a := by
  fin_cases a <;> rfl

theorem enc_dec {p : Fin 2 × Fin 2} (hp : ¬ (p.1 = 1 ∧ p.2 = 1)) : enc (dec p) = p := by
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;> simp_all [enc, dec]

theorem enc_legal (a : Fin 3) : ¬ ((enc a).1 = 1 ∧ (enc a).2 = 1) := by
  fin_cases a <;> simp [enc]

theorem enc_dec' {x : Fin n × Fin 2 → Fin 2} {v : Fin n} (hx : ¬ IsIllegal x v) :
    enc (dec (x (v, 0), x (v, 1))) = (x (v, 0), x (v, 1)) :=
  enc_dec (p := (x (v, 0), x (v, 1))) hx

theorem pair_eq_of_dec {x z : Fin n × Fin 2 → Fin 2} {v : Fin n} (hx : ¬ IsIllegal x v)
    (hz : ¬ IsIllegal z v) (h : dec (x (v, 0), x (v, 1)) = dec (z (v, 0), z (v, 1))) :
    x (v, 0) = z (v, 0) ∧ x (v, 1) = z (v, 1) := by
  have h1 := enc_dec' hx
  have h2 := enc_dec' hz
  rw [h] at h1
  rw [h1] at h2
  exact Prod.ext_iff.mp h2

theorem pair_ext {x z : Fin n × Fin 2 → Fin 2} (h : ∀ v, x (v, 0) = z (v, 0) ∧ x (v, 1) = z (v, 1)) :
    x = z := by
  funext ⟨v, b⟩
  fin_cases b
  · exact (h v).1
  · exact (h v).2

/-- The admissibility condition of `emb`. -/
def EmbCond (U : Finset (Fin n)) (x y : Fin n × Fin 2 → Fin 2) : Prop :=
  (∀ v, v ∉ U → x (v, 0) = y (v, 0) ∧ x (v, 1) = y (v, 1)) ∧
    (∀ v ∈ U, ¬ IsIllegal x v ∧ ¬ IsIllegal y v)

theorem emb_of_cond {U : Finset (Fin n)} {M : QtOp n} {x y : Fin n × Fin 2 → Fin 2}
    (h : EmbCond U x y) : emb U M x y = M (decU U x) (decU U y) := by
  classical
  simp only [emb, Matrix.of_apply]
  exact if_pos h

theorem emb_of_not {U : Finset (Fin n)} {M : QtOp n} {x y : Fin n × Fin 2 → Fin 2}
    (h : ¬ EmbCond U x y) : emb U M x y = 0 := by
  classical
  simp only [emb, Matrix.of_apply]
  exact if_neg h

theorem cond_of_emb_ne {U : Finset (Fin n)} {M : QtOp n} {x y : Fin n × Fin 2 → Fin 2}
    (h : emb U M x y ≠ 0) : EmbCond U x y := by
  by_contra hc
  exact h (emb_of_not hc)

theorem supp_val_eq {R U : Finset (Fin n)} (hRU : R ⊆ U) {M : QtOp n}
    (hM : SupportedOn (d := fun _ : Fin n => 3) M R) (x z : Fin n × Fin 2 → Fin 2)
    (hxz : ∀ v, v ∉ R → x (v, 0) = z (v, 0) ∧ x (v, 1) = z (v, 1)) :
    M (decU R x) (decU R z) = M (decU U x) (decU U z) := by
  classical
  apply supported_eq hM
  · intro u hu; simp [decU, hu, hRU hu]
  · intro u hu; simp [decU, hu, hRU hu]
  · intro u hu; simp [decU, hu]
  · intro u hu
    by_cases huU : u ∈ U
    · simp only [decU, if_pos huU]
      rw [(hxz u hu).1, (hxz u hu).2]
    · simp [decU, huU]

/-- Products of embedded operators. -/
theorem emb_mul (R₁ R₂ : Finset (Fin n)) (M₁ M₂ : QtOp n)
    (h₁ : SupportedOn (d := fun _ : Fin n => 3) M₁ R₁)
    (h₂ : SupportedOn (d := fun _ : Fin n => 3) M₂ R₂) :
    emb R₁ M₁ * emb R₂ M₂ = emb (R₁ ∪ R₂) (M₁ * M₂) := by
  classical
  ext x y
  set U := R₁ ∪ R₂ with hU
  have hR1 : R₁ ⊆ U := Finset.subset_union_left
  have hR2 : R₂ ⊆ U := Finset.subset_union_right
  rw [Matrix.mul_apply]
  by_cases hout : EmbCond U x y
  · rw [emb_of_cond hout, Matrix.mul_apply]
    obtain ⟨hxy, hleg⟩ := hout
    apply Finset.sum_bij_ne_zero (fun z _ _ => decU U z)
    · intro z _ _; exact Finset.mem_univ _
    · -- injectivity
      intro z₁ _ hz₁ z₂ _ hz₂ heq
      have c₁ := cond_of_emb_ne (left_ne_zero_of_mul hz₁)
      have d₁ := cond_of_emb_ne (right_ne_zero_of_mul hz₁)
      have c₂ := cond_of_emb_ne (left_ne_zero_of_mul hz₂)
      have d₂ := cond_of_emb_ne (right_ne_zero_of_mul hz₂)
      apply pair_ext
      intro v
      by_cases hv1 : v ∈ R₁
      · have := congrFun heq v
        simp only [decU, hR1 hv1, if_true] at this
        exact pair_eq_of_dec (c₁.2 v hv1).2 (c₂.2 v hv1).2 this
      · by_cases hv2 : v ∈ R₂
        · have := congrFun heq v
          simp only [decU, hR2 hv2, if_true] at this
          exact pair_eq_of_dec (d₁.2 v hv2).1 (d₂.2 v hv2).1 this
        · have e1 := c₁.1 v hv1
          have e2 := c₂.1 v hv1
          exact ⟨e1.1.symm.trans e2.1, e1.2.symm.trans e2.2⟩
    · -- surjectivity
      intro Z _ hZ
      have hZ1 : M₁ (decU U x) Z ≠ 0 := left_ne_zero_of_mul hZ
      have hZ2 : M₂ Z (decU U y) ≠ 0 := right_ne_zero_of_mul hZ
      have hZx : ∀ v, v ∉ R₁ → Z v = decU U x v := by
        intro v hv
        by_contra hne
        exact hZ1 (supported_zero h₁ _ _ v hv (Ne.symm hne))
      have hZy : ∀ v, v ∉ R₂ → Z v = decU U y v := by
        intro v hv
        by_contra hne
        exact hZ2 (supported_zero h₂ _ _ v hv hne)
      set z : Fin n × Fin 2 → Fin 2 := fun p =>
        if p.1 ∈ U then (if p.2 = 0 then (enc (Z p.1)).1 else (enc (Z p.1)).2) else x p with hz
      have hzU : ∀ v ∈ U, (z (v, 0), z (v, 1)) = enc (Z v) := by
        intro v hv
        simp [hz, hv]
      have hzlegal : ∀ v ∈ U, ¬ IsIllegal z v := by
        intro v hv hill
        apply enc_legal (Z v)
        rw [← hzU v hv]
        exact hill
      have hdz : decU U z = Z := by
        funext v
        by_cases hv : v ∈ U
        · simp only [decU, if_pos hv]
          rw [hzU v hv, dec_enc]
        · simp only [decU, if_neg hv]
          have hv1 : v ∉ R₁ := fun h => hv (hR1 h)
          rw [hZx v hv1]
          simp [decU, hv]
      have hzx : ∀ v, v ∉ R₁ → x (v, 0) = z (v, 0) ∧ x (v, 1) = z (v, 1) := by
        intro v hv1
        by_cases hv : v ∈ U
        · have h1 := hzU v hv
          rw [hZx v hv1] at h1
          simp only [decU, if_pos hv] at h1
          rw [enc_dec' (hleg v hv).1] at h1
          exact ⟨(Prod.ext_iff.mp h1).1.symm, (Prod.ext_iff.mp h1).2.symm⟩
        · simp [hz, hv]
      have hzy : ∀ v, v ∉ R₂ → z (v, 0) = y (v, 0) ∧ z (v, 1) = y (v, 1) := by
        intro v hv2
        by_cases hv : v ∈ U
        · have h1 := hzU v hv
          rw [hZy v hv2] at h1
          simp only [decU, if_pos hv] at h1
          rw [enc_dec' (hleg v hv).2] at h1
          exact Prod.ext_iff.mp h1
        · have := hxy v hv
          simp only [hz, if_neg hv]
          exact this
      have hc1 : EmbCond R₁ x z :=
        ⟨hzx, fun v hv => ⟨(hleg v (hR1 hv)).1, hzlegal v (hR1 hv)⟩⟩
      have hc2 : EmbCond R₂ z y :=
        ⟨hzy, fun v hv => ⟨hzlegal v (hR2 hv), (hleg v (hR2 hv)).2⟩⟩
      refine ⟨z, Finset.mem_univ _, ?_, hdz⟩
      rw [emb_of_cond hc1, emb_of_cond hc2, supp_val_eq hR1 h₁ x z hzx,
        supp_val_eq hR2 h₂ z y hzy, hdz]
      exact hZ
    · -- values agree
      intro z _ hz0
      have c₁ := cond_of_emb_ne (left_ne_zero_of_mul hz0)
      have d₁ := cond_of_emb_ne (right_ne_zero_of_mul hz0)
      rw [emb_of_cond c₁, emb_of_cond d₁, supp_val_eq hR1 h₁ x z c₁.1, supp_val_eq hR2 h₂ z y d₁.1]
  · rw [emb_of_not hout]
    apply Finset.sum_eq_zero
    intro z _
    by_contra hne
    have c₁ := cond_of_emb_ne (left_ne_zero_of_mul hne)
    have d₁ := cond_of_emb_ne (right_ne_zero_of_mul hne)
    apply hout
    constructor
    · intro v hv
      have hv1 : v ∉ R₁ := fun h => hv (hR1 h)
      have hv2 : v ∉ R₂ := fun h => hv (hR2 h)
      exact ⟨(c₁.1 v hv1).1.trans (d₁.1 v hv2).1, (c₁.1 v hv1).2.trans (d₁.1 v hv2).2⟩
    · intro v hv
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · refine ⟨(c₁.2 v hv1).1, ?_⟩
        by_cases hv2 : v ∈ R₂
        · exact (d₁.2 v hv2).2
        · intro hill
          apply (c₁.2 v hv1).2
          unfold IsIllegal at hill ⊢
          rw [(d₁.1 v hv2).1, (d₁.1 v hv2).2]
          exact hill
      · refine ⟨?_, (d₁.2 v hv2).2⟩
        by_cases hv1 : v ∈ R₁
        · exact (c₁.2 v hv1).1
        · intro hill
          apply (d₁.2 v hv2).1
          unfold IsIllegal at hill ⊢
          rw [← (c₁.1 v hv1).1, ← (c₁.1 v hv1).2]
          exact hill

end Emb

section LocGen

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- An elementwise form of "supported within `R`". -/
def Loc (O : Matrix (V → Fin q) (V → Fin q) ℂ) (R : Finset V) : Prop :=
  (∀ x y : V → Fin q, (∃ v, v ∉ R ∧ x v ≠ y v) → O x y = 0) ∧
  (∀ x y x' y' : V → Fin q, (∀ v ∈ R, x v = x' v) → (∀ v ∈ R, y v = y' v) →
     (∀ v, v ∉ R → x v = y v) → (∀ v, v ∉ R → x' v = y' v) → O x y = O x' y')

theorem supp_iff (O : Matrix (V → Fin q) (V → Fin q) ℂ) (R : Finset V) :
    SupportedOn (d := fun _ : V => q) O R ↔ Loc O R := by
  constructor
  · rintro ⟨A, rfl⟩
    constructor
    · rintro x y ⟨v, hv, hne⟩
      simp only [embedOp, Matrix.of_apply]
      rw [if_neg]
      intro h
      exact hne (h v hv)
    · intro x y x' y' hx hy h1 h2
      simp only [embedOp, Matrix.of_apply]
      rw [if_pos h1, if_pos h2]
      congr 1
      · funext ⟨v, hv⟩; exact hx v hv
      · funext ⟨v, hv⟩; exact hy v hv
  · rintro ⟨h1, h2⟩
    let ext : (∀ v : R, Fin ((fun _ : V => q) v)) → V → Fin q :=
      fun a v => if h : v ∈ R then a ⟨v, h⟩ else 0
    refine ⟨fun a b => O (ext a) (ext b), ?_⟩
    ext x y
    simp only [embedOp, Matrix.of_apply]
    split_ifs with h
    · apply h2
      · intro v hv; simp [ext, hv]
      · intro v hv; simp [ext, hv]
      · exact h
      · intro v hv; simp [ext, hv]
    · push_neg at h
      obtain ⟨v, hv, hne⟩ := h
      exact h1 x y ⟨v, hv, hne⟩

theorem loc_univ (O : Matrix (V → Fin q) (V → Fin q) ℂ) : Loc O Finset.univ := by
  constructor
  · rintro x y ⟨v, hv, _⟩
    exact absurd (Finset.mem_univ v) hv
  · intro x y x' y' hx hy _ _
    have e1 : x = x' := funext fun v => hx v (Finset.mem_univ v)
    have e2 : y = y' := funext fun v => hy v (Finset.mem_univ v)
    rw [e1, e2]

theorem loc_mono {O : Matrix (V → Fin q) (V → Fin q) ℂ} {R R' : Finset V} (h : Loc O R) (hRR : R ⊆ R') : Loc O R' := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · rintro x y ⟨v, hv, hne⟩
    exact h1 x y ⟨v, fun hvR => hv (hRR hvR), hne⟩
  · intro x y x' y' hx hy hxy hxy'
    by_cases hc : ∃ v, v ∉ R ∧ x v ≠ y v
    · obtain ⟨v, hv, hne⟩ := hc
      have hvR' : v ∈ R' := by
        by_contra hvR'
        exact hne (hxy v hvR')
      rw [h1 x y ⟨v, hv, hne⟩, h1 x' y' ⟨v, hv, by rw [← hx v hvR', ← hy v hvR']; exact hne⟩]
    · push_neg at hc
      apply h2 x y x' y' (fun v hv => hx v (hRR hv)) (fun v hv => hy v (hRR hv)) hc
      intro v hv
      by_cases hvR' : v ∈ R'
      · rw [← hx v hvR', ← hy v hvR']; exact hc v hv
      · exact hxy' v hvR'

theorem loc_inter {O : Matrix (V → Fin q) (V → Fin q) ℂ} {R₁ R₂ : Finset V} (h₁ : Loc O R₁) (h₂ : Loc O R₂) :
    Loc O (R₁ ∩ R₂) := by
  constructor
  · rintro x y ⟨v, hv, hne⟩
    rw [Finset.mem_inter, not_and_or] at hv
    rcases hv with hv | hv
    · exact h₁.1 x y ⟨v, hv, hne⟩
    · exact h₂.1 x y ⟨v, hv, hne⟩
  · intro x y x' y' hx hy hxy hxy'
    -- intermediate pair: agree with `(x, y)` on `R₂`, with `(x', y')` off `R₂`
    let x'' : V → Fin q := fun v => if v ∈ R₂ then x v else x' v
    let y'' : V → Fin q := fun v => if v ∈ R₂ then y v else y' v
    have hxy2 : ∀ v, v ∉ R₂ → x v = y v := fun v hv =>
      hxy v (fun h => hv (Finset.mem_inter.mp h).2)
    have hxy2' : ∀ v, v ∉ R₂ → x' v = y' v := fun v hv =>
      hxy' v (fun h => hv (Finset.mem_inter.mp h).2)
    have hxy1' : ∀ v, v ∉ R₁ → x' v = y' v := fun v hv =>
      hxy' v (fun h => hv (Finset.mem_inter.mp h).1)
    have e1 : O x y = O x'' y'' := by
      apply h₂.2 x y x'' y''
      · intro v hv; simp [x'', hv]
      · intro v hv; simp [y'', hv]
      · exact hxy2
      · intro v hv; simp [x'', y'', hv, hxy2' v hv]
    have e2 : O x'' y'' = O x' y' := by
      apply h₁.2 x'' y'' x' y'
      · intro v hv
        by_cases hv2 : v ∈ R₂
        · simp only [x'', hv2, if_true]; exact hx v (Finset.mem_inter.mpr ⟨hv, hv2⟩)
        · simp [x'', hv2]
      · intro v hv
        by_cases hv2 : v ∈ R₂
        · simp only [y'', hv2, if_true]; exact hy v (Finset.mem_inter.mpr ⟨hv, hv2⟩)
        · simp [y'', hv2]
      · intro v hv
        by_cases hv2 : v ∈ R₂
        · simp only [x'', y'', hv2, if_true]
          exact hxy v (fun h => hv (Finset.mem_inter.mp h).1)
        · simp only [x'', y'', hv2, if_false]; exact hxy2' v hv2
      · exact hxy1'
    rw [e1, e2]

theorem loc_conjTranspose {O : Matrix (V → Fin q) (V → Fin q) ℂ} {R : Finset V} (h : Loc O R) : Loc Oᴴ R := by
  constructor
  · rintro x y ⟨v, hv, hne⟩
    rw [Matrix.conjTranspose_apply, h.1 y x ⟨v, hv, Ne.symm hne⟩, star_zero]
  · intro x y x' y' hx hy hxy hxy'
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      h.2 y x y' x' hy hx (fun v hv => (hxy v hv).symm) (fun v hv => (hxy' v hv).symm)]

theorem loc_eq {E : Matrix (V → Fin q) (V → Fin q) ℂ} {R : Finset V} (h : Loc E R) {x z x' z' : V → Fin q}
    (hx : ∀ v ∈ R, x v = x' v) (hz : ∀ v ∈ R, z v = z' v)
    (hiff : ∀ v, v ∉ R → (x v = z v ↔ x' v = z' v)) : E x z = E x' z' := by
  by_cases hc : ∃ v, v ∉ R ∧ x v ≠ z v
  · obtain ⟨v, hv, hne⟩ := hc
    rw [h.1 x z ⟨v, hv, hne⟩, h.1 x' z' ⟨v, hv, fun he => hne ((hiff v hv).mpr he)⟩]
  · push_neg at hc
    exact h.2 x z x' z' hx hz hc (fun v hv => (hiff v hv).mp (hc v hv))

theorem loc_mul {E F : Matrix (V → Fin q) (V → Fin q) ℂ} {R R' : Finset V} (hE : Loc E R) (hF : Loc F R') :
    Loc (E * F) (R ∪ R') := by
  constructor
  · rintro x y ⟨v, hv, hne⟩
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    rw [Finset.mem_union, not_or] at hv
    by_cases hxz : x v = z v
    · have : z v ≠ y v := by rw [← hxz]; exact hne
      rw [hF.1 z y ⟨v, hv.2, this⟩, mul_zero]
    · rw [hE.1 x z ⟨v, hv.1, hxz⟩, zero_mul]
  · intro x y x' y' hx hy hxy hxy'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    set U := R ∪ R' with hU
    let φ : (V → Fin q) → (V → Fin q) := fun z v =>
      if v ∈ U then z v else Equiv.swap (x v) (x' v) (z v)
    have hinv : Function.Involutive φ := by
      intro z
      funext v
      by_cases hv : v ∈ U
      · simp [φ, hv]
      · simp [φ, hv, Equiv.swap_apply_self]
    have hterm : ∀ z, E x z * F z y = E x' (φ z) * F (φ z) y' := by
      intro z
      have hswap : ∀ v, v ∉ U → (x v = z v ↔ x' v = φ z v) := by
        intro v hv
        simp only [φ, hv, if_false]
        constructor
        · intro h; rw [← h, Equiv.swap_apply_left]
        · intro h
          have := congrArg (Equiv.swap (x v) (x' v)) h
          rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at this
          exact this
      congr 1
      · apply loc_eq hE
        · intro v hv; exact hx v (Finset.mem_union_left _ hv)
        · intro v hv
          have hvU : v ∈ U := Finset.mem_union_left R' hv
          simp [φ, hvU]
        · intro v hv
          by_cases hvU : v ∈ U
          · simp only [φ, hvU, if_true]
            rw [hx v hvU]
          · exact hswap v hvU
      · apply loc_eq hF
        · intro v hv
          have hvU : v ∈ U := Finset.mem_union_right R hv
          simp [φ, hvU]
        · intro v hv; exact hy v (Finset.mem_union_right _ hv)
        · intro v hv
          by_cases hvU : v ∈ U
          · simp only [φ, hvU, if_true]
            rw [hy v hvU]
          · rw [← hxy v hvU, ← hxy' v hvU]
            constructor
            · intro h; exact ((hswap v hvU).mp h.symm).symm
            · intro h; exact ((hswap v hvU).mpr h.symm).symm
    rw [Finset.sum_congr rfl (fun z _ => hterm z)]
    exact Equiv.sum_comp (hinv.toPerm φ) (fun z => E x' z * F z y')

/-- An operator is supported on its support. -/
theorem loc_opSupport (O : Matrix (V → Fin q) (V → Fin q) ℂ) : Loc O (opSupport (d := fun _ : V => q) O) := by
  classical
  have key : ∀ T : Finset V, T ⊆ Finset.univ \ opSupport (d := fun _ : V => q) O →
      Loc O (Finset.univ \ T) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simpa using loc_univ O
    | insert v T hv ih =>
      intro hsub
      have hT : T ⊆ Finset.univ \ opSupport (d := fun _ : V => q) O :=
        (Finset.subset_insert v T).trans hsub
      have hvS : v ∉ opSupport (d := fun _ : V => q) O := by
        have := hsub (Finset.mem_insert_self v T)
        rw [Finset.mem_sdiff] at this
        exact this.2
      have hloc : Loc O (Finset.univ.erase v) := by
        rw [← supp_iff]
        by_contra hns
        apply hvS
        simp only [opSupport, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hns
      have := loc_inter (ih hT) hloc
      convert this using 1
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or,
        Finset.mem_inter, Finset.mem_erase, and_true]
      tauto
  have := key (Finset.univ \ opSupport (d := fun _ : V => q) O) le_rfl
  simpa using this

theorem opSupport_subset {O : Matrix (V → Fin q) (V → Fin q) ℂ} {R : Finset V} (h : Loc O R) :
    opSupport (d := fun _ : V => q) O ⊆ R := by
  intro v hv
  by_contra hvR
  simp only [opSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  apply hv
  rw [supp_iff]
  apply loc_mono h
  intro w hw
  rw [Finset.mem_erase]
  exact ⟨fun h' => hvR (h' ▸ hw), Finset.mem_univ w⟩


theorem loc_add {O O' : Matrix (V → Fin q) (V → Fin q) ℂ} {R : Finset V} (h : Loc O R) (h' : Loc O' R) :
    Loc (O + O') R := by
  constructor
  · intro x y hxy
    rw [Matrix.add_apply, h.1 x y hxy, h'.1 x y hxy, add_zero]
  · intro x y x' y' hx hy h1 h2
    rw [Matrix.add_apply, Matrix.add_apply, h.2 x y x' y' hx hy h1 h2, h'.2 x y x' y' hx hy h1 h2]

theorem loc_smul {O : Matrix (V → Fin q) (V → Fin q) ℂ} {R : Finset V} (c : ℂ) (h : Loc O R) :
    Loc (c • O) R := by
  constructor
  · intro x y hxy
    rw [Matrix.smul_apply, h.1 x y hxy, smul_zero]
  · intro x y x' y' hx hy h1 h2
    rw [Matrix.smul_apply, Matrix.smul_apply, h.2 x y x' y' hx hy h1 h2]

theorem loc_one (R : Finset V) : Loc (1 : Matrix (V → Fin q) (V → Fin q) ℂ) R := by
  constructor
  · rintro x y ⟨v, _, hne⟩
    rw [Matrix.one_apply_ne]
    intro h; exact hne (congrFun h v)
  · intro x y x' y' hx hy h1 h2
    by_cases hxy : x = y
    · subst hxy
      have : x' = y' := by
        funext v
        by_cases hv : v ∈ R
        · rw [← hx v hv, ← hy v hv]
        · exact h2 v hv
      subst this
      simp
    · have : x' ≠ y' := by
        intro h'
        apply hxy
        funext v
        by_cases hv : v ∈ R
        · rw [hx v hv, hy v hv, h']
        · exact h1 v hv
      rw [Matrix.one_apply_ne hxy, Matrix.one_apply_ne this]

theorem loc_sub {O O' : Matrix (V → Fin q) (V → Fin q) ℂ} {R : Finset V} (h : Loc O R) (h' : Loc O' R) :
    Loc (O - O') R := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ O']
  exact loc_add h (loc_smul _ h')

end LocGen

section Check

variable {n : ℕ} {κ : Type}

theorem weyl_cube (a b : Fin n → ℤ) : ∃ c : ℂ,
    weyl (fun _ : Fin n => 3) a b * weyl (fun _ : Fin n => 3) a b * weyl (fun _ : Fin n => 3) a b =
      c • (1 : QtOp n) := by
  refine ⟨ph (∑ v, b v * a v) * ph (∑ v, (b + b) v * a v), ?_⟩
  rw [weyl_mul_weyl, Matrix.smul_mul, weyl_mul_weyl, smul_smul]
  congr 1
  rw [← weyl_zero_zero]
  apply weyl_congr
  · intro v; simp only [Pi.add_apply, Pi.zero_apply]
    exact (Int.modEq_zero_iff_dvd.mpr ⟨a v, by ring⟩)
  · intro v; simp only [Pi.add_apply, Pi.zero_apply]
    exact (Int.modEq_zero_iff_dvd.mpr ⟨b v, by ring⟩)

theorem check_cube (S : κ → QtOp n) (hS : IsCheckList S) (i : κ) : S i * S i * S i = 1 := by
  obtain ⟨c, hc, a, b, hab⟩ := hS.1 i
  obtain ⟨c', hc'⟩ := weyl_cube a b
  have hmem : S i * S i * S i ∈ stabGroup S := by
    show S i * S i * S i ∈ Submonoid.closure (Set.range S)
    have h1 : S i ∈ Submonoid.closure (Set.range S) := Submonoid.subset_closure ⟨i, rfl⟩
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h1 h1) h1
  have heq : S i * S i * S i = (c * c * c * c') • (1 : QtOp n) := by
    rw [hab]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [hc', smul_smul, smul_smul, smul_smul]
  rw [heq] at hmem ⊢
  rw [hS.2.2.2 _ hmem, one_smul]

theorem check_unitary (S : κ → QtOp n) (hS : IsCheckList S) (i : κ) : S i * (S i)ᴴ = 1 := by
  obtain ⟨c, hc, a, b, hab⟩ := hS.1 i
  rw [hab, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, weyl_unitary]
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  rw [hcc, one_smul]

theorem check_adj (S : κ → QtOp n) (hS : IsCheckList S) (i : κ) : (S i)ᴴ = S i * S i := by
  calc (S i)ᴴ = (S i * S i * S i) * (S i)ᴴ := by rw [check_cube S hS i, Matrix.one_mul]
    _ = S i * S i * (S i * (S i)ᴴ) := by rw [Matrix.mul_assoc (S i * S i)]
    _ = S i * S i := by rw [check_unitary S hS i, Matrix.mul_one]

/-- The code projector `P_i = (1 + S_i + S_i²)/3`. -/
noncomputable def cproj (S : κ → QtOp n) (i : κ) : QtOp n := (1 / 3 : ℂ) • (1 + S i + S i * S i)

theorem qutritTerm_eq (S : κ → QtOp n) (i : κ) : qutritTerm S i = 1 - cproj S i := rfl

theorem three_smul' (X : QtOp n) : X + X + X = (3 : ℂ) • X := by
  rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]

theorem cproj_idem (S : κ → QtOp n) (hS : IsCheckList S) (i : κ) :
    cproj S i * cproj S i = cproj S i := by
  have h3 := check_cube S hS i
  set T := S i with hT
  have e : (1 + T + T * T) * (1 + T + T * T) =
      (1 + T + T * T) + (1 + T + T * T) + (1 + T + T * T) + (T * T * T - 1) * (T + 1 + 1) := by
    noncomm_ring
  rw [h3, sub_self, zero_mul, add_zero, three_smul'] at e
  unfold cproj
  rw [← hT, Matrix.smul_mul, Matrix.mul_smul, e, smul_smul, smul_smul]
  congr 1
  norm_num

theorem cproj_herm (S : κ → QtOp n) (hS : IsCheckList S) (i : κ) : (cproj S i)ᴴ = cproj S i := by
  have h3 := check_cube S hS i
  have ha := check_adj S hS i
  unfold cproj
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_mul, ha]
  have e4 : S i * S i * (S i * S i) = S i := by
    rw [show S i * S i * (S i * S i) = (S i * S i * S i) * S i by noncomm_ring, h3, Matrix.one_mul]
  rw [e4]
  congr 1
  · simp
  · abel

theorem cproj_ne_one (S : κ → QtOp n) (hS : IsCheckList S) (i : κ) : cproj S i ≠ 1 := by
  intro h
  have h3 := check_cube S hS i
  apply hS.2.1 i
  set T := S i with hT
  have h1 : 1 + T + T * T = (3 : ℂ) • (1 : QtOp n) := by
    have := congrArg (fun M => (3 : ℂ) • M) h
    simp only [cproj, smul_smul] at this
    rw [show (3 : ℂ) * (1 / 3) = 1 by norm_num, one_smul] at this
    rw [← hT] at this
    exact this
  -- `(T - 1)(T + 2) = 0` and `T + 2` is invertible
  have h2 : (T - 1) * (T + 1 + 1) = 0 := by
    have e : (T - 1) * (T + 1 + 1) = (1 + T + T * T) - (1 + 1 + 1) := by noncomm_ring
    rw [e, h1, ← three_smul' (1 : QtOp n), sub_self]
  have h4 : (T + 1 + 1) * (T * T - T - T + 1 + 1 + 1 + 1) = T * T * T + (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := by
    noncomm_ring
  rw [h3] at h4
  have h9 : (T - 1) * (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 0 := by
    calc (T - 1) * (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) =
        (T - 1) * ((T + 1 + 1) * (T * T - T - T + 1 + 1 + 1 + 1)) := by
          rw [h4]; congr 1; abel
      _ = 0 := by rw [← Matrix.mul_assoc, h2, zero_mul]
  have h9' : (9 : ℂ) • (T - 1) = 0 := by
    rw [← h9]
    rw [show (9 : ℂ) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by norm_num]
    simp only [add_smul, one_smul, mul_add, mul_one]
  rcases smul_eq_zero.mp h9' with h | h
  · norm_num at h
  · exact sub_eq_zero.mp h

end Check

section Terms

variable {n : ℕ} {κ : Type}

theorem term_orthProj (S : κ → QtOp n) (hS : IsCheckList S) (i : κ) : IsOrthProj (qutritTerm S i) := by
  rw [qutritTerm_eq]
  constructor
  · rw [sub_mul, mul_sub, mul_sub, cproj_idem S hS i, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, cproj_herm S hS i]

theorem term_ne_zero (S : κ → QtOp n) (hS : IsCheckList S) (i : κ) : qutritTerm S i ≠ 0 := by
  rw [qutritTerm_eq]
  intro h
  exact cproj_ne_one S hS i (sub_eq_zero.mp h).symm

theorem term_loc (S : κ → QtOp n) (i : κ) :
    Loc (qutritTerm S i) (opSupport (d := fun _ : Fin n => 3) (S i)) := by
  have hS := loc_opSupport (q := 3) (S i)
  rw [qutritTerm_eq]
  unfold cproj
  apply loc_sub (loc_one _)
  apply loc_smul
  apply loc_add (loc_add (loc_one _) hS)
  have := loc_mul hS hS
  rwa [Finset.union_self] at this

theorem term_supp_sub (S : κ → QtOp n) (i : κ) :
    opSupport (d := fun _ : Fin n => 3) (qutritTerm S i) ⊆ opSupport (d := fun _ : Fin n => 3) (S i) :=
  opSupport_subset (term_loc S i)

theorem term_supported (S : κ → QtOp n) (i : κ) :
    SupportedOn (d := fun _ : Fin n => 3) (qutritTerm S i)
      (opSupport (d := fun _ : Fin n => 3) (qutritTerm S i)) :=
  (supp_iff _ _).mpr (loc_opSupport _)

theorem term_comm (S : κ → QtOp n) (hS : IsCheckList S) (i j : κ) :
    qutritTerm S i * qutritTerm S j = qutritTerm S j * qutritTerm S i := by
  have hc : Commute (S i) (S j) := hS.2.2.1 i j
  have hP : Commute (1 + S i + S i * S i) (1 + S j + S j * S j) := by
    apply Commute.add_left
    apply Commute.add_left
    · exact Commute.one_left _
    · exact (Commute.add_right (Commute.add_right (Commute.one_right _) hc) (hc.mul_right hc))
    · exact (Commute.add_right (Commute.add_right (Commute.one_right _)
        (hc.mul_left hc)) ((hc.mul_right hc).mul_left (hc.mul_right hc)))
  have hQ : Commute (qutritTerm S i) (qutritTerm S j) := by
    rw [qutritTerm_eq, qutritTerm_eq]
    unfold cproj
    apply Commute.sub_left (Commute.one_left _)
    apply Commute.sub_right (Commute.one_right _)
    exact (hP.smul_left _).smul_right _
  exact hQ.eq

end Terms

section EmbFacts

variable {n : ℕ}

theorem emb_conjTranspose (U : Finset (Fin n)) (M : QtOp n) : (emb U M)ᴴ = emb U Mᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  have hsymm : EmbCond U y x ↔ EmbCond U x y := by
    unfold EmbCond
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun v hv => ⟨(h1 v hv).1.symm, (h1 v hv).2.symm⟩, fun v hv => ⟨(h2 v hv).2, (h2 v hv).1⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun v hv => ⟨(h1 v hv).1.symm, (h1 v hv).2.symm⟩, fun v hv => ⟨(h2 v hv).2, (h2 v hv).1⟩⟩
  by_cases hc : EmbCond U x y
  · rw [emb_of_cond (hsymm.mpr hc), emb_of_cond hc, Matrix.conjTranspose_apply]
  · rw [emb_of_not (fun h => hc (hsymm.mp h)), emb_of_not hc, star_zero]

theorem emb_orthProj (R : Finset (Fin n)) (h : QtOp n) (hP : IsOrthProj h)
    (hR : SupportedOn (d := fun _ : Fin n => 3) h R) : IsOrthProj (emb R h) := by
  constructor
  · rw [emb_mul R R h h hR hR, Finset.union_self, hP.1]
  · unfold Matrix.IsHermitian
    rw [emb_conjTranspose, hP.2.eq]

/-- Encoding of a qutrit configuration into qubit pairs. -/
def encC (X : Fin n → Fin 3) : Fin n × Fin 2 → Fin 2 :=
  fun p => if p.2 = 0 then (enc (X p.1)).1 else (enc (X p.1)).2

theorem encC_pair (X : Fin n → Fin 3) (v : Fin n) : (encC X (v, 0), encC X (v, 1)) = enc (X v) := by
  simp [encC]

theorem encC_legal (X : Fin n → Fin 3) (v : Fin n) : ¬ IsIllegal (encC X) v := by
  intro h
  apply enc_legal (X v)
  rw [← encC_pair]
  exact h

theorem decU_encC (U : Finset (Fin n)) (X : Fin n → Fin 3) (v : Fin n) (hv : v ∈ U) :
    decU U (encC X) v = X v := by
  simp only [decU, if_pos hv]
  rw [encC_pair, dec_enc]

theorem emb_ne_zero (R : Finset (Fin n)) (h : QtOp n) (hne : h ≠ 0)
    (hR : SupportedOn (d := fun _ : Fin n => 3) h R) : emb R h ≠ 0 := by
  classical
  have hL := (supp_iff _ _).mp hR
  obtain ⟨X, Y, hXY⟩ : ∃ X Y, h X Y ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hne (Matrix.ext hc)
  have hXYoff : ∀ v, v ∉ R → X v = Y v := by
    intro v hv
    by_contra hne'
    exact hXY (hL.1 X Y ⟨v, hv, hne'⟩)
  intro h0
  have := congrFun (congrFun h0 (encC X)) (encC Y)
  have hcond : EmbCond R (encC X) (encC Y) := by
    constructor
    · intro v hv
      simp [encC, hXYoff v hv]
    · intro v _
      exact ⟨encC_legal X v, encC_legal Y v⟩
  rw [emb_of_cond hcond, Matrix.zero_apply] at this
  apply hXY
  rw [← this]
  apply hL.2
  · intro v hv; rw [decU_encC R X v hv]
  · intro v hv; rw [decU_encC R Y v hv]
  · exact hXYoff
  · intro v hv; simp [decU, hv]

end EmbFacts

section Qubit

variable {n : ℕ}

open scoped Classical

theorem emb_loc (U : Finset (Fin n)) (M : QtOp n) :
    Loc (q := 2) (V := Fin n × Fin 2) (emb U M) (U ×ˢ Finset.univ) := by
  classical
  constructor
  · rintro x y ⟨⟨v, b⟩, hp, hne⟩
    apply emb_of_not
    intro hc
    have hv : v ∉ U := fun h => hp (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
    apply hne
    fin_cases b
    · exact (hc.1 v hv).1
    · exact (hc.1 v hv).2
  · intro x y x' y' hx hy h1 h2
    have hxv : ∀ v ∈ U, x (v, 0) = x' (v, 0) ∧ x (v, 1) = x' (v, 1) := fun v hv =>
      ⟨hx _ (Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩),
       hx _ (Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩)⟩
    have hyv : ∀ v ∈ U, y (v, 0) = y' (v, 0) ∧ y (v, 1) = y' (v, 1) := fun v hv =>
      ⟨hy _ (Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩),
       hy _ (Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩)⟩
    have hoff : ∀ v, v ∉ U → x (v, 0) = y (v, 0) ∧ x (v, 1) = y (v, 1) := fun v hv =>
      ⟨h1 _ (fun h => hv (Finset.mem_product.mp h).1), h1 _ (fun h => hv (Finset.mem_product.mp h).1)⟩
    have hoff' : ∀ v, v ∉ U → x' (v, 0) = y' (v, 0) ∧ x' (v, 1) = y' (v, 1) := fun v hv =>
      ⟨h2 _ (fun h => hv (Finset.mem_product.mp h).1), h2 _ (fun h => hv (Finset.mem_product.mp h).1)⟩
    have hdx : decU U x = decU U x' := by
      funext v
      by_cases hv : v ∈ U
      · simp only [decU, if_pos hv, (hxv v hv).1, (hxv v hv).2]
      · simp [decU, hv]
    have hdy : decU U y = decU U y' := by
      funext v
      by_cases hv : v ∈ U
      · simp only [decU, if_pos hv, (hyv v hv).1, (hyv v hv).2]
      · simp [decU, hv]
    have hiff : EmbCond U x y ↔ EmbCond U x' y' := by
      constructor
      · rintro ⟨_, hl⟩
        refine ⟨hoff', fun v hv => ?_⟩
        unfold IsIllegal
        rw [← (hxv v hv).1, ← (hxv v hv).2, ← (hyv v hv).1, ← (hyv v hv).2]
        exact hl v hv
      · rintro ⟨_, hl⟩
        refine ⟨hoff, fun v hv => ?_⟩
        unfold IsIllegal
        rw [(hxv v hv).1, (hxv v hv).2, (hyv v hv).1, (hyv v hv).2]
        exact hl v hv
    by_cases hc : EmbCond U x y
    · rw [emb_of_cond hc, emb_of_cond (hiff.mp hc), hdx, hdy]
    · rw [emb_of_not hc, emb_of_not (fun h => hc (hiff.mpr h))]

theorem penalty_apply (v : Fin n) (x y : Fin n × Fin 2 → Fin 2) :
    penalty v x y = if x = y ∧ IsIllegal x v then 1 else 0 := by
  classical
  simp only [penalty, Matrix.of_apply]

theorem penalty_loc (v : Fin n) :
    Loc (q := 2) (V := Fin n × Fin 2) (penalty v) ({v} ×ˢ Finset.univ) := by
  classical
  constructor
  · rintro x y ⟨p, _, hne⟩
    rw [penalty_apply, if_neg]
    rintro ⟨h, _⟩
    exact hne (congrFun h p)
  · intro x y x' y' hx hy h1 h2
    have hv0 : (v, (0 : Fin 2)) ∈ ({v} : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin 2)) := by simp
    have hv1 : (v, (1 : Fin 2)) ∈ ({v} : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin 2)) := by simp
    have hxy : x = y ↔ x' = y' := by
      constructor
      · intro h
        funext p
        by_cases hp : p ∈ ({v} : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin 2))
        · rw [← hx p hp, ← hy p hp, h]
        · exact h2 p hp
      · intro h
        funext p
        by_cases hp : p ∈ ({v} : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin 2))
        · rw [hx p hp, hy p hp, h]
        · exact h1 p hp
    have hill : IsIllegal x v ↔ IsIllegal x' v := by
      unfold IsIllegal
      rw [hx _ hv0, hx _ hv1]
    rw [penalty_apply, penalty_apply]
    by_cases hc : x = y ∧ IsIllegal x v
    · rw [if_pos hc, if_pos ⟨hxy.mp hc.1, hill.mp hc.2⟩]
    · rw [if_neg hc, if_neg (fun h => hc ⟨hxy.mpr h.1, hill.mpr h.2⟩)]

theorem penalty_orthProj (v : Fin n) : IsOrthProj (penalty v) := by
  classical
  constructor
  · ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [penalty_apply v x x, penalty_apply v x y]
      by_cases hxy : x = y
      · subst hxy
        by_cases hi : IsIllegal x v <;> simp [hi]
      · simp [hxy]
    · intro z _ hz
      rw [penalty_apply v x z, if_neg (fun h => hz h.1.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ x) h
  · ext x y
    rw [Matrix.conjTranspose_apply, penalty_apply, penalty_apply]
    by_cases hxy : x = y
    · subst hxy; split_ifs <;> simp
    · rw [if_neg (fun h => hxy h.1.symm), if_neg (fun h => hxy h.1), star_zero]

theorem penalty_ne_zero (v : Fin n) : penalty v ≠ 0 := by
  intro h
  have := congrFun (congrFun h (fun _ => 1)) (fun _ => 1)
  rw [penalty_apply, if_pos ⟨rfl, rfl, rfl⟩, Matrix.zero_apply] at this
  exact one_ne_zero this

theorem penalty_mul_apply (v : Fin n) (E : PairOp n) (x y : Fin n × Fin 2 → Fin 2) :
    (penalty v * E) x y = if IsIllegal x v then E x y else 0 := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [penalty_apply]
    by_cases h : IsIllegal x v <;> simp [h]
  · intro z _ hz
    rw [penalty_apply, if_neg (fun h => hz h.1.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ x) h

theorem mul_penalty_apply (v : Fin n) (E : PairOp n) (x y : Fin n × Fin 2 → Fin 2) :
    (E * penalty v) x y = if IsIllegal y v then E x y else 0 := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [penalty_apply]
    by_cases h : IsIllegal y v <;> simp [h]
  · intro z _ hz
    rw [penalty_apply, if_neg (fun h => hz h.1), mul_zero]
  · intro h; exact absurd (Finset.mem_univ y) h

theorem penalty_emb_comm (v : Fin n) (U : Finset (Fin n)) (M : QtOp n) :
    penalty v * emb U M = emb U M * penalty v := by
  classical
  ext x y
  rw [penalty_mul_apply, mul_penalty_apply]
  by_cases hc : EmbCond U x y
  · have hiff : IsIllegal x v ↔ IsIllegal y v := by
      by_cases hv : v ∈ U
      · exact ⟨fun h => absurd h (hc.2 v hv).1, fun h => absurd h (hc.2 v hv).2⟩
      · unfold IsIllegal
        rw [(hc.1 v hv).1, (hc.1 v hv).2]
    by_cases hi : IsIllegal x v
    · rw [if_pos hi, if_pos (hiff.mp hi)]
    · rw [if_neg hi, if_neg (fun h => hi (hiff.mpr h))]
  · rw [emb_of_not hc]
    simp

theorem penalty_comm (v w : Fin n) : penalty v * penalty w = penalty w * penalty v := by
  classical
  ext x y
  rw [penalty_mul_apply, mul_penalty_apply, penalty_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases h1 : IsIllegal x v <;> by_cases h2 : IsIllegal x w <;> simp [h1, h2]
  · simp [hxy]

end Qubit

section Spec

variable {X : Type} [Fintype X] [DecidableEq X]

theorem sum_comm_of {ι : Type} (P : ι → Matrix X X ℂ) (hcomm : ∀ t t', P t * P t' = P t' * P t)
    (t : ι) (s : Finset ι) : P t * (∑ u ∈ s, P u) = (∑ u ∈ s, P u) * P t := by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun u _ => hcomm t u)

/-- Eigenvalues of a sum of commuting idempotents are natural numbers. -/
theorem nat_eigen {ι : Type} (P : ι → Matrix X X ℂ) (hidem : ∀ t, P t * P t = P t)
    (hcomm : ∀ t t', P t * P t' = P t' * P t) (s : Finset ι) :
    ∀ (μ : ℂ) (φ : X → ℂ), φ ≠ 0 → (∑ t ∈ s, P t) *ᵥ φ = μ • φ → ∃ z : ℕ, μ = z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro μ φ hφ h
    rw [Finset.sum_empty, Matrix.zero_mulVec] at h
    refine ⟨0, ?_⟩
    by_contra hμ
    apply hφ
    have := (smul_eq_zero.mp h.symm)
    rcases this with h1 | h1
    · exact absurd h1 (by simpa using hμ)
    · exact h1
  | insert t s ht ih =>
    intro μ φ hφ h
    rw [Finset.sum_insert ht] at h
    set Hs := ∑ u ∈ s, P u with hHs
    have hc : P t * Hs = Hs * P t := sum_comm_of P hcomm t s
    have hcH : P t * (P t + Hs) = (P t + Hs) * P t := by
      rw [mul_add, add_mul, hc]
    by_cases hPφ : P t *ᵥ φ = 0
    · -- `φ` lies in the kernel of `P t`
      have : Hs *ᵥ φ = μ • φ := by
        rw [Matrix.add_mulVec, hPφ, zero_add] at h
        exact h
      exact ih μ φ hφ this
    · have h1 : (P t + Hs) *ᵥ (P t *ᵥ φ) = μ • (P t *ᵥ φ) := by
        rw [Matrix.mulVec_mulVec, ← hcH, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul]
      have h2 : Hs *ᵥ (P t *ᵥ φ) = (μ - 1) • (P t *ᵥ φ) := by
        rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, hidem t] at h1
        rw [sub_smul, one_smul, ← h1]
        abel
      obtain ⟨z, hz⟩ := ih (μ - 1) _ hPφ h2
      exact ⟨z + 1, by push_cast; linear_combination hz⟩

theorem orthProj_psd {P : Matrix X X ℂ} (hP : IsOrthProj P) : P.PosSemidef := by
  have : P = Pᴴ * P := by rw [hP.2.eq, hP.1]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self P

theorem one_sub_orthProj {P : Matrix X X ℂ} (hP : IsOrthProj P) : IsOrthProj (1 - P) := by
  constructor
  · rw [sub_mul, mul_sub, mul_sub, hP.1, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.2.eq]

theorem psd_sum {ι : Type} (s : Finset ι) (A : ι → Matrix X X ℂ) (h : ∀ t ∈ s, (A t).PosSemidef) :
    (∑ t ∈ s, A t).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert t s ht ih =>
    rw [Finset.sum_insert ht]
    exact (h t (Finset.mem_insert_self t s)).add (ih (fun u hu => h u (Finset.mem_insert_of_mem hu)))

theorem dot_self_zero' (v : X → ℂ) (h : star v ⬝ᵥ v = 0) : v = 0 := by
  funext x
  have hsum : ∑ y, Complex.normSq (v y) = 0 := by
    have : (∑ y, (Complex.normSq (v y) : ℂ)) = 0 := by
      rw [← h]
      simp only [dotProduct, Pi.star_apply]
      apply Finset.sum_congr rfl
      intro y _
      rw [Complex.normSq_eq_conj_mul_self]
      rfl
    exact_mod_cast this
  have hnn : ∀ y ∈ Finset.univ, 0 ≤ Complex.normSq (v y) := fun y _ => Complex.normSq_nonneg _
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum x (Finset.mem_univ x)
  simpa using this

/-- The kernel of a sum of orthogonal projectors. -/
theorem ker_sum {ι : Type} (s : Finset ι) (P : ι → Matrix X X ℂ) (hP : ∀ t, IsOrthProj (P t))
    (φ : X → ℂ) : (∑ t ∈ s, P t) *ᵥ φ = 0 ↔ ∀ t ∈ s, P t *ᵥ φ = 0 := by
  constructor
  · intro h t ht
    have hdot : ∑ u ∈ s, star (P u *ᵥ φ) ⬝ᵥ (P u *ᵥ φ) = 0 := by
      have e : ∀ u, star (P u *ᵥ φ) ⬝ᵥ (P u *ᵥ φ) = star φ ⬝ᵥ (P u *ᵥ φ) := by
        intro u
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          (hP u).2.eq, (hP u).1]
      simp only [e]
      rw [← dotProduct_sum]
      rw [show (∑ u ∈ s, P u *ᵥ φ) = (∑ u ∈ s, P u) *ᵥ φ by rw [Matrix.sum_mulVec], h,
        dotProduct_zero]
    have hnn : ∀ u ∈ s, 0 ≤ (star (P u *ᵥ φ) ⬝ᵥ (P u *ᵥ φ)).re := by
      intro u _
      simp only [dotProduct, Pi.star_apply]
      rw [Complex.re_sum]
      apply Finset.sum_nonneg
      intro y _
      rw [show star ((P u *ᵥ φ) y) * (P u *ᵥ φ) y = (Complex.normSq ((P u *ᵥ φ) y) : ℂ) by
        rw [Complex.normSq_eq_conj_mul_self]; rfl]
      simp [Complex.normSq_nonneg]
    have hre : ∑ u ∈ s, (star (P u *ᵥ φ) ⬝ᵥ (P u *ᵥ φ)).re = 0 := by
      rw [← Complex.re_sum, hdot, Complex.zero_re]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre t ht
    apply dot_self_zero'
    apply Complex.ext
    · exact h0
    · simp only [dotProduct, Pi.star_apply, Complex.zero_im]
      rw [Complex.im_sum]
      apply Finset.sum_eq_zero
      intro y _
      rw [show star ((P t *ᵥ φ) y) * (P t *ᵥ φ) y = (Complex.normSq ((P t *ᵥ φ) y) : ℂ) by
        rw [Complex.normSq_eq_conj_mul_self]; rfl]
      exact Complex.ofReal_im _
  · intro h
    rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero h

end Spec

section JLemmas

variable {n : ℕ}

open scoped Classical

def decC (x : Fin n × Fin 2 → Fin 2) : Fin n → Fin 3 := fun v => dec (x (v, 0), x (v, 1))

def Legal (x : Fin n × Fin 2 → Fin 2) : Prop := ∀ v, ¬ IsIllegal x v

theorem J_cond_iff (x : Fin n × Fin 2 → Fin 2) (Y : Fin n → Fin 3) :
    (∀ v, (x (v, 0), x (v, 1)) = enc (Y v)) ↔ x = encC Y := by
  constructor
  · intro h
    apply pair_ext
    intro v
    have := Prod.ext_iff.mp ((h v).trans (encC_pair Y v).symm)
    exact this
  · rintro rfl v
    exact encC_pair Y v

theorem encC_decC {x : Fin n × Fin 2 → Fin 2} (hx : Legal x) : encC (decC x) = x := by
  apply pair_ext
  intro v
  have := (encC_pair (decC x) v).trans (enc_dec' (hx v))
  exact Prod.ext_iff.mp this

theorem decC_encC (Y : Fin n → Fin 3) : decC (encC Y) = Y := by
  funext v
  simp only [decC]
  rw [encC_pair, dec_enc]

theorem encC_legal' (Y : Fin n → Fin 3) : Legal (encC Y) := fun v => encC_legal Y v

theorem J_mulVec (ψ : (Fin n → Fin 3) → ℂ) (x : Fin n × Fin 2 → Fin 2) :
    (Jmap n *ᵥ ψ) x = if Legal x then ψ (decC x) else 0 := by
  simp only [Matrix.mulVec, dotProduct, Jmap, Matrix.of_apply]
  by_cases hx : Legal x
  · rw [if_pos hx, Finset.sum_eq_single (decC x)]
    · rw [if_pos ((J_cond_iff x _).mpr (encC_decC hx).symm), one_mul]
    · intro Y _ hY
      rw [if_neg, zero_mul]
      intro h
      apply hY
      rw [(J_cond_iff x Y).mp h, decC_encC]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro Y _
    rw [if_neg, zero_mul]
    intro h
    apply hx
    rw [(J_cond_iff x Y).mp h]
    exact encC_legal' Y

theorem J_injective (ψ : (Fin n → Fin 3) → ℂ) (h : Jmap n *ᵥ ψ = 0) : ψ = 0 := by
  funext Y
  have := congrFun h (encC Y)
  rw [J_mulVec, if_pos (encC_legal' Y), decC_encC] at this
  exact this

theorem penalty_mulVec (v : Fin n) (φ : (Fin n × Fin 2 → Fin 2) → ℂ) (x : Fin n × Fin 2 → Fin 2) :
    (penalty v *ᵥ φ) x = if IsIllegal x v then φ x else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single x]
  · rw [penalty_apply]
    by_cases h : IsIllegal x v <;> simp [h]
  · intro z _ hz
    rw [penalty_apply, if_neg (fun h => hz h.1.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ x) h

theorem range_J_iff (φ : (Fin n × Fin 2 → Fin 2) → ℂ) :
    (∀ v, penalty v *ᵥ φ = 0) ↔ φ = Jmap n *ᵥ (fun Y => φ (encC Y)) := by
  constructor
  · intro h
    funext x
    rw [J_mulVec]
    by_cases hx : Legal x
    · rw [if_pos hx, encC_decC hx]
    · rw [if_neg hx]
      unfold Legal at hx
      push_neg at hx
      obtain ⟨v, hv⟩ := hx
      have := congrFun (h v) x
      rw [penalty_mulVec, if_pos hv] at this
      exact this
  · intro h v
    funext x
    rw [penalty_mulVec]
    by_cases hv : IsIllegal x v
    · rw [if_pos hv, h, J_mulVec, if_neg (fun hl => hl v hv)]
      rfl
    · rw [if_neg hv]; rfl

/-- Embedded operators act through `J` on legal states. -/
theorem emb_J (R : Finset (Fin n)) (h : QtOp n) (hR : SupportedOn (d := fun _ : Fin n => 3) h R) :
    emb R h * Jmap n = Jmap n * h := by
  have hL := (supp_iff _ _).mp hR
  ext x Y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (encC Y)]
  · simp only [Jmap, Matrix.of_apply]
    rw [if_pos ((J_cond_iff _ _).mpr rfl), mul_one]
    by_cases hx : Legal x
    · rw [Finset.sum_eq_single (decC x)]
      · rw [if_pos ((J_cond_iff x _).mpr (encC_decC hx).symm), one_mul]
        by_cases hoff : ∀ v, v ∉ R → x (v, 0) = encC Y (v, 0) ∧ x (v, 1) = encC Y (v, 1)
        · have hc : EmbCond R x (encC Y) := ⟨hoff, fun v _ => ⟨hx v, encC_legal Y v⟩⟩
          rw [emb_of_cond hc]
          apply hL.2
          · intro v hv; simp [decU, decC, hv]
          · intro v hv; rw [decU_encC R Y v hv]
          · intro v hv; simp [decU, hv]
          · intro v hv
            simp only [decC]
            rw [(hoff v hv).1, (hoff v hv).2, encC_pair, dec_enc]
        · rw [emb_of_not (fun hc => hoff hc.1)]
          push_neg at hoff
          obtain ⟨v, hv, hne⟩ := hoff
          symm
          apply hL.1
          refine ⟨v, hv, ?_⟩
          intro heq
          have h1 := enc_dec' (hx v)
          have h2 : (x (v, 0), x (v, 1)) = (encC Y (v, 0), encC Y (v, 1)) := by
            rw [← h1, encC_pair]
            simp only [decC] at heq
            rw [heq]
          exact hne (Prod.ext_iff.mp h2).1 (Prod.ext_iff.mp h2).2
      · intro Z _ hZ
        rw [if_neg, zero_mul]
        intro hc
        apply hZ
        rw [(J_cond_iff x Z).mp hc, decC_encC]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero]
      · apply emb_of_not
        intro hc
        apply hx
        intro v hill
        by_cases hv : v ∈ R
        · exact (hc.2 v hv).1 hill
        · apply encC_legal Y v
          unfold IsIllegal at hill ⊢
          rw [← (hc.1 v hv).1, ← (hc.1 v hv).2]
          exact hill
      · intro Z _
        rw [if_neg, zero_mul]
        intro hc
        apply hx
        rw [(J_cond_iff x Z).mp hc]
        exact encC_legal' Z
  · intro y _ hy
    simp only [Jmap, Matrix.of_apply]
    rw [if_neg, mul_zero]
    intro hc
    exact hy ((J_cond_iff y Y).mp hc)
  · intro h'; exact absurd (Finset.mem_univ _) h'

end JLemmas

section Sectors

variable {n : ℕ}

open scoped Classical

theorem single_mem_sector (y : Fin n × Fin 2 → Fin 2) :
    (Pi.single y 1 : (Fin n × Fin 2 → Fin 2) → ℂ) ∈ illegalSector (illegalSet y) :=
  Submodule.subset_span ⟨y, rfl, rfl⟩

theorem sector_orth (F F' : Finset (Fin n)) (hFF : F ≠ F') :
    SubOrth (illegalSector F) (illegalSector F') := by
  intro φ hφ ψ hψ
  -- first for generators on the left
  have hgen : ∀ a : Fin n × Fin 2 → Fin 2, illegalSet a = F →
      star (Pi.single a 1 : (Fin n × Fin 2 → Fin 2) → ℂ) ⬝ᵥ ψ = 0 := by
    intro a ha
    induction hψ using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨b, hb, rfl⟩ := hg
      have hab : a ≠ b := by
        intro h; apply hFF; rw [← ha, ← hb, h]
      simp only [dotProduct, Pi.star_apply]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hxa : x = a
      · rw [hxa, Pi.single_eq_of_ne hab]; simp
      · rw [Pi.single_eq_of_ne hxa]; simp
    | zero => exact dotProduct_zero _
    | add u w _ _ h1 h2 => rw [dotProduct_add, h1, h2, add_zero]
    | smul c u _ h1 => rw [dotProduct_smul, h1, smul_zero]
  induction hφ using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a, ha, rfl⟩ := hg
    exact hgen a ha
  | zero => simp
  | add u w _ _ h1 h2 => rw [star_add, add_dotProduct, h1, h2, add_zero]
  | smul c u _ h1 => rw [star_smul, smul_dotProduct, h1, smul_zero]

theorem sector_sup : (⨆ F : Finset (Fin n), illegalSector F) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro φ
  have : φ = ∑ x, φ x • (Pi.single x 1 : (Fin n × Fin 2 → Fin 2) → ℂ) := by
    funext y
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  apply Submodule.sum_mem
  intro x _
  apply Submodule.smul_mem
  exact Submodule.mem_iSup_of_mem (illegalSet x) (single_mem_sector x)

/-- An operator whose nonzero entries preserve the illegal set preserves every sector. -/
theorem sector_inv (M : PairOp n)
    (hM : ∀ x y, M x y ≠ 0 → illegalSet x = illegalSet y) (F : Finset (Fin n))
    (φ : (Fin n × Fin 2 → Fin 2) → ℂ) (hφ : φ ∈ illegalSector F) : M *ᵥ φ ∈ illegalSector F := by
  induction hφ using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨y, hy, rfl⟩ := hg
    have : M *ᵥ (Pi.single y 1 : (Fin n × Fin 2 → Fin 2) → ℂ) =
        ∑ x, M x y • (Pi.single x 1 : (Fin n × Fin 2 → Fin 2) → ℂ) := by
      funext z
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
    rw [this]
    apply Submodule.sum_mem
    intro x _
    by_cases hx : M x y = 0
    · rw [hx, zero_smul]; exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      rw [← hy, ← hM x y hx]
      exact single_mem_sector x
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u w _ _ h1 h2 => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ h1 h2
  | smul c u _ h1 => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ h1

theorem emb_illegal (U : Finset (Fin n)) (M : QtOp n) (x y : Fin n × Fin 2 → Fin 2)
    (h : emb U M x y ≠ 0) : illegalSet x = illegalSet y := by
  have hc := cond_of_emb_ne h
  ext v
  simp only [illegalSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hv : v ∈ U
  · exact ⟨fun h' => absurd h' (hc.2 v hv).1, fun h' => absurd h' (hc.2 v hv).2⟩
  · unfold IsIllegal
    rw [(hc.1 v hv).1, (hc.1 v hv).2]

theorem penalty_illegal (v : Fin n) (x y : Fin n × Fin 2 → Fin 2) (h : penalty v x y ≠ 0) :
    illegalSet x = illegalSet y := by
  rw [penalty_apply] at h
  by_cases hc : x = y ∧ IsIllegal x v
  · rw [hc.1]
  · rw [if_neg hc] at h; exact absurd rfl h

end Sectors


section Final

variable {n : ℕ} {κ : Type}

theorem S_cproj (S : κ → QtOp n) (hS : IsCheckList S) (i : κ) : S i * cproj S i = cproj S i := by
  have h3 := check_cube S hS i
  unfold cproj
  rw [Matrix.mul_smul]
  congr 1
  have e : S i * (1 + S i + S i * S i) = S i + S i * S i + S i * S i * S i := by noncomm_ring
  rw [e, h3]
  abel

theorem term_mulVec_zero_iff (S : κ → QtOp n) (hS : IsCheckList S) (i : κ) (ψ : (Fin n → Fin 3) → ℂ) :
    qutritTerm S i *ᵥ ψ = 0 ↔ (S i - 1) *ᵥ ψ = 0 := by
  rw [qutritTerm_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    sub_eq_zero, sub_eq_zero]
  constructor
  · intro h
    conv_lhs => rw [h]
    rw [Matrix.mulVec_mulVec, S_cproj S hS i]
    exact h.symm
  · intro h
    unfold cproj
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, h, h]
    rw [show ψ + ψ + ψ = (3 : ℂ) • ψ by
      rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul], smul_smul]
    norm_num

theorem mem_codeSpace (S : κ → QtOp n) (ψ : (Fin n → Fin 3) → ℂ) :
    ψ ∈ codeSpace S ↔ ∀ i, (S i - 1) *ᵥ ψ = 0 := by
  simp only [codeSpace, commonFix, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.toLin'_apply]
  constructor
  · intro h i; exact h (S i) ⟨i, rfl⟩
  · rintro h g ⟨i, rfl⟩; exact h i

open scoped Classical in
theorem HF_formula [Fintype κ] (S : κ → QtOp n) (F : Finset (Fin n))
    (φ : (Fin n × Fin 2 → Fin 2) → ℂ) (hφ : φ ∈ illegalSector F) :
    embeddedHam S *ᵥ φ = (F.card : ℂ) • φ +
      ∑ i ∈ Finset.univ.filter (fun i =>
          Disjoint (opSupport (d := fun _ : Fin n => 3) (qutritTerm S i)) F),
        embedTerm (qutritTerm S i) *ᵥ φ := by
  induction hφ using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨y, hy, rfl⟩ := hg
    unfold embeddedHam
    rw [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec]
    have hpen : ∑ v, penalty v *ᵥ (Pi.single y 1 : (Fin n × Fin 2 → Fin 2) → ℂ) =
        (F.card : ℂ) • (Pi.single y 1 : (Fin n × Fin 2 → Fin 2) → ℂ) := by
      funext x
      rw [Finset.sum_apply]
      simp only [penalty_mulVec, Pi.smul_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy
        simp only [Pi.single_eq_same, mul_one]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [← hy]
        rfl
      · simp [Pi.single_eq_of_ne hxy]
    have hemb0 : ∀ i ∉ Finset.univ.filter (fun i =>
        Disjoint (opSupport (d := fun _ : Fin n => 3) (qutritTerm S i)) F),
        embedTerm (qutritTerm S i) *ᵥ (Pi.single y 1 : (Fin n × Fin 2 → Fin 2) → ℂ) = 0 := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff] at hi
      obtain ⟨v, hvR, hvF⟩ := hi
      have hill : IsIllegal y v := by
        rw [← hy] at hvF
        simp only [illegalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hvF
        exact hvF
      funext x
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [Finset.sum_eq_single y]
      · rw [embedTerm_eq, emb_of_not]
        · simp
        · intro hc; exact (hc.2 v hvR).2 hill
      · intro z _ hz; rw [Pi.single_eq_of_ne hz, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ y) h'
    rw [hpen, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i =>
        Disjoint (opSupport (d := fun _ : Fin n => 3) (qutritTerm S i)) F)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun i => ¬ Disjoint
        (opSupport (d := fun _ : Fin n => 3) (qutritTerm S i)) F)) (fun i hi => hemb0 i (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi))]
    rw [add_zero, add_comm]
  | zero => simp
  | add u w _ _ h1 h2 =>
    rw [Matrix.mulVec_add, h1, h2, smul_add, Finset.sum_congr rfl (fun i _ => Matrix.mulVec_add _ u w),
      Finset.sum_add_distrib]
    abel
  | smul c u _ h1 =>
    rw [Matrix.mulVec_smul, h1, smul_add, smul_comm, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => (Matrix.mulVec_smul _ c u).symm)

end Final



section C19

variable {X : Type} [Fintype X] [DecidableEq X]

theorem projOnto_mem (C : Submodule ℂ (X → ℂ)) (v : X → ℂ) : projOnto C *ᵥ v ∈ C := by
  set L : (X → ℂ) →ₗ[ℂ] EuclideanSpace ℂ X :=
    (WithLp.linearEquiv 2 ℂ (X → ℂ)).symm.toLinearMap with hL
  set K := C.map L with hK
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (projOnto C) = K.starProjection := by
    simp only [projOnto]
    exact StarAlgEquiv.apply_symm_apply _ _
  have h2 : K.starProjection (WithLp.toLp 2 v) ∈ K := by
    rw [Submodule.starProjection_apply]
    exact Submodule.coe_mem _
  have h3 : projOnto C *ᵥ v = WithLp.ofLp (K.starProjection (WithLp.toLp 2 v)) := by
    rw [← h1, Matrix.ofLp_toEuclideanCLM]
  rw [h3]
  obtain ⟨c, hc, hce⟩ := Submodule.mem_map.mp h2
  rw [← hce]
  exact hc

theorem matRange_projOnto_le (C : Submodule ℂ (X → ℂ)) : matRange (projOnto C) ≤ C := by
  rintro _ ⟨v, rfl⟩
  rw [Matrix.toLin'_apply]
  exact projOnto_mem C v

/-- `∏_{j=0}^{m} (K - j)`. -/
noncomputable def polyK (K : Matrix X X ℂ) : ℕ → Matrix X X ℂ
  | 0 => K
  | m + 1 => polyK K m * (K - ((m + 1 : ℕ) : ℂ) • 1)

theorem polyK_eigen (K : Matrix X X ℂ) (lam : ℂ) (χ : X → ℂ) (h : K *ᵥ χ = lam • χ) (m : ℕ) :
    polyK K m *ᵥ χ = (∏ j ∈ Finset.range (m + 1), (lam - j)) • χ := by
  induction m with
  | zero =>
    simp only [polyK, zero_add, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, sub_zero]
    exact h
  | succ m ih =>
    simp only [polyK]
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← sub_smul, Matrix.mulVec_smul, ih, smul_smul,
      Finset.prod_range_succ (fun j : ℕ => lam - (j : ℂ)) (m + 1)]
    congr 1
    push_cast
    ring

theorem polyK_comm (K A : Matrix X X ℂ) (h : A * K = K * A) (m : ℕ) :
    A * polyK K m = polyK K m * A := by
  induction m with
  | zero => exact h
  | succ m ih =>
    simp only [polyK]
    rw [← Matrix.mul_assoc, ih, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]

theorem polyK_intertwine {Y : Type} [Fintype Y] [DecidableEq Y] (K : Matrix X X ℂ)
    (K' : Matrix Y Y ℂ) (J : Matrix X Y ℂ) (h : K * J = J * K') (m : ℕ) :
    polyK K m * J = J * polyK K' m := by
  induction m with
  | zero => exact h
  | succ m ih =>
    simp only [polyK]
    calc polyK K m * (K - ((m + 1 : ℕ) : ℂ) • 1) * J =
        polyK K m * ((K - ((m + 1 : ℕ) : ℂ) • 1) * J) := Matrix.mul_assoc _ _ _
      _ = polyK K m * (J * (K' - ((m + 1 : ℕ) : ℂ) • 1)) := by
          congr 1
          rw [Matrix.sub_mul, h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul,
            Matrix.mul_one]
      _ = (polyK K m * J) * (K' - ((m + 1 : ℕ) : ℂ) • 1) := (Matrix.mul_assoc _ _ _).symm
      _ = J * (polyK K' m * (K' - ((m + 1 : ℕ) : ℂ) • 1)) := by rw [ih, Matrix.mul_assoc]

theorem prod_range_eq_zero_iff (lam : ℂ) (m : ℕ) :
    (∏ j ∈ Finset.range (m + 1), (lam - j)) = 0 ↔ ∃ j : ℕ, j ≤ m ∧ lam = j := by
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, hj, h0⟩
    exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), sub_eq_zero.mp h0⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), sub_self _⟩

end C19

section Repair

variable {n : ℕ}

open scoped Classical

/-- The projector onto `H_F`. -/
noncomputable def PiF (F : Finset (Fin n)) : PairOp n :=
  Matrix.diagonal fun x => if illegalSet x = F then 1 else 0

theorem PiF_single (F : Finset (Fin n)) (y : Fin n × Fin 2 → Fin 2) :
    PiF F *ᵥ (Pi.single y 1 : (Fin n × Fin 2 → Fin 2) → ℂ) =
      (if illegalSet y = F then 1 else 0 : ℂ) • (Pi.single y 1 : (Fin n × Fin 2 → Fin 2) → ℂ) := by
  funext x
  simp only [PiF, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [Pi.single_eq_of_ne hxy]

theorem PiF_fix (F : Finset (Fin n)) (φ : (Fin n × Fin 2 → Fin 2) → ℂ) (hφ : φ ∈ illegalSector F) :
    PiF F *ᵥ φ = φ := by
  induction hφ using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨y, hy, rfl⟩ := hg
    rw [PiF_single, if_pos hy, one_smul]
  | zero => exact Matrix.mulVec_zero _
  | add u w _ _ h1 h2 => rw [Matrix.mulVec_add, h1, h2]
  | smul c u _ h1 => rw [Matrix.mulVec_smul, h1]

theorem PiF_mem (F : Finset (Fin n)) (φ : (Fin n × Fin 2 → Fin 2) → ℂ) :
    PiF F *ᵥ φ ∈ illegalSector F := by
  have : PiF F *ᵥ φ = ∑ x, (if illegalSet x = F then φ x else 0) •
      (Pi.single x 1 : (Fin n × Fin 2 → Fin 2) → ℂ) := by
    funext z
    simp only [PiF, Matrix.mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single z]
    · by_cases h : illegalSet z = F <;> simp [h, mul_comm]
    · intro x _ hx; simp [Pi.single_eq_of_ne (Ne.symm hx)]
    · intro h; exact absurd (Finset.mem_univ z) h
  rw [this]
  apply Submodule.sum_mem
  intro x _
  by_cases h : illegalSet x = F
  · rw [if_pos h]
    apply Submodule.smul_mem
    rw [← h]
    exact single_mem_sector x
  · rw [if_neg h, zero_smul]; exact Submodule.zero_mem _

theorem PiF_comm (F : Finset (Fin n)) (M : PairOp n)
    (hM : ∀ x y, M x y ≠ 0 → illegalSet x = illegalSet y) : PiF F * M = M * PiF F := by
  ext x y
  simp only [PiF, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : M x y = 0
  · simp [h0]
  · rw [hM x y h0, mul_comm]

theorem rc_invol (F : Finset (Fin n)) (x : Fin n × Fin 2 → Fin 2) :
    repairConfig F (repairConfig F x) = x := by
  funext ⟨v, b⟩
  by_cases hv : v ∈ F
  · have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    fin_cases b <;> simp only [repairConfig, hv, true_and, Fin.zero_eta, Fin.mk_one] <;>
    · rcases h2 (x (v, 0)) with ha | ha <;> rcases h2 (x (v, 1)) with hc | hc <;> simp [ha, hc]
  · simp [repairConfig, hv]

theorem rc_local (F : Finset (Fin n)) (x z : Fin n × Fin 2 → Fin 2) (v : Fin n)
    (h : ∀ b, x (v, b) = z (v, b)) (b : Fin 2) : repairConfig F x (v, b) = repairConfig F z (v, b) := by
  simp only [repairConfig, h]

theorem repair_mul_apply (F : Finset (Fin n)) (M : PairOp n) (x y : Fin n × Fin 2 → Fin 2) :
    (repairOp F * M) x y = M (repairConfig F x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (repairConfig F x)]
  · simp only [repairOp, Matrix.of_apply, rc_invol, if_true, one_mul]
  · intro z _ hz
    simp only [repairOp, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h
    apply hz
    rw [h, rc_invol]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mul_repair_apply (F : Finset (Fin n)) (M : PairOp n) (x y : Fin n × Fin 2 → Fin 2) :
    (M * repairOp F) x y = M x (repairConfig F y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (repairConfig F y)]
  · simp only [repairOp, Matrix.of_apply, if_true, mul_one]
  · intro z _ hz
    simp only [repairOp, Matrix.of_apply]
    rw [if_neg hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem rc_off (F : Finset (Fin n)) (x : Fin n × Fin 2 → Fin 2) (v : Fin n) (hv : v ∉ F) (b : Fin 2) :
    repairConfig F x (v, b) = x (v, b) := by
  simp [repairConfig, hv]

theorem rc_pair_iff (F : Finset (Fin n)) (x y : Fin n × Fin 2 → Fin 2) (v : Fin n) :
    (x (v, 0) = repairConfig F y (v, 0) ∧ x (v, 1) = repairConfig F y (v, 1)) ↔
      (repairConfig F x (v, 0) = y (v, 0) ∧ repairConfig F x (v, 1) = y (v, 1)) := by
  constructor
  · rintro ⟨h0, h1⟩
    have e : ∀ b, x (v, b) = repairConfig F y (v, b) := by
      intro b; fin_cases b
      · exact h0
      · exact h1
    have : ∀ b, repairConfig F x (v, b) = y (v, b) := by
      intro b
      rw [rc_local F x (repairConfig F y) v e b, rc_invol]
    exact ⟨this 0, this 1⟩
  · rintro ⟨h0, h1⟩
    have e : ∀ b, repairConfig F x (v, b) = y (v, b) := by
      intro b; fin_cases b
      · exact h0
      · exact h1
    have : ∀ b, x (v, b) = repairConfig F y (v, b) := by
      intro b
      rw [← rc_local F (repairConfig F x) y v e b, rc_invol]
    exact ⟨this 0, this 1⟩

theorem repair_emb_comm (F R : Finset (Fin n)) (hRF : Disjoint R F) (M : QtOp n) :
    repairOp F * emb R M = emb R M * repairOp F := by
  ext x y
  rw [repair_mul_apply, mul_repair_apply]
  have hR : ∀ v ∈ R, v ∉ F := fun v hv hvF => Finset.disjoint_left.mp hRF hv hvF
  have hdx : decU R (repairConfig F x) = decU R x := by
    funext v
    by_cases hv : v ∈ R
    · simp only [decU, if_pos hv, rc_off F x v (hR v hv)]
    · simp [decU, hv]
  have hdy : decU R (repairConfig F y) = decU R y := by
    funext v
    by_cases hv : v ∈ R
    · simp only [decU, if_pos hv, rc_off F y v (hR v hv)]
    · simp [decU, hv]
  have hiff : EmbCond R (repairConfig F x) y ↔ EmbCond R x (repairConfig F y) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun v hv => (rc_pair_iff F x y v).mpr (h1 v hv), fun v hv => ?_⟩
      have := h2 v hv
      unfold IsIllegal at this ⊢
      rw [rc_off F x v (hR v hv), rc_off F x v (hR v hv)] at this
      rw [rc_off F y v (hR v hv), rc_off F y v (hR v hv)]
      exact this
    · rintro ⟨h1, h2⟩
      refine ⟨fun v hv => (rc_pair_iff F x y v).mp (h1 v hv), fun v hv => ?_⟩
      have := h2 v hv
      unfold IsIllegal at this ⊢
      rw [rc_off F y v (hR v hv), rc_off F y v (hR v hv)] at this
      rw [rc_off F x v (hR v hv), rc_off F x v (hR v hv)]
      exact this
  by_cases hc : EmbCond R x (repairConfig F y)
  · rw [emb_of_cond (hiff.mpr hc), emb_of_cond hc, hdx, hdy]
  · rw [emb_of_not (fun h => hc (hiff.mp h)), emb_of_not hc]

theorem repair_single (F : Finset (Fin n)) (y : Fin n × Fin 2 → Fin 2) :
    repairOp F *ᵥ (Pi.single y 1 : (Fin n × Fin 2 → Fin 2) → ℂ) =
      Pi.single (repairConfig F y) 1 := by
  funext x
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single y]
  · simp only [repairOp, Matrix.of_apply, Pi.single_eq_same, mul_one]
    by_cases h : x = repairConfig F y
    · subst h; simp
    · rw [if_neg h, Pi.single_eq_of_ne h]
  · intro z _ hz; rw [Pi.single_eq_of_ne hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ y) h

theorem illegalSet_repair (F : Finset (Fin n)) (y : Fin n × Fin 2 → Fin 2) (hy : illegalSet y = F) :
    illegalSet (repairConfig F y) = ∅ := by
  ext v
  simp only [illegalSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  intro hill
  by_cases hv : v ∈ F
  · have hyv : IsIllegal y v := by
      rw [← hy] at hv
      simp only [illegalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact hv
    unfold IsIllegal at hill hyv
    simp only [repairConfig, hv, true_and] at hill
    rw [hyv.1, hyv.2] at hill
    simp at hill
  · rw [IsIllegal, rc_off F y v hv, rc_off F y v hv] at hill
    have : v ∈ illegalSet y := by
      simp only [illegalSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hill
    rw [hy] at this
    exact hv this

theorem repair_sector (F : Finset (Fin n)) (φ : (Fin n × Fin 2 → Fin 2) → ℂ) (hφ : φ ∈ illegalSector F) :
    repairOp F *ᵥ φ ∈ illegalSector ∅ := by
  induction hφ using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨y, hy, rfl⟩ := hg
    rw [repair_single, ← illegalSet_repair F y hy]
    exact single_mem_sector _
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u w _ _ h1 h2 => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ h1 h2
  | smul c u _ h1 => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ h1

theorem legal_sector_J (φ : (Fin n × Fin 2 → Fin 2) → ℂ) (hφ : φ ∈ illegalSector (∅ : Finset (Fin n))) :
    φ = Jmap n *ᵥ (fun Y => φ (encC Y)) := by
  apply (range_J_iff φ).mp
  intro v
  induction hφ using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨y, hy, rfl⟩ := hg
    funext x
    rw [penalty_mulVec]
    split_ifs with hill
    · by_cases hxy : x = y
      · subst hxy
        exfalso
        have : v ∈ illegalSet x := by
          simp only [illegalSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hill
        rw [hy] at this
        exact Finset.notMem_empty v this
      · rw [Pi.single_eq_of_ne hxy]; rfl
    · rfl
  | zero => exact Matrix.mulVec_zero _
  | add u w _ _ h1 h2 => rw [Matrix.mulVec_add, h1, h2, add_zero]
  | smul c u _ h1 => rw [Matrix.mulVec_smul, h1, smul_zero]

end Repair

section Syn

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem omega3_eq' : omega3 = ph 1 := by
  unfold omega3 ph
  congr 1
  push_cast
  ring

theorem omega3_cube : omega3 ^ 3 = 1 := by
  rw [omega3_eq', ← ph_three_mul 1]
  rw [show (3 : ℤ) * 1 = 1 + 1 + 1 by norm_num, ph_add, ph_add]
  ring

theorem omega3_ne_one : omega3 ≠ 1 := by
  rw [omega3_eq']
  intro h
  rw [ph_eq_one_iff] at h
  omega

theorem omega3_sum : 1 + omega3 + omega3 ^ 2 = 0 := by
  have h : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = 0 := by
    have : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = omega3 ^ 3 - 1 := by ring
    rw [this, omega3_cube, sub_self]
  rcases mul_eq_zero.mp h with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) omega3_ne_one
  · exact h1

theorem omega3_pow_val (r : ZMod 3) : omega3 ^ (r.val * 3) = 1 := by
  rw [pow_mul', omega3_cube, one_pow]

/-- The sum `1 + ω^r + ω^{2r}` is `3` or `0`. -/
theorem omega3_geom (r : ZMod 3) :
    1 + omega3 ^ r.val + omega3 ^ (2 * r.val) = if r = 0 then 3 else 0 := by
  have hr := ZMod.val_lt r
  have hne : r.val ≠ 0 → r ≠ 0 := fun h h' => h (by rw [h', ZMod.val_zero])
  rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2) with h | h | h
  · rw [h, if_pos ((ZMod.val_eq_zero r).mp h)]; norm_num
  · rw [h, if_neg (hne (by omega)), ← omega3_sum]; ring
  · rw [h, if_neg (hne (by omega)), show 2 * 2 = 3 + 1 by norm_num, pow_add, omega3_cube, one_mul,
      pow_one, ← omega3_sum]
    ring

variable (S : κ → QtOp n)

theorem checks_comm_set (hS : IsCheckList S) :
    ∀ a ∈ Set.range S, ∀ b ∈ Set.range S, a * b = b * a := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact hS.2.2.1 i j

/-- The joint syndrome projectors, built in the commutative algebra generated by the checks. -/
noncomputable def synProj (hS : IsCheckList S) (s : κ → ZMod 3) : QtOp n :=
  letI : CommRing (Algebra.adjoin ℂ (Set.range S)) :=
    Algebra.adjoinCommRingOfComm ℂ (checks_comm_set S hS)
  ((∏ i, ((1 / 3 : ℂ) • (1 + (omega3 ^ (2 * (s i).val)) •
      (⟨S i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℂ (Set.range S)) +
      (omega3 ^ (s i).val) • ((⟨S i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℂ (Set.range S)) *
        ⟨S i, Algebra.subset_adjoin ⟨i, rfl⟩⟩))) : Algebra.adjoin ℂ (Set.range S)) : QtOp n)


/-- The algebra-level factor `Q_{i,r}`. -/
noncomputable def QA (i : κ) (r : ZMod 3) : Algebra.adjoin ℂ (Set.range S) :=
  (1 / 3 : ℂ) • (1 + (omega3 ^ (2 * r.val)) •
      (⟨S i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℂ (Set.range S)) +
      (omega3 ^ r.val) • ((⟨S i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℂ (Set.range S)) *
        ⟨S i, Algebra.subset_adjoin ⟨i, rfl⟩⟩))

theorem QA_coe (i : κ) (r : ZMod 3) :
    ((QA S i r : Algebra.adjoin ℂ (Set.range S)) : QtOp n) =
      (1 / 3 : ℂ) • (1 + (omega3 ^ (2 * r.val)) • S i + (omega3 ^ r.val) • (S i * S i)) := rfl

theorem synProj_eq (hS : IsCheckList S) (s : κ → ZMod 3) :
    synProj S hS s =
      letI : CommRing (Algebra.adjoin ℂ (Set.range S)) :=
        Algebra.adjoinCommRingOfComm ℂ (checks_comm_set S hS)
      ((∏ i, QA S i (s i) : Algebra.adjoin ℂ (Set.range S)) : QtOp n) := rfl

theorem S_QA (hS : IsCheckList S) (i : κ) (r : ZMod 3) :
    S i * ((QA S i r : Algebra.adjoin ℂ (Set.range S)) : QtOp n) =
      (omega3 ^ r.val) • ((QA S i r : Algebra.adjoin ℂ (Set.range S)) : QtOp n) := by
  have h3 := check_cube S hS i
  rw [QA_coe, Matrix.mul_smul, smul_comm]
  congr 1
  have e1 : omega3 ^ r.val * omega3 ^ (2 * r.val) = 1 := by
    rw [← pow_add, show r.val + 2 * r.val = r.val * 3 by ring, omega3_pow_val]
  have e2 : omega3 ^ r.val * omega3 ^ r.val = omega3 ^ (2 * r.val) := by
    rw [← pow_add]; ring_nf
  have lhs : S i * (1 + (omega3 ^ (2 * r.val)) • S i + (omega3 ^ r.val) • (S i * S i)) =
      S i + (omega3 ^ (2 * r.val)) • (S i * S i) + (omega3 ^ r.val) • (1 : QtOp n) := by
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
      ← Matrix.mul_assoc, h3]
  have rhs : (omega3 ^ r.val) • (1 + (omega3 ^ (2 * r.val)) • S i + (omega3 ^ r.val) • (S i * S i)) =
      (omega3 ^ r.val) • (1 : QtOp n) + S i + (omega3 ^ (2 * r.val)) • (S i * S i) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, e1, one_smul, e2]
  rw [lhs, rhs]
  abel

theorem synProj_S (hS : IsCheckList S) (s : κ → ZMod 3) (i : κ) :
    S i * synProj S hS s = (omega3 ^ (s i).val) • synProj S hS s := by
  letI : CommRing (Algebra.adjoin ℂ (Set.range S)) :=
    Algebra.adjoinCommRingOfComm ℂ (checks_comm_set S hS)
  rw [synProj_eq]
  have hprod := Finset.mul_prod_erase Finset.univ (fun j => QA S j (s j)) (Finset.mem_univ i)
  rw [← hprod]
  have hmul : ((QA S i (s i) * ∏ j ∈ Finset.univ.erase i, QA S j (s j) :
      Algebra.adjoin ℂ (Set.range S)) : QtOp n) =
      (QA S i (s i) : QtOp n) * ((∏ j ∈ Finset.univ.erase i, QA S j (s j) :
        Algebra.adjoin ℂ (Set.range S)) : QtOp n) := rfl
  rw [hmul, ← Matrix.mul_assoc, S_QA S hS i (s i), Matrix.smul_mul]


theorem QA_sum (i : κ) : (∑ r : ZMod 3, QA S i r : Algebra.adjoin ℂ (Set.range S)) = 1 := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finset_sum]
  simp only [QA_coe]
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have v0 : (0 : ZMod 3).val = 0 := rfl
  have v1 : (1 : ZMod 3).val = 1 := rfl
  have v2 : (2 : ZMod 3).val = 2 := rfl
  rw [v0, v1, v2]
  have hs := omega3_sum
  have h4 : omega3 ^ (2 * 2) = omega3 := by
    rw [show 2 * 2 = 3 + 1 by norm_num, pow_add, omega3_cube, one_mul, pow_one]
  simp only [mul_zero, pow_zero, one_smul, mul_one, pow_one, h4]
  rw [show ((1 : Algebra.adjoin ℂ (Set.range S)) : QtOp n) = 1 from rfl]
  rw [← smul_add, ← smul_add]
  have e : (1 + S i + S i * S i) + ((1 + omega3 ^ 2 • S i + omega3 • (S i * S i)) +
      (1 + omega3 • S i + omega3 ^ 2 • (S i * S i))) =
      (3 : ℂ) • (1 : QtOp n) + (1 + omega3 + omega3 ^ 2) • S i + (1 + omega3 + omega3 ^ 2) • (S i * S i) := by
    rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num]
    simp only [add_smul, one_smul]
    abel
  rw [e, hs, zero_smul, zero_smul, add_zero, add_zero, smul_smul]
  norm_num

theorem synProj_sum (hS : IsCheckList S) : ∑ s : κ → ZMod 3, synProj S hS s = 1 := by
  letI : CommRing (Algebra.adjoin ℂ (Set.range S)) :=
    Algebra.adjoinCommRingOfComm ℂ (checks_comm_set S hS)
  have h : (∑ s : κ → ZMod 3, ∏ i, QA S i (s i) : Algebra.adjoin ℂ (Set.range S)) = 1 := by
    rw [← Fintype.prod_sum (fun i r => QA S i r)]
    simp only [QA_sum, Finset.prod_const_one]
  have := congrArg (fun a : Algebra.adjoin ℂ (Set.range S) => (a : QtOp n)) h
  rw [AddSubmonoidClass.coe_finset_sum] at this
  exact this

theorem synProj_comm (hS : IsCheckList S) (s : κ → ZMod 3) (M : QtOp n)
    (hM : M ∈ Algebra.adjoin ℂ (Set.range S)) : synProj S hS s * M = M * synProj S hS s := by
  letI : CommRing (Algebra.adjoin ℂ (Set.range S)) :=
    Algebra.adjoinCommRingOfComm ℂ (checks_comm_set S hS)
  rw [synProj_eq]
  have := congrArg (fun a : Algebra.adjoin ℂ (Set.range S) => (a : QtOp n))
    (mul_comm (∏ i, QA S i (s i)) (⟨M, hM⟩ : Algebra.adjoin ℂ (Set.range S)))
  exact this

theorem term_mem_adjoin (i : κ) : qutritTerm S i ∈ Algebra.adjoin ℂ (Set.range S) := by
  have hS : S i ∈ Algebra.adjoin ℂ (Set.range S) := Algebra.subset_adjoin ⟨i, rfl⟩
  rw [qutritTerm_eq]
  unfold cproj
  apply Subalgebra.sub_mem _ (Subalgebra.one_mem _)
  apply Subalgebra.smul_mem
  exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _) hS) (Subalgebra.mul_mem _ hS hS)

theorem term_on_sector (hS : IsCheckList S) (i : κ) (r : ZMod 3) (ξ : (Fin n → Fin 3) → ℂ)
    (hξ : S i *ᵥ ξ = (omega3 ^ r.val) • ξ) :
    qutritTerm S i *ᵥ ξ = (if r = 0 then 0 else 1 : ℂ) • ξ := by
  have h2 : (S i * S i) *ᵥ ξ = (omega3 ^ (2 * r.val)) • ξ := by
    rw [← Matrix.mulVec_mulVec, hξ, Matrix.mulVec_smul, hξ, smul_smul, ← pow_add]
    ring_nf
  rw [qutritTerm_eq, Matrix.sub_mulVec, Matrix.one_mulVec]
  unfold cproj
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hξ, h2]
  have e : ξ + (omega3 ^ r.val) • ξ + (omega3 ^ (2 * r.val)) • ξ =
      (1 + omega3 ^ r.val + omega3 ^ (2 * r.val)) • ξ := by
    simp only [add_smul, one_smul]
  rw [e, omega3_geom, smul_smul]
  by_cases hr : r = 0
  · rw [if_pos hr, if_pos hr]; norm_num
  · rw [if_neg hr, if_neg hr]; simp

end Syn



theorem main19 {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (S : κ → QtOp n)
    (Δ e : ℕ) (hS : IsCheckList S) (hΔ : 1 ≤ Δ) (hinc : CheckIncidenceLE S Δ)
    (F : Finset (Fin n)) (hF : F.card ≤ e) :
    (illegalSector F ⊓ matRange (specProj (embeddedHam S) (Set.Icc 0 e))).map
        (Matrix.toLin' (repairOp F)) ≤ legalLowSector S (e * Δ) := by
  classical
  rintro _ ⟨ψ, ⟨hψF, hψW⟩, rfl⟩
  rw [Matrix.toLin'_apply]
  set D := Finset.univ.filter (fun i =>
    Disjoint (opSupport (d := fun _ : Fin n => 3) (qutritTerm S i)) F) with hD
  set K : PairOp n := ∑ i ∈ D, embedTerm (qutritTerm S i) with hK
  set Kq : QtOp n := ∑ i ∈ D, qutritTerm S i with hKq
  set m := e - F.card with hm
  have hemb : ∀ i, embedTerm (qutritTerm S i) =
      emb (opSupport (d := fun _ : Fin n => 3) (qutritTerm S i)) (qutritTerm S i) :=
    fun i => embedTerm_eq _
  have hsupp := fun i => term_supported S i
  have hidem : ∀ i, embedTerm (qutritTerm S i) * embedTerm (qutritTerm S i) =
      embedTerm (qutritTerm S i) := fun i => by
    rw [hemb]; exact (emb_orthProj _ _ (term_orthProj S hS i) (hsupp i)).1
  have hcomm : ∀ i j, embedTerm (qutritTerm S i) * embedTerm (qutritTerm S j) =
      embedTerm (qutritTerm S j) * embedTerm (qutritTerm S i) := fun i j => by
    rw [hemb, hemb, emb_mul _ _ _ _ (hsupp i) (hsupp j), emb_mul _ _ _ _ (hsupp j) (hsupp i),
      Finset.union_comm, term_comm S hS i j]
  -- the Hamiltonian commutes with `Π_F`
  have hHsum : embeddedHam S = ∑ t, embTerms S t := by
    rw [Fintype.sum_sum_type]; rfl
  have hPiH : PiF F * embeddedHam S = embeddedHam S * PiF F := by
    rw [hHsum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    apply PiF_comm
    cases t with
    | inl i =>
      intro x y hxy
      have e1 : embTerms S (Sum.inl i) = embedTerm (qutritTerm S i) := rfl
      rw [e1, hemb] at hxy
      exact emb_illegal _ _ x y hxy
    | inr v => exact penalty_illegal v
  -- Step 1
  have hW : ψ ∈ ⨆ μ ∈ Set.Icc (0 : ℝ) e, Module.End.eigenspace (Matrix.toLin' (embeddedHam S)) (μ : ℂ) :=
    matRange_projOnto_le _ hψW
  have hkey : ∀ χ, χ ∈ (⨆ μ ∈ Set.Icc (0 : ℝ) e,
      Module.End.eigenspace (Matrix.toLin' (embeddedHam S)) (μ : ℂ)) →
      polyK K m *ᵥ (PiF F *ᵥ χ) = 0 := by
    intro χ hχ
    induction hχ using Submodule.iSup_induction' with
    | mem μ χ hμχ =>
      induction hμχ using Submodule.iSup_induction' with
      | mem hμ χ hχ =>
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hχ
        set η := PiF F *ᵥ χ with hη
        have hηF : η ∈ illegalSector F := PiF_mem F χ
        have hHη : embeddedHam S *ᵥ η = (μ : ℂ) • η := by
          rw [hη, Matrix.mulVec_mulVec, ← hPiH, ← Matrix.mulVec_mulVec, hχ, Matrix.mulVec_smul]
        have hKη : K *ᵥ η = ((μ : ℂ) - F.card) • η := by
          have h1 := HF_formula S F η hηF
          rw [hHη, ← Matrix.sum_mulVec] at h1
          rw [hK, sub_smul, h1]
          abel
        by_cases hη0 : η = 0
        · rw [hη0, Matrix.mulVec_zero]
        · obtain ⟨z, hz⟩ := nat_eigen (fun i => embedTerm (qutritTerm S i)) hidem hcomm D _ η hη0 hKη
          have hzm : z ≤ m := by
            have h1 : (z : ℝ) = μ - F.card := by
              have := congrArg Complex.re hz
              simpa using this.symm
            have h2 : μ ≤ e := hμ.2
            have h3 : (z : ℝ) ≤ (e : ℝ) - F.card := by linarith
            have h4 : z + F.card ≤ e := by exact_mod_cast (by linarith : (z : ℝ) + F.card ≤ e)
            omega
          rw [polyK_eigen K _ η hKη m, hz]
          have : (∏ j ∈ Finset.range (m + 1), ((z : ℂ) - j)) = 0 :=
            (prod_range_eq_zero_iff _ m).mpr ⟨z, hzm, rfl⟩
          rw [this, zero_smul]
      | zero => rw [Matrix.mulVec_zero, Matrix.mulVec_zero]
      | add x y _ _ h1 h2 => rw [Matrix.mulVec_add, Matrix.mulVec_add, h1, h2, add_zero]
    | zero => rw [Matrix.mulVec_zero, Matrix.mulVec_zero]
    | add x y _ _ h1 h2 => rw [Matrix.mulVec_add, Matrix.mulVec_add, h1, h2, add_zero]
  have hstep1 : polyK K m *ᵥ ψ = 0 := by
    have := hkey ψ hW
    rwa [PiF_fix F ψ hψF] at this
  -- Step 2
  set φ : (Fin n → Fin 3) → ℂ := fun Y => (repairOp F *ᵥ ψ) (encC Y) with hφ
  have hRψ : repairOp F *ᵥ ψ = Jmap n *ᵥ φ := legal_sector_J _ (repair_sector F ψ hψF)
  have hKR : repairOp F * K = K * repairOp F := by
    rw [hK, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hemb]
    apply repair_emb_comm
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi
  have hKJ : K * Jmap n = Jmap n * Kq := by
    rw [hK, hKq, Matrix.sum_mul, Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hemb, emb_J _ _ (hsupp i)]
  have hstep2 : polyK Kq m *ᵥ φ = 0 := by
    apply J_injective
    rw [Matrix.mulVec_mulVec, ← polyK_intertwine K Kq (Jmap n) hKJ m, ← Matrix.mulVec_mulVec, ← hRψ,
      Matrix.mulVec_mulVec, ← polyK_comm K (repairOp F) hKR m, ← Matrix.mulVec_mulVec, hstep1,
      Matrix.mulVec_zero]
  -- Step 3
  have hφsum : φ = ∑ s, synProj S hS s *ᵥ φ := by
    rw [← Matrix.sum_mulVec, synProj_sum, Matrix.one_mulVec]
  refine ⟨φ, ?_, by rw [Matrix.toLin'_apply]; exact hRψ.symm⟩
  rw [hφsum]
  apply Submodule.sum_mem
  intro s _
  set ξ := synProj S hS s *ᵥ φ with hξ
  have hξS : ∀ i, S i *ᵥ ξ = (omega3 ^ (s i).val) • ξ := by
    intro i
    rw [hξ, Matrix.mulVec_mulVec, synProj_S, Matrix.smul_mulVec]
  have hξsec : ξ ∈ syndromeSector S s := by
    simp only [syndromeSector, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.toLin'_apply]
    intro i
    rw [Matrix.sub_mulVec, hξS i, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  by_cases hξ0 : ξ = 0
  · rw [hξ0]; exact Submodule.zero_mem _
  · have hKqξ : Kq *ᵥ ξ = ((D.filter (fun i => s i ≠ 0)).card : ℂ) • ξ := by
      rw [hKq, Matrix.sum_mulVec,
        Finset.sum_congr rfl (fun i _ => term_on_sector S hS i (s i) ξ (hξS i)), ← Finset.sum_smul]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcommP : synProj S hS s * Kq = Kq * synProj S hS s := by
      rw [hKq, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => synProj_comm S hS s _ (term_mem_adjoin S i))
    have hpoly : polyK Kq m *ᵥ ξ = 0 := by
      rw [hξ, Matrix.mulVec_mulVec, ← polyK_comm Kq (synProj S hS s) hcommP m,
        ← Matrix.mulVec_mulVec, hstep2, Matrix.mulVec_zero]
    have heig := polyK_eigen Kq _ ξ hKqξ m
    rw [hpoly] at heig
    have hc : (∏ j ∈ Finset.range (m + 1),
        (((D.filter (fun i => s i ≠ 0)).card : ℂ) - j)) = 0 := by
      by_contra hc
      exact hξ0 ((smul_eq_zero.mp heig.symm).resolve_left hc)
    obtain ⟨j, hj, hjeq⟩ := (prod_range_eq_zero_iff _ m).mp hc
    have hcardD : (D.filter (fun i => s i ≠ 0)).card ≤ m := by
      have : (D.filter (fun i => s i ≠ 0)).card = j := by exact_mod_cast hjeq
      omega
    have hcompl : (Finset.univ.filter (fun i => i ∉ D)).card ≤ F.card * Δ := by
      have hsub : (Finset.univ.filter (fun i => i ∉ D)) ⊆
          F.biUnion (fun v => Finset.univ.filter (fun i => v ∈ opSupport (d := fun _ : Fin n => 3) (S i))) := by
        intro i hi
        simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff] at hi
        obtain ⟨v, hv1, hv2⟩ := hi
        rw [Finset.mem_biUnion]
        exact ⟨v, hv2, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact term_supp_sub S i hv1⟩
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ v ∈ F, (Finset.univ.filter (fun i => v ∈ opSupport (d := fun _ : Fin n => 3) (S i))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ F, Δ := Finset.sum_le_sum (fun v _ => hinc v)
        _ = F.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
    have hwt : synWeight s ≤ e * Δ := by
      unfold synWeight
      have h1 : (Finset.univ.filter fun i => s i ≠ 0) ⊆
          (D.filter (fun i => s i ≠ 0)) ∪ (Finset.univ.filter (fun i => i ∉ D)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_cases hiD : i ∈ D
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiD, hi⟩)
        · exact Finset.mem_union_right _ (by simp [hiD])
      have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      have h3 : m + F.card * Δ ≤ e * Δ := by
        have : m ≤ m * Δ := Nat.le_mul_of_pos_right m hΔ
        have he : e = m + F.card := by omega
        rw [he, add_mul]
        omega
      omega
    have hreal : s ∈ realizableLE S (e * Δ) := by
      simp only [realizableLE, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => hξ0 ?_, hwt⟩
      rw [h] at hξsec
      exact (Submodule.mem_bot ℂ).mp hξsec
    exact Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hreal hξsec)

end NLTMGauged.Aux19

open NLTMGauged

theorem solution {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (S : κ → QtOp n)
    (Δ e : ℕ) (hS : IsCheckList S) (hΔ : 1 ≤ Δ) (hinc : CheckIncidenceLE S Δ)
    (F : Finset (Fin n)) (hF : F.card ≤ e) :
    (illegalSector F ⊓ matRange (specProj (embeddedHam S) (Set.Icc 0 e))).map
        (Matrix.toLin' (repairOp F)) ≤ legalLowSector S (e * Δ) :=
  NLTMGauged.Aux19.main19 S Δ e hS hΔ hinc F hF
