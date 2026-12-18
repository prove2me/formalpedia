-- Prove2me | solution 1 for NLTMGauged.claim_1_lemma_20
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:33:33.112254+00:00
-- url     : https://prove2.me/submissions/c4e00509-7d61-44b8-a84e-81c9b3c26215

import Mathlib
import Definitions.hex_f4.hex_b2.Def_NLTMGauged_SyndromeSectors

open Matrix

namespace NLTMGauged.Aux20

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

section Synd

variable {n : ℕ}

theorem omega3_eq : omega3 = ph 1 := by
  unfold omega3 ph
  congr 1
  push_cast
  ring

theorem ph_inj {k l : ℤ} (h : ph k = ph l) : k ≡ l [ZMOD 3] := by
  have : ph (k - l) = 1 := by
    have h2 : ph (k - l) * ph l = ph l := by rw [← ph_add, sub_add_cancel, h]
    have hl := ph_ne_zero l
    calc ph (k - l) = ph (k - l) * ph l / ph l := by field_simp
      _ = 1 := by rw [h2, div_self hl]
  rw [ph_eq_one_iff] at this
  exact (Int.modEq_iff_dvd.mpr (by obtain ⟨m, hm⟩ := this; exact ⟨-m, by linarith⟩))

theorem weyl_ne_zero (a b : Fin n → ℤ) : weyl (fun _ : Fin n => 3) a b ≠ 0 := by
  intro h
  have := congrFun (congrFun h (fun v => c3 ((((0 : Fin 3) : ℕ) : ℤ) + a v))) (fun _ => 0)
  exact weyl_apply_shift a b _ this

/-- The syndrome of a generalized Pauli against a generalized Pauli check. -/
theorem syndrome_val {κ : Type} (S : κ → QtOp n) (i : κ) (ci c : ℂ) (hci : ci ≠ 0) (hc : c ≠ 0)
    (α β a b : Fin n → ℤ) (hSi : S i = ci • weyl (fun _ : Fin n => 3) α β) :
    syndrome S (c • weyl (fun _ : Fin n => 3) a b) i =
      ((∑ v, β v * a v - ∑ v, b v * α v : ℤ) : ZMod 3) := by
  set k := ∑ v, β v * a v - ∑ v, b v * α v with hk
  set M := (c • weyl (fun _ : Fin n => 3) a b) * S i with hM
  have hSP : S i * (c • weyl (fun _ : Fin n => 3) a b) = ph k • M := by
    have e1 : S i * (c • weyl (fun _ : Fin n => 3) a b) =
        (ci * c) • (weyl (fun _ : Fin n => 3) α β * weyl (fun _ : Fin n => 3) a b) := by
      rw [hSi, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have e2 : M = (c * ci) • (weyl (fun _ : Fin n => 3) a b * weyl (fun _ : Fin n => 3) α β) := by
      rw [hM, hSi, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [e1, e2, weyl_comm α β a b, smul_smul, smul_smul]
    congr 1
    rw [hk]
    ring
  have hM0 : M ≠ 0 := by
    rw [hM, hSi, Matrix.smul_mul, Matrix.mul_smul, smul_smul, weyl_mul_weyl, smul_smul]
    intro h0
    rcases smul_eq_zero.mp h0 with h1 | h1
    · exact mul_ne_zero (mul_ne_zero hc hci) (ph_ne_zero _) h1
    · exact weyl_ne_zero _ _ h1
  have key : ∀ z : ℂ, z • M = M ↔ z = 1 := by
    intro z
    constructor
    · intro h
      by_contra hz
      have : (z - 1) • M = 0 := by rw [sub_smul, one_smul, h, sub_self]
      rcases smul_eq_zero.mp this with h1 | h1
      · exact hz (sub_eq_zero.mp h1)
      · exact hM0 h1
    · intro h; rw [h, one_smul]
  have key2 : ∀ z w : ℂ, z • M = w • M ↔ z = w := by
    intro z w
    constructor
    · intro h
      by_contra hz
      have : (z - w) • M = 0 := by rw [sub_smul, h, sub_self]
      rcases smul_eq_zero.mp this with h1 | h1
      · exact hz (sub_eq_zero.mp h1)
      · exact hM0 h1
    · intro h; rw [h]
  simp only [syndrome]
  rw [hSP]
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hph : ph k = 1 := (ph_eq_one_iff k).mpr (Int.dvd_of_emod_eq_zero h0)
    rw [if_pos ((key _).mpr hph)]
    symm
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast Int.dvd_of_emod_eq_zero h0
  · have hph : ph k = ph 1 := ph_modEq (by unfold Int.ModEq; rw [h1]; rfl)
    have hne1 : ph k ≠ 1 := by
      intro h
      rw [ph_eq_one_iff] at h
      omega
    rw [if_neg (fun h => hne1 ((key _).mp h)), omega3_eq, if_pos ((key2 _ _).mpr hph)]
    rw [show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) by simp, zmod_eq_iff]
    unfold Int.ModEq; rw [h1]; rfl
  · have hne1 : ph k ≠ 1 := by
      intro h
      rw [ph_eq_one_iff] at h
      omega
    have hne2 : ph k ≠ ph 1 := by
      intro h
      have := ph_inj h
      unfold Int.ModEq at this
      omega
    rw [if_neg (fun h => hne1 ((key _).mp h)), omega3_eq, if_neg (fun h => hne2 ((key2 _ _).mp h))]
    rw [show (2 : ZMod 3) = ((2 : ℤ) : ZMod 3) by simp, zmod_eq_iff]
    unfold Int.ModEq; rw [h2]; rfl

theorem swt_eq_synWeight {κ : Type} [Fintype κ] (S : κ → QtOp n) (P : QtOp n) :
    syndromeWeight S P = synWeight (syndrome S P) := by
  classical
  unfold syndromeWeight synWeight
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold syndrome
  constructor
  · intro h
    simp only [if_neg h]
    split_ifs <;> decide
  · intro h hc
    apply h
    simp only [if_pos hc]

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

/-- A single-site Weyl operator is supported on its site. -/
theorem single_site_support (v : Fin n) (α₀ β₀ : ℤ) :
    (opSupport (d := fun _ : Fin n => 3)
      (weyl (fun _ : Fin n => 3) (Pi.single v α₀) (Pi.single v β₀))).card ≤ 1 := by
  classical
  have hsub : opSupport (d := fun _ : Fin n => 3)
      (weyl (fun _ : Fin n => 3) (Pi.single v α₀) (Pi.single v β₀)) ⊆ {v} := by
    intro w hw
    rw [Finset.mem_singleton]
    by_contra hwv
    simp only [opSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    apply hw
    apply supported_of
    · rintro x y ⟨u, hu, hne⟩
      have hu' : u = w := by
        by_contra h; exact hu (Finset.mem_erase.mpr ⟨h, Finset.mem_univ u⟩)
      subst hu'
      rw [weyl_apply, if_neg]
      intro hc
      apply hne
      apply fin3_eq_of_modEq
      have := hc u
      rw [Pi.single_eq_of_ne hwv, add_zero] at this
      exact this
    · intro x y x' y' hx hy hxy hxy'
      have hw1 : x w = y w := hxy w (Finset.notMem_erase w _)
      have hw2 : x' w = y' w := hxy' w (Finset.notMem_erase w _)
      rw [weyl_apply, weyl_apply]
      have hcond : (∀ u, ((x u : ℕ) : ℤ) ≡ ((y u : ℕ) : ℤ) + (Pi.single v α₀ : Fin n → ℤ) u [ZMOD 3]) ↔
          (∀ u, ((x' u : ℕ) : ℤ) ≡ ((y' u : ℕ) : ℤ) + (Pi.single v α₀ : Fin n → ℤ) u [ZMOD 3]) := by
        constructor
        · intro hc u
          by_cases huw : u = w
          · subst huw; rw [hw2, Pi.single_eq_of_ne hwv, add_zero]
          · have hu : u ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨huw, Finset.mem_univ u⟩
            rw [← hx u hu, ← hy u hu]; exact hc u
        · intro hc u
          by_cases huw : u = w
          · subst huw; rw [hw1, Pi.single_eq_of_ne hwv, add_zero]
          · have hu : u ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨huw, Finset.mem_univ u⟩
            rw [hx u hu, hy u hu]; exact hc u
      have hph : ∑ u, (Pi.single v β₀ : Fin n → ℤ) u * ((y u : ℕ) : ℤ) =
          ∑ u, (Pi.single v β₀ : Fin n → ℤ) u * ((y' u : ℕ) : ℤ) := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases huv : u = v
        · subst huv
          have hu : u ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨fun h => hwv h.symm, Finset.mem_univ u⟩
          rw [hy u hu]
        · rw [Pi.single_eq_of_ne huv, zero_mul, zero_mul]
      by_cases hc : ∀ u, ((x u : ℕ) : ℤ) ≡ ((y u : ℕ) : ℤ) + (Pi.single v α₀ : Fin n → ℤ) u [ZMOD 3]
      · rw [if_pos hc, if_pos (hcond.mp hc), hph]
      · rw [if_neg hc, if_neg (fun h => hc (hcond.mpr h))]
  calc _ ≤ ({v} : Finset (Fin n)).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton v

end Synd

section Tools

variable {n : ℕ}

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

/-- Restriction of an exponent vector to a set of sites. -/
def res (R : Finset (Fin n)) (a : Fin n → ℤ) : Fin n → ℤ := fun u => if u ∈ R then a u else 0

theorem res_empty (a : Fin n → ℤ) : res ∅ a = 0 := by
  funext u; simp [res]

theorem res_insert (R : Finset (Fin n)) (v : Fin n) (hv : v ∉ R) (a : Fin n → ℤ) :
    res (insert v R) a = Pi.single v (a v) + res R a := by
  funext u
  simp only [res, Finset.mem_insert, Pi.add_apply]
  by_cases huv : u = v
  · subst huv; simp [hv]
  · simp [huv, Pi.single_eq_of_ne huv]

theorem res_sdiff (R R' : Finset (Fin n)) (hR' : R' ⊆ R) (a : Fin n → ℤ) :
    res R a = res R' a + res (R \ R') a := by
  funext u
  simp only [res, Pi.add_apply, Finset.mem_sdiff]
  by_cases hu : u ∈ R'
  · simp [hu, hR' hu]
  · by_cases hu2 : u ∈ R <;> simp [hu, hu2]

theorem synWeight_add {κ : Type} [Fintype κ] (u w : κ → ZMod 3) :
    synWeight (u + w) ≤ synWeight u + synWeight w := by
  classical
  unfold synWeight
  calc (Finset.univ.filter fun i => (u + w) i ≠ 0).card ≤
      ((Finset.univ.filter fun i => u i ≠ 0) ∪ (Finset.univ.filter fun i => w i ≠ 0)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply] at hi ⊢
        by_contra hc
        push_neg at hc
        exact hi (by rw [hc.1, hc.2, add_zero])
    _ ≤ _ := Finset.card_union_le _ _

theorem synWeight_neg {κ : Type} [Fintype κ] (u : κ → ZMod 3) : synWeight (-u) = synWeight u := by
  classical
  unfold synWeight
  congr 1
  ext i
  simp

theorem synWeight_sub {κ : Type} [Fintype κ] (u w : κ → ZMod 3) :
    synWeight (u - w) ≤ synWeight u + synWeight w := by
  rw [sub_eq_add_neg]
  exact (synWeight_add _ _).trans (by rw [synWeight_neg])

theorem synWeight_sum {κ ι : Type} [Fintype κ] (s : Finset ι) (f : ι → κ → ZMod 3) :
    synWeight (∑ j ∈ s, f j) ≤ ∑ j ∈ s, synWeight (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold synWeight
    simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (synWeight_add _ _).trans (Nat.add_le_add_left ih _)

theorem synWeight_le_of_supp {κ : Type} [Fintype κ] (u : κ → ZMod 3) (T : Finset κ)
    (h : ∀ i, i ∉ T → u i = 0) : synWeight u ≤ T.card := by
  classical
  unfold synWeight
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  by_contra hiT
  exact hi (h i hiT)

end Tools

section PathBuild

variable {n : ℕ} {κ : Type} [Fintype κ]

/-- `C` is reached from `I` by a single-site path whose syndrome weights stay `≤ w`. -/
def Good (S : κ → QtOp n) (w : ℕ) (C : QtOp n) : Prop :=
  ∃ T : ℕ, ∃ path : Fin (T + 1) → QtOp n, path 0 = 1 ∧ (∀ j, IsGenPauli (path j)) ∧
    (∀ j : Fin T, (opSupport (d := fun _ : Fin n => 3) (path j.succ * (path j.castSucc)ᴴ)).card ≤ 1) ∧
    path (Fin.last T) = C ∧ ∀ j, syndromeWeight S (path j) ≤ w

theorem good_one (S : κ → QtOp n) (w : ℕ) : Good S w 1 := by
  classical
  refine ⟨0, fun _ => 1, rfl, fun _ => ⟨1, by simp, 0, 0, by rw [weyl_zero_zero, one_smul]⟩,
    fun j => j.elim0, rfl, fun _ => ?_⟩
  unfold syndromeWeight
  simp

theorem good_snoc (S : κ → QtOp n) (w : ℕ) (c : ℂ) (hc : ‖c‖ = 1) (A B : Fin n → ℤ)
    (hG : Good S w (c • weyl (fun _ : Fin n => 3) A B)) (F : QtOp n)
    (hF : (opSupport (d := fun _ : Fin n => 3) F).card ≤ 1)
    (hFC : IsGenPauli (F * (c • weyl (fun _ : Fin n => 3) A B)))
    (hw : syndromeWeight S (F * (c • weyl (fun _ : Fin n => 3) A B)) ≤ w) :
    Good S w (F * (c • weyl (fun _ : Fin n => 3) A B)) := by
  obtain ⟨T, path, h0, hgen, hstep, hlast, hwt⟩ := hG
  set C := c • weyl (fun _ : Fin n => 3) A B with hC
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  have hCC : C * Cᴴ = 1 := by
    rw [hC, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, weyl_unitary,
      hcc, one_smul]
  refine ⟨T + 1, Fin.snoc path (F * C), ?_, ?_, ?_, ?_, ?_⟩
  · have : (0 : Fin (T + 2)) = Fin.castSucc (0 : Fin (T + 1)) := rfl
    rw [this, Fin.snoc_castSucc, h0]
  · intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Fin.snoc_last]; exact hFC
    · rw [Fin.snoc_castSucc]; exact hgen j'
  · intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hlast, Matrix.mul_assoc, hCC,
        Matrix.mul_one]
      exact hF
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hstep j'
  · exact Fin.snoc_last _ _
  · intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Fin.snoc_last]; exact hw
    · rw [Fin.snoc_castSucc]; exact hwt j'

theorem prod_rev_ofFn : ∀ (L : ℕ) (P : Fin L → QtOp n) (c : Fin L → ℂ) (_ : ∀ r, ‖c r‖ = 1)
    (a b : Fin L → Fin n → ℤ) (_ : ∀ r, P r = c r • weyl (fun _ : Fin n => 3) (a r) (b r)),
    ∃ cQ : ℂ, ‖cQ‖ = 1 ∧ ((List.ofFn P).reverse).prod =
      cQ • weyl (fun _ : Fin n => 3) (∑ r, a r) (∑ r, b r) := by
  intro L
  induction L with
  | zero =>
    intro P c _ a b _
    refine ⟨1, by simp, ?_⟩
    simp only [List.ofFn_zero, List.reverse_nil, List.prod_nil, Finset.univ_eq_empty,
      Finset.sum_empty, one_smul]
    rw [weyl_zero_zero]
  | succ L ih =>
    intro P c hc a b hP
    obtain ⟨cQ, hcQ, hQ⟩ := ih (fun i => P i.succ) (fun i => c i.succ) (fun i => hc i.succ)
      (fun i => a i.succ) (fun i => b i.succ) (fun i => hP i.succ)
    refine ⟨cQ * c 0 * ph (∑ v, (∑ r : Fin L, b r.succ) v * a 0 v), ?_, ?_⟩
    · rw [norm_mul, norm_mul, hcQ, hc 0, one_mul, one_mul]
      unfold ph
      rw [Complex.norm_exp]
      simp
    · rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton, hQ, hP 0,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, weyl_mul_weyl, smul_smul,
        Fin.sum_univ_succ, Fin.sum_univ_succ (f := b), add_comm (a 0), add_comm (b 0)]

end PathBuild

theorem syndrome_zero_comm {n : ℕ} {κ : Type} (S : κ → QtOp n) (P : QtOp n) (i : κ)
    (h : syndrome S P i = 0) : S i * P = P * S i := by
  classical
  by_contra hc
  simp only [syndrome, if_neg hc] at h
  split_ifs at h <;> exact absurd h (by decide)

theorem main20 {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (S : κ → QtOp n)
    (k Δ t q : ℕ) (hS : IsQutritCode S k) (hinc : CheckIncidenceLE S Δ)
    (hB : ((2 * t + q / 2 * Δ : ℕ) : ℕ∞) < energyBarrier S)
    (L : ℕ) (P : Fin L → QtOp n)
    (hP : ∀ r, IsGenPauli (P r) ∧ (opSupport (d := fun _ : Fin n => 3) (P r)).card ≤ q)
    (s : Fin (L + 1) → (κ → ZMod 3)) (hs : ∀ r, s r ∈ realizableLE S t)
    (hstep : ∀ r : Fin L, s r.succ = s r.castSucc + syndrome S (P r))
    (hclosed : s (Fin.last L) = s 0) :
    ∃ c : ℂ, ∃ g ∈ stabGroup S, ((List.ofFn P).reverse).prod = c • g := by
  classical
  set w := 2 * t + q / 2 * Δ with hw
  -- the checks as Weyl operators
  choose ci hci α β hSab using hS.1.1
  have hci0 : ∀ i, ci i ≠ 0 := fun i h => by have := hci i; rw [h, norm_zero] at this; norm_num at this
  set σ : (Fin n → ℤ) → (Fin n → ℤ) → κ → ZMod 3 :=
    fun a b i => ((∑ v, β i v * a v - ∑ v, b v * α i v : ℤ) : ZMod 3) with hσ
  have hσsyn : ∀ (c : ℂ), c ≠ 0 → ∀ a b, syndrome S (c • weyl (fun _ : Fin n => 3) a b) = σ a b :=
    fun c hc a b => funext fun i => syndrome_val S i (ci i) c (hci0 i) hc (α i) (β i) a b (hSab i)
  have hσadd : ∀ a b a' b', σ (a + a') (b + b') = σ a b + σ a' b' := by
    intro a b a' b'
    funext i
    simp only [hσ, Pi.add_apply]
    push_cast
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  have hσzero : σ 0 0 = 0 := by
    funext i
    simp [hσ]
  have hσcongr : ∀ a a' b b', (∀ v, a v ≡ a' v [ZMOD 3]) → (∀ v, b v ≡ b' v [ZMOD 3]) →
      σ a b = σ a' b' := by
    intro a a' b b' ha hb
    funext i
    simp only [hσ]
    rw [zmod_eq_iff]
    apply Int.ModEq.sub
    · exact Int.ModEq.sum (fun v _ => Int.ModEq.mul_left _ (ha v))
    · exact Int.ModEq.sum (fun v _ => Int.ModEq.mul_right _ (hb v))
  have hσsingle : ∀ v (α₀ β₀ : ℤ) i, v ∉ opSupport (d := fun _ : Fin n => 3) (S i) →
      σ (Pi.single v α₀) (Pi.single v β₀) i = 0 := by
    intro v α₀ β₀ i hv
    rw [hSab i] at hv
    obtain ⟨h1, h2⟩ := exps_zero_off_support (α i) (β i) (ci i) (hci0 i) v hv
    simp only [hσ]
    have e1 : ∑ u, β i u * (Pi.single v α₀ : Fin n → ℤ) u = β i v * α₀ := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro u _ hu; rw [Pi.single_eq_of_ne hu, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ v) h'
    have e2 : ∑ u, (Pi.single v β₀ : Fin n → ℤ) u * α i u = β₀ * α i v := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro u _ hu; rw [Pi.single_eq_of_ne hu, zero_mul]
      · intro h'; exact absurd (Finset.mem_univ v) h'
    rw [e1, e2]
    push_cast
    rw [h1, h2]
    ring
  have hσres : ∀ (R : Finset (Fin n)) a b, synWeight (σ (res R a) (res R b)) ≤ R.card * Δ := by
    intro R a b
    have hsum : σ (res R a) (res R b) = ∑ v ∈ R, σ (Pi.single v (a v)) (Pi.single v (b v)) := by
      induction R using Finset.induction_on with
      | empty => rw [res_empty, res_empty, hσzero, Finset.sum_empty]
      | insert v R hv ih => rw [res_insert R v hv, res_insert R v hv, hσadd, ih, Finset.sum_insert hv]
    rw [hsum]
    refine (synWeight_sum _ _).trans ?_
    calc ∑ v ∈ R, synWeight (σ (Pi.single v (a v)) (Pi.single v (b v))) ≤ ∑ v ∈ R, Δ := by
          apply Finset.sum_le_sum
          intro v _
          refine (synWeight_le_of_supp _
            (Finset.univ.filter fun i => v ∈ opSupport (d := fun _ : Fin n => 3) (S i)) ?_).trans (hinc v)
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hσsingle v _ _ i hi
      _ = R.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
  -- the Paulis of the loop
  choose cP hcP aP bP hPab using fun r => (hP r).1
  have hcP0 : ∀ r, cP r ≠ 0 := fun r h => by have := hcP r; rw [h, norm_zero] at this; norm_num at this
  have hsynP : ∀ r, syndrome S (P r) = σ (aP r) (bP r) := fun r => by rw [hPab r, hσsyn _ (hcP0 r)]
  -- natural-number indexing
  set sN : ℕ → κ → ZMod 3 := fun r => s ⟨min r L, by omega⟩ with hsN
  set aE : ℕ → Fin n → ℤ := fun r => if h : r < L then aP ⟨r, h⟩ else 0 with haE
  set bE : ℕ → Fin n → ℤ := fun r => if h : r < L then bP ⟨r, h⟩ else 0 with hbE
  set AN : ℕ → Fin n → ℤ := fun r => ∑ r' ∈ Finset.range r, aE r' with hAN
  set BN : ℕ → Fin n → ℤ := fun r => ∑ r' ∈ Finset.range r, bE r' with hBN
  have hsNstep : ∀ r (hr : r < L), sN (r + 1) = sN r + σ (aP ⟨r, hr⟩) (bP ⟨r, hr⟩) := by
    intro r hr
    have := hstep ⟨r, hr⟩
    rw [hsynP] at this
    simp only [hsN]
    have e1 : (⟨min (r + 1) L, by omega⟩ : Fin (L + 1)) = (⟨r, hr⟩ : Fin L).succ := by
      ext; simp; omega
    have e2 : (⟨min r L, by omega⟩ : Fin (L + 1)) = (⟨r, hr⟩ : Fin L).castSucc := by
      ext; simp; omega
    rw [e1, e2]
    exact this
  have htele : ∀ r, r ≤ L → σ (AN r) (BN r) = sN r - sN 0 := by
    intro r
    induction r with
    | zero => intro _; simp only [hAN, hBN, Finset.range_zero, Finset.sum_empty]; rw [hσzero, sub_self]
    | succ r ih =>
      intro hr
      have hr' : r < L := by omega
      have eA : AN (r + 1) = AN r + aP ⟨r, hr'⟩ := by
        simp only [hAN, Finset.sum_range_succ, haE, dif_pos hr']
      have eB : BN (r + 1) = BN r + bP ⟨r, hr'⟩ := by
        simp only [hBN, Finset.sum_range_succ, hbE, dif_pos hr']
      rw [eA, eB, hσadd, ih (by omega), hsNstep r hr']
      abel
  have hsNwt : ∀ r, synWeight (sN r) ≤ t := by
    intro r
    have := hs ⟨min r L, by omega⟩
    simp only [realizableLE, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2
  have hdiffwt : ∀ r r', synWeight (sN r - sN r') ≤ 2 * t := by
    intro r r'
    have := synWeight_sub (sN r) (sN r')
    have h1 := hsNwt r
    have h2 := hsNwt r'
    omega
  -- exponents vanish off the supports
  have hoff : ∀ r v, v ∉ opSupport (d := fun _ : Fin n => 3) (P r) →
      (aP r v : ZMod 3) = 0 ∧ (bP r v : ZMod 3) = 0 := by
    intro r v hv
    rw [hPab r] at hv
    exact exps_zero_off_support _ _ _ (hcP0 r) v hv
  have hresfull : ∀ r, (∀ v, res (opSupport (d := fun _ : Fin n => 3) (P r)) (aP r) v ≡ aP r v [ZMOD 3]) ∧
      (∀ v, res (opSupport (d := fun _ : Fin n => 3) (P r)) (bP r) v ≡ bP r v [ZMOD 3]) := by
    intro r
    constructor
    · intro v
      simp only [res]
      split_ifs with hv
      · rfl
      · have := (hoff r v hv).1
        rw [← Int.cast_zero, zmod_eq_iff] at this
        exact this.symm
    · intro v
      simp only [res]
      split_ifs with hv
      · rfl
      · have := (hoff r v hv).2
        rw [← Int.cast_zero, zmod_eq_iff] at this
        exact this.symm
  -- the key subset bound
  have hbound : ∀ r (hr : r < L) (R' : Finset (Fin n)),
      R' ⊆ opSupport (d := fun _ : Fin n => 3) (P ⟨r, hr⟩) →
      synWeight ((sN r - sN 0) + σ (res R' (aP ⟨r, hr⟩)) (res R' (bP ⟨r, hr⟩))) ≤ w := by
    intro r hr R' hR'
    set R := opSupport (d := fun _ : Fin n => 3) (P ⟨r, hr⟩) with hR
    have hRq : R.card ≤ q := (hP ⟨r, hr⟩).2
    by_cases hc : R'.card ≤ q / 2
    · have h1 := synWeight_add (sN r - sN 0) (σ (res R' (aP ⟨r, hr⟩)) (res R' (bP ⟨r, hr⟩)))
      have h2 := hdiffwt r 0
      have h3 := hσres R' (aP ⟨r, hr⟩) (bP ⟨r, hr⟩)
      have h4 : R'.card * Δ ≤ q / 2 * Δ := Nat.mul_le_mul_right _ hc
      rw [hw]
      omega
    · push_neg at hc
      have hsplit : σ (res R' (aP ⟨r, hr⟩)) (res R' (bP ⟨r, hr⟩)) =
          σ (aP ⟨r, hr⟩) (bP ⟨r, hr⟩) - σ (res (R \ R') (aP ⟨r, hr⟩)) (res (R \ R') (bP ⟨r, hr⟩)) := by
        have e := hσcongr _ _ _ _ (hresfull ⟨r, hr⟩).1 (hresfull ⟨r, hr⟩).2
        rw [res_sdiff R R' hR', res_sdiff R R' hR', hσadd] at e
        rw [← e]
        abel
      have heq : (sN r - sN 0) + σ (res R' (aP ⟨r, hr⟩)) (res R' (bP ⟨r, hr⟩)) =
          (sN (r + 1) - sN 0) - σ (res (R \ R') (aP ⟨r, hr⟩)) (res (R \ R') (bP ⟨r, hr⟩)) := by
        rw [hsplit, hsNstep r hr]
        abel
      rw [heq]
      have h1 := synWeight_sub (sN (r + 1) - sN 0) (σ (res (R \ R') (aP ⟨r, hr⟩)) (res (R \ R') (bP ⟨r, hr⟩)))
      have h2 := hdiffwt (r + 1) 0
      have h3 := hσres (R \ R') (aP ⟨r, hr⟩) (bP ⟨r, hr⟩)
      have hcard : (R \ R').card ≤ q / 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hR']
        omega
      have h4 : (R \ R').card * Δ ≤ q / 2 * Δ := Nat.mul_le_mul_right _ hcard
      rw [hw]
      omega
  -- building the path
  have hgood : ∀ r, r ≤ L → ∃ c : ℂ, ‖c‖ = 1 ∧ Good S w (c • weyl (fun _ : Fin n => 3) (AN r) (BN r)) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨1, by simp, ?_⟩
      simp only [hAN, hBN, Finset.range_zero, Finset.sum_empty, one_smul]
      rw [weyl_zero_zero]
      exact good_one S w
    | succ r ih =>
      intro hr
      have hr' : r < L := by omega
      obtain ⟨c, hc, hG⟩ := ih (by omega)
      set a := aP ⟨r, hr'⟩ with ha
      set b := bP ⟨r, hr'⟩ with hb
      set R := opSupport (d := fun _ : Fin n => 3) (P ⟨r, hr'⟩) with hR
      have hinner : ∀ R' : Finset (Fin n), R' ⊆ R → ∃ c' : ℂ, ‖c'‖ = 1 ∧
          Good S w (c' • weyl (fun _ : Fin n => 3) (AN r + res R' a) (BN r + res R' b)) := by
        intro R'
        induction R' using Finset.induction_on with
        | empty =>
          intro _
          refine ⟨c, hc, ?_⟩
          rw [res_empty, res_empty, add_zero, add_zero]
          exact hG
        | insert v R' hv ih2 =>
          intro hsub
          obtain ⟨c', hc', hG'⟩ := ih2 ((Finset.subset_insert v R').trans hsub)
          set F := weyl (fun _ : Fin n => 3) (Pi.single v (a v)) (Pi.single v (b v)) with hF
          set phase := ph (∑ u, (Pi.single v (b v) : Fin n → ℤ) u * (AN r + res R' a) u) with hphase
          have hFC : F * (c' • weyl (fun _ : Fin n => 3) (AN r + res R' a) (BN r + res R' b)) =
              (c' * phase) • weyl (fun _ : Fin n => 3) (AN r + res (insert v R') a)
                (BN r + res (insert v R') b) := by
            rw [Matrix.mul_smul, hF, weyl_mul_weyl, smul_smul, res_insert R' v hv, res_insert R' v hv]
            congr 2
            · abel
            · abel
          have hnorm : ‖c' * phase‖ = 1 := by
            rw [norm_mul, hc', one_mul, hphase]
            unfold ph
            rw [Complex.norm_exp]
            simp
          refine ⟨c' * phase, hnorm, ?_⟩
          rw [← hFC]
          apply good_snoc S w c' hc' _ _ hG' F (single_site_support v _ _)
          · rw [hFC]; exact ⟨_, hnorm, _, _, rfl⟩
          · rw [hFC, swt_eq_synWeight, hσsyn _ (by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm),
              hσadd, htele r (by omega)]
            exact hbound r hr' (insert v R') hsub
      obtain ⟨c', hc', hG'⟩ := hinner R le_rfl
      refine ⟨c', hc', ?_⟩
      have eA : AN (r + 1) = AN r + a := by simp only [hAN, Finset.sum_range_succ, haE, dif_pos hr', ha]
      have eB : BN (r + 1) = BN r + b := by simp only [hBN, Finset.sum_range_succ, hbE, dif_pos hr', hb]
      rw [eA, eB]
      rw [weyl_congr (a := AN r + res R a) (a' := AN r + a) (b := BN r + res R b) (b' := BN r + b)
        (fun v => Int.ModEq.add_left _ ((hresfull ⟨r, hr'⟩).1 v))
        (fun v => Int.ModEq.add_left _ ((hresfull ⟨r, hr'⟩).2 v))] at hG'
      exact hG'
  obtain ⟨c, hc, T, path, h0, hgen, hsteps, hlast, hwts⟩ := hgood L le_rfl
  -- the loop product
  obtain ⟨cQ, hcQ, hQ⟩ := prod_rev_ofFn L P cP hcP aP bP hPab
  have hcQ0 : cQ ≠ 0 := fun h => by rw [h, norm_zero] at hcQ; norm_num at hcQ
  have hAL : AN L = ∑ r, aP r := by
    simp only [hAN, haE]
    rw [Finset.sum_range (fun r' => if h : r' < L then aP ⟨r', h⟩ else 0)]
    apply Finset.sum_congr rfl
    intro r _
    rw [dif_pos r.isLt]
  have hBL : BN L = ∑ r, bP r := by
    simp only [hBN, hbE]
    rw [Finset.sum_range (fun r' => if h : r' < L then bP ⟨r', h⟩ else 0)]
    apply Finset.sum_congr rfl
    intro r _
    rw [dif_pos r.isLt]
  set Q := ((List.ofFn P).reverse).prod with hQdef
  -- the loop commutes with every check
  have hsynQ : syndrome S Q = 0 := by
    rw [hQ, hσsyn _ hcQ0, ← hAL, ← hBL, htele L le_rfl]
    simp only [hsN, min_self]
    rw [show (⟨L, by omega⟩ : Fin (L + 1)) = Fin.last L from rfl, hclosed]
    rw [show (⟨min 0 L, by omega⟩ : Fin (L + 1)) = 0 by ext; simp, sub_self]
  have hcommQ : ∀ i, S i * Q = Q * S i := fun i =>
    syndrome_zero_comm S Q i (by rw [hsynQ]; rfl)
  by_contra hno
  have hlogQ : IsNontrivialLogical S Q := by
    refine ⟨⟨cQ, hcQ, _, _, hQ⟩, hcommQ, ?_⟩
    rintro ⟨c', g, hg, hQg⟩
    exact hno ⟨c', g, hg, hQg⟩
  -- the endpoint of the path is a scalar multiple of the loop
  have hend : path (Fin.last T) = (c / cQ) • Q := by
    rw [hlast, hQ, smul_smul, div_mul_cancel₀ c hcQ0, hAL, hBL]
  have hlogP : IsNontrivialLogical S (path (Fin.last T)) := by
    rw [hend]
    refine ⟨hgen _ |> fun h => by rw [hend] at h; exact h, fun i => ?_, ?_⟩
    · rw [Matrix.mul_smul, hcommQ i, Matrix.smul_mul]
    · rintro ⟨c', g, hg, hcg⟩
      apply hlogQ.2.2
      have hc0 : c / cQ ≠ 0 := div_ne_zero (fun h => by rw [h, norm_zero] at hc; norm_num at hc) hcQ0
      refine ⟨c' / (c / cQ), g, hg, ?_⟩
      calc Q = (c / cQ)⁻¹ • ((c / cQ) • Q) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
        _ = (c / cQ)⁻¹ • (c' • g) := by rw [hcg]
        _ = (c' / (c / cQ)) • g := by rw [smul_smul]; congr 1; ring
  have hle : energyBarrier S ≤ (w : ℕ∞) := by
    unfold energyBarrier
    refine iInf_le_of_le T (iInf_le_of_le path (iInf_le_of_le ⟨⟨h0, hgen, hsteps⟩, hlogP⟩ ?_))
    exact_mod_cast Finset.sup_le (fun j _ => hwts j)
  exact absurd hB (not_lt.mpr hle)

end NLTMGauged.Aux20

open NLTMGauged

theorem solution {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (S : κ → QtOp n)
    (k Δ t q : ℕ) (hS : IsQutritCode S k) (hk : 1 ≤ k) (hΔ : 1 ≤ Δ)
    (hinc : CheckIncidenceLE S Δ)
    (hB : ((2 * t + q / 2 * Δ : ℕ) : ℕ∞) < energyBarrier S)
    (L : ℕ) (P : Fin L → QtOp n)
    (hP : ∀ r, IsGenPauli (P r) ∧ (opSupport (d := fun _ : Fin n => 3) (P r)).card ≤ q)
    (s : Fin (L + 1) → (κ → ZMod 3)) (hs : ∀ r, s r ∈ realizableLE S t)
    (hstep : ∀ r : Fin L, s r.succ = s r.castSucc + syndrome S (P r))
    (hclosed : s (Fin.last L) = s 0) :
    ∃ c : ℂ, ∃ g ∈ stabGroup S, ((List.ofFn P).reverse).prod = c • g :=
  NLTMGauged.Aux20.main20 S k Δ t q hS hinc hB L P hP s hs hstep hclosed
