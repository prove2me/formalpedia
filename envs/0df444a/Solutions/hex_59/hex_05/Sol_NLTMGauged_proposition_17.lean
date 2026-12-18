-- Prove2me | solution 1 for NLTMGauged.proposition_17
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:18:06.536328+00:00
-- url     : https://prove2.me/submissions/d6be98cd-9ae1-4ed5-8af7-e3e9d2608d2c

import Mathlib
import Definitions.hex_dd.hex_7d.Def_NLTMGauged_SmallSetExpansion
import Definitions.hex_ea.hex_69.Def_NLTMGauged_TernaryCSS
import Definitions.hex_de.hex_ec.Def_NLTMGauged_EnergyBarrier

open Matrix

namespace NLTMGauged.Aux17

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

section Syndrome

variable {n mX mZ : ℕ}

theorem dvd_iff_zmod (u : Fin n → ZMod 3) (a : Fin n → ℤ) :
    (3 : ℤ) ∣ ∑ v, ((u v).val : ℤ) * a v ↔ (∑ v, u v * (a v : ZMod 3)) = 0 := by
  have key : ((∑ v, ((u v).val : ℤ) * a v : ℤ) : ZMod 3) = ∑ v, u v * (a v : ZMod 3) := by
    push_cast
    simp [ZMod.natCast_val]
  rw [← key, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

theorem swt_ge_Z (HX : Matrix (Fin mX) (Fin n) (ZMod 3)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 3))
    (a b : Fin n → ℤ) (c : ℂ) (hc : c ≠ 0) :
    hwt (HZ *ᵥ (fun v => (a v : ZMod 3))) ≤
      syndromeWeight (cssChecks HX HZ) (c • weyl (fun _ : Fin n => 3) a b) := by
  classical
  unfold hwt syndromeWeight
  apply Finset.card_le_card_of_injOn Sum.inr
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj ⊢
    simp only [cssChecks, Sum.elim_inr, zPauli]
    rw [Ne, Z_comm_iff a b _ c hc]
    intro hd
    apply hj
    have := (dvd_iff_zmod (HZ j) a).mp hd
    simpa [Matrix.mulVec, dotProduct] using this
  · intro j _ j' _ h
    exact Sum.inr_injective h

theorem swt_ge_X (HX : Matrix (Fin mX) (Fin n) (ZMod 3)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 3))
    (a b : Fin n → ℤ) (c : ℂ) (hc : c ≠ 0) :
    hwt (HX *ᵥ (fun v => (b v : ZMod 3))) ≤
      syndromeWeight (cssChecks HX HZ) (c • weyl (fun _ : Fin n => 3) a b) := by
  classical
  unfold hwt syndromeWeight
  apply Finset.card_le_card_of_injOn Sum.inl
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
    simp only [cssChecks, Sum.elim_inl, xPauli]
    rw [Ne, X_comm_iff a b _ c hc]
    intro hd
    apply hi
    have hd' : (3 : ℤ) ∣ ∑ v, (((HX i v).val : ℕ) : ℤ) * b v := by
      have : ∑ v, b v * (((HX i v).val : ℕ) : ℤ) = ∑ v, (((HX i v).val : ℕ) : ℤ) * b v :=
        Finset.sum_congr rfl (fun v _ => mul_comm _ _)
      rw [← this]; exact hd
    have := (dvd_iff_zmod (HX i) b).mp hd'
    simpa [Matrix.mulVec, dotProduct] using this
  · intro i _ i' _ h
    exact Sum.inl_injective h

/-- Commuting with every check forces the syndromes to vanish. -/
theorem syn_zero_of_comm (HX : Matrix (Fin mX) (Fin n) (ZMod 3)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 3))
    (a b : Fin n → ℤ) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ i, cssChecks HX HZ i * (c • weyl (fun _ : Fin n => 3) a b) =
      (c • weyl (fun _ : Fin n => 3) a b) * cssChecks HX HZ i) :
    HZ *ᵥ (fun v => (a v : ZMod 3)) = 0 ∧ HX *ᵥ (fun v => (b v : ZMod 3)) = 0 := by
  constructor
  · funext j
    have := h (Sum.inr j)
    simp only [cssChecks, Sum.elim_inr, zPauli] at this
    rw [Z_comm_iff a b _ c hc] at this
    have := (dvd_iff_zmod (HZ j) a).mp this
    simpa [Matrix.mulVec, dotProduct] using this
  · funext i
    have := h (Sum.inl i)
    simp only [cssChecks, Sum.elim_inl, xPauli] at this
    rw [X_comm_iff a b _ c hc] at this
    have hd' : (3 : ℤ) ∣ ∑ v, (((HX i v).val : ℕ) : ℤ) * b v := by
      have e : ∑ v, b v * (((HX i v).val : ℕ) : ℤ) = ∑ v, (((HX i v).val : ℕ) : ℤ) * b v :=
        Finset.sum_congr rfl (fun v _ => mul_comm _ _)
      rw [← e]; exact this
    have := (dvd_iff_zmod (HX i) b).mp hd'
    simpa [Matrix.mulVec, dotProduct] using this

end Syndrome

section Stab

variable {n mX mZ : ℕ}

theorem val_add_modEq (u u' : ZMod 3) :
    (((u + u').val : ℕ) : ℤ) ≡ ((u.val : ℕ) : ℤ) + ((u'.val : ℕ) : ℤ) [ZMOD 3] := by
  rw [ZMod.val_add]
  push_cast
  exact Int.mod_modEq _ 3

theorem xPauli_add (u u' : Fin n → ZMod 3) : xPauli (u + u') = xPauli u * xPauli u' := by
  ext x y
  unfold xPauli
  rw [X_mul_weyl_apply, weyl_apply]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Pi.add_apply]
  have e : ∀ v, ((y v : ℕ) : ℤ) + (((u v + u' v).val : ℕ) : ℤ) ≡
      ((y v : ℕ) : ℤ) + (((u v).val : ℕ) : ℤ) + (((u' v).val : ℕ) : ℤ) [ZMOD 3] := by
    intro v
    have := Int.ModEq.add_left ((y v : ℕ) : ℤ) (val_add_modEq (u v) (u' v))
    rw [← add_assoc] at this
    exact this
  have hiff : (∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + (((u v + u' v).val : ℕ) : ℤ) [ZMOD 3]) ↔
      (∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + (((u v).val : ℕ) : ℤ) + (((u' v).val : ℕ) : ℤ)
        [ZMOD 3]) :=
    ⟨fun h v => (h v).trans (e v), fun h v => (h v).trans (e v).symm⟩
  by_cases hc : ∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + (((u v).val : ℕ) : ℤ) +
      (((u' v).val : ℕ) : ℤ) [ZMOD 3]
  · rw [if_pos (hiff.mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]

theorem zmod_val_modEq (k : ℤ) : ((((k : ZMod 3).val : ℕ)) : ℤ) ≡ k [ZMOD 3] := by
  rw [ZMod.val_intCast]
  exact Int.mod_modEq k 3

theorem zPauli_add (u u' : Fin n → ZMod 3) : zPauli (u + u') = zPauli u * zPauli u' := by
  ext x y
  unfold zPauli
  rw [Z_mul_weyl_apply, weyl_apply, weyl_apply]
  simp only [Pi.zero_apply, add_zero, Pi.add_apply]
  by_cases hc : ∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) [ZMOD 3]
  · rw [if_pos hc, if_pos hc]
    have hxy : x = y := funext fun v => fin3_eq_of_modEq (hc v)
    subst hxy
    rw [← ph_add]
    apply ph_modEq
    rw [← Finset.sum_add_distrib]
    apply Int.ModEq.sum
    intro v _
    have := Int.ModEq.mul_right (((x v : ℕ) : ℤ)) (val_add_modEq (u v) (u' v))
    calc (((u v + u' v).val : ℕ) : ℤ) * ((x v : ℕ) : ℤ) ≡
        ((((u v).val : ℕ) : ℤ) + (((u' v).val : ℕ) : ℤ)) * ((x v : ℕ) : ℤ) [ZMOD 3] := this
      _ = _ := by ring
  · rw [if_neg hc, if_neg hc, mul_zero]

theorem xPauli_zero : xPauli (0 : Fin n → ZMod 3) = 1 := by
  ext x y
  unfold xPauli
  rw [weyl_apply, Matrix.one_apply]
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, add_zero, zero_mul,
    Finset.sum_const_zero, ph_zero]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro hc
    exact h (funext fun v => fin3_eq_of_modEq (hc v))

theorem zPauli_zero : zPauli (0 : Fin n → ZMod 3) = 1 := by
  ext x y
  unfold zPauli
  rw [weyl_apply, Matrix.one_apply]
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, add_zero, zero_mul,
    Finset.sum_const_zero, ph_zero]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro hc
    exact h (funext fun v => fin3_eq_of_modEq (hc v))

theorem weyl_split (a b : Fin n → ℤ) :
    weyl (fun _ : Fin n => 3) a b = xPauli (fun v => (a v : ZMod 3)) * zPauli (fun v => (b v : ZMod 3)) := by
  ext x y
  unfold xPauli zPauli
  rw [weyl_mul_Z_apply, weyl_apply, weyl_apply]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, ph_zero]
  have hiff : (∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + a v [ZMOD 3]) ↔
      (∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + ((((a v : ZMod 3)).val : ℕ) : ℤ) [ZMOD 3]) :=
    ⟨fun h v => (h v).trans (Int.ModEq.add_left _ (zmod_val_modEq (a v)).symm),
     fun h v => (h v).trans (Int.ModEq.add_left _ (zmod_val_modEq (a v)))⟩
  by_cases hc : ∀ v, ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + a v [ZMOD 3]
  · rw [if_pos hc, if_pos (hiff.mp hc), one_mul]
    apply ph_modEq
    apply Int.ModEq.sum
    intro v _
    exact Int.ModEq.mul_right _ (zmod_val_modEq (b v)).symm
  · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h)), zero_mul]

theorem xPauli_nsmul (k : ℕ) (u : Fin n → ZMod 3) : xPauli (k • u) = xPauli u ^ k := by
  induction k with
  | zero => rw [zero_smul, xPauli_zero, pow_zero]
  | succ k ih => rw [succ_nsmul, xPauli_add, ih, pow_succ]

theorem zPauli_nsmul (k : ℕ) (u : Fin n → ZMod 3) : zPauli (k • u) = zPauli u ^ k := by
  induction k with
  | zero => rw [zero_smul, zPauli_zero, pow_zero]
  | succ k ih => rw [succ_nsmul, zPauli_add, ih, pow_succ]

theorem x_mem (HX : Matrix (Fin mX) (Fin n) (ZMod 3)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 3))
    (u : Fin n → ZMod 3) (hu : u ∈ rowSpace HX) : xPauli u ∈ stabGroup (cssChecks HX HZ) := by
  show xPauli u ∈ Submonoid.closure (Set.range (cssChecks HX HZ))
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    exact Submonoid.subset_closure ⟨Sum.inl i, rfl⟩
  | zero => rw [xPauli_zero]; exact Submonoid.one_mem _
  | add u u' _ _ h1 h2 => rw [xPauli_add]; exact Submonoid.mul_mem _ h1 h2
  | smul c u _ h =>
    have : c • u = (c.val : ℕ) • u := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_zmod_val]
    rw [this, xPauli_nsmul]
    exact Submonoid.pow_mem _ h _

theorem z_mem (HX : Matrix (Fin mX) (Fin n) (ZMod 3)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 3))
    (u : Fin n → ZMod 3) (hu : u ∈ rowSpace HZ) : zPauli u ∈ stabGroup (cssChecks HX HZ) := by
  show zPauli u ∈ Submonoid.closure (Set.range (cssChecks HX HZ))
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    exact Submonoid.subset_closure ⟨Sum.inr i, rfl⟩
  | zero => rw [zPauli_zero]; exact Submonoid.one_mem _
  | add u u' _ _ h1 h2 => rw [zPauli_add]; exact Submonoid.mul_mem _ h1 h2
  | smul c u _ h =>
    have : c • u = (c.val : ℕ) • u := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_zmod_val]
    rw [this, zPauli_nsmul]
    exact Submonoid.pow_mem _ h _

theorem weyl_mem_stab (HX : Matrix (Fin mX) (Fin n) (ZMod 3)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 3))
    (a b : Fin n → ℤ) (ha : (fun v => (a v : ZMod 3)) ∈ rowSpace HX)
    (hb : (fun v => (b v : ZMod 3)) ∈ rowSpace HZ) :
    weyl (fun _ : Fin n => 3) a b ∈ stabGroup (cssChecks HX HZ) := by
  rw [weyl_split]
  exact Submonoid.mul_mem _ (x_mem HX HZ _ ha) (z_mem HX HZ _ hb)

end Stab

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

section Dist

variable {n : ℕ}

theorem hd_attained (y : Fin n → ZMod 3) (A : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    ∃ z ∈ A, hwt (y - z) = hdist y A := by
  have hne : ({w | ∃ z ∈ A, hwt (y - z) = w} : Set ℕ).Nonempty := ⟨_, 0, A.zero_mem, rfl⟩
  have := Nat.sInf_mem hne
  obtain ⟨z, hz, hw⟩ := this
  exact ⟨z, hz, hw⟩

theorem hd_le (y : Fin n → ZMod 3) (A : Submodule (ZMod 3) (Fin n → ZMod 3)) {z : Fin n → ZMod 3}
    (hz : z ∈ A) : hdist y A ≤ hwt (y - z) :=
  Nat.sInf_le ⟨z, hz, rfl⟩

theorem hwt_zero' : hwt (0 : Fin n → ZMod 3) = 0 := by
  classical
  unfold hwt
  simp

theorem hwt_eq_zero {u : Fin n → ZMod 3} (h : hwt u = 0) : u = 0 := by
  classical
  unfold hwt at h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  funext v
  by_contra hv
  exact h (Finset.mem_univ v) hv

theorem hd_zero (A : Submodule (ZMod 3) (Fin n → ZMod 3)) : hdist 0 A = 0 := by
  have := hd_le (0 : Fin n → ZMod 3) A A.zero_mem
  rw [sub_zero, hwt_zero'] at this
  omega

theorem mem_of_hd_zero {y : Fin n → ZMod 3} {A : Submodule (ZMod 3) (Fin n → ZMod 3)}
    (h : hdist y A = 0) : y ∈ A := by
  obtain ⟨z, hz, hw⟩ := hd_attained y A
  rw [h] at hw
  have := hwt_eq_zero hw
  rw [sub_eq_zero] at this
  rw [this]
  exact hz

theorem hd_sub (y : Fin n → ZMod 3) (A : Submodule (ZMod 3) (Fin n → ZMod 3)) {z : Fin n → ZMod 3}
    (hz : z ∈ A) : hdist (y - z) A = hdist y A := by
  apply le_antisymm
  · obtain ⟨z', hz', hw⟩ := hd_attained y A
    have := hd_le (y - z) A (A.sub_mem hz' hz)
    rw [show y - z - (z' - z) = y - z' by abel, hw] at this
    exact this
  · obtain ⟨z', hz', hw⟩ := hd_attained (y - z) A
    have := hd_le y A (A.add_mem hz' hz)
    rw [show y - (z' + z) = y - z - z' by abel, hw] at this
    exact this

theorem hwt_le_diff (u u' : Fin n → ZMod 3) :
    hwt u' ≤ hwt u + (Finset.univ.filter fun v => u v ≠ u' v).card := by
  classical
  unfold hwt
  calc (Finset.univ.filter fun v => u' v ≠ 0).card ≤
      ((Finset.univ.filter fun v => u v ≠ 0) ∪ (Finset.univ.filter fun v => u v ≠ u' v)).card := by
        apply Finset.card_le_card
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
        by_contra hc
        push_neg at hc
        exact hv (hc.2 ▸ hc.1)
    _ ≤ _ := Finset.card_union_le _ _

theorem hd_step (y y' : Fin n → ZMod 3) (A : Submodule (ZMod 3) (Fin n → ZMod 3))
    (h : (Finset.univ.filter fun v => y v ≠ y' v).card ≤ 1) : hdist y' A ≤ hdist y A + 1 := by
  classical
  obtain ⟨z, hz, hw⟩ := hd_attained y A
  have h1 := hd_le y' A hz
  have h2 := hwt_le_diff (y - z) (y' - z)
  have h3 : (Finset.univ.filter fun v => (y - z) v ≠ (y' - z) v) =
      (Finset.univ.filter fun v => y v ≠ y' v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, ne_eq, sub_left_inj]
  rw [h3, hw] at h2
  omega

/-- Discrete intermediate values. -/
theorem nat_ivt (g : ℕ → ℕ) (h0 : g 0 = 0) (T : ℕ) (hstep : ∀ i < T, g (i + 1) ≤ g i + 1) :
    ∀ K, K ≤ g T → ∃ i ≤ T, g i = K := by
  induction T with
  | zero =>
    intro K hK
    exact ⟨0, le_rfl, by rw [h0] at hK ⊢; omega⟩
  | succ T ih =>
    intro K hK
    by_cases h : K ≤ g T
    · obtain ⟨i, hi, hgi⟩ := ih (fun i hi => hstep i (by omega)) K h
      exact ⟨i, by omega, hgi⟩
    · have := hstep T (by omega)
      exact ⟨T + 1, le_rfl, by omega⟩

end Dist

section Start

variable {n : ℕ}

theorem start_zero (a b : Fin n → ℤ) (c : ℂ) (hc : c ≠ 0)
    (h : (1 : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) = c • weyl (fun _ : Fin n => 3) a b) :
    (∀ v, (a v : ZMod 3) = 0) ∧ (∀ v, (b v : ZMod 3) = 0) := by
  have ha : ∀ v, (a v : ZMod 3) = 0 := by
    intro v
    by_contra hne
    set y : Fin n → Fin 3 := fun _ => 0 with hy
    set x : Fin n → Fin 3 := fun w => c3 (((y w : ℕ) : ℤ) + a w) with hx
    have hxy : x ≠ y := by
      intro heq
      apply hne
      have h1 : ((x v : ℕ) : ℤ) ≡ ((y v : ℕ) : ℤ) + a v [ZMOD 3] := c3_modEq _
      rw [heq] at h1
      simp only [hy, Fin.val_zero, Nat.cast_zero, zero_add] at h1
      rw [← Int.cast_zero, zmod_eq_iff]
      exact h1.symm
    have := congrFun (congrFun h x) y
    rw [Matrix.one_apply_ne hxy, Matrix.smul_apply, smul_eq_mul] at this
    exact mul_ne_zero hc (weyl_apply_shift a b y) this.symm
  refine ⟨ha, ?_⟩
  have hdiag : ∀ y : Fin n → Fin 3, c * ph (∑ w, b w * ((y w : ℕ) : ℤ)) = 1 := by
    intro y
    have := congrFun (congrFun h y) y
    rw [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, weyl_apply, if_pos] at this
    · exact this.symm
    · intro w
      have : (a w : ZMod 3) = ((0 : ℤ) : ZMod 3) := by rw [ha w, Int.cast_zero]
      have h2 := (zmod_eq_iff _ _).mp this
      calc ((y w : ℕ) : ℤ) = ((y w : ℕ) : ℤ) + 0 := by ring
        _ ≡ ((y w : ℕ) : ℤ) + a w [ZMOD 3] := Int.ModEq.add_left _ h2.symm
  intro v
  have h0 := hdiag (fun _ => 0)
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, Finset.sum_const_zero, ph_zero, mul_one] at h0
  have h1 := hdiag (Function.update (fun _ => 0) v 1)
  rw [h0, one_mul] at h1
  have hs : ∑ w, b w * (((Function.update (fun _ : Fin n => (0 : Fin 3)) v 1 w : Fin 3) : ℕ) : ℤ) = b v := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hw
      rw [Function.update_of_ne hw]
      simp
    · intro h'; exact absurd (Finset.mem_univ v) h'
  rw [hs, ph_eq_one_iff] at h1
  rw [← Int.cast_zero, zmod_eq_iff]
  exact Int.modEq_zero_iff_dvd.mpr h1

end Start

section Main

variable {n mX mZ : ℕ}

theorem rowX_ker (HX : Matrix (Fin mX) (Fin n) (ZMod 3)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 3))
    (h : HX * HZᵀ = 0) (z : Fin n → ZMod 3) (hz : z ∈ rowSpace HX) : HZ *ᵥ z = 0 := by
  induction hz using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    funext j
    have := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← this]
    apply Finset.sum_congr rfl
    intro v _
    ring
  | zero => exact Matrix.mulVec_zero _
  | add u u' _ _ h1 h2 => rw [Matrix.mulVec_add, h1, h2, add_zero]
  | smul c u _ h1 => rw [Matrix.mulVec_smul, h1, smul_zero]

theorem rowZ_ker (HX : Matrix (Fin mX) (Fin n) (ZMod 3)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 3))
    (h : HX * HZᵀ = 0) (z : Fin n → ZMod 3) (hz : z ∈ rowSpace HZ) : HX *ᵥ z = 0 := by
  induction hz using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j, rfl⟩ := hu
    funext i
    have := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact this
  | zero => exact Matrix.mulVec_zero _
  | add u u' _ _ h1 h2 => rw [Matrix.mulVec_add, h1, h2, add_zero]
  | smul c u _ h1 => rw [Matrix.mulVec_smul, h1, smul_zero]

/-- The core estimate along a path of syndromes. -/
theorem core_bound {m' : ℕ} (H : Matrix (Fin m') (Fin n) (ZMod 3))
    (A : Submodule (ZMod 3) (Fin n → ZMod 3)) (hHA : ∀ z ∈ A, H *ᵥ z = 0)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hn : 0 < (n : ℝ))
    (hsse : ∀ y : Fin n → ZMod 3, (hwt y : ℝ) ≤ α * n → β * (hdist y A : ℝ) / n ≤ (hwt (H *ᵥ y) : ℝ) / m')
    (T : ℕ) (u : Fin (T + 1) → Fin n → ZMod 3) (h0 : u 0 = 0)
    (hstep : ∀ j : Fin T, (Finset.univ.filter fun v => u j.castSucc v ≠ u j.succ v).card ≤ 1)
    (hT : u (Fin.last T) ∉ A) (hHT : H *ᵥ u (Fin.last T) = 0) :
    ∃ j, β * (⌊α * n / 2⌋₊ : ℝ) / n * m' ≤ (hwt (H *ᵥ u j) : ℝ) := by
  classical
  -- the endpoint is far from `A`
  have hfar : α * n < (hdist (u (Fin.last T)) A : ℝ) := by
    by_contra hle
    push_neg at hle
    obtain ⟨z, hz, hw⟩ := hd_attained (u (Fin.last T)) A
    have hy := hsse (u (Fin.last T) - z) (by rw [hw]; exact hle)
    rw [Matrix.mulVec_sub, hHT, hHA z hz, sub_zero, hwt_zero', Nat.cast_zero, zero_div,
      hd_sub _ A hz] at hy
    have h1 : (hdist (u (Fin.last T)) A : ℝ) ≤ 0 := by
      by_contra hpos
      push_neg at hpos
      have : 0 < β * (hdist (u (Fin.last T)) A : ℝ) / n := by positivity
      linarith
    have h2 : hdist (u (Fin.last T)) A = 0 := by exact_mod_cast le_antisymm h1 (Nat.cast_nonneg _)
    exact hT (mem_of_hd_zero h2)
  -- intermediate values
  set g : ℕ → ℕ := fun i => hdist (u ⟨min i T, by omega⟩) A with hg
  have hg0 : g 0 = 0 := by
    simp only [hg, Nat.zero_min]
    rw [show (⟨0, by omega⟩ : Fin (T + 1)) = 0 from rfl, h0]
    exact hd_zero A
  have hgstep : ∀ i < T, g (i + 1) ≤ g i + 1 := by
    intro i hi
    simp only [hg]
    have e1 : (⟨min (i + 1) T, by omega⟩ : Fin (T + 1)) = (⟨i, hi⟩ : Fin T).succ := by
      ext; simp; omega
    have e2 : (⟨min i T, by omega⟩ : Fin (T + 1)) = (⟨i, hi⟩ : Fin T).castSucc := by
      ext; simp; omega
    rw [e1, e2]
    exact hd_step _ _ A (hstep ⟨i, hi⟩)
  set K := ⌊α * n / 2⌋₊ with hK
  have hKle : (K : ℝ) ≤ α * n / 2 := Nat.floor_le (by positivity)
  have hKT : K ≤ g T := by
    have : (K : ℝ) < (g T : ℝ) := by
      simp only [hg, min_self]
      rw [show (⟨T, by omega⟩ : Fin (T + 1)) = Fin.last T from rfl]
      have : α * n / 2 < α * n := by linarith [mul_pos hα hn]
      linarith
    exact_mod_cast this.le
  obtain ⟨i, hi, hgi⟩ := nat_ivt g hg0 T hgstep K hKT
  refine ⟨⟨i, by omega⟩, ?_⟩
  have hgi' : hdist (u ⟨i, by omega⟩) A = K := by
    simp only [hg, Nat.min_eq_left hi] at hgi
    exact hgi
  obtain ⟨z, hz, hw⟩ := hd_attained (u ⟨i, by omega⟩) A
  have hy := hsse (u ⟨i, by omega⟩ - z) (by
    rw [hw, hgi']
    have : α * n / 2 ≤ α * n := by linarith [mul_pos hα hn]
    linarith)
  rw [Matrix.mulVec_sub, hHA z hz, sub_zero, hd_sub _ A hz, hgi'] at hy
  by_cases hm : m' = 0
  · subst hm; simp
  · have hm' : (0 : ℝ) < m' := by exact_mod_cast Nat.pos_of_ne_zero hm
    rw [le_div_iff₀ hm'] at hy
    calc β * (K : ℝ) / n * m' = β * (K : ℝ) / n * m' := rfl
      _ ≤ _ := hy

end Main

section Final

variable {n mX mZ : ℕ}

theorem path_bound (HX : Matrix (Fin mX) (Fin n) (ZMod 3)) (HZ : Matrix (Fin mZ) (Fin n) (ZMod 3))
    (hcss : HX * HZᵀ = 0) (α β : ℝ) (hsse : SmallSetExpansion HX HZ α β) (hn : 0 < (n : ℝ))
    (T : ℕ) (P : Fin (T + 1) → QtOp n) (hpath : IsSingleSitePath P)
    (hlog : IsNontrivialLogical (cssChecks HX HZ) (P (Fin.last T))) :
    β * ((min mX mZ : ℕ) : ℝ) / n * ⌊α * n / 2⌋₊ ≤
      ((Finset.univ.sup fun j => syndromeWeight (cssChecks HX HZ) (P j) : ℕ) : ℝ) := by
  classical
  obtain ⟨hα0, _, hβ0, hsse'⟩ := hsse
  choose c hc a b hab using hpath.2.1
  have hc0 : ∀ j, c j ≠ 0 := fun j h => by have := hc j; rw [h, norm_zero] at this; norm_num at this
  set abar : Fin (T + 1) → Fin n → ZMod 3 := fun j v => (a j v : ZMod 3) with habar
  set bbar : Fin (T + 1) → Fin n → ZMod 3 := fun j v => (b j v : ZMod 3) with hbbar
  -- start
  have hst := start_zero (a 0) (b 0) (c 0) (hc0 0) (by rw [← hab 0]; exact hpath.1.symm)
  have ha0 : abar 0 = 0 := funext fun v => hst.1 v
  have hb0 : bbar 0 = 0 := funext fun v => hst.2 v
  -- steps
  have hstepAB : ∀ j : Fin T, ∀ v, (abar j.castSucc v ≠ abar j.succ v ∨ bbar j.castSucc v ≠ bbar j.succ v) →
      v ∈ opSupport (d := fun _ : Fin n => 3) (P j.succ * (P j.castSucc)ᴴ) := by
    intro j v hv
    by_contra hns
    rw [hab j.succ, hab j.castSucc] at hns
    have := step_support (a j.succ) (b j.succ) (a j.castSucc) (b j.castSucc) (c j.succ) (c j.castSucc)
      (hc0 _) (hc0 _) v hns
    rcases hv with hv | hv
    · exact hv this.1.symm
    · exact hv this.2.symm
  have hstepA : ∀ j : Fin T, (Finset.univ.filter fun v => abar j.castSucc v ≠ abar j.succ v).card ≤ 1 := by
    intro j
    refine le_trans (Finset.card_le_card ?_) (hpath.2.2 j)
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hstepAB j v (Or.inl hv)
  have hstepB : ∀ j : Fin T, (Finset.univ.filter fun v => bbar j.castSucc v ≠ bbar j.succ v).card ≤ 1 := by
    intro j
    refine le_trans (Finset.card_le_card ?_) (hpath.2.2 j)
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hstepAB j v (Or.inr hv)
  -- the logical endpoint
  have hcomm : ∀ i, cssChecks HX HZ i * (c (Fin.last T) • weyl (fun _ : Fin n => 3) (a (Fin.last T)) (b (Fin.last T))) =
      (c (Fin.last T) • weyl (fun _ : Fin n => 3) (a (Fin.last T)) (b (Fin.last T))) * cssChecks HX HZ i := by
    intro i; rw [← hab]; exact hlog.2.1 i
  obtain ⟨hZT, hXT⟩ := syn_zero_of_comm HX HZ _ _ _ (hc0 _) hcomm
  have hnot : ¬ (abar (Fin.last T) ∈ rowSpace HX ∧ bbar (Fin.last T) ∈ rowSpace HZ) := by
    rintro ⟨h1, h2⟩
    apply hlog.2.2
    exact ⟨c (Fin.last T), _, weyl_mem_stab HX HZ _ _ h1 h2, hab _⟩
  -- the bound at some step
  have hfinal : ∀ j : Fin (T + 1), ∀ m' : ℕ, (min mX mZ : ℕ) ≤ m' →
      β * (⌊α * n / 2⌋₊ : ℝ) / n * m' ≤ (syndromeWeight (cssChecks HX HZ) (P j) : ℝ) →
      β * ((min mX mZ : ℕ) : ℝ) / n * ⌊α * n / 2⌋₊ ≤
        ((Finset.univ.sup fun j => syndromeWeight (cssChecks HX HZ) (P j) : ℕ) : ℝ) := by
    intro j m' hm' hb
    have h1 : (syndromeWeight (cssChecks HX HZ) (P j) : ℝ) ≤
        ((Finset.univ.sup fun j => syndromeWeight (cssChecks HX HZ) (P j) : ℕ) : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun j => syndromeWeight (cssChecks HX HZ) (P j)) (Finset.mem_univ j)
    have h2 : β * ((min mX mZ : ℕ) : ℝ) / n * ⌊α * n / 2⌋₊ ≤ β * (⌊α * n / 2⌋₊ : ℝ) / n * m' := by
      have : ((min mX mZ : ℕ) : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'
      have hK0 : (0 : ℝ) ≤ (⌊α * n / 2⌋₊ : ℝ) := Nat.cast_nonneg _
      calc β * ((min mX mZ : ℕ) : ℝ) / n * ⌊α * n / 2⌋₊ =
          (β * ⌊α * n / 2⌋₊ / n) * ((min mX mZ : ℕ) : ℝ) := by ring
        _ ≤ (β * ⌊α * n / 2⌋₊ / n) * m' := by
            apply mul_le_mul_of_nonneg_left this
            positivity
    linarith
  by_cases hA : abar (Fin.last T) ∈ rowSpace HX
  · have hB : bbar (Fin.last T) ∉ rowSpace HZ := fun hB => hnot ⟨hA, hB⟩
    obtain ⟨j, hj⟩ := core_bound HX (rowSpace HZ) (rowZ_ker HX HZ hcss) α β hα0 hβ0 hn
      (fun y hy => (hsse' y hy).2) T bbar hb0 hstepB hB hXT
    apply hfinal j mX (min_le_left _ _)
    refine le_trans hj ?_
    rw [hab j]
    exact_mod_cast swt_ge_X HX HZ (a j) (b j) (c j) (hc0 j)
  · obtain ⟨j, hj⟩ := core_bound HZ (rowSpace HX) (rowX_ker HX HZ hcss) α β hα0 hβ0 hn
      (fun y hy => (hsse' y hy).1) T abar ha0 hstepA hA hZT
    apply hfinal j mZ (min_le_right _ _)
    refine le_trans hj ?_
    rw [hab j]
    exact_mod_cast swt_ge_Z HX HZ (a j) (b j) (c j) (hc0 j)

theorem main17 (n mX mZ k : ℕ) (HX : Matrix (Fin mX) (Fin n) (ZMod 3))
    (HZ : Matrix (Fin mZ) (Fin n) (ZMod 3)) (hcss : IsTernaryCSS HX HZ k) (hk : 1 ≤ k)
    (α β cm : ℝ) (hsse : SmallSetExpansion HX HZ α β) (hcm : 0 < cm)
    (hm : cm * n ≤ (min mX mZ : ℕ)) (hn : 4 / α ≤ n) :
    ENNReal.ofReal (β * ((min mX mZ : ℕ) : ℝ) / n * ⌊α * n / 2⌋₊) ≤
        ((energyBarrier (cssChecks HX HZ) : ℕ∞) : ENNReal) ∧
      α * β * cm / 4 * n ≤ β * ((min mX mZ : ℕ) : ℝ) / n * ⌊α * n / 2⌋₊ := by
  have hα0 : 0 < α := hsse.1
  have hβ0 : 0 < β := hsse.2.2.1
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  constructor
  · set B := β * ((min mX mZ : ℕ) : ℝ) / n * ⌊α * n / 2⌋₊ with hB
    have hN : ((⌈B⌉₊ : ℕ) : ℕ∞) ≤ energyBarrier (cssChecks HX HZ) := by
      unfold energyBarrier
      refine le_iInf fun T => le_iInf fun P => le_iInf fun hcond => ?_
      have := path_bound HX HZ hcss.1 α β hsse hn0 T P hcond.1 hcond.2
      exact_mod_cast Nat.ceil_le.mpr this
    calc ENNReal.ofReal B ≤ ENNReal.ofReal (⌈B⌉₊ : ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil B)
      _ = (((⌈B⌉₊ : ℕ) : ℕ∞) : ENNReal) := by rw [ENNReal.ofReal_natCast]; rfl
      _ ≤ _ := ENat.toENNReal_le.mpr hN
  · have hK : α * n / 4 ≤ (⌊α * n / 2⌋₊ : ℝ) := by
      have h1 : α * n / 2 - 1 < (⌊α * n / 2⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one (α * n / 2)
        linarith
      have h2 : 4 ≤ α * n := by
        rw [div_le_iff₀ hα0] at hn
        linarith
      linarith
    have hmin : cm * n ≤ ((min mX mZ : ℕ) : ℝ) := hm
    calc α * β * cm / 4 * n = β * (cm * n) / n * (α * n / 4) := by field_simp
      _ ≤ β * ((min mX mZ : ℕ) : ℝ) / n * (α * n / 4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply div_le_div_of_nonneg_right _ hn0.le
          exact mul_le_mul_of_nonneg_left hmin hβ0.le
      _ ≤ β * ((min mX mZ : ℕ) : ℝ) / n * ⌊α * n / 2⌋₊ := by
          apply mul_le_mul_of_nonneg_left hK
          positivity

end Final

end NLTMGauged.Aux17

open NLTMGauged

theorem solution (n mX mZ k : ℕ) (HX : Matrix (Fin mX) (Fin n) (ZMod 3))
    (HZ : Matrix (Fin mZ) (Fin n) (ZMod 3)) (hcss : IsTernaryCSS HX HZ k) (hk : 1 ≤ k)
    (α β cm : ℝ) (hsse : SmallSetExpansion HX HZ α β) (hcm : 0 < cm)
    (hm : cm * n ≤ (min mX mZ : ℕ)) (hn : 4 / α ≤ n) :
    ENNReal.ofReal (β * ((min mX mZ : ℕ) : ℝ) / n * ⌊α * n / 2⌋₊) ≤
        ((energyBarrier (cssChecks HX HZ) : ℕ∞) : ENNReal) ∧
      α * β * cm / 4 * n ≤ β * ((min mX mZ : ℕ) : ℝ) / n * ⌊α * n / 2⌋₊ :=
  NLTMGauged.Aux17.main17 n mX mZ k HX HZ hcss hk α β cm hsse hcm hm hn
