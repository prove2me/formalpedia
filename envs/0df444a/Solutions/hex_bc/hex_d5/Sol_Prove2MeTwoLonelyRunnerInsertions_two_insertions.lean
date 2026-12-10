-- Prove2me | solution 1 for Prove2MeTwoLonelyRunnerInsertions.two_insertions
-- status  : ACCEPTED   (prove)
-- author  : @sakusakushiitake
-- created : 2026-12-10T12:47:44.763783+00:00
-- url     : https://prove2.me/submissions/5c6ed1a7-bb91-4c56-bf8f-460fc283ed85

import Mathlib
import Definitions.hex_c0.hex_59.Def_Prove2MeTwoLonelyRunnerInsertions

/- Adapted from 1337isnot1337/solved-conjectures, commit
523f5e19c44cc03b583527c1ba16bd55fa7207d7, lean/Conjectures/Loneliness*.lean.
https://github.com/1337isnot1337/solved-conjectures/tree/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures
Selected distance lemmas, the two-speed argument and rational certificates
are assembled here for the official phaseDistance definition.

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace Loneliness
noncomputable def distance (x : ℝ) : ℝ := |x - (round x : ℝ)|

theorem distance_le_int (x : ℝ) (k : ℤ) : distance x ≤ |x - k| := round_le x k

theorem distance_lower_of_cell {x r : ℝ} {k : ℤ}
    (hl : r ≤ x - k) (hu : x - k ≤ 1 - r) : r ≤ distance x := by
  rcases le_or_gt (round x) k with hk | hk
  · have hk' : (round x : ℝ) ≤ k := by exact_mod_cast hk
    exact le_trans (by linarith : r ≤ x - round x) (le_abs_self _)
  · have hki : k + 1 ≤ round x := by omega
    have hk' : (k : ℝ) + 1 ≤ round x := by exact_mod_cast hki
    exact le_trans (by linarith : r ≤ -(x - round x)) (neg_le_abs _)

theorem distance_int_sub (n : ℤ) (x : ℝ) : distance ((n:ℝ)-x) = distance x := by
  have aux (y : ℝ) : distance ((n:ℝ)-y) ≤ distance y := by
    refine (distance_le_int _ (n - round y)).trans_eq ?_
    rw [Int.cast_sub, show (n:ℝ)-y-(n-round y) = -(y-round y) by ring, abs_neg]
    rfl
  exact le_antisymm (aux x) (by simpa using aux ((n:ℝ)-x))

def LowerCertificate : List ℕ → ℚ → ℚ → List ℤ → Prop
  | [], _, _, [] => True
  | d :: ds, r, t, k :: ks =>
    r ≤ (d : ℚ) * t - k ∧ (d : ℚ) * t - k ≤ 1 - r ∧ LowerCertificate ds r t ks
  | _, _, _, _ => False

instance (ds : List ℕ) (r t : ℚ) (ks : List ℤ) :
    Decidable (LowerCertificate ds r t ks) := by
  induction ds generalizing ks with
  | nil => cases ks <;> simp only [LowerCertificate] <;> infer_instance
  | cons d ds ih =>
    cases ks with
    | nil => exact isFalse id
    | cons k ks =>
      unfold LowerCertificate
      exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (ih ks))

theorem lowerCertificate_sound {ds : List ℕ} {r t : ℚ} {ks : List ℤ}
    (h : LowerCertificate ds r t ks) :
    ∀ d ∈ ds, (r : ℝ) ≤ distance (d * (t : ℝ)) := by
  induction ds generalizing ks with
  | nil => simp
  | cons d ds ih =>
    cases ks with
    | nil => exact False.elim h
    | cons k ks =>
      rcases h with ⟨hl, hu, htail⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · apply distance_lower_of_cell (k := k)
        · exact_mod_cast hl
        · exact_mod_cast hu
      · exact ih htail e he

theorem distance_le_add (x y : ℝ) : distance x ≤ |x - y| + distance y := by
  calc
    distance x ≤ |x - (round y : ℝ)| := distance_le_int x (round y)
    _ = |(x - y) + (y - (round y : ℝ))| := by congr 1; ring
    _ ≤ |x - y| + |y - (round y : ℝ)| := abs_add_le _ _

theorem lipschitz_distance : LipschitzWith 1 distance := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have hxy := distance_le_add x y
  have hyx := distance_le_add y x
  rw [abs_sub_comm y x] at hyx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem continuous_distance : Continuous distance := lipschitz_distance.continuous


theorem distance_int_div (p n : ℤ) (hn : 0 < n) :
    distance ((p : ℝ) / n) =
      ((min (p % n) (n - p % n) : ℤ) : ℝ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfract : Int.fract ((p : ℝ) / n) = ((p % n : ℤ) : ℝ) / n := by
    have hnN : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.le
    have hnC : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast hnN
    have h := (Int.fract_div_intCast_eq_div_intCast_mod (m := p) (n := n.toNat) :
      Int.fract ((p : ℝ) / n.toNat) = ((p % (n.toNat : ℤ) : ℤ) : ℝ) / n.toNat)
    simpa only [hnN, hnC] using h
  rw [distance, abs_sub_round_eq_min, hfract]
  have hsub : (1 : ℝ) - ((p % n : ℤ) : ℝ) / n =
      ((n - p % n : ℤ) : ℝ) / n := by
    push_cast
    rw [sub_div, div_self hnR.ne']
  rw [hsub, Int.cast_min]
  exact min_div_div_right hnR.le _ _

end Loneliness


namespace Loneliness.CriticalFamilies

theorem distance_neg (x : ℝ) : distance (-x) = distance x := by
  simpa using distance_int_sub 0 x

theorem distance_add_int (x : ℝ) (n : ℤ) : distance (x + n) = distance x := by
  calc
    distance (x + n) = distance ((n : ℝ) - (-x)) := by congr 1; ring
    _ = distance (-x) := distance_int_sub n (-x)
    _ = distance x := distance_neg x


end Loneliness.CriticalFamilies

namespace Loneliness.Modular
def folded (m a : ℕ) : ℕ := min (a % m) (m - a % m)
theorem distance_nat_div (a m : ℕ) (hm : 0 < m) :
    distance ((a : ℝ) / m) = (folded m a : ℝ) / m := by
  have h := distance_int_div (a : ℤ) (m : ℤ) (by exact_mod_cast hm)
  have hmod : a % m ≤ m := (Nat.mod_lt a hm).le
  simpa only [← Int.natCast_emod, Nat.cast_min, Nat.cast_sub hmod,
    Int.cast_natCast, Int.cast_min, Int.cast_sub, folded] using h


end Loneliness.Modular

/-! Literal interval certificates for two unrestricted added speeds.
The second speed is unbounded: an interval of width at least `2*δ/v`
always contains a point whose `v`-phase has distance at least `δ`.
No sampled-time maximum is used. -/

namespace Loneliness.TwoInsertions

noncomputable section

def window (p : ℕ) : Set ℝ := Set.Icc (1 / (p + 2 : ℝ)) (1 / (p : ℝ))

def TwoSpeedWindow (p b c : ℕ) : Prop :=
  ∃ t ∈ window p,
    1 / (p + 2 : ℝ) ≤ distance ((b : ℝ) * t) ∧
    1 / (p + 2 : ℝ) ≤ distance ((c : ℝ) * t)

theorem exists_good_on_interval (v a b δ : ℝ) (hv : 0 < v)
    (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2) (hwidth : 2*δ/v ≤ b-a) :
    ∃ t ∈ Set.Icc a b, δ ≤ distance (v*t) := by
  have hab : a ≤ b := by
    have hn : 0 ≤ 2*δ/v := by positivity
    linarith
  by_cases hgood : δ ≤ distance (v*a)
  · exact ⟨a, ⟨le_rfl, hab⟩, hgood⟩
  · have hbad : |v*a - (round (v*a) : ℝ)| < δ := lt_of_not_ge hgood
    obtain ⟨hl, hu⟩ := abs_lt.mp hbad
    let z : ℤ := round (v*a)
    let t : ℝ := ((z : ℝ)+δ)/v
    have hscaled : 2*δ ≤ (b-a)*v := (div_le_iff₀ hv).mp hwidth
    have hvt : v*t = (z : ℝ)+δ := by
      dsimp [t]
      field_simp [ne_of_gt hv]
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · apply (le_div_iff₀ hv).mpr
      dsimp [z]
      nlinarith
    · apply (div_le_iff₀ hv).mpr
      dsimp [z]
      nlinarith
    · apply distance_lower_of_cell (k := z)
      · rw [hvt]
        linarith
      · rw [hvt]
        linarith

theorem twoSpeedWindow_symm {p b c : ℕ} (h : TwoSpeedWindow p b c) :
    TwoSpeedWindow p c b := by
  obtain ⟨t, ht, hb, hc⟩ := h
  exact ⟨t, ht, hc, hb⟩

end

structure IntervalCertificate where
  left : ℚ
  right : ℚ
  shift : ℤ
  cutoff : ℕ
  deriving DecidableEq, Repr

def IntervalCertificate.Valid (p b : ℕ) (a : IntervalCertificate) : Prop :=
  1 / (p + 2 : ℚ) ≤ a.left ∧ a.left ≤ a.right ∧
  a.right ≤ 1 / (p : ℚ) ∧
  1 / (p + 2 : ℚ) ≤ (b : ℚ)*a.left-a.shift ∧
  (b : ℚ)*a.right-a.shift ≤ 1-1/(p+2 : ℚ) ∧
  0 < a.cutoff ∧ 2 ≤ (p+2 : ℚ)*a.cutoff*(a.right-a.left)

instance (p b : ℕ) (a : IntervalCertificate) : Decidable (a.Valid p b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem IntervalCertificate.good {p b : ℕ} {a : IntervalCertificate}
    (h : a.Valid p b) {t : ℝ} (ht : t ∈ Set.Icc (a.left : ℝ) a.right) :
    1/(p+2 : ℝ) ≤ distance ((b : ℝ)*t) := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hl : 1/(p+2 : ℝ) ≤ (b : ℝ)*(a.left : ℝ)-a.shift := by
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_natCast, Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast] using
      (Rat.cast_le (K := ℝ)).mpr h.2.2.2.1
  have hu : (b : ℝ)*(a.right : ℝ)-a.shift ≤ 1-1/(p+2 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_natCast, Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast] using
      (Rat.cast_le (K := ℝ)).mpr h.2.2.2.2.1
  apply distance_lower_of_cell (k := a.shift)
  · nlinarith [mul_le_mul_of_nonneg_left ht.1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left ht.2 hb]

theorem IntervalCertificate.unbounded_second {p b c : ℕ} {a : IntervalCertificate}
    (hp : 3 ≤ p) (h : a.Valid p b) (hc : a.cutoff ≤ c) : TwoSpeedWindow p b c := by
  have hcpos : 0 < c := lt_of_lt_of_le h.2.2.2.2.2.1 hc
  have hcr : (0 : ℝ) < c := by exact_mod_cast hcpos
  have hq : (0 : ℝ) < p+2 := by positivity
  have hq2 : (2 : ℝ) ≤ p+2 := by
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hwidth : 2*(1/(p+2 : ℝ))/(c : ℝ) ≤ (a.right : ℝ)-a.left := by
    have hscale : (2 : ℝ) ≤ (p+2 : ℝ)*(a.cutoff : ℝ)*
        ((a.right : ℝ)-(a.left : ℝ)) := by exact_mod_cast h.2.2.2.2.2.2
    have hnonneg : (0 : ℝ) ≤ (a.right : ℝ)-a.left := by
      exact_mod_cast sub_nonneg.mpr h.2.1
    have hcut : (a.cutoff : ℝ) ≤ c := by exact_mod_cast hc
    have hbound := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcut hq.le) hnonneg
    apply (div_le_iff₀ hcr).mpr
    have hdiv : 2/(p+2 : ℝ) ≤ ((a.right : ℝ)-a.left)*(c : ℝ) :=
      (div_le_iff₀ hq).mpr (by nlinarith)
    simpa only [one_div, div_eq_mul_inv, one_mul] using hdiv
  obtain ⟨t, ht, hct⟩ := exists_good_on_interval (c : ℝ) a.left a.right
    (1/(p+2 : ℝ)) hcr (by positivity)
    ((one_div_le_one_div_of_le (by norm_num) hq2)) hwidth
  refine ⟨t, ⟨?_, ?_⟩, IntervalCertificate.good h ht, hct⟩
  · have hl : 1/(p+2 : ℝ) ≤ (a.left : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat,
        Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr h.1
    exact hl.trans ht.1
  · have hu : (a.right : ℝ) ≤ 1/(p : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
        (Rat.cast_le (K := ℝ)).mpr h.2.2.1
    exact ht.2.trans hu

structure PairCertificate where
  time : ℚ
  firstShift : ℤ
  secondShift : ℤ
  deriving DecidableEq, Repr

def PairCertificate.Valid (p b c : ℕ) (a : PairCertificate) : Prop :=
  1/(p+2 : ℚ) ≤ a.time ∧ a.time ≤ 1/(p : ℚ) ∧
  LowerCertificate [b,c] (1/(p+2 : ℚ)) a.time [a.firstShift,a.secondShift]

instance (p b c : ℕ) (a : PairCertificate) : Decidable (a.Valid p b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem PairCertificate.sound {p b c : ℕ} {a : PairCertificate}
    (h : a.Valid p b c) : TwoSpeedWindow p b c := by
  refine ⟨a.time, ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr h.1
  · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ)).mpr h.2.1
  · have hgood := lowerCertificate_sound h.2.2 b (by simp)
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_natCast] using hgood
  · have hgood := lowerCertificate_sound h.2.2 c (by simp)
    simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_natCast] using hgood

end Loneliness.TwoInsertions

/-! A finite row proves an unbounded second-speed statement. It stores one
good interval for the first speed and exact witnesses only below the
proved interval cutoff. -/

namespace Loneliness.TwoInsertions

structure BaseRow where
  interval : IntervalCertificate
  witnesses : List PairCertificate
  deriving DecidableEq, Repr

def BaseRow.Valid (p b : ℕ) (r : BaseRow) : Prop :=
  r.interval.Valid p b ∧ r.interval.cutoff ≤ b+r.witnesses.length ∧
    ∀ i : Fin r.witnesses.length, (r.witnesses.get i).Valid p b (b+i.val)

instance (p b : ℕ) (r : BaseRow) : Decidable (r.Valid p b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem BaseRow.sound {p b c : ℕ} {r : BaseRow}
    (hp : 3 ≤ p) (h : r.Valid p b) (hbc : b ≤ c) : TwoSpeedWindow p b c := by
  by_cases hc : r.interval.cutoff ≤ c
  · exact IntervalCertificate.unbounded_second hp h.1 hc
  · have hi : c-b < r.witnesses.length := by
      have hlength := h.2.1
      omega
    let i : Fin r.witnesses.length := ⟨c-b, hi⟩
    have hgood := PairCertificate.sound (h.2.2 i)
    have he : b+i.val = c := by dsimp [i]; omega
    rwa [he] at hgood

def smallBound (p : ℕ) : ℕ := 2*p*(p+2)/(p-2)

theorem checked_rows_sound (p : ℕ) (rows : List BaseRow)
    (hp : 3 ≤ p) (hsize : rows.length = smallBound p)
    (hvalid : ∀ i : Fin rows.length, (rows.get i).Valid p (i.val+1))
    (b c : ℕ) (hb : 1 ≤ b) (hbound : b ≤ smallBound p) (hbc : b ≤ c) :
    TwoSpeedWindow p b c := by
  have hi : b-1 < rows.length := by omega
  let i : Fin rows.length := ⟨b-1, hi⟩
  have hindex : i.val+1 = b := by dsimp [i]; omega
  have hrow := hvalid i
  rw [hindex] at hrow
  exact BaseRow.sound hp hrow hbc

end Loneliness.TwoInsertions

/-! Exact periodic bad-length bounds on arbitrary real intervals.
The last theorem supplies the analytic cutoff used by the finite rows. -/

namespace Loneliness.TwoInsertions

open MeasureTheory Set
open scoped Interval

noncomputable section

theorem periodic_integral_upper (f : ℝ → ℝ) (T M a b : ℝ)
    (hT : 0 < T) (hf : Function.Periodic f T) (hnonneg : ∀ x, 0 ≤ f x)
    (hInt : ∀ x y, IntervalIntegrable f volume x y)
    (hM : (∫ x in 0..T, f x) = M) :
    (∫ x in a..b, f x) ≤ (b-a)*M/T+M := by
  let g : ℝ → ℝ := fun x => f (x+a)
  have hg : Function.Periodic g T := by
    intro x
    dsimp [g]
    rw [show x+T+a = (x+a)+T by ring]
    exact hf (x+a)
  have hgInt (x y : ℝ) : IntervalIntegrable g volume x y := by
    simpa only [g, add_sub_cancel_right] using (hInt (x+a) (y+a)).comp_add_right a
  have hgM : (∫ x in 0..T, g x) = M := by
    have hper : (∫ x in a..a+T, f x) = M := by
      simpa only [zero_add, hM] using hf.intervalIntegral_add_eq a 0
    dsimp [g]
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm T a] using hper
  have hMnonneg : 0 ≤ M := by
    rw [← hM]
    exact intervalIntegral.integral_nonneg_of_forall hT.le hnonneg
  have hSup : sSup ((fun t : ℝ => ∫ x in 0..t, g x) '' Icc 0 T) ≤ M := by
    apply csSup_le
    · exact ⟨0, 0, ⟨le_rfl, hT.le⟩, by simp⟩
    · rintro y ⟨t, ht, rfl⟩
      rw [← hgM]
      exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall (fun x => hnonneg (x+a))) (hgInt 0 T)
  have h := hg.integral_le_sSup_add_zsmul_of_pos (hgInt 0 T) hT (b-a)
  rw [hgM] at h
  have hfloor := mul_le_mul_of_nonneg_right (Int.floor_le ((b-a)/T)) hMnonneg
  have hshift : (∫ x in 0..b-a, g x) = ∫ x in a..b, f x := by
    dsimp [g]
    rw [intervalIntegral.integral_comp_add_right]
    simp only [zero_add, sub_add_cancel]
  rw [hshift] at h
  simp only [zsmul_eq_mul] at h
  calc
    (∫ x in a..b, f x) ≤ M + ((b-a)/T)*M := by linarith
    _ = (b-a)*M/T+M := by ring

def badIndicator (δ : ℝ) : ℝ → ℝ := by
  classical
  exact {x | distance x ≤ δ}.indicator (fun _ => 1)

theorem badIndicator_nonneg (δ x : ℝ) : 0 ≤ badIndicator δ x := by
  classical
  by_cases h : distance x ≤ δ <;> simp [badIndicator, h]

theorem badIndicator_eq_one {δ x : ℝ} (h : distance x ≤ δ) :
    badIndicator δ x = 1 := by
  classical
  simp [badIndicator, h]

theorem badIndicator_measurableSet (δ : ℝ) : MeasurableSet {x | distance x ≤ δ} :=
  (isClosed_le continuous_distance continuous_const).measurableSet

theorem badIndicator_intervalIntegrable (δ a b : ℝ) :
    IntervalIntegrable (badIndicator δ) volume a b := by
  have h : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b :=
    intervalIntegrable_const
  exact ⟨h.1.indicator (badIndicator_measurableSet δ),
    h.2.indicator (badIndicator_measurableSet δ)⟩

theorem badIndicator_periodic (δ : ℝ) : Function.Periodic (badIndicator δ) 1 := by
  classical
  intro x
  have hd : distance (x+1) = distance x := by
    simpa using CriticalFamilies.distance_add_int x 1
  simp only [badIndicator, Set.indicator_apply, mem_ofPred_eq, hd]

theorem distance_on_unit (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    distance x = min x (1-x) := by
  rcases lt_or_eq_of_le hx.2 with hx1 | rfl
  · unfold distance
    rw [abs_sub_round_eq_min, Int.fract_eq_self.mpr ⟨hx.1, hx1⟩]
  · norm_num [distance]

theorem badIndicator_integral_one (δ : ℝ) (hδ : 0 ≤ δ) (hhalf : δ < 1/2) :
    (∫ x in 0..1, badIndicator δ x) = 2*δ := by
  classical
  have hset : {x : ℝ | distance x ≤ δ} ∩ Ioc 0 1 = Ioc 0 δ ∪ Icc (1-δ) 1 := by
    ext x
    constructor
    · rintro ⟨hbad, hx0, hx1⟩
      change distance x ≤ δ at hbad
      rw [distance_on_unit x ⟨hx0.le, hx1⟩] at hbad
      rcases min_le_iff.mp hbad with hleft | hright
      · exact Or.inl ⟨hx0, hleft⟩
      · exact Or.inr ⟨by linarith, hx1⟩
    · rintro (hx | hx)
      · have hx1 : x ≤ 1 := by linarith [hx.2]
        refine ⟨?_, hx.1, hx1⟩
        change distance x ≤ δ
        rw [distance_on_unit x ⟨hx.1.le, hx1⟩]
        exact (min_le_left _ _).trans hx.2
      · have hx0 : 0 < x := by linarith [hx.1]
        refine ⟨?_, hx0, hx.2⟩
        change distance x ≤ δ
        rw [distance_on_unit x ⟨hx0.le, hx.2⟩]
        exact (min_le_right _ _).trans (by linarith [hx.1])
  have hd : Disjoint (Ioc (0 : ℝ) δ) (Icc (1-δ) 1) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    linarith [hx.2, hy.1]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  change (∫ x in Ioc (0 : ℝ) 1,
    ({x : ℝ | distance x ≤ δ}.indicator (fun _ => (1 : ℝ))) x) = _
  rw [integral_indicator_const (1 : ℝ) (badIndicator_measurableSet δ),
    measureReal_restrict_apply (badIndicator_measurableSet δ), hset,
    measureReal_union hd measurableSet_Icc measure_Ioc_lt_top.ne measure_Icc_lt_top.ne,
    Real.volume_real_Ioc_of_le hδ,
    Real.volume_real_Icc_of_le (by linarith : 1-δ ≤ (1 : ℝ))]
  simp only [smul_eq_mul, mul_one]
  ring

theorem speed_bad_integral_bound (v δ a b : ℝ) (hv : 0 < v)
    (hδ : 0 ≤ δ) (hhalf : δ < 1/2) :
    (∫ t in a..b, badIndicator δ (v*t)) ≤ 2*δ*(b-a)+2*δ/v := by
  have h := periodic_integral_upper (badIndicator δ) 1 (2*δ) (v*a) (v*b)
    (by norm_num) (badIndicator_periodic δ) (badIndicator_nonneg δ)
    (badIndicator_intervalIntegrable δ) (badIndicator_integral_one δ hδ hhalf)
  rw [intervalIntegral.integral_comp_mul_left (badIndicator δ) hv.ne']
  simp only [smul_eq_mul]
  calc
    v⁻¹*(∫ x in v*a..v*b, badIndicator δ x) ≤
        v⁻¹*((v*b-v*a)*(2*δ)/1+2*δ) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hv.le)
    _ = 2*δ*(b-a)+2*δ/v := by field_simp [hv.ne']

theorem two_speed_interval_of_length (v w δ a b : ℝ)
    (hv : 0 < v) (hw : 0 < w) (hδ : 0 ≤ δ) (hhalf : δ < 1/2)
    (hab : a ≤ b) (hbound : 4*δ*(b-a)+2*δ/v+2*δ/w < b-a) :
    ∃ t ∈ Icc a b, δ ≤ distance (v*t) ∧ δ ≤ distance (w*t) := by
  classical
  by_contra hn
  have hcover : ∀ t ∈ Icc a b, (1 : ℝ) ≤ badIndicator δ (v*t)+badIndicator δ (w*t) := by
    intro t ht
    by_cases hbad : distance (v*t) ≤ δ
    · rw [badIndicator_eq_one hbad]
      linarith [badIndicator_nonneg δ (w*t)]
    · have hbad' : distance (w*t) ≤ δ := by
        by_contra hw'
        exact hn ⟨t, ht, (lt_of_not_ge hbad).le, (lt_of_not_ge hw').le⟩
      rw [badIndicator_eq_one hbad']
      linarith [badIndicator_nonneg δ (v*t)]
  have hi (u : ℝ) (hu : 0 < u) :
      IntervalIntegrable (fun t => badIndicator δ (u*t)) volume a b := by
    simpa only [mul_div_cancel_left₀ _ hu.ne'] using
      (badIndicator_intervalIntegrable δ (u*a) (u*b)).comp_mul_left (c := u)
  have h := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    ((hi v hv).add (hi w hw)) hcover
  rw [intervalIntegral.integral_add (hi v hv) (hi w hw)] at h
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
  linarith [speed_bad_integral_bound v δ a b hv hδ hhalf,
    speed_bad_integral_bound w δ a b hw hδ hhalf]

theorem window_of_measure (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b) (hc : 0 < c)
    (hbound : 4/(p+2 : ℝ)+(p : ℝ)/b+(p : ℝ)/c < 1) :
    TwoSpeedWindow p b c := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hq : (0 : ℝ) < p+2 := by positivity
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hwidth : 1/(p : ℝ)-1/(p+2 : ℝ) = 2/((p : ℝ)*(p+2)) := by
    field_simp [hpR.ne', hq.ne']
    ring
  have hpos : (0 : ℝ) < 1/(p : ℝ)-1/(p+2 : ℝ) := by rw [hwidth]; positivity
  have heq : 4*(1/(p+2 : ℝ))*(1/(p : ℝ)-1/(p+2 : ℝ))+
        2*(1/(p+2 : ℝ))/(b : ℝ)+2*(1/(p+2 : ℝ))/(c : ℝ) =
      (4/(p+2 : ℝ)+(p : ℝ)/b+(p : ℝ)/c)*
        (1/(p : ℝ)-1/(p+2 : ℝ)) := by
    rw [hwidth]
    field_simp [hpR.ne', hq.ne', hbR.ne', hcR.ne']
  apply two_speed_interval_of_length (b : ℝ) (c : ℝ) (1/(p+2 : ℝ))
    (1/(p+2 : ℝ)) (1/(p : ℝ)) hbR hcR (by positivity)
  · apply (div_lt_iff₀ hq).mpr
    linarith
  · linarith
  · rw [heq]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hbound hpos

end

end Loneliness.TwoInsertions

/-! The elementary residue and divisor reductions for the prescribed
two-speed interval. The two extra speeds have no imposed upper bound. -/

namespace Loneliness.TwoInsertions

theorem reciprocal_residue_lower (v d : ℕ) (hd : 0 < d) (hnot : ¬ d ∣ v) :
    1/(d : ℝ) ≤ distance ((v : ℝ)/(d : ℝ)) := by
  have hmod : v%d < d := Nat.mod_lt v hd
  have hnonzero : v%d ≠ 0 := fun h => hnot (Nat.dvd_of_mod_eq_zero h)
  have hfold : 1 ≤ Modular.folded d v := by
    unfold Modular.folded
    omega
  have hfoldR : (1 : ℝ) ≤ (Modular.folded d v : ℝ) := by exact_mod_cast hfold
  rw [Modular.distance_nat_div v d hd]
  exact div_le_div_of_nonneg_right hfoldR (Nat.cast_nonneg d)

theorem failed_endpoints_divisibility (p b c : ℕ) (hp : 3 ≤ p)
    (hfail : ¬ TwoSpeedWindow p b c) :
    ∀ d : ℕ, p ≤ d → d ≤ p+2 → d ∣ b ∨ d ∣ c := by
  intro d hpd hdq
  by_cases hb : d ∣ b
  · exact Or.inl hb
  right
  by_contra hc
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hd : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo : 1/(p+2 : ℝ) ≤ 1/(d : ℝ) :=
    one_div_le_one_div_of_le hdR (by exact_mod_cast hdq)
  have hhi : 1/(d : ℝ) ≤ 1/(p : ℝ) :=
    one_div_le_one_div_of_le hpR (by exact_mod_cast hpd)
  apply hfail
  refine ⟨1/(d : ℝ), ⟨hlo, hhi⟩, ?_, ?_⟩
  · simpa only [div_eq_mul_inv, one_mul] using hlo.trans (reciprocal_residue_lower b d hd hb)
  · simpa only [div_eq_mul_inv, one_mul] using hlo.trans (reciprocal_residue_lower c d hd hc)

theorem common_divisors_product_bound (a d v : ℕ) (hv : 0 < v)
    (ha : a ∣ v) (hd : d ∣ v) : a*d ≤ Nat.gcd a d*v := by
  have hl : Nat.lcm a d ≤ v := Nat.le_of_dvd hv (Nat.lcm_dvd ha hd)
  have h := Nat.mul_le_mul_left (Nat.gcd a d) hl
  rwa [Nat.gcd_mul_lcm] at h

theorem consecutive_divisors_product_le (p v : ℕ) (hv : 0 < v)
    (h₀ : p ∣ v) (h₁ : p+1 ∣ v) : p*(p+1) ≤ v := by
  have h := common_divisors_product_bound p (p+1) v hv h₀ h₁
  have hg : Nat.gcd p (p+1) = 1 := by
    rw [Nat.add_comm p 1, Nat.gcd_add_self_right]
    simp
  simpa only [hg, one_mul] using h

theorem two_apart_divisors_product_le (p v : ℕ) (hv : 0 < v)
    (h₀ : p ∣ v) (h₂ : p+2 ∣ v) : p*(p+2) ≤ 2*v := by
  have h := common_divisors_product_bound p (p+2) v hv h₀ h₂
  have hg : Nat.gcd p (p+2) ≤ 2 := by
    rw [Nat.add_comm p 2, Nat.gcd_add_self_right]
    exact Nat.gcd_le_right p (by decide)
  exact h.trans (Nat.mul_le_mul_right v hg)

theorem failed_endpoints_large_second (p b c : ℕ) (hp : 3 ≤ p)
    (hb : 0 < b) (hbc : b ≤ c) (hfail : ¬ TwoSpeedWindow p b c) :
    p*(p+2) ≤ 2*c := by
  have hc : 0 < c := hb.trans_le hbc
  have hdiv := failed_endpoints_divisibility p b c hp hfail
  have h₀ := hdiv p le_rfl (by omega)
  have h₁ := hdiv (p+1) (by omega) (by omega)
  have h₂ := hdiv (p+2) (by omega) le_rfl
  have hpair (v : ℕ) (hv : 0 < v)
      (h : (p ∣ v ∧ p+1 ∣ v) ∨ (p ∣ v ∧ p+2 ∣ v) ∨
        (p+1 ∣ v ∧ p+2 ∣ v)) : p*(p+2) ≤ 2*v := by
    rcases h with h | h | h
    · have hbound := consecutive_divisors_product_le p v hv h.1 h.2
      nlinarith
    · exact two_apart_divisors_product_le p v hv h.1 h.2
    · have hbound := consecutive_divisors_product_le (p+1) v hv h.1
        (by simpa only [Nat.add_assoc] using h.2)
      nlinarith
  by_cases hbp : (p ∣ b ∧ p+1 ∣ b) ∨ (p ∣ b ∧ p+2 ∣ b) ∨
      (p+1 ∣ b ∧ p+2 ∣ b)
  · exact (hpair b hb hbp).trans (Nat.mul_le_mul_left 2 hbc)
  · apply hpair c hc
    tauto

theorem divisor_eq_below_twice (d b : ℕ) (_hd : 0 < d) (hb : 0 < b)
    (hsmall : b < 2*d) (hdiv : d ∣ b) : b = d := by
  obtain ⟨k, rfl⟩ := hdiv
  have hkpos : 0 < k := by
    by_contra h
    have hk : k = 0 := by omega
    simp [hk] at hb
  have hk2 : k < 2 := by nlinarith
  have hk : k = 1 := by omega
  simp [hk]

theorem large_first_measure_bound (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b)
    (hbc : b ≤ c) (hlarge : smallBound p < b) :
    4/(p+2 : ℝ)+(p : ℝ)/b+(p : ℝ)/c < 1 := by
  have hd : 0 < p-2 := by omega
  have hprod : 2*p*(p+2) < b*(p-2) :=
    (Nat.div_lt_iff_lt_mul hd).mp hlarge
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hcR : (0 : ℝ) < c := by exact_mod_cast (hb.trans_le hbc)
  have hq : (0 : ℝ) < p+2 := by positivity
  have hprodR : (2 : ℝ)*p*(p+2) < (b : ℝ)*((p : ℝ)-2) := by
    have hcast : (2 : ℝ)*p*(p+2) < (b : ℝ)*((p-2 : ℕ) : ℝ) := by
      exact_mod_cast hprod
    simpa only [Nat.cast_sub (show 2 ≤ p by omega), Nat.cast_ofNat] using hcast
  have hsmall : 4/(p+2 : ℝ)+2*(p : ℝ)/b < 1 := by
    have heq : 4/(p+2 : ℝ)+2*(p : ℝ)/b =
        (4*(b : ℝ)+2*(p : ℝ)*(p+2))/((p+2 : ℝ)*(b : ℝ)) := by
      field_simp [hbR.ne', hq.ne']
    rw [heq]
    apply (div_lt_iff₀ (mul_pos hq hbR)).mpr
    nlinarith
  have hterm : (p : ℝ)/c ≤ (p : ℝ)/b :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg p) hbR (by exact_mod_cast hbc)
  rw [mul_div_assoc] at hsmall
  linarith

theorem window_above_small_bound (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b)
    (hbc : b ≤ c) (hlarge : smallBound p < b) : TwoSpeedWindow p b c :=
  window_of_measure p b c hp hb (hb.trans_le hbc)
    (large_first_measure_bound p b c hp hb hbc hlarge)

end Loneliness.TwoInsertions

/-! Explicit perturbed reciprocal times finish the unbounded-speed argument
when the first speed is below twice the old runner count. -/

namespace Loneliness.TwoInsertions

theorem central_speed_window (p c : ℕ) (hp : 3 ≤ p) (hc : 0 < c)
    (hdiv : p+1 ∣ c) (hbound : p*(p+1) ≤ c) : TwoSpeedWindow p p c := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hr : (0 : ℝ) < p+1 := by positivity
  have hq : (0 : ℝ) < p+2 := by positivity
  have hboundR : (p : ℝ)*(p+1) ≤ c := by exact_mod_cast hbound
  have hhalf : 1/(p+2 : ℝ) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hbase : 1/(p+1 : ℝ) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hshift : (p : ℝ)/((p+2 : ℝ)*(c : ℝ)) ≤
      1/((p+1 : ℝ)*(p+2 : ℝ)) := by
    apply (div_le_div_iff₀ (mul_pos hq hcR) (mul_pos hr hq)).mpr
    have hm := mul_le_mul_of_nonneg_left hboundR hq.le
    nlinarith
  have hgap : 1/(p+1 : ℝ)-1/(p+2 : ℝ) =
      1/((p+1 : ℝ)*(p+2 : ℝ)) := by
    field_simp [hr.ne', hq.ne']; ring
  let t : ℝ := 1/(p+1 : ℝ)+1/((p+2 : ℝ)*(c : ℝ))
  have hbt : (p : ℝ)*t = 1-1/(p+1 : ℝ)+
      (p : ℝ)/((p+2 : ℝ)*(c : ℝ)) := by
    dsimp [t]
    field_simp [hr.ne', hq.ne', hcR.ne']; ring
  have hblo : 1/(p+2 : ℝ) ≤ (p : ℝ)*t := by
    have hn : (0 : ℝ) ≤ (p : ℝ)/((p+2 : ℝ)*(c : ℝ)) := by positivity
    linarith
  have hbhi : (p : ℝ)*t ≤ 1-1/(p+2 : ℝ) := by linarith
  obtain ⟨k, hk⟩ := hdiv
  have hkR : (c : ℝ) = (p+1 : ℝ)*(k : ℝ) := by exact_mod_cast hk
  have hck : (c : ℝ)/(p+1 : ℝ) = k := by
    apply (div_eq_iff hr.ne').mpr
    nlinarith
  have hct : (c : ℝ)*t = (k : ℝ)+1/(p+2 : ℝ) := by
    calc
      (c : ℝ)*t = (c : ℝ)/(p+1 : ℝ)+1/(p+2 : ℝ) := by
        dsimp [t]
        field_simp [hr.ne', hq.ne', hcR.ne']
      _ = _ := by rw [hck]
  refine ⟨t, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hrecip : 1/(p+2 : ℝ) ≤ 1/(p+1 : ℝ) :=
      one_div_le_one_div_of_le hr (by linarith)
    dsimp [t]
    have hn : (0 : ℝ) ≤ 1/((p+2 : ℝ)*(c : ℝ)) := by positivity
    linarith
  · apply (le_div_iff₀ hpR).mpr
    have hδ : (0 : ℝ) ≤ 1/(p+2 : ℝ) := by positivity
    nlinarith
  · apply distance_lower_of_cell (k := 0)
    · simpa using hblo
    · simpa using hbhi
  · apply distance_lower_of_cell (k := (k : ℤ))
    · norm_num only [Int.cast_natCast]
      linarith
    · norm_num only [Int.cast_natCast]
      linarith

theorem shifted_left_window (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b)
    (hc : 0 < c) (hdiv : p ∣ c) (hnot : ¬ p ∣ b) (hbound : p*b ≤ 2*c) :
    TwoSpeedWindow p b c := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hq : (0 : ℝ) < p+2 := by positivity
  have hboundR : (p : ℝ)*(b : ℝ) ≤ 2*(c : ℝ) := by exact_mod_cast hbound
  have hpc : p ≤ 2*c := by nlinarith
  have hpcR : (p : ℝ) ≤ 2*(c : ℝ) := by exact_mod_cast hpc
  have hgap : 1/(p : ℝ)-1/(p+2 : ℝ) = 2/((p : ℝ)*(p+2)) := by
    field_simp [hpR.ne', hq.ne']; ring
  have hstep : 1/((p+2 : ℝ)*(c : ℝ)) ≤ 2/((p : ℝ)*(p+2)) := by
    apply (div_le_div_iff₀ (mul_pos hq hcR) (mul_pos hpR hq)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hpcR hq.le]
  have hmove : (b : ℝ)/((p+2 : ℝ)*(c : ℝ)) ≤
      2/((p : ℝ)*(p+2)) := by
    apply (div_le_div_iff₀ (mul_pos hq hcR) (mul_pos hpR hq)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hboundR hq.le]
  let t : ℝ := 1/(p : ℝ)-1/((p+2 : ℝ)*(c : ℝ))
  have hdiff : (b : ℝ)/(p : ℝ)-(b : ℝ)*t =
      (b : ℝ)/((p+2 : ℝ)*(c : ℝ)) := by
    dsimp [t]
    ring
  have hdist : 1/(p : ℝ) ≤ distance ((b : ℝ)/(p : ℝ)) :=
    reciprocal_residue_lower b p (by omega) hnot
  have hclose := distance_le_add ((b : ℝ)/(p : ℝ)) ((b : ℝ)*t)
  rw [hdiff, abs_of_nonneg (by positivity)] at hclose
  obtain ⟨k, hk⟩ := hdiv
  have hkR : (c : ℝ) = (p : ℝ)*(k : ℝ) := by exact_mod_cast hk
  have hck : (c : ℝ)/(p : ℝ) = k := by
    apply (div_eq_iff hpR.ne').mpr
    nlinarith
  have hct : (c : ℝ)*t = (k : ℝ)-1/(p+2 : ℝ) := by
    calc
      (c : ℝ)*t = (c : ℝ)/(p : ℝ)-1/(p+2 : ℝ) := by
        dsimp [t]
        field_simp [hpR.ne', hq.ne', hcR.ne']
      _ = _ := by rw [hck]
  refine ⟨t, ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp [t]
    linarith
  · dsimp [t]
    have hn : (0 : ℝ) ≤ 1/((p+2 : ℝ)*(c : ℝ)) := by positivity
    linarith
  · linarith
  · rw [hct]
    have heq : distance ((k : ℝ)-1/(p+2 : ℝ)) = distance (1/(p+2 : ℝ)) := by
      simpa only [Int.cast_natCast] using distance_int_sub (k : ℤ) (1/(p+2 : ℝ))
    rw [heq]
    apply distance_lower_of_cell (k := 0)
    · simp
    · have hhalf : 1/(p+2 : ℝ) ≤ 1/2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      norm_num only [Int.cast_zero, sub_zero]
      linarith

theorem noncentral_divisibility_bound (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b)
    (hbc : b ≤ c) (hsmall : b < 2*p) (hne : b ≠ p)
    (hfail : ¬ TwoSpeedWindow p b c) : ¬ p ∣ b ∧ p ∣ c ∧ p*b ≤ 2*c := by
  have hp0 : 0 < p := by omega
  have hc : 0 < c := hb.trans_le hbc
  have hnot : ¬ p ∣ b := fun hd => hne (divisor_eq_below_twice p b hp0 hb hsmall hd)
  have hdiv := failed_endpoints_divisibility p b c hp hfail
  have hpc : p ∣ c := (hdiv p le_rfl (by omega)).resolve_left hnot
  refine ⟨hnot, hpc, ?_⟩
  by_cases hnext : b = p+1
  · have hbound := failed_endpoints_large_second p b c hp hb hbc hfail
    subst b
    nlinarith
  · have hnotnext : ¬ p+1 ∣ b := by
      intro hd
      exact hnext (divisor_eq_below_twice (p+1) b (by omega) hb (by omega) hd)
    have hnextc : p+1 ∣ c := (hdiv (p+1) (by omega) (by omega)).resolve_left hnotnext
    have hbound := consecutive_divisors_product_le p c hc hpc hnextc
    nlinarith

theorem large_parameter_window (p b c : ℕ) (hp : 11 ≤ p) (hb : 0 < b)
    (hbc : b ≤ c) : TwoSpeedWindow p b c := by
  by_contra hfail
  have hp3 : 3 ≤ p := by omega
  have hc : 0 < c := hb.trans_le hbc
  have hpR : (11 : ℝ) ≤ p := by exact_mod_cast hp
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hq : (0 : ℝ) < p+2 := by positivity
  by_cases hbig : 2*p ≤ b
  · have hbp : (p : ℝ)/(b : ℝ) ≤ 1/2 := by
      apply (div_le_iff₀ hbR).mpr
      have hbigR : (2 : ℝ)*p ≤ b := by exact_mod_cast hbig
      linarith
    have hbound := failed_endpoints_large_second p b c hp3 hb hbc hfail
    have hcp : (p : ℝ)/(c : ℝ) ≤ 2/(p+2 : ℝ) := by
      apply (div_le_div_iff₀ hcR hq).mpr
      exact_mod_cast hbound
    have hstrict : 6/(p+2 : ℝ) < 1/2 := by
      apply (div_lt_iff₀ hq).mpr
      linarith
    apply hfail (window_of_measure p b c hp3 hb hc ?_)
    have heq : 4/(p+2 : ℝ)+2/(p+2 : ℝ) = 6/(p+2 : ℝ) := by ring
    linarith
  · have hsmall : b < 2*p := by omega
    by_cases hcentral : b = p
    · subst b
      have hdiv := failed_endpoints_divisibility p p c hp3 hfail
      have h₁ : p+1 ∣ c := (hdiv (p+1) (by omega) (by omega)).resolve_left (by
        intro hd
        have hle := Nat.le_of_dvd (show 0 < p by omega) hd
        omega)
      have h₂ : p+2 ∣ c := (hdiv (p+2) (by omega) le_rfl).resolve_left (by
        intro hd
        have hle := Nat.le_of_dvd (show 0 < p by omega) hd
        omega)
      have hbound := consecutive_divisors_product_le (p+1) c hc h₁
        (by simpa only [Nat.add_assoc] using h₂)
      exact hfail (central_speed_window p c hp3 hc h₁ (by nlinarith))
    · obtain ⟨hnot, hpc, hbound⟩ :=
        noncentral_divisibility_bound p b c hp3 hb hbc hsmall hcentral hfail
      exact hfail (shifted_left_window p b c hp3 hb hc hpc hnot hbound)

end Loneliness.TwoInsertions

namespace Loneliness.TwoInsertions.Small3

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def rows : List BaseRow := [
  ⟨⟨(1/5), (1/3), 0, 3⟩, [⟨(1/5), 0, 0⟩, ⟨(1/5), 0, 0⟩]⟩,
  ⟨⟨(1/5), (1/3), 0, 3⟩, [⟨(1/5), 0, 0⟩]⟩,
  ⟨⟨(1/5), (4/15), 0, 6⟩, [⟨(1/5), 0, 0⟩, ⟨(1/5), 0, 0⟩, ⟨(6/25), 0, 1⟩]⟩,
  ⟨⟨(3/10), (1/3), 1, 12⟩, [⟨(1/5), 0, 0⟩, ⟨(3/10), 1, 1⟩, ⟨(1/5), 0, 1⟩, ⟨(1/5), 0, 1⟩, ⟨(1/5), 0, 1⟩, ⟨(1/5), 0, 1⟩, ⟨(8/25), 1, 3⟩, ⟨(1/5), 0, 2⟩]⟩,
  ⟨⟨(6/25), (1/3), 1, 5⟩, []⟩,
  ⟨⟨(1/5), (3/10), 1, 4⟩, []⟩,
  ⟨⟨(1/5), (9/35), 1, 7⟩, []⟩,
  ⟨⟨(11/40), (1/3), 2, 7⟩, []⟩,
  ⟨⟨(11/45), (14/45), 2, 6⟩, []⟩,
  ⟨⟨(11/50), (7/25), 2, 7⟩, []⟩,
  ⟨⟨(1/5), (14/55), 2, 8⟩, []⟩,
  ⟨⟨(4/15), (19/60), 3, 8⟩, []⟩,
  ⟨⟨(16/65), (19/65), 3, 9⟩, []⟩,
  ⟨⟨(8/35), (19/70), 3, 10⟩, []⟩,
  ⟨⟨(16/75), (19/75), 3, 10⟩, []⟩,
  ⟨⟨(1/5), (19/80), 3, 11⟩, []⟩,
  ⟨⟨(21/85), (24/85), 4, 12⟩, []⟩,
  ⟨⟨(7/30), (4/15), 4, 12⟩, []⟩,
  ⟨⟨(21/95), (24/95), 4, 13⟩, []⟩,
  ⟨⟨(21/100), (6/25), 4, 14⟩, []⟩,
  ⟨⟨(1/5), (8/35), 4, 14⟩, []⟩,
  ⟨⟨(13/55), (29/110), 5, 15⟩, []⟩,
  ⟨⟨(26/115), (29/115), 5, 16⟩, []⟩,
  ⟨⟨(13/60), (29/120), 5, 16⟩, []⟩,
  ⟨⟨(26/125), (29/125), 5, 17⟩, []⟩,
  ⟨⟨(1/5), (29/130), 5, 18⟩, []⟩,
  ⟨⟨(31/135), (34/135), 6, 18⟩, []⟩,
  ⟨⟨(31/140), (17/70), 6, 19⟩, []⟩,
  ⟨⟨(31/145), (34/145), 6, 20⟩, []⟩,
  ⟨⟨(31/150), (17/75), 6, 20⟩, []⟩]

theorem size_checked : rows.length = smallBound 3 := by decide +kernel

theorem rows_checked : ∀ i : Fin rows.length,
    (rows.get i).Valid 3 (i.val+1) := by decide +kernel

theorem bounded_first (b c : ℕ) (hb : 1 ≤ b)
    (hbound : b ≤ smallBound 3) (hbc : b ≤ c) : TwoSpeedWindow 3 b c :=
  checked_rows_sound 3 rows (by decide) size_checked rows_checked b c hb hbound hbc

end Loneliness.TwoInsertions.Small3

namespace Loneliness.TwoInsertions.Small4

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def rows : List BaseRow := [
  ⟨⟨(1/6), (1/4), 0, 4⟩, [⟨(1/6), 0, 0⟩, ⟨(1/6), 0, 0⟩, ⟨(1/6), 0, 0⟩]⟩,
  ⟨⟨(1/6), (1/4), 0, 4⟩, [⟨(1/6), 0, 0⟩, ⟨(1/6), 0, 0⟩]⟩,
  ⟨⟨(1/6), (1/4), 0, 4⟩, [⟨(1/6), 0, 0⟩]⟩,
  ⟨⟨(1/6), (5/24), 0, 8⟩, [⟨(1/6), 0, 0⟩, ⟨(1/6), 0, 0⟩, ⟨(7/36), 0, 1⟩, ⟨(1/6), 0, 1⟩]⟩,
  ⟨⟨(7/30), (1/4), 1, 20⟩, [⟨(1/6), 0, 0⟩, ⟨(7/30), 1, 1⟩, ⟨(1/6), 0, 1⟩, ⟨(1/6), 0, 1⟩, ⟨(1/6), 0, 1⟩, ⟨(1/6), 0, 1⟩, ⟨(1/6), 0, 1⟩, ⟨(7/30), 1, 2⟩, ⟨(1/6), 0, 2⟩, ⟨(1/6), 0, 2⟩, ⟨(1/6), 0, 2⟩, ⟨(1/6), 0, 2⟩, ⟨(1/6), 0, 2⟩, ⟨(7/30), 1, 4⟩, ⟨(1/6), 0, 3⟩]⟩,
  ⟨⟨(7/36), (1/4), 1, 6⟩, []⟩,
  ⟨⟨(1/6), (1/4), 1, 4⟩, []⟩,
  ⟨⟨(1/6), (11/48), 1, 6⟩, []⟩,
  ⟨⟨(1/6), (11/54), 1, 9⟩, []⟩,
  ⟨⟨(13/60), (1/4), 2, 10⟩, []⟩,
  ⟨⟨(13/66), (1/4), 2, 7⟩, []⟩,
  ⟨⟨(13/72), (17/72), 2, 6⟩, []⟩,
  ⟨⟨(1/6), (17/78), 2, 7⟩, []⟩,
  ⟨⟨(1/6), (17/84), 2, 10⟩, []⟩,
  ⟨⟨(19/90), (1/4), 3, 9⟩, []⟩,
  ⟨⟨(19/96), (23/96), 3, 8⟩, []⟩,
  ⟨⟨(19/102), (23/102), 3, 9⟩, []⟩,
  ⟨⟨(19/108), (23/108), 3, 9⟩, []⟩,
  ⟨⟨(1/6), (23/114), 3, 10⟩, []⟩,
  ⟨⟨(5/24), (29/120), 4, 10⟩, []⟩,
  ⟨⟨(25/126), (29/126), 4, 11⟩, []⟩,
  ⟨⟨(25/132), (29/132), 4, 11⟩, []⟩,
  ⟨⟨(25/138), (29/138), 4, 12⟩, []⟩,
  ⟨⟨(25/144), (29/144), 4, 12⟩, []⟩]

theorem size_checked : rows.length = smallBound 4 := by decide +kernel

theorem rows_checked : ∀ i : Fin rows.length,
    (rows.get i).Valid 4 (i.val+1) := by decide +kernel

theorem bounded_first (b c : ℕ) (hb : 1 ≤ b)
    (hbound : b ≤ smallBound 4) (hbc : b ≤ c) : TwoSpeedWindow 4 b c :=
  checked_rows_sound 4 rows (by decide) size_checked rows_checked b c hb hbound hbc

end Loneliness.TwoInsertions.Small4

namespace Loneliness.TwoInsertions.Small5

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def rows : List BaseRow := [
  ⟨⟨(1/7), (1/5), 0, 5⟩, [⟨(1/7), 0, 0⟩, ⟨(1/7), 0, 0⟩, ⟨(1/7), 0, 0⟩, ⟨(1/7), 0, 0⟩]⟩,
  ⟨⟨(1/7), (1/5), 0, 5⟩, [⟨(1/7), 0, 0⟩, ⟨(1/7), 0, 0⟩, ⟨(1/7), 0, 0⟩]⟩,
  ⟨⟨(1/7), (1/5), 0, 5⟩, [⟨(1/7), 0, 0⟩, ⟨(1/7), 0, 0⟩]⟩,
  ⟨⟨(1/7), (1/5), 0, 5⟩, [⟨(1/7), 0, 0⟩]⟩,
  ⟨⟨(1/7), (6/35), 0, 10⟩, [⟨(1/7), 0, 0⟩, ⟨(1/7), 0, 0⟩, ⟨(8/49), 0, 1⟩, ⟨(1/7), 0, 1⟩, ⟨(1/7), 0, 1⟩]⟩,
  ⟨⟨(4/21), (1/5), 1, 30⟩, [⟨(1/7), 0, 0⟩, ⟨(4/21), 1, 1⟩, ⟨(1/7), 0, 1⟩, ⟨(1/7), 0, 1⟩, ⟨(1/7), 0, 1⟩, ⟨(1/7), 0, 1⟩, ⟨(1/7), 0, 1⟩, ⟨(1/7), 0, 1⟩, ⟨(4/21), 1, 2⟩, ⟨(1/7), 0, 2⟩, ⟨(1/7), 0, 2⟩, ⟨(1/7), 0, 2⟩, ⟨(1/7), 0, 2⟩, ⟨(1/7), 0, 2⟩, ⟨(1/7), 0, 2⟩, ⟨(29/147), 1, 4⟩, ⟨(1/7), 0, 3⟩, ⟨(1/7), 0, 3⟩, ⟨(1/7), 0, 3⟩, ⟨(1/7), 0, 3⟩, ⟨(1/7), 0, 3⟩, ⟨(1/7), 0, 3⟩, ⟨(4/21), 1, 5⟩, ⟨(1/7), 0, 4⟩]⟩,
  ⟨⟨(8/49), (1/5), 1, 8⟩, [⟨(8/49), 1, 1⟩]⟩,
  ⟨⟨(1/7), (1/5), 1, 5⟩, []⟩,
  ⟨⟨(1/7), (1/5), 1, 5⟩, []⟩,
  ⟨⟨(1/7), (13/70), 1, 7⟩, []⟩,
  ⟨⟨(1/7), (13/77), 1, 11⟩, []⟩,
  ⟨⟨(5/28), (1/5), 2, 14⟩, [⟨(1/7), 1, 1⟩, ⟨(1/7), 1, 1⟩]⟩,
  ⟨⟨(15/91), (1/5), 2, 9⟩, []⟩,
  ⟨⟨(15/98), (1/5), 2, 7⟩, []⟩,
  ⟨⟨(1/7), (4/21), 2, 6⟩, []⟩,
  ⟨⟨(1/7), (5/28), 2, 8⟩, []⟩,
  ⟨⟨(1/7), (20/119), 2, 12⟩, []⟩,
  ⟨⟨(11/63), (1/5), 3, 12⟩, []⟩,
  ⟨⟨(22/133), (1/5), 3, 9⟩, []⟩,
  ⟨⟨(11/70), (27/140), 3, 8⟩, []⟩,
  ⟨⟨(22/147), (9/49), 3, 9⟩, []⟩,
  ⟨⟨(1/7), (27/154), 3, 9⟩, []⟩,
  ⟨⟨(1/7), (27/161), 3, 12⟩, []⟩]

theorem size_checked : rows.length = smallBound 5 := by decide +kernel

theorem rows_checked : ∀ i : Fin rows.length,
    (rows.get i).Valid 5 (i.val+1) := by decide +kernel

theorem bounded_first (b c : ℕ) (hb : 1 ≤ b)
    (hbound : b ≤ smallBound 5) (hbc : b ≤ c) : TwoSpeedWindow 5 b c :=
  checked_rows_sound 5 rows (by decide) size_checked rows_checked b c hb hbound hbc

end Loneliness.TwoInsertions.Small5

namespace Loneliness.TwoInsertions.Small6

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def rows : List BaseRow := [
  ⟨⟨(1/8), (1/6), 0, 6⟩, [⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩]⟩,
  ⟨⟨(1/8), (1/6), 0, 6⟩, [⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩]⟩,
  ⟨⟨(1/8), (1/6), 0, 6⟩, [⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩]⟩,
  ⟨⟨(1/8), (1/6), 0, 6⟩, [⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩]⟩,
  ⟨⟨(1/8), (1/6), 0, 6⟩, [⟨(1/8), 0, 0⟩]⟩,
  ⟨⟨(1/8), (7/48), 0, 12⟩, [⟨(1/8), 0, 0⟩, ⟨(1/8), 0, 0⟩, ⟨(9/64), 0, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(1/8), 0, 1⟩]⟩,
  ⟨⟨(9/56), (1/6), 1, 42⟩, [⟨(1/8), 0, 0⟩, ⟨(9/56), 1, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(1/8), 0, 1⟩, ⟨(9/56), 1, 2⟩, ⟨(1/8), 0, 2⟩, ⟨(1/8), 0, 2⟩, ⟨(1/8), 0, 2⟩, ⟨(1/8), 0, 2⟩, ⟨(1/8), 0, 2⟩, ⟨(1/8), 0, 2⟩, ⟨(1/8), 0, 2⟩, ⟨(9/56), 1, 3⟩, ⟨(1/8), 0, 3⟩, ⟨(1/8), 0, 3⟩, ⟨(1/8), 0, 3⟩, ⟨(1/8), 0, 3⟩, ⟨(1/8), 0, 3⟩, ⟨(1/8), 0, 3⟩, ⟨(1/8), 0, 3⟩, ⟨(9/56), 1, 5⟩, ⟨(1/8), 0, 4⟩, ⟨(1/8), 0, 4⟩, ⟨(1/8), 0, 4⟩, ⟨(1/8), 0, 4⟩, ⟨(1/8), 0, 4⟩, ⟨(1/8), 0, 4⟩, ⟨(1/8), 0, 4⟩, ⟨(9/56), 1, 6⟩, ⟨(1/8), 0, 5⟩]⟩,
  ⟨⟨(9/64), (1/6), 1, 10⟩, [⟨(9/64), 1, 1⟩, ⟨(9/64), 1, 1⟩]⟩,
  ⟨⟨(1/8), (1/6), 1, 6⟩, []⟩,
  ⟨⟨(1/8), (1/6), 1, 6⟩, []⟩,
  ⟨⟨(1/8), (1/6), 1, 6⟩, []⟩,
  ⟨⟨(1/8), (5/32), 1, 8⟩, []⟩,
  ⟨⟨(1/8), (15/104), 1, 13⟩, []⟩,
  ⟨⟨(17/112), (1/6), 2, 17⟩, [⟨(1/8), 1, 1⟩, ⟨(1/8), 1, 1⟩, ⟨(17/128), 1, 2⟩]⟩,
  ⟨⟨(17/120), (1/6), 2, 10⟩, []⟩,
  ⟨⟨(17/128), (1/6), 2, 8⟩, []⟩,
  ⟨⟨(1/8), (1/6), 2, 6⟩, []⟩,
  ⟨⟨(1/8), (23/144), 2, 8⟩, []⟩,
  ⟨⟨(1/8), (23/152), 2, 10⟩, []⟩,
  ⟨⟨(1/8), (23/160), 2, 14⟩, []⟩,
  ⟨⟨(25/168), (1/6), 3, 14⟩, []⟩,
  ⟨⟨(25/176), (1/6), 3, 11⟩, []⟩,
  ⟨⟨(25/184), (1/6), 3, 9⟩, []⟩,
  ⟨⟨(25/192), (31/192), 3, 8⟩, []⟩]

theorem size_checked : rows.length = smallBound 6 := by decide +kernel

theorem rows_checked : ∀ i : Fin rows.length,
    (rows.get i).Valid 6 (i.val+1) := by decide +kernel

theorem bounded_first (b c : ℕ) (hb : 1 ≤ b)
    (hbound : b ≤ smallBound 6) (hbc : b ≤ c) : TwoSpeedWindow 6 b c :=
  checked_rows_sound 6 rows (by decide) size_checked rows_checked b c hb hbound hbc

end Loneliness.TwoInsertions.Small6

namespace Loneliness.TwoInsertions.Small7

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def rows : List BaseRow := [
  ⟨⟨(1/9), (1/7), 0, 7⟩, [⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩]⟩,
  ⟨⟨(1/9), (1/7), 0, 7⟩, [⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩]⟩,
  ⟨⟨(1/9), (1/7), 0, 7⟩, [⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩]⟩,
  ⟨⟨(1/9), (1/7), 0, 7⟩, [⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩]⟩,
  ⟨⟨(1/9), (1/7), 0, 7⟩, [⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩]⟩,
  ⟨⟨(1/9), (1/7), 0, 7⟩, [⟨(1/9), 0, 0⟩]⟩,
  ⟨⟨(1/9), (8/63), 0, 14⟩, [⟨(1/9), 0, 0⟩, ⟨(1/9), 0, 0⟩, ⟨(10/81), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩]⟩,
  ⟨⟨(5/36), (1/7), 1, 56⟩, [⟨(1/9), 0, 0⟩, ⟨(5/36), 1, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(1/9), 0, 1⟩, ⟨(5/36), 1, 2⟩, ⟨(1/9), 0, 2⟩, ⟨(1/9), 0, 2⟩, ⟨(1/9), 0, 2⟩, ⟨(1/9), 0, 2⟩, ⟨(1/9), 0, 2⟩, ⟨(1/9), 0, 2⟩, ⟨(1/9), 0, 2⟩, ⟨(1/9), 0, 2⟩, ⟨(5/36), 1, 3⟩, ⟨(1/9), 0, 3⟩, ⟨(1/9), 0, 3⟩, ⟨(1/9), 0, 3⟩, ⟨(1/9), 0, 3⟩, ⟨(1/9), 0, 3⟩, ⟨(1/9), 0, 3⟩, ⟨(1/9), 0, 3⟩, ⟨(1/9), 0, 3⟩, ⟨(23/162), 1, 5⟩, ⟨(1/9), 0, 4⟩, ⟨(1/9), 0, 4⟩, ⟨(1/9), 0, 4⟩, ⟨(1/9), 0, 4⟩, ⟨(1/9), 0, 4⟩, ⟨(1/9), 0, 4⟩, ⟨(1/9), 0, 4⟩, ⟨(1/9), 0, 4⟩, ⟨(5/36), 1, 6⟩, ⟨(1/9), 0, 5⟩, ⟨(1/9), 0, 5⟩, ⟨(1/9), 0, 5⟩, ⟨(1/9), 0, 5⟩, ⟨(1/9), 0, 5⟩, ⟨(1/9), 0, 5⟩, ⟨(1/9), 0, 5⟩, ⟨(1/9), 0, 5⟩, ⟨(5/36), 1, 7⟩, ⟨(1/9), 0, 6⟩]⟩,
  ⟨⟨(10/81), (1/7), 1, 12⟩, [⟨(10/81), 1, 1⟩, ⟨(10/81), 1, 1⟩, ⟨(10/81), 1, 1⟩]⟩,
  ⟨⟨(1/9), (1/7), 1, 7⟩, []⟩,
  ⟨⟨(1/9), (1/7), 1, 7⟩, []⟩,
  ⟨⟨(1/9), (1/7), 1, 7⟩, []⟩,
  ⟨⟨(1/9), (1/7), 1, 7⟩, []⟩,
  ⟨⟨(1/9), (17/126), 1, 10⟩, []⟩,
  ⟨⟨(1/9), (17/135), 1, 15⟩, []⟩,
  ⟨⟨(19/144), (1/7), 2, 21⟩, [⟨(1/9), 1, 1⟩, ⟨(1/9), 1, 1⟩, ⟨(19/162), 1, 2⟩, ⟨(1/9), 1, 2⟩, ⟨(1/9), 1, 2⟩]⟩,
  ⟨⟨(19/153), (1/7), 2, 12⟩, []⟩,
  ⟨⟨(19/162), (1/7), 2, 9⟩, []⟩,
  ⟨⟨(1/9), (1/7), 2, 7⟩, []⟩,
  ⟨⟨(1/9), (1/7), 2, 7⟩, []⟩,
  ⟨⟨(1/9), (26/189), 2, 9⟩, []⟩,
  ⟨⟨(1/9), (13/99), 2, 11⟩, []⟩,
  ⟨⟨(1/9), (26/207), 2, 16⟩, []⟩,
  ⟨⟨(7/54), (1/7), 3, 17⟩, []⟩,
  ⟨⟨(28/225), (1/7), 3, 13⟩, []⟩]

theorem size_checked : rows.length = smallBound 7 := by decide +kernel

theorem rows_checked : ∀ i : Fin rows.length,
    (rows.get i).Valid 7 (i.val+1) := by decide +kernel

theorem bounded_first (b c : ℕ) (hb : 1 ≤ b)
    (hbound : b ≤ smallBound 7) (hbc : b ≤ c) : TwoSpeedWindow 7 b c :=
  checked_rows_sound 7 rows (by decide) size_checked rows_checked b c hb hbound hbc

end Loneliness.TwoInsertions.Small7

namespace Loneliness.TwoInsertions.Small8

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def rows : List BaseRow := [
  ⟨⟨(1/10), (1/8), 0, 8⟩, [⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩]⟩,
  ⟨⟨(1/10), (1/8), 0, 8⟩, [⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩]⟩,
  ⟨⟨(1/10), (1/8), 0, 8⟩, [⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩]⟩,
  ⟨⟨(1/10), (1/8), 0, 8⟩, [⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩]⟩,
  ⟨⟨(1/10), (1/8), 0, 8⟩, [⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩]⟩,
  ⟨⟨(1/10), (1/8), 0, 8⟩, [⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩]⟩,
  ⟨⟨(1/10), (1/8), 0, 8⟩, [⟨(1/10), 0, 0⟩]⟩,
  ⟨⟨(1/10), (9/80), 0, 16⟩, [⟨(1/10), 0, 0⟩, ⟨(1/10), 0, 0⟩, ⟨(11/100), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩]⟩,
  ⟨⟨(11/90), (1/8), 1, 72⟩, [⟨(1/10), 0, 0⟩, ⟨(11/90), 1, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(1/10), 0, 1⟩, ⟨(11/90), 1, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(1/10), 0, 2⟩, ⟨(11/90), 1, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(1/10), 0, 3⟩, ⟨(11/90), 1, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(1/10), 0, 4⟩, ⟨(11/90), 1, 6⟩, ⟨(1/10), 0, 5⟩, ⟨(1/10), 0, 5⟩, ⟨(1/10), 0, 5⟩, ⟨(1/10), 0, 5⟩, ⟨(1/10), 0, 5⟩, ⟨(1/10), 0, 5⟩, ⟨(1/10), 0, 5⟩, ⟨(1/10), 0, 5⟩, ⟨(1/10), 0, 5⟩, ⟨(11/90), 1, 7⟩, ⟨(1/10), 0, 6⟩, ⟨(1/10), 0, 6⟩, ⟨(1/10), 0, 6⟩, ⟨(1/10), 0, 6⟩, ⟨(1/10), 0, 6⟩, ⟨(1/10), 0, 6⟩, ⟨(1/10), 0, 6⟩, ⟨(1/10), 0, 6⟩, ⟨(1/10), 0, 6⟩, ⟨(11/90), 1, 8⟩, ⟨(1/10), 0, 7⟩]⟩,
  ⟨⟨(11/100), (1/8), 1, 14⟩, [⟨(11/100), 1, 1⟩, ⟨(11/100), 1, 1⟩, ⟨(11/100), 1, 1⟩, ⟨(11/100), 1, 1⟩]⟩,
  ⟨⟨(1/10), (1/8), 1, 8⟩, []⟩,
  ⟨⟨(1/10), (1/8), 1, 8⟩, []⟩,
  ⟨⟨(1/10), (1/8), 1, 8⟩, []⟩,
  ⟨⟨(1/10), (1/8), 1, 8⟩, []⟩,
  ⟨⟨(1/10), (1/8), 1, 8⟩, []⟩,
  ⟨⟨(1/10), (19/160), 1, 11⟩, []⟩,
  ⟨⟨(1/10), (19/170), 1, 17⟩, []⟩,
  ⟨⟨(7/60), (1/8), 2, 24⟩, [⟨(1/10), 1, 1⟩, ⟨(1/10), 1, 1⟩, ⟨(21/200), 1, 2⟩, ⟨(1/10), 1, 2⟩, ⟨(1/10), 1, 2⟩, ⟨(1/10), 1, 2⟩]⟩,
  ⟨⟨(21/190), (1/8), 2, 14⟩, []⟩,
  ⟨⟨(21/200), (1/8), 2, 10⟩, []⟩,
  ⟨⟨(1/10), (1/8), 2, 8⟩, []⟩,
  ⟨⟨(1/10), (1/8), 2, 8⟩, []⟩,
  ⟨⟨(1/10), (1/8), 2, 8⟩, []⟩,
  ⟨⟨(1/10), (29/240), 2, 10⟩, []⟩,
  ⟨⟨(1/10), (29/250), 2, 13⟩, []⟩,
  ⟨⟨(1/10), (29/260), 2, 18⟩, []⟩]

theorem size_checked : rows.length = smallBound 8 := by decide +kernel

theorem rows_checked : ∀ i : Fin rows.length,
    (rows.get i).Valid 8 (i.val+1) := by decide +kernel

theorem bounded_first (b c : ℕ) (hb : 1 ≤ b)
    (hbound : b ≤ smallBound 8) (hbc : b ≤ c) : TwoSpeedWindow 8 b c :=
  checked_rows_sound 8 rows (by decide) size_checked rows_checked b c hb hbound hbc

end Loneliness.TwoInsertions.Small8

namespace Loneliness.TwoInsertions.Small9

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def rows : List BaseRow := [
  ⟨⟨(1/11), (1/9), 0, 9⟩, [⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩]⟩,
  ⟨⟨(1/11), (1/9), 0, 9⟩, [⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩]⟩,
  ⟨⟨(1/11), (1/9), 0, 9⟩, [⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩]⟩,
  ⟨⟨(1/11), (1/9), 0, 9⟩, [⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩]⟩,
  ⟨⟨(1/11), (1/9), 0, 9⟩, [⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩]⟩,
  ⟨⟨(1/11), (1/9), 0, 9⟩, [⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩]⟩,
  ⟨⟨(1/11), (1/9), 0, 9⟩, [⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩]⟩,
  ⟨⟨(1/11), (1/9), 0, 9⟩, [⟨(1/11), 0, 0⟩]⟩,
  ⟨⟨(1/11), (10/99), 0, 18⟩, [⟨(1/11), 0, 0⟩, ⟨(1/11), 0, 0⟩, ⟨(12/121), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩]⟩,
  ⟨⟨(6/55), (1/9), 1, 90⟩, [⟨(1/11), 0, 0⟩, ⟨(6/55), 1, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(1/11), 0, 1⟩, ⟨(6/55), 1, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(1/11), 0, 2⟩, ⟨(6/55), 1, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(1/11), 0, 3⟩, ⟨(6/55), 1, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(1/11), 0, 4⟩, ⟨(67/605), 1, 6⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(1/11), 0, 5⟩, ⟨(6/55), 1, 7⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(1/11), 0, 6⟩, ⟨(6/55), 1, 8⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(1/11), 0, 7⟩, ⟨(6/55), 1, 9⟩, ⟨(1/11), 0, 8⟩]⟩,
  ⟨⟨(12/121), (1/9), 1, 16⟩, [⟨(12/121), 1, 1⟩, ⟨(12/121), 1, 1⟩, ⟨(12/121), 1, 1⟩, ⟨(12/121), 1, 1⟩, ⟨(12/121), 1, 1⟩]⟩,
  ⟨⟨(1/11), (1/9), 1, 9⟩, []⟩,
  ⟨⟨(1/11), (1/9), 1, 9⟩, []⟩,
  ⟨⟨(1/11), (1/9), 1, 9⟩, []⟩,
  ⟨⟨(1/11), (1/9), 1, 9⟩, []⟩,
  ⟨⟨(1/11), (1/9), 1, 9⟩, []⟩,
  ⟨⟨(1/11), (1/9), 1, 9⟩, []⟩,
  ⟨⟨(1/11), (7/66), 1, 12⟩, []⟩,
  ⟨⟨(1/11), (21/209), 1, 19⟩, []⟩,
  ⟨⟨(23/220), (1/9), 2, 28⟩, [⟨(1/11), 1, 1⟩, ⟨(1/11), 1, 1⟩, ⟨(23/242), 1, 2⟩, ⟨(1/11), 1, 2⟩, ⟨(1/11), 1, 2⟩, ⟨(1/11), 1, 2⟩, ⟨(1/11), 1, 2⟩, ⟨(1/11), 1, 2⟩]⟩,
  ⟨⟨(23/231), (1/9), 2, 16⟩, []⟩,
  ⟨⟨(23/242), (1/9), 2, 12⟩, []⟩,
  ⟨⟨(1/11), (1/9), 2, 9⟩, []⟩,
  ⟨⟨(1/11), (1/9), 2, 9⟩, []⟩,
  ⟨⟨(1/11), (1/9), 2, 9⟩, []⟩,
  ⟨⟨(1/11), (1/9), 2, 9⟩, []⟩,
  ⟨⟨(1/11), (32/297), 2, 11⟩, []⟩,
  ⟨⟨(1/11), (8/77), 2, 14⟩, []⟩]

theorem size_checked : rows.length = smallBound 9 := by decide +kernel

theorem rows_checked : ∀ i : Fin rows.length,
    (rows.get i).Valid 9 (i.val+1) := by decide +kernel

theorem bounded_first (b c : ℕ) (hb : 1 ≤ b)
    (hbound : b ≤ smallBound 9) (hbc : b ≤ c) : TwoSpeedWindow 9 b c :=
  checked_rows_sound 9 rows (by decide) size_checked rows_checked b c hb hbound hbc

end Loneliness.TwoInsertions.Small9

namespace Loneliness.TwoInsertions.Small10

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def rows : List BaseRow := [
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (1/10), 0, 10⟩, [⟨(1/12), 0, 0⟩]⟩,
  ⟨⟨(1/12), (11/120), 0, 20⟩, [⟨(1/12), 0, 0⟩, ⟨(1/12), 0, 0⟩, ⟨(13/144), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩]⟩,
  ⟨⟨(13/132), (1/10), 1, 110⟩, [⟨(1/12), 0, 0⟩, ⟨(13/132), 1, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(1/12), 0, 1⟩, ⟨(13/132), 1, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(1/12), 0, 2⟩, ⟨(13/132), 1, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(1/12), 0, 3⟩, ⟨(13/132), 1, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(1/12), 0, 4⟩, ⟨(13/132), 1, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(1/12), 0, 5⟩, ⟨(13/132), 1, 7⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(1/12), 0, 6⟩, ⟨(13/132), 1, 8⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(1/12), 0, 7⟩, ⟨(13/132), 1, 9⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(1/12), 0, 8⟩, ⟨(13/132), 1, 10⟩, ⟨(1/12), 0, 9⟩]⟩,
  ⟨⟨(13/144), (1/10), 1, 18⟩, [⟨(13/144), 1, 1⟩, ⟨(13/144), 1, 1⟩, ⟨(13/144), 1, 1⟩, ⟨(13/144), 1, 1⟩, ⟨(13/144), 1, 1⟩, ⟨(13/144), 1, 1⟩]⟩,
  ⟨⟨(1/12), (1/10), 1, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 1, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 1, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 1, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 1, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 1, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 1, 10⟩, []⟩,
  ⟨⟨(1/12), (23/240), 1, 14⟩, []⟩,
  ⟨⟨(1/12), (23/252), 1, 21⟩, []⟩,
  ⟨⟨(25/264), (1/10), 2, 32⟩, [⟨(1/12), 1, 1⟩, ⟨(1/12), 1, 1⟩, ⟨(25/288), 1, 2⟩, ⟨(1/12), 1, 2⟩, ⟨(1/12), 1, 2⟩, ⟨(1/12), 1, 2⟩, ⟨(1/12), 1, 2⟩, ⟨(1/12), 1, 2⟩, ⟨(1/12), 1, 2⟩, ⟨(1/12), 1, 2⟩]⟩,
  ⟨⟨(25/276), (1/10), 2, 18⟩, []⟩,
  ⟨⟨(25/288), (1/10), 2, 13⟩, []⟩,
  ⟨⟨(1/12), (1/10), 2, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 2, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 2, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 2, 10⟩, []⟩,
  ⟨⟨(1/12), (1/10), 2, 10⟩, []⟩,
  ⟨⟨(1/12), (7/72), 2, 12⟩, []⟩]

theorem size_checked : rows.length = smallBound 10 := by decide +kernel

theorem rows_checked : ∀ i : Fin rows.length,
    (rows.get i).Valid 10 (i.val+1) := by decide +kernel

theorem bounded_first (b c : ℕ) (hb : 1 ≤ b)
    (hbound : b ≤ smallBound 10) (hbc : b ≤ c) : TwoSpeedWindow 10 b c :=
  checked_rows_sound 10 rows (by decide) size_checked rows_checked b c hb hbound hbc

end Loneliness.TwoInsertions.Small10

namespace Loneliness.TwoInsertions

theorem small_bounded_window (p b c : ℕ) (hp : 3 ≤ p) (hp' : p ≤ 10)
    (hb : 1 ≤ b) (hbound : b ≤ smallBound p) (hbc : b ≤ c) :
    TwoSpeedWindow p b c := by
  interval_cases p
  · exact Small3.bounded_first b c hb hbound hbc
  · exact Small4.bounded_first b c hb hbound hbc
  · exact Small5.bounded_first b c hb hbound hbc
  · exact Small6.bounded_first b c hb hbound hbc
  · exact Small7.bounded_first b c hb hbound hbc
  · exact Small8.bounded_first b c hb hbound hbc
  · exact Small9.bounded_first b c hb hbound hbc
  · exact Small10.bounded_first b c hb hbound hbc

end Loneliness.TwoInsertions

/-! The full two-speed interval theorem. Both added positive integer speeds
are unrestricted, and the time is a real number in the prescribed interval. -/

namespace Loneliness.TwoInsertions

theorem two_speed_window_sorted (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b)
    (hbc : b ≤ c) : TwoSpeedWindow p b c := by
  by_cases hsmallp : p ≤ 10
  · by_cases hsmallb : b ≤ smallBound p
    · exact small_bounded_window p b c hp hsmallp hb hsmallb hbc
    · exact window_above_small_bound p b c hp hb hbc (by omega)
  · exact large_parameter_window p b c (by omega) hb hbc

theorem two_speed_window (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b) (hc : 0 < c) :
    ∃ t ∈ Set.Icc (1/(p+2 : ℝ)) (1/(p : ℝ)),
      1/(p+2 : ℝ) ≤ distance ((b : ℝ)*t) ∧
      1/(p+2 : ℝ) ≤ distance ((c : ℝ)*t) := by
  rcases le_total b c with hbc | hcb
  · exact two_speed_window_sorted p b c hp hb hbc
  · exact twoSpeedWindow_symm (two_speed_window_sorted p c b hp hc hcb)

end Loneliness.TwoInsertions

open Prove2MeTwoLonelyRunnerInsertions

private lemma phase_eq (x : ℝ) : phaseDistance x = Loneliness.distance x := by
  rw [Loneliness.distance, abs_sub_round_eq_min]
  rfl

theorem solution (p b c : ℕ) (hp : 3 ≤ p) (hb : 0 < b) (hc : 0 < c) :
    ∃ t ∈ window p, delay p ≤ phaseDistance ((b : ℝ)*t) ∧
      delay p ≤ phaseDistance ((c : ℝ)*t) := by
  obtain ⟨t,ht,hs,hu⟩ := Loneliness.TwoInsertions.two_speed_window p b c hp hb hc
  exact ⟨t,ht,by rw [phase_eq]; exact hs,by rw [phase_eq]; exact hu⟩


