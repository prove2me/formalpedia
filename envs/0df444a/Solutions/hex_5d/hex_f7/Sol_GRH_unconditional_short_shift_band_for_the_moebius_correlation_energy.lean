-- Prove2me | solution 1 for GRH.unconditional_short_shift_band_for_the_moebius_correlation_energy
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T16:19:46.075734+00:00
-- url     : https://prove2.me/submissions/5539e9ce-3780-41de-a78b-39804c1b78a6

import Definitions.hex_ac.hex_c9.Def_GRH_MoebiusCorrelation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset GRH.BinomialMoebius GRH.MoebiusCorrelation
open scoped Classical

private theorem rowMass (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r) (n K : ℕ) :
    (∑ k ∈ range K, weight x r n k) ≤ (x+r)^n := by
  have p (k : ℕ) : 0 ≤ weight x r n k := by unfold weight;positivity
  have bound : (∑ k ∈ range K, weight x r n k) ≤ ∑ k ∈ range (n+1), weight x r n k := by
    by_cases h : K≤n+1
    · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun k _ _ => p k)
    · apply le_of_eq
      symm
      exact sum_subset (range_mono (by omega)) (fun k _ hn => by
        have lt : n<k := by simpa using hn
        simp [weight,Nat.choose_eq_zero_of_lt lt])
  rw [add_comm x r,add_pow]
  exact bound

private theorem realEq {q : ℕ} (a : ZMod q) (j k : ℕ) :
    (coeffMoment a j k:ℂ)=moment (classCoeff a) j k := by
  unfold coeffMoment moment momentAt
  push_cast
  apply sum_congr rfl
  intro n _
  by_cases h : (n:ZMod q)=a <;> simp [coeff,classCoeff,h,w]

private theorem covers (q n m : ℕ) [NeZero q] :
    (∑ a ∈ unitClasses q, coeff a n*coeff a m)=
      if sameUnit q n m then (ArithmeticFunction.moebius n:ℝ)*(ArithmeticFunction.moebius m:ℝ) else 0 := by
  classical
  by_cases u : IsUnit (n:ZMod q)
  · rw [sum_eq_single (n:ZMod q)]
    · by_cases he : (n:ZMod q)=(m:ZMod q)
      · simp [sameUnit,he,coeff,show IsUnit (m:ZMod q) from he ▸ u]
      · simp [sameUnit,he,u,coeff,Ne.symm he]
    · intro b _ hb;simp [coeff,Ne.symm hb]
    · intro hh;exact (hh (mem_filter.mpr ⟨mem_univ _,u⟩)).elim
  · rw [if_neg (show ¬sameUnit q n m from fun h => u h.2)]
    apply sum_eq_zero
    intro a ha
    have ne : (n:ZMod q)≠a := fun h => u (h ▸ (mem_filter.mp ha).2)
    simp [coeff,ne]

private noncomputable def pairValue (j n m : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n:ℝ)*(ArithmeticFunction.moebius m:ℝ)*row j n m

private theorem expand (q j : ℕ) [NeZero q] :
    energy q j=∑ n ∈ range (length j), ∑ m ∈ range (length j),
      if sameUnit q n m then pairValue j n m else 0 := by
  classical
  let R := range (length j)
  have each (a : ZMod q) : (∑ k ∈ R, (coeffMoment a j k)^2)=
      ∑ n ∈ R, ∑ m ∈ R, coeff a n*coeff a m*row j n m := by
    unfold coeffMoment
    simp_rw [pow_two,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    rw [row,mul_sum]
    exact sum_congr rfl (fun k _ => by ring)
  change (∑ a ∈ unitClasses q, ∑ k ∈ R, (coeffMoment a j k)^2)=_
  simp_rw [each]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [←sum_mul,covers]
  split <;> simp [pairValue]

private theorem countNear (q n H N : ℕ) [NeZero q] :
    ((range N).filter (fun m => sameUnit q n m ∧ ¬distant q H n m)).card ≤ 2*H+1 := by
  classical
  let T := (range N).filter (fun m => sameUnit q n m ∧ ¬distant q H n m)
  let L := Icc (n/q-H) (n/q+H)
  have maps : Set.MapsTo (fun m : ℕ => m/q) (T:Set ℕ) (L:Set ℕ) := by
    intro m hm
    have h := (mem_filter.mp hm).2.2
    change ¬(n/q+H<m/q ∨ m/q+H<n/q) at h
    apply mem_Icc.mpr
    change n/q-H≤ m/q ∧ m/q≤n/q+H
    exact ⟨Nat.sub_le_iff_le_add.mpr (le_of_not_gt (fun hh => h (Or.inr hh))),le_of_not_gt (fun hh => h (Or.inl hh))⟩
  have inj : (T:Set ℕ).InjOn (fun m : ℕ => m/q) := by
    intro m hm b hb e
    have h := (mem_filter.mp hm).2.1.1.symm.trans (mem_filter.mp hb).2.1.1
    have rem := congrArg ZMod.val h
    rw [ZMod.val_natCast,ZMod.val_natCast] at rem
    change m/q=b/q at e
    calc m = q*(m/q)+m%q := (Nat.div_add_mod m q).symm
         _ = q*(b/q)+b%q := by rw [e,rem]
         _ = b := Nat.div_add_mod b q
  apply (card_le_card_of_injOn _ maps inj).trans
  dsimp only [L]
  rw [Nat.card_Icc]
  omega

private theorem pairBound (j n m : ℕ) : |pairValue j n m| ≤ (center j+radius j)^n := by
  classical
  let D : ℝ := scale j
  let x := center j
  let r := radius j
  let z := x+r
  let N := length j
  have hD1 : 1≤D := by change (1:ℝ)≤((2^j:ℕ):ℝ);exact_mod_cast Nat.one_le_two_pow
  have hD : 0<D := zero_lt_one.trans_le hD1
  have hx : 0≤x := by change 0≤1-1/D;linarith only [(div_le_one hD).mpr hD1]
  have hr : 0≤r := by change 0≤3/(4*D);positivity
  have z0 : 0≤z := add_nonneg hx hr
  have gap : 1-z=1/(4*D) := by dsimp only [z,x,r,center,radius,D];ring
  have z1 : z<1 := by linarith only [gap,show 0<1/(4*D) by positivity]
  have wp (n k : ℕ) : 0≤w j n k := by change 0≤weight x r n k;unfold weight;positivity
  have mass (n : ℕ) : (∑ k ∈ range N, w j n k) ≤ z^n := rowMass x r hx hr n N
  have cap (m k : ℕ) (hk : k ∈ range N) : w j m k≤1 :=
    ((single_le_sum (s:=range N) (fun i _ => wp m i) hk).trans (mass m)).trans (pow_le_one₀ z0 z1.le)
  have pb (n m : ℕ) : |pairValue j n m| ≤ z^n := by
    have p : 0≤row j n m := sum_nonneg (fun k _ => mul_nonneg (wp n k) (wp m k))
    have rowBound : row j n m≤z^n := (sum_le_sum (fun k hk => mul_le_of_le_one_right (wp n k) (cap m k hk))).trans (mass n)
    have mu (b : ℕ) : |(ArithmeticFunction.moebius b:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=b)
    rw [pairValue,abs_mul,abs_mul,abs_of_nonneg p]
    exact (mul_le_of_le_one_left p ((mul_le_of_le_one_left (abs_nonneg _) (mu n)).trans (mu m))).trans rowBound
  exact pb n m

private theorem bandOriginal (q j H : ℕ) [NeZero q] :
    (∀ B : ZMod q → ℝ, (∀ a ∈ unitClasses q, (∑ k ∈ range (length j), ‖moment (classCoeff a) j k‖) ≤ B a) →
      energy q j ≤ ∑ a ∈ unitClasses q, (B a)^2) ∧
    (∀ a : ZMod q, IsUnit a → ∀ k<length j, ‖moment (classCoeff a) j k‖^2 ≤ energy q j) ∧
    |energy q j-far q j H| ≤ 4*(scale j:ℝ)*(2*(H:ℝ)+1) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro B bounds
    unfold energy
    apply sum_le_sum
    intro a ha
    have eqn (k : ℕ) : (coeffMoment a j k)^2 = ‖moment (classCoeff a) j k‖^2 := by
      rw [←realEq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    simp_rw [eqn]
    have p := sum_sq_le_sq_sum_of_nonneg (s:=range (length j)) (fun k _ => norm_nonneg (moment (classCoeff a) j k))
    exact p.trans (pow_le_pow_left₀ (sum_nonneg fun k _ => norm_nonneg _) (bounds a ha) 2)
  · intro a ha k hk
    rw [←realEq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have term := single_le_sum (s:=range (length j)) (f:=fun r => (coeffMoment a j r)^2)
      (fun r _ => sq_nonneg _) (mem_range.mpr hk)
    exact term.trans (single_le_sum (s:=unitClasses q) (f:=fun b => ∑ r ∈ range (length j), (coeffMoment b j r)^2)
      (fun b _ => sum_nonneg (fun r _ => sq_nonneg _)) (mem_filter.mpr ⟨mem_univ _,ha⟩))
  · let D : ℝ := scale j
    let x := center j
    let r := radius j
    let z := x+r
    let N := length j
    have hD1 : 1≤D := by change (1:ℝ)≤((2^j:ℕ):ℝ);exact_mod_cast Nat.one_le_two_pow
    have hD : 0<D := zero_lt_one.trans_le hD1
    have hx : 0≤x := by change 0≤1-1/D;linarith only [(div_le_one hD).mpr hD1]
    have hr : 0≤r := by change 0≤3/(4*D);positivity
    have z0 : 0≤z := add_nonneg hx hr
    have gap : 1-z=1/(4*D) := by dsimp only [z,x,r,center,radius,D];ring
    have z1 : z<1 := by linarith only [gap,show 0<1/(4*D) by positivity]
    have pb (n m : ℕ) : |pairValue j n m| ≤ z^n := pairBound j n m
    let close := fun n m => sameUnit q n m ∧ ¬distant q H n m
    have eqn : energy q j-far q j H = ∑ n ∈ range N, ∑ m ∈ range N,
        if close n m then pairValue j n m else 0 := by
      rw [expand]
      unfold far
      rw [←sum_sub_distrib]
      apply sum_congr rfl
      intro n _
      rw [←sum_sub_distrib]
      apply sum_congr rfl
      intro m _
      by_cases hs : sameUnit q n m <;> by_cases hd : distant q H n m <;> simp [hs,hd,close,pairValue]
    have geo : (∑ n ∈ range N, z^n) ≤ 4*D := by
      have h : (∑ n ∈ range N, z^n) ≤ 1/(1-z) := by
        apply (le_div_iff₀ (by linarith)).mpr
        rw [geom_sum_mul_neg]
        linarith only [pow_nonneg z0 N]
      rwa [gap,one_div_one_div] at h
    rw [eqn]
    calc
      _ ≤ ∑ n ∈ range N, (2*(H:ℝ)+1)*z^n := (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun n _ => by
        apply (abs_sum_le_sum_abs ..).trans
        calc
          _ ≤ ∑ m ∈ range N, if close n m then z^n else 0 := sum_le_sum (fun m _ => by
            by_cases h : close n m
            · simpa [h] using pb n m
            · simp [h])
          _ = (((range N).filter (close n)).card:ℝ)*z^n := by rw [←sum_filter];simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast countNear q n H N) (pow_nonneg z0 n)))
      _ ≤ _ := by rw [←mul_sum];exact (mul_le_mul_of_nonneg_left geo (by positivity)).trans_eq (by ring)

private theorem geomCap {z : ℝ} (hz : 0≤z) (hlt : z<1) (N : ℕ) :
    (∑ n ∈ range N, z^n) ≤ 1/(1-z) := by
  apply (le_div_iff₀ (by linarith)).mpr
  rw [geom_sum_mul_neg]
  linarith only [pow_nonneg hz N]

private theorem strides {z : ℝ} (hz : 0≤z) (hlt : z<1) (q N : ℕ) [NeZero q] :
    (∑ t ∈ range N, z^(q*(t+1))) ≤ 1/((q:ℝ)*(1-z)) := by
  have hq : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have ylt : z^q<1 := pow_lt_one₀ hz hlt (NeZero.ne q)
  have y0 : 0≤z^q := pow_nonneg hz _
  have block : (q:ℝ)*z^q ≤ ∑ i ∈ range q, z^i := by
    calc _ = ∑ _i ∈ range q, z^q := by simp
         _ ≤ _ := sum_le_sum (fun i hi => pow_le_pow_of_le_one hz hlt.le (mem_range.mp hi).le)
  have comp := mul_le_mul_of_nonneg_right block (sub_nonneg.mpr hlt.le)
  rw [geom_sum_mul_neg] at comp
  calc
    _ = z^q*(∑ i ∈ range N, (z^q)^i) := by
      rw [mul_sum]
      exact sum_congr rfl (fun i _ => by rw [pow_mul,pow_succ,mul_comm])
    _ ≤ z^q*(1/(1-z^q)) := mul_le_mul_of_nonneg_left (geomCap y0 ylt N) y0
    _ ≤ _ := by
      rw [mul_one_div]
      apply (div_le_div_iff₀ (sub_pos.mpr ylt) (mul_pos hq (sub_pos.mpr hlt))).mpr
      linarith only [comp]

private noncomputable def side (q j H n m : ℕ) : ℝ :=
  if sameUnit q n m ∧ n/q+H<m/q then pairValue j n m else 0

private theorem reflectPair (j n m : ℕ) : pairValue j n m=pairValue j m n := by
  have r : row j n m=row j m n := sum_congr rfl (fun k _ => mul_comm ..)
  unfold pairValue
  rw [r,mul_comm (ArithmeticFunction.moebius n:ℝ) (ArithmeticFunction.moebius m:ℝ)]

private theorem halfSum (q j H : ℕ) [NeZero q] :
    far q j H=2*(∑ n ∈ range (length j), ∑ m ∈ range (length j), side q j H n m) := by
  classical
  let R := range (length j)
  have part (n m : ℕ) : (if sameUnit q n m ∧ distant q H n m then pairValue j n m else 0)=
      side q j H n m+side q j H m n := by
    have symm : sameUnit q m n ↔ sameUnit q n m :=
      ⟨fun h => ⟨h.1.symm,h.1 ▸ h.2⟩,fun h => ⟨h.1.symm,h.1 ▸ h.2⟩⟩
    by_cases s : sameUnit q n m
    · by_cases l : n/q+H<m/q
      · have rr : ¬m/q+H<n/q := by omega
        simp [side,distant,symm,s,l,rr]
      · by_cases rr : m/q+H<n/q
        · simp [side,distant,symm,s,l,rr,reflectPair j n m]
        · simp [side,distant,symm,s,l,rr]
    · simp [side,symm,s]
  have swap : (∑ n ∈ R, ∑ m ∈ R, side q j H m n)=(∑ n ∈ R, ∑ m ∈ R, side q j H n m) := sum_comm
  change (∑ n ∈ R, ∑ m ∈ R, if sameUnit q n m ∧ distant q H n m then pairValue j n m else 0)=_
  simp_rw [part,sum_add_distrib]
  rw [swap,two_mul]

private theorem halfRow (q j H n : ℕ) [NeZero q] :
    let z := center j+radius j
    |∑ m ∈ range (length j), side q j H n m| ≤
      z^n*z^(q*H)*(∑ t ∈ range (length j), z^(q*(t+1))) := by
  classical
  let z := center j+radius j
  let N := length j
  let T := (range N).filter (fun m => sameUnit q n m ∧ n/q+H<m/q)
  let f := fun m : ℕ => m/q-(n/q+H+1)
  have step (m : ℕ) (hm : m∈T) : m=n+q*H+q*(f m+1) := by
    have spec := (mem_filter.mp hm).2
    have rem := congrArg ZMod.val spec.1.1
    simp only [ZMod.val_natCast] at rem
    have quotient : m/q=n/q+H+1+f m := (Nat.add_sub_of_le (show n/q+H+1≤ m/q from spec.2)).symm
    calc m = q*(m/q)+m%q := (Nat.div_add_mod m q).symm
         _ = (q*(n/q)+n%q)+q*H+q*(f m+1) := by rw [quotient,rem];ring
         _ = _ := by rw [Nat.div_add_mod n q]
  have inj : (T:Set ℕ).InjOn f := by
    intro a ha b hb e
    exact (step a ha).trans ((congrArg (fun t => n+q*H+q*(t+1)) e).trans (step b hb).symm)
  have sub : T.image f ⊆ range N := by
    intro t ht
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr ((Nat.sub_le _ _).trans_lt ((Nat.div_le_self m q).trans_lt (mem_range.mp (mem_filter.mp hm).1)))
  have hd1 : 1 ≤ (scale j:ℝ) := by unfold scale;exact_mod_cast Nat.one_le_two_pow
  have hd : 0 < (scale j:ℝ) := zero_lt_one.trans_le hd1
  have z0 : 0≤z := by
    have hx : 0≤center j := sub_nonneg.mpr ((div_le_one hd).mpr hd1)
    exact add_nonneg hx (show 0≤radius j by unfold radius;positivity)
  dsimp only
  change |∑ m ∈ range N, side q j H n m| ≤ z^n*z^(q*H)*(∑ t ∈ range N, z^(q*(t+1)))
  calc
    _ ≤ ∑ m ∈ range N, if sameUnit q n m ∧ n/q+H<m/q then z^m else 0 :=
      (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun m _ => by
        by_cases h : sameUnit q n m ∧ n/q+H<m/q
        · simpa only [side,if_pos h,reflectPair j n m] using pairBound j m n
        · simp [side,h]))
    _ = ∑ m ∈ T, z^m := by rw [sum_filter]
    _ = ∑ t ∈ T.image f, z^(n+q*H+q*(t+1)) := by
      rw [sum_image inj]
      exact sum_congr rfl (fun m hm => congrArg (z^·) (step m hm))
    _ ≤ ∑ t ∈ range N, z^(n+q*H+q*(t+1)) :=
      sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => pow_nonneg z0 _)
    _ = _ := by rw [mul_sum];exact sum_congr rfl (fun t _ => by rw [pow_add,pow_add])

private theorem separated (q j H : ℕ) [NeZero q] :
    |far q j H| ≤ 32*(scale j:ℝ)^2*(center j+radius j)^(q*H)/(q:ℝ) := by
  let D : ℝ := scale j
  let z := center j+radius j
  let N := length j
  have hd1 : 1≤D := by change (1:ℝ)≤((2^j:ℕ):ℝ);exact_mod_cast Nat.one_le_two_pow
  have hd : 0<D := zero_lt_one.trans_le hd1
  have hq : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have z0 : 0≤z := add_nonneg (sub_nonneg.mpr ((div_le_one hd).mpr hd1))
    (show 0≤radius j by unfold radius;positivity)
  have gap : 1-z=1/(4*D) := by dsimp only [z,center,radius,D];ring
  have z1 : z<1 := by linarith only [gap,show 0<1/(4*D) by positivity]
  have st := strides z0 z1 q N
  have sc : 1/((q:ℝ)*(1-z))=4*D/q := by rw [gap];field_simp
  rw [sc] at st
  have geo := geomCap z0 z1 N
  rw [gap,one_div_one_div] at geo
  have h : |∑ n ∈ range N, ∑ m ∈ range N, side q j H n m| ≤ (4*D)*(z^(q*H)*(4*D/q)) := by
    calc
      _ ≤ ∑ n ∈ range N, z^n*(z^(q*H)*(4*D/q)) := (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun n _ =>
        (halfRow q j H n).trans ((mul_le_mul_of_nonneg_left st (mul_nonneg (pow_nonneg z0 _) (pow_nonneg z0 _))).trans_eq (by ring))))
      _ ≤ _ := by rw [←sum_mul];exact mul_le_mul_of_nonneg_right geo (by positivity)
  rw [halfSum,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change 2*|∑ n ∈ range N, ∑ m ∈ range N, side q j H n m| ≤ 32*D^2*z^(q*H)/q
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

private theorem powerInRange (q j H : ℕ) [NeZero q] (σ : ℝ)
    (h : (scale j:ℝ)^(2-2*σ)*(center j+radius j)^(q*H) ≤ q) :
    |far q j H| ≤ 32*(scale j:ℝ)^(2*σ) := by
  let D : ℝ := scale j
  let z := center j+radius j
  have hd : 0<D := by dsimp [D,scale];positivity
  have hq : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have power : D^(2*σ)*D^(2-2*σ)=D^2 := by
    rw [←Real.rpow_add hd,show 2*σ+(2-2*σ)=2 by ring,Real.rpow_two]
  change D^(2-2*σ)*z^(q*H) ≤ q at h
  have a := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hd.le (2*σ))
  rw [←mul_assoc,power] at a
  exact (separated q j H).trans ((div_le_iff₀ hq).mpr (by
    change 32*D^2*z^(q*H) ≤ 32*D^(2*σ)*q
    nlinarith only [a]))

private theorem noPairs (q j H : ℕ) [NeZero q] (h : length j≤q*(H+1)) :
    far q j H=0 := by
  classical
  rw [halfSum]
  have zero : (∑ n ∈ range (length j), ∑ m ∈ range (length j), side q j H n m)=0 := by
    apply sum_eq_zero
    intro n _
    apply sum_eq_zero
    intro m hm
    apply if_neg
    intro hd
    have hH : H+1≤ m/q := Nat.succ_le_of_lt ((Nat.le_add_left H (n/q)).trans_lt hd.2)
    have cap := (Nat.mul_le_mul_left q hH).trans (Nat.mul_div_le m q)
    exact (Nat.not_lt_of_ge (h.trans cap)) (mem_range.mp hm)
  rw [zero,mul_zero]

theorem solution (q j H : ℕ) [NeZero q] :
    (∀ B : ZMod q → ℝ, (∀ a ∈ unitClasses q, (∑ k ∈ range (length j), ‖moment (classCoeff a) j k‖) ≤ B a) →
      energy q j ≤ ∑ a ∈ unitClasses q, (B a)^2) ∧
    (∀ a : ZMod q, IsUnit a → ∀ k<length j, ‖moment (classCoeff a) j k‖^2 ≤ energy q j) ∧
    |energy q j-far q j H| ≤ 4*(scale j:ℝ)*(2*(H:ℝ)+1) ∧
    |far q j H| ≤ 32*(scale j:ℝ)^2*(center j+radius j)^(q*H)/(q:ℝ) ∧
    (∀ σ : ℝ, (scale j:ℝ)^(2-2*σ)*(center j+radius j)^(q*H) ≤ q →
      |far q j H| ≤ 32*(scale j:ℝ)^(2*σ)) ∧
    (length j≤q*(H+1) → far q j H=0) := by
  have b := bandOriginal q j H
  exact ⟨b.1,b.2.1,b.2.2,separated q j H,powerInRange q j H,noPairs q j H⟩
