-- Prove2me | solution 1 for hypergeometric_count_variation_is_uniform_under_vanishing_sampling_fraction
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:40:27.554426+00:00
-- url     : https://prove2.me/submissions/ce3c3c90-da6a-4932-b783-4d0871fd2cd9

import Definitions.hex_e9.hex_d8.Def_B66P0204
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MarkedSampling

private noncomputable abbrev wstep (N K : ℕ) (i j : ℕ) : ℝ := clipUnit (((K:ℝ)-j)/((N:ℝ)-i))
private noncomputable abbrev istep (p : ℝ) (_i _j : ℕ) : ℝ := p

private theorem clip01 (x : ℝ) : 0≤clipUnit x ∧ clipUnit x≤1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

private theorem clip_of_bounds {x : ℝ} (l : 0≤x) (u : x≤1) : clipUnit x=x := by
  simp [clipUnit,min_eq_right u,max_eq_right l]

private theorem clipSq {p : ℝ} (hp : 0≤p) (hq : p≤1) (x : ℝ) :
    (clipUnit x-p)^2 ≤ (x-p)^2 := by
  rcases le_or_gt x 0 with h|h
  · rw [show clipUnit x=0 by simp [clipUnit,min_eq_right (h.trans zero_le_one),max_eq_left h]]
    nlinarith [mul_nonneg (neg_nonneg.mpr h) hp,sq_nonneg x]
  rcases le_or_gt x 1 with h'|h'
  · rw [clip_of_bounds h.le h']
  · rw [show clipUnit x=1 by simp [clipUnit,min_eq_left h'.le]]
    nlinarith [sq_nonneg (x-1),mul_nonneg (sub_nonneg.mpr h'.le) (sub_nonneg.mpr hq)]

private theorem lawPos (step : ℕ→ℕ→ℝ) (bounds : ∀ i j,0≤step i j ∧ step i j≤1) (i j : ℕ) :
    0≤countLaw step i j := by
  induction i generalizing j with
  | zero => simp only [countLaw]; split <;> positivity
  | succ i ih =>
    rw [countLaw]
    apply add_nonneg (mul_nonneg (sub_nonneg.mpr (bounds _ _).2) (ih _))
    split
    · exact le_rfl
    · exact mul_nonneg (bounds _ _).1 (ih _)

private theorem lawZero (step : ℕ→ℕ→ℝ) (i j : ℕ) (h : i<j) : countLaw step i j=0 := by
  induction i generalizing j with
  | zero => simp [countLaw,h.ne']
  | succ i ih => rw [countLaw,ih j (by omega),if_neg (by omega),ih (j-1) (by omega)]; ring

private noncomputable def first (step : ℕ→ℕ→ℝ) (i j : ℕ) : ℝ :=
  (1-step i j)*countLaw step i j

private noncomputable def second (step : ℕ→ℕ→ℝ) (i j : ℕ) : ℝ :=
  step i j*countLaw step i j

private theorem splitLaw (step : ℕ→ℕ→ℝ) (i j : ℕ) :
    countLaw step (i+1) j = first step i j + if j=0 then 0 else second step i (j-1) := rfl

private theorem expectNext (step : ℕ→ℕ→ℝ) (i : ℕ) (g : ℕ→ℝ) :
    (∑ j∈Finset.range (i+2), countLaw step (i+1) j*g j)=
    ∑ j∈Finset.range (i+1), countLaw step i j*((1-step i j)*g j+step i j*g (j+1)) := by
  simp_rw [splitLaw,add_mul,Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (f:=fun j => first step i j*g j)]
  simp only [first,lawZero step i (i+1) (by omega),mul_zero,add_zero]
  rw [Finset.sum_range_succ' (f:=fun j => (if j=0 then 0 else second step i (j-1))*g j)]
  simp only [Nat.add_one_ne_zero,if_false,if_true,Nat.add_sub_cancel,zero_mul,add_zero]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold second
  ring

private theorem massOne (step : ℕ→ℕ→ℝ) (i : ℕ) :
    (∑ j∈Finset.range (i+1),countLaw step i j)=1 := by
  induction i with
  | zero => simp [countLaw]
  | succ i ih =>
    have H := expectNext step i (fun _ => 1)
    simpa [show ∀ j, 1-step i j+step i j=1 by intro; ring,ih] using H

private theorem wFeasibleZero {N K : ℕ} (hKN : K≤N) (i j : ℕ) (hi : i≤N)
    (illegal : K < j ∨ N - K < i - j) : countLaw (wstep N K) i j=0 := by
  induction i generalizing j with
  | zero =>
    have e : j≠0 := by rcases illegal with H|H <;> omega
    simp [countLaw,e]
  | succ i ih =>
    have inext : i<N := by omega
    have hn : (i:ℝ)<N := by exact_mod_cast inext
    have denom : 0 < (N:ℝ)-i := sub_pos.mpr hn
    rw [countLaw]
    have z1 : (1-wstep N K i j)*countLaw (wstep N K) i j=0 := by
      by_cases H : K < j ∨ N - K < i - j
      · rw [ih j (by omega) H,mul_zero]
      · have E : K+i=N+j := by
          rcases illegal with hh|hh
          · exact (H (Or.inl hh)).elim
          · have b : ¬ (N - K < i - j) := fun e => H (Or.inr e)
            omega
        have En : ((K:ℝ)+i)=(N:ℝ)+j := by exact_mod_cast E
        have Eq : ((K:ℝ)-j)/((N:ℝ)-i)=1 := (div_eq_iff denom.ne').mpr (by linarith)
        simp [Eq,clipUnit]
    have z2 : (if j=0 then 0 else wstep N K i (j-1)*countLaw (wstep N K) i (j-1))=0 := by
      by_cases hj : j=0
      · simp [hj]
      rw [if_neg hj]
      by_cases H : K < j-1 ∨ N - K < i-(j-1)
      · rw [ih (j-1) (by omega) H,mul_zero]
      · have e : j-1=K := by
          rcases illegal with hh|hh
          · have a : ¬ (K < j-1) := fun e => H (Or.inl e)
            omega
          · exact (H (Or.inr (by omega))).elim
        simp [e,clipUnit]
    rw [z1,z2,add_zero]

private theorem rawOnSupport {N K i j : ℕ} (hKN : K≤N) (hi : i<N)
    (nz : countLaw (wstep N K) i j ≠ 0) :
    wstep N K i j=((K:ℝ)-j)/((N:ℝ)-i) := by
  have d : (i:ℝ)<N := by exact_mod_cast hi
  have a : j≤K := by by_contra! H; exact nz (wFeasibleZero hKN i j (by omega) (Or.inl H))
  have b : i-j≤N-K := by by_contra! H; exact nz (wFeasibleZero hKN i j (by omega) (Or.inr H))
  have e : K+i≤N+j := by omega
  have E : ((K:ℝ)+i)≤(N:ℝ)+j := by exact_mod_cast e
  refine clip_of_bounds (div_nonneg (sub_nonneg.mpr (by exact_mod_cast a)) (sub_pos.mpr d).le) ?_
  apply (div_le_iff₀ (sub_pos.mpr d)).mpr
  linarith

private theorem rawDrift {N K i j : ℕ} (hN : 0<N) (hi : i<N) :
    ((K:ℝ)-j)/((N:ℝ)-i)-(K:ℝ)/N = -((j:ℝ)-i*((K:ℝ)/N))/((N:ℝ)-i) := by
  have a : (0:ℝ)<N := by exact_mod_cast hN
  have b : (i:ℝ)<N := by exact_mod_cast hi
  field_simp [a.ne',(sub_pos.mpr b).ne']
  <;> ring

private noncomputable def centered (p : ℝ) (i j : ℕ) : ℝ := (j:ℝ)-i*p
private noncomputable def mean (step : ℕ→ℕ→ℝ) (p : ℝ) (i : ℕ) : ℝ :=
  ∑ j∈Finset.range (i+1),countLaw step i j*centered p i j
private noncomputable def variance (step : ℕ→ℕ→ℝ) (p : ℝ) (i : ℕ) : ℝ :=
  ∑ j∈Finset.range (i+1),countLaw step i j*(centered p i j)^2

private theorem meanStep {step : ℕ→ℕ→ℝ} {p d : ℝ} (i : ℕ)
    (drift : ∀ j, countLaw step i j≠0 → step i j-p= -d*centered p i j) :
    mean step p (i+1)=(1-d)*mean step p i := by
  unfold mean
  rw [expectNext step i (centered p (i+1)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hz : countLaw step i j=0
  · simp [hz]
  · have H := drift j hz
    unfold centered at H ⊢
    push_cast
    rw [show step i j=p-d*((j:ℝ)-i*p) by linarith]
    ring

private theorem varStep {step : ℕ→ℕ→ℝ} {p d : ℝ} (i : ℕ)
    (drift : ∀ j, countLaw step i j≠0 → step i j-p= -d*centered p i j) :
    variance step p (i+1)=(1-2*d)*variance step p i-(d*(1-2*p))*mean step p i+p*(1-p) := by
  unfold variance
  rw [expectNext step i (fun j => (centered p (i+1) j)^2)]
  have A : (∑ j∈Finset.range (i+1),countLaw step i j*(p*(1-p)))=p*(1-p) := by
    rw [←Finset.sum_mul,massOne,one_mul]
  rw [←A,mean,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hz : countLaw step i j=0
  · simp [hz]
  · have H := drift j hz
    unfold centered at H ⊢
    push_cast
    rw [show step i j=p-d*((j:ℝ)-i*p) by linarith]
    ring

private theorem momentBound {step : ℕ→ℕ→ℝ} (p : ℝ) (s : ℕ) (d : ℕ→ℝ)
    (d0 : ∀ i<s,0≤d i) (bounds : ∀ i j,0≤step i j ∧ step i j≤1)
    (drift : ∀ i<s,∀ j, countLaw step i j≠0 → step i j-p= -d i*centered p i j) :
    ∀ i≤s, mean step p i=0 ∧ variance step p i ≤ (i:ℝ)*p*(1-p) := by
  intro i
  induction i with
  | zero => simp [mean,variance,countLaw,centered]
  | succ i ih =>
    intro hi
    have E := ih (by omega)
    have D := drift i (by omega)
    have v0 : 0≤variance step p i := Finset.sum_nonneg (fun j _ => mul_nonneg (lawPos step bounds i j) (sq_nonneg _))
    constructor
    · rw [meanStep i D,E.1,mul_zero]
    · rw [varStep i D,E.1,mul_zero,sub_zero]
      push_cast
      have q := mul_nonneg (d0 i (by omega)) v0
      nlinarith [E.2]

end MarkedSampling

namespace MarkedSampling

private noncomputable def distSq (x y : ℝ) : ℝ := (√x-√y)^2
private noncomputable def lawDist (β γ : ℕ→ℕ→ℝ) (i : ℕ) : ℝ :=
  ∑ j∈Finset.range (i+1),distSq (countLaw β i j) (countLaw γ i j)

private theorem distExpand {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    distSq x y=x+y-2*√x*√y := by
  unfold distSq
  nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy]

private theorem mergeDist {x y u v : ℝ} (hx : 0≤x) (hy : 0≤y) (hu : 0≤u) (hv : 0≤v) :
    distSq (x+y) (u+v) ≤ distSq x u + distSq y v := by
  have h₁ : 0≤√x*√u+√y*√v := by positivity
  have h₂ : 0≤√(x+y)*√(u+v) := by positivity
  have H : (√x*√u+√y*√v)^2 ≤ (√(x+y)*√(u+v))^2 := by
    rw [mul_pow,Real.sq_sqrt (add_nonneg hx hy),Real.sq_sqrt (add_nonneg hu hv)]
    have C (a b c d : ℝ) : (a*c+b*d)^2 ≤ (a^2+b^2)*(c^2+d^2) := by
      nlinarith [sq_nonneg (a*d-b*c)]
    simpa only [Real.sq_sqrt hx,Real.sq_sqrt hy,Real.sq_sqrt hu,Real.sq_sqrt hv] using
      C (√x) (√y) (√u) (√v)
  have k : √x*√u+√y*√v ≤ √(x+y)*√(u+v) := by
    nlinarith [H,mul_nonneg h₂ (sub_nonneg.mpr (show 0≤√x*√u+√y*√v from h₁))]
  rw [distExpand (add_nonneg hx hy) (add_nonneg hu hv),distExpand hx hu,distExpand hy hv]
  linarith

private theorem splitDist {x y a b : ℝ} (hx : 0≤x) (hy : 0≤y)
    (ha : 0≤a) (ha' : a≤1) (hb : 0≤b) (hb' : b≤1) :
    distSq ((1-a)*x) ((1-b)*y)+distSq (a*x) (b*y)=
    distSq x y+√x*√y*(distSq a b+distSq (1-a) (1-b)) := by
  have ac := sub_nonneg.mpr ha'
  have bc := sub_nonneg.mpr hb'
  rw [distExpand (mul_nonneg ac hx) (mul_nonneg bc hy),distExpand (mul_nonneg ha hx) (mul_nonneg hb hy),
    distExpand hx hy,distExpand ha hb,distExpand ac bc]
  rw [Real.sqrt_mul ac,Real.sqrt_mul bc,Real.sqrt_mul ha,Real.sqrt_mul hb]
  ring

private theorem lawDistStep (β γ : ℕ→ℕ→ℝ) (i : ℕ)
    (B : ∀ i j,0≤β i j ∧ β i j≤1) (G : ∀ i j,0≤γ i j ∧ γ i j≤1) :
    lawDist β γ (i+1) ≤ lawDist β γ i + ∑ j∈Finset.range (i+1),
      √(countLaw β i j)*√(countLaw γ i j)*
        (distSq (β i j) (γ i j)+distSq (1-β i j) (1-γ i j)) := by
  let late (b : ℕ→ℕ→ℝ) (j : ℕ) := if j=0 then 0 else second b i (j-1)
  have lateNonneg (b : ℕ→ℕ→ℝ) (hb : ∀ i j,0≤b i j ∧ b i j≤1) (j : ℕ) : 0≤late b j := by
    unfold late
    split
    · exact le_rfl
    · exact mul_nonneg (hb _ _).1 (lawPos b hb _ _)
  have E1 : (∑ j∈Finset.range (i+2),distSq (first β i j) (first γ i j))=
      ∑ j∈Finset.range (i+1),distSq (first β i j) (first γ i j) := by
    rw [Finset.sum_range_succ]
    simp [first,lawZero β i (i+1) (by omega),lawZero γ i (i+1) (by omega),distSq]
  have E2 : (∑ j∈Finset.range (i+2),distSq (late β j) (late γ j))=
      ∑ j∈Finset.range (i+1),distSq (second β i j) (second γ i j) := by
    rw [Finset.sum_range_succ']
    simp [late,distSq]
  calc
    _ ≤ ∑ j∈Finset.range (i+2),(distSq (first β i j) (first γ i j)+distSq (late β j) (late γ j)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [splitLaw β,splitLaw γ]
      exact mergeDist (mul_nonneg (sub_nonneg.mpr (B _ _).2) (lawPos β B _ _))
        (lateNonneg β B _) (mul_nonneg (sub_nonneg.mpr (G _ _).2) (lawPos γ G _ _)) (lateNonneg γ G _)
    _ = _ := by
      rw [Finset.sum_add_distrib,E1,E2,lawDist,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      exact splitDist (lawPos β B _ _) (lawPos γ G _ _) (B _ _).1 (B _ _).2 (G _ _).1 (G _ _).2

private theorem oneDist {a p : ℝ} (ha : 0≤a) (hp : 0<p) :
    distSq a p ≤ (a-p)^2/p := by
  apply (le_div_iff₀ hp).mpr
  have E : p≤(√a+√p)^2 := by
    nlinarith [Real.sq_sqrt hp.le,sq_nonneg (√a),mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg p)]
  calc
    distSq a p*p ≤ (√a-√p)^2*(√a+√p)^2 :=
      mul_le_mul_of_nonneg_left E (sq_nonneg _)
    _ = _ := by
      rw [←mul_pow,show (√a-√p)*(√a+√p)=a-p by nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hp.le]]

private theorem binaryDist {a p : ℝ} (ha : 0≤a) (ha' : a≤1) (hp : 0<p) (hp' : p<1) :
    distSq a p+distSq (1-a) (1-p) ≤ (a-p)^2/(p*(1-p)) := by
  apply (le_div_iff₀ (mul_pos hp (sub_pos.mpr hp'))).mpr
  have H := (le_div_iff₀ hp).mp (oneDist ha hp)
  have H' := (le_div_iff₀ (sub_pos.mpr hp')).mp (oneDist (sub_nonneg.mpr ha') (sub_pos.mpr hp'))
  have E := mul_le_mul_of_nonneg_right H (sub_nonneg.mpr hp'.le)
  have E' := mul_le_mul_of_nonneg_right H' hp.le
  linarith [show ((1-a)-(1-p))^2=(a-p)^2 by ring]

private theorem distControlsTV (β γ : ℕ→ℕ→ℝ) (i : ℕ)
    (B : ∀ i j,0≤β i j ∧ β i j≤1) (G : ∀ i j,0≤γ i j ∧ γ i j≤1) :
    countTV i (countLaw β i) (countLaw γ i)^2 ≤ lawDist β γ i := by
  let X := countLaw β i
  let Y := countLaw γ i
  have E (j : ℕ) : |X j-Y j| = |√(X j)-√(Y j)| * (√(X j)+√(Y j)) := by
    have dif : X j-Y j=(√(X j)-√(Y j))*(√(X j)+√(Y j)) := by
      nlinarith [Real.sq_sqrt (lawPos β B i j),Real.sq_sqrt (lawPos γ G i j)]
    calc
      _ = |(√(X j)-√(Y j))*(√(X j)+√(Y j))| := congrArg abs dif
      _ = _ := by
        have h : |√(X j)+√(Y j)|=√(X j)+√(Y j) :=
          abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        rw [abs_mul,h]
  have H := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (i+1))
    (fun j => |√(X j)-√(Y j)|) (fun j => √(X j)+√(Y j))
  simp only [←E,sq_abs] at H
  have Z : (∑ j∈Finset.range (i+1),(√(X j)+√(Y j))^2)≤4 := calc
    _ ≤ ∑ j∈Finset.range (i+1),2*(X j+Y j) := by
      apply Finset.sum_le_sum; intro j _
      nlinarith [Real.sq_sqrt (lawPos β B i j),Real.sq_sqrt (lawPos γ G i j),
        sq_nonneg (√(X j)-√(Y j))]
    _ = _ := by rw [←Finset.mul_sum,Finset.sum_add_distrib]; simp [X,Y,massOne]; ring
  have D : 0≤lawDist β γ i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have J := H.trans (mul_le_mul_of_nonneg_left Z D)
  change (∑ j∈Finset.range (i+1),|countLaw β i j-countLaw γ i j|)^2≤lawDist β γ i*4 at J
  unfold countTV
  nlinarith only [J]

private theorem endpoint {N K r : ℕ} (hN : 0<N) (hKN : K≤N) (hr : r≤N)
    (hK : K=0 ∨ K=N) : countLaw (wstep N K) r=countLaw (istep ((K:ℝ)/N)) r := by
  induction r with
  | zero => rfl
  | succ i ih =>
    have hin : i<N := by omega
    have D : (0:ℝ)<N := by exact_mod_cast hN
    have E : (i:ℝ)<N := by exact_mod_cast hin
    have equalStep {j : ℕ} (nz : countLaw (wstep N K) i j≠0) :
        wstep N K i j=(K:ℝ)/N := by
      rw [rawOnSupport hKN hin nz]
      rcases hK with hk|hk
      · have ez : j=0 := by by_contra! H; exact nz (wFeasibleZero hKN i j (by omega) (Or.inl (by omega)))
        simp [hk,ez]
      · have ez : j=i := by
          by_contra! H
          rcases lt_or_gt_of_ne H with h|h
          · exact nz (wFeasibleZero hKN i j (by omega) (Or.inr (by omega)))
          · exact nz (lawZero _ _ _ h)
        simp [hk,ez,D.ne',(sub_pos.mpr E).ne']
    have a (j : ℕ) : wstep N K i j*countLaw (wstep N K) i j=
        (K:ℝ)/N*countLaw (wstep N K) i j := by
      by_cases H : countLaw (wstep N K) i j=0
      · rw [H,mul_zero,mul_zero]
      · rw [equalStep H]
    funext j
    rw [countLaw,countLaw,←ih (by omega)]
    change _= (1-(K:ℝ)/N)*countLaw (wstep N K) i j +
      if j=0 then 0 else ((K:ℝ)/N)*countLaw (wstep N K) i (j-1)
    split <;> linarith [a j,a (j-1)]

private theorem uniformBound (N K r : ℕ) (hN : 0<N) (hKN : K≤N) (hr : r≤N) :
    countTV r (without N K r) (iid N K r) ≤ (r:ℝ)/((N:ℝ)-r+1) := by
  let p : ℝ := (K:ℝ)/N
  let a := wstep N K
  let b := istep p
  have Db : 0<(N:ℝ)-r+1 := by
    have h : (r:ℝ)≤N := by exact_mod_cast hr
    linarith
  by_cases ends : K=0 ∨ K=N
  · change countTV r (countLaw a r) (countLaw b r)≤_
    rw [endpoint hN hKN hr ends]
    change countTV r (countLaw b r) (countLaw b r)≤_
    simpa only [countTV,sub_self,abs_zero,Finset.sum_const_zero,zero_div] using
      (div_nonneg (Nat.cast_nonneg r) Db.le)
  have N0 : (0:ℝ)<N := by exact_mod_cast hN
  have K0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  have KN : (K:ℝ)<N := by exact_mod_cast (show K<N by omega)
  have p0 : 0<p := div_pos K0 N0
  have p1 : p<1 := (div_lt_iff₀ N0).mpr (by linarith)
  have AB (i j : ℕ) : 0≤a i j ∧ a i j≤1 := clip01 _
  have BB (i j : ℕ) : 0≤b i j ∧ b i j≤1 := ⟨p0.le,p1.le⟩
  have rwDrift {i j : ℕ} (hi : i<N) :
      ((K:ℝ)-j)/((N:ℝ)-i)-p = -(centered p i j)/((N:ℝ)-i) :=
    rawDrift hN hi
  have AS := momentBound p r (fun i => ((N:ℝ)-i)⁻¹)
    (fun i hi => inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast (show i≤N by omega))))
    AB (fun i hi j nz => by
      rw [show a i j=((K:ℝ)-j)/((N:ℝ)-i) from rawOnSupport hKN (by omega) nz,
        rwDrift (show i<N by omega),div_eq_mul_inv]
      ring)
  have BS := momentBound p r (fun _ => 0) (fun _ _ => le_rfl) BB
    (fun i _ j _ => by change p-p= -0*centered p i j; ring)
  have localDist (i : ℕ) (hi : i<r) : lawDist a b (i+1) ≤ lawDist a b i+(i:ℝ)/((N:ℝ)-i)^2 := by
    let D := ((N:ℝ)-i)^2*(p*(1-p))
    have iN : (i:ℝ)<N := by exact_mod_cast (show i<N by omega)
    have d0 : 0<D := mul_pos (sq_pos_of_pos (sub_pos.mpr iN)) (mul_pos p0 (sub_pos.mpr p1))
    let X := countLaw a i
    let Y := countLaw b i
    have pt (j : ℕ) : distSq (a i j) p+distSq (1-a i j) (1-p) ≤ (centered p i j)^2/D := by
      have H := clipSq p0.le p1.le (((K:ℝ)-j)/((N:ℝ)-i))
      change (a i j-p)^2 ≤ _ at H
      rw [rwDrift (show i<N by omega),div_pow,neg_sq] at H
      refine (binaryDist (AB i j).1 (AB i j).2 p0 p1).trans ?_
      have T := div_le_div_of_nonneg_right H (mul_nonneg p0.le (sub_nonneg.mpr p1.le))
      simpa only [D,div_eq_mul_inv,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc] using T
    have each (j : ℕ) : √(X j)*√(Y j)*(distSq (a i j) p+distSq (1-a i j) (1-p)) ≤
        (X j*(centered p i j)^2+Y j*(centered p i j)^2)*(1/2)*(1/D) := by
      have root : √(X j)*√(Y j) ≤ (X j+Y j)/2 := by
        nlinarith [Real.sq_sqrt (lawPos a AB i j),Real.sq_sqrt (lawPos b BB i j),sq_nonneg (√(X j)-√(Y j))]
      calc
        _ ≤ √(X j)*√(Y j)*((centered p i j)^2/D) := mul_le_mul_of_nonneg_left (pt j) (by positivity)
        _ ≤ ((X j+Y j)/2)*((centered p i j)^2/D) :=
          mul_le_mul_of_nonneg_right root (div_nonneg (sq_nonneg _) d0.le)
        _ = _ := by ring
    refine (lawDistStep a b i AB BB).trans (add_le_add le_rfl ?_)
    calc
      _ ≤ ∑ j∈Finset.range (i+1),
          (X j*(centered p i j)^2+Y j*(centered p i j)^2)*(1/2)*(1/D) :=
        Finset.sum_le_sum (fun j _ => each j)
      _ = (variance a p i+variance b p i)*(1/2)*(1/D) := by
        simp [variance,X,Y,←Finset.sum_mul,Finset.sum_add_distrib]
      _ ≤ (((i:ℝ)*p*(1-p))+((i:ℝ)*p*(1-p)))*(1/2)*(1/D) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (add_le_add (AS i hi.le).2 (BS i hi.le).2) (by norm_num))
          (by positivity)
      _ = _ := by
        unfold D
        field_simp [(sub_pos.mpr iN).ne',p0.ne',(sub_pos.mpr p1).ne']
        <;> ring
  have accum (i : ℕ) (hi : i≤r) : lawDist a b i ≤ (i:ℝ)^2/((N:ℝ)-r+1)^2 := by
    induction i with
    | zero => simp [lawDist,countLaw,distSq]
    | succ i ih =>
      have C : (i:ℝ)+1≤r := by exact_mod_cast hi
      have larger : ((N:ℝ)-r+1)^2≤((N:ℝ)-i)^2 := by
        nlinarith [mul_nonneg (show (0:ℝ)≤(N:ℝ)-i+((N:ℝ)-r+1) by linarith)
          (show (0:ℝ)≤(N:ℝ)-i-((N:ℝ)-r+1) by linarith)]
      refine (localDist i (by omega)).trans (add_le_add (ih (by omega))
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos Db) larger)) |>.trans ?_
      push_cast
      rw [←add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have i0 : (0:ℝ)≤(i:ℝ) := Nat.cast_nonneg _
      nlinarith
  have T : countTV r (without N K r) (iid N K r)^2 ≤ ((r:ℝ)/((N:ℝ)-r+1))^2 := by
    rw [div_pow]
    exact (distControlsTV a b r AB BB).trans (accum r le_rfl)
  have V : 0≤countTV r (without N K r) (iid N K r) := by
    unfold countTV
    positivity
  have L : 0≤(r:ℝ)/((N:ℝ)-r+1) := div_nonneg (by positivity) Db.le
  nlinarith [mul_nonneg (sub_nonneg.mpr (show (0:ℝ)≤(r:ℝ)/((N:ℝ)-r+1) from L)) V]

end MarkedSampling

open MarkedSampling

theorem solution (N K r : ℕ) (hN : 0<N) (hKN : K≤N) (hr : r≤N) :
    countTV r (without N K r) (iid N K r) ≤ (r:ℝ)/((N:ℝ)-r+1) ∧
    ∀ ε : ℝ, 0<ε → (r:ℝ)/(N:ℝ)≤ε/(1+ε) → countTV r (without N K r) (iid N K r)≤ε := by
  have H := MarkedSampling.uniformBound N K r hN hKN hr
  refine ⟨H,?_⟩
  intro ε e h
  have N0 : (0:ℝ)<N := by exact_mod_cast hN
  have rN : (r:ℝ)≤N := by exact_mod_cast hr
  apply H.trans
  apply (div_le_iff₀ (by linarith : 0<(N:ℝ)-r+1)).mpr
  have v := (div_le_div_iff₀ N0 (by linarith : 0<1+ε)).mp h
  linarith
