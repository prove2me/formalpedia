-- Prove2me | solution 1 for ThreeSumFuture.two_stride_prefix_count
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T07:02:55.196421+00:00
-- url     : https://prove2.me/submissions/2bc0e133-a47b-4fa3-9c49-b00733eea9e1

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (a b u v : ℤ) (ha : 0 < a) (hb : 0 < b) (hbez : a*u+b*v=1) :
    let i (t : ℤ) := (u*t)%b
    let j (t : ℤ) := (v*t)%a
    let level (t : ℤ) := (u*t)/b + (v*t)/a
    ∀ p q : ℤ, q ≤ p →
      let count := 1+level p-level q-(if i p<i q then 1 else 0)-(if j p<j q then 1 else 0)
      0 ≤ count ∧ Nonempty (Fin count.toNat ≃
        {xy : ℤ × ℤ // 0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ a*xy.1+b*xy.2=p-q}) := by
  intro i j level
  have norm (t : ℤ) : a*i t + b*j t + a*b*level t = t := by
    calc
      _ = a*((u*t)%b+b*((u*t)/b)) + b*((v*t)%a+a*((v*t)/a)) := by
        dsimp [i,j,level]; ring
      _ = a*(u*t)+b*(v*t) := by rw [Int.emod_add_mul_ediv,Int.emod_add_mul_ediv]
      _ = (a*u+b*v)*t := by ring
      _ = t := by rw [hbez,one_mul]
  intro p q hp count
  let ci : ℤ := if i p<i q then 1 else 0
  let cj : ℤ := if j p<j q then 1 else 0
  let I := i p-i q+b*ci
  let J := j p-j q+a*cj
  let L := level p-level q-ci-cj
  have hi (t : ℤ) : 0 ≤ i t ∧ i t < b :=
    ⟨Int.emod_nonneg _ hb.ne',Int.emod_lt_of_pos _ hb⟩
  have hj (t : ℤ) : 0 ≤ j t ∧ j t < a :=
    ⟨Int.emod_nonneg _ ha.ne',Int.emod_lt_of_pos _ ha⟩
  have hI : 0 ≤ I ∧ I < b := by
    have := hi p; have := hi q
    dsimp [I,ci]; split <;> simp only [mul_one,mul_zero] <;> omega
  have hJ : 0 ≤ J ∧ J < a := by
    have := hj p; have := hj q
    dsimp [J,cj]; split <;> simp only [mul_one,mul_zero] <;> omega
  have he : a*I+b*J+a*b*L=p-q := by
    calc
      _ = (a*i p+b*j p+a*b*level p)-(a*i q+b*j q+a*b*level q) := by
        dsimp [I,J,L]; ring
      _ = _ := by rw [norm p,norm q]
  have hc : count=L+1 := by change 1+level p-level q-ci-cj=L+1; dsimp [L]; ring
  have hpos : 0 ≤ L+1 := by
    by_contra hn
    have hneg : L+2 ≤ 0 := by omega
    have hmul := mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hb).le hneg
    have h1 := mul_pos ha (sub_pos.mpr hI.2)
    have h2 := mul_pos hb (sub_pos.mpr hJ.2)
    nlinarith
  rw [hc]
  refine ⟨hpos,?_⟩
  let R := {xy : ℤ × ℤ // 0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧ a*xy.1+b*xy.2=p-q}
  let F (k : Fin (L+1).toNat) : R := by
    let w : ℤ := k.val
    have hw : 0 ≤ w := by dsimp [w]; omega
    have hk := k.isLt
    have hrem : 0 ≤ L-w := by dsimp [w]; omega
    exact ⟨(I+b*w,J+a*(L-w)), add_nonneg hI.1 (mul_nonneg hb.le hw),
      add_nonneg hJ.1 (mul_nonneg ha.le hrem),
      (by change a*(I+b*w)+b*(J+a*(L-w))=p-q; rw [← he]; ring)⟩
  refine ⟨Equiv.ofBijective F ⟨?_,?_⟩⟩
  · intro k t h
    have hk := congrArg (fun y : R => y.val.1) h
    change I+b*(k.val:ℤ)=I+b*(t.val:ℤ) at hk
    have hval := mul_left_cancel₀ hb.ne' (add_left_cancel hk)
    apply Fin.ext
    exact_mod_cast hval
  · rintro ⟨⟨x,y⟩,hx,hy,hxy⟩
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    change a*x+b*y=p-q at hxy
    let r := a*u*L+v*(x-I)-u*(y-J)
    let s := b*v*L+u*(y-J)-v*(x-I)
    have hr : x-I=b*r := by
      calc
        _ = (a*u+b*v)*(x-I) := by rw [hbez,one_mul]
        _ = b*r+u*((a*x+b*y)-(a*I+b*J+a*b*L)) := by dsimp [r]; ring
        _ = _ := by rw [hxy,he]; ring
    have hs : y-J=a*s := by
      calc
        _ = (a*u+b*v)*(y-J) := by rw [hbez,one_mul]
        _ = a*s+v*((a*x+b*y)-(a*I+b*J+a*b*L)) := by dsimp [s]; ring
        _ = _ := by rw [hxy,he]; ring
    have hrs : r+s=L := by
      calc
        _ = (a*u+b*v)*L := by dsimp [r,s]; ring
        _ = _ := by rw [hbez,one_mul]
    have hr0 : 0 ≤ r := by
      by_contra hn
      have hneg : r+1 ≤ 0 := by omega
      have hmul := mul_nonpos_of_nonneg_of_nonpos hb.le hneg
      nlinarith [hI.2]
    have hs0 : 0 ≤ s := by
      by_contra hn
      have hneg : s+1 ≤ 0 := by omega
      have hmul := mul_nonpos_of_nonneg_of_nonpos ha.le hneg
      nlinarith [hJ.2]
    have hk : r.toNat < (L+1).toNat := by omega
    have hcast : (r.toNat : ℤ)=r := by omega
    refine ⟨⟨r.toNat,hk⟩,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change I+b*(r.toNat:ℤ)=x
      rw [hcast]; omega
    · change J+a*(L-(r.toNat:ℤ))=y
      rw [hcast, show L-r=s by omega]; omega
