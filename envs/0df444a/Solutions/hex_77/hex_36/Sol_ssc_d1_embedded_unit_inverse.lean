-- Prove2me | solution 1 for ssc_d1_embedded_unit_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:12.372236+00:00
-- url     : https://prove2.me/submissions/848be47f-b822-46b1-b05e-a14d01df7ee0

import Definitions.hex_78.hex_b6.Def_SscInverseSeed
import Definitions.hex_71.hex_ca.Def_SscExtension
import Theorems.hex_1a.hex_09.Thm_ssc_d1_frobenius_inverse

open Ssc.D1

private theorem accumulatorMap {A R S : Type} [CommRing R] [CommRing S]
    (ops : RingCode A) (read : A→S) (ok : ops.Correct read) (f : R→+*S)
    (base : RingCode R) (baseOk : base.Correct id) (x : A) (y : R) (xy : read x=f y)
    (n : ℕ) (a : A) (b : R) (ab : read a=f b) :
    read (FrobeniusSeed.accumulate ops x n a)=f (FrobeniusSeed.accumulate base y n b) := by
  induction n with
  | zero => exact ab
  | succ n ih =>
    let a' := FrobeniusSeed.accumulate ops x n a
    let b' := FrobeniusSeed.accumulate base y n b
    change read (ops.mul (ops.mul a' a') x)=f (base.mul (base.mul b' b') y)
    have mul_ (i j : R) : base.mul i j=i*j := baseOk.2.2.2 i j
    rw [ok.2.2.2,ok.2.2.2,mul_,mul_,map_mul,map_mul,show read a'=f b' from ih,xy]

private theorem refineMap {A R S : Type} [CommRing R] [CommRing S]
    (ops : RingCode A) (read : A→S) (ok : ops.Correct read) (f : R→+*S)
    (base : RingCode R) (baseOk : base.Correct id) (u x a : A) (y b : R)
    (one : read u=1) (xy : read x=f y) (ab : read a=f b) (n : ℕ) :
    read (RingCode.refineInverse ops u x n a)=f (RingCode.refineInverse base 1 y n b) := by
  induction n with
  | zero => exact ab
  | succ n ih =>
    let a' := RingCode.refineInverse ops u x n a
    let b' := RingCode.refineInverse base 1 y n b
    change read (ops.mul a' (ops.sub (ops.add u u) (ops.mul x a')))=f (base.mul b' (base.sub (base.add 1 1) (base.mul y b')))
    have mul_ (i j : R) : base.mul i j=i*j := baseOk.2.2.2 i j
    have add_ (i j : R) : base.add i j=i+j := baseOk.2.1 i j
    have sub_ (i j : R) : base.sub i j=i-j := baseOk.2.2.1 i j
    rw [ok.2.2.2,ok.2.2.1,ok.2.1,ok.2.2.2,one,xy,show read a'=f b' from ih,mul_,sub_,add_,mul_,map_mul,map_sub,map_add,map_one,map_mul]

/-- Inverting a coefficient-extension unit after embedding it into the possibly nonreduced
truncated ring gives the inverse of that embedded element. -/
theorem solution {A R : Type} [CommRing R] (p d : ℕ) (f : Polynomial (Scalars p))
    (mon : f.Monic) (degree : f.natDegree=d+1) (irr : Irreducible (f.map (reduction p)))
    (embed : AdjoinRoot f→+*R) (ops : RingCode A) (read : A→R) (ok : ops.Correct read)
    (u x : A) (one : read u=1) (y : AdjoinRoot f) (unit : IsUnit y) (encoded : read x=embed y) :
    read x*read (RingCode.refineInverse ops u x (p+1) (FrobeniusSeed.seed ops u x d))=1 := by
  let base : RingCode (AdjoinRoot f) := ⟨0,(·+·),(·-·),(·*·)⟩
  have spec : base.Correct id := ⟨rfl,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  let first := FrobeniusSeed.accumulate base y d 1
  have acc := accumulatorMap ops read ok embed base spec x y encoded d u 1 (one.trans (map_one embed).symm)
  have seed : read (FrobeniusSeed.seed ops u x d)=embed (FrobeniusSeed.seed base 1 y d) := by
    change read (ops.mul _ _)=embed (first*first)
    rw [ok.2.2.2,acc,map_mul]
  have follow := refineMap ops read ok embed base spec u x _ y _ one encoded seed (p+1)
  have old := ssc_d1_frobenius_inverse p d f mon degree irr base id spec 1 y rfl unit
  rw [encoded,follow,←map_mul,show y*RingCode.refineInverse base 1 y (p+1) (FrobeniusSeed.seed base 1 y d)=1 from old,map_one]
