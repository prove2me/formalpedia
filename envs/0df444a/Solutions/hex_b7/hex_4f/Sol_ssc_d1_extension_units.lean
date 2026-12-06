-- Prove2me | solution 1 for ssc_d1_extension_units
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:35.098673+00:00
-- url     : https://prove2.me/submissions/4fead2b9-93ab-41a1-a1c4-2d3c44973ee1

import Definitions.hex_71.hex_ca.Def_SscExtension
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Polynomial.Coeff
private theorem reducesLift (p : ℕ) (v : Polynomial (ZMod 2)) :
    (Ssc.D1.liftBinary (Ssc.D1.Scalars p) v).map (Ssc.D1.reduction p) = v := by
  classical
  unfold Ssc.D1.liftBinary
  rw [Polynomial.map_sum]
  simpa only [Polynomial.map_monomial,map_natCast,ZMod.natCast_zmod_val] using v.as_sum_support.symm

private theorem kernelEven (p : ℕ) {z : Ssc.D1.Scalars p} (hz : Ssc.D1.reduction p z = 0) :
    (2:Ssc.D1.Scalars p) ∣ z := by
  have h : ((z.val:ℕ):ZMod 2)=0 := by
    rw [← map_natCast (Ssc.D1.reduction p) z.val, ZMod.natCast_zmod_val,hz]
  obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff z.val 2).mp h
  refine ⟨(k:Ssc.D1.Scalars p),?_⟩
  calc
    z = (z.val:Ssc.D1.Scalars p) := (ZMod.natCast_zmod_val z).symm
    _ = 2*(k:Ssc.D1.Scalars p) := by rw [hk]; push_cast; rfl

theorem solution (p : ℕ) (f b : Polynomial (Ssc.D1.Scalars p))
    (coprime : IsCoprime (b.map (Ssc.D1.reduction p)) (f.map (Ssc.D1.reduction p))) :
    IsUnit (AdjoinRoot.mk f b) := by
  obtain ⟨B,C,bezout⟩ := coprime
  let g := Ssc.D1.liftBinary (Ssc.D1.Scalars p) B
  let h := Ssc.D1.liftBinary (Ssc.D1.Scalars p) C
  let diff := g*b+h*f-1
  have reduce : diff.map (Ssc.D1.reduction p)=0 := by
    simp only [diff,g,h,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_one,reducesLift,bezout,sub_self]
  have even : Polynomial.C (2:Ssc.D1.Scalars p) ∣ diff := by
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    apply kernelEven
    rw [← Polynomial.coeff_map,reduce,Polynomial.coeff_zero]
  obtain ⟨v,hv⟩ := even
  let U := AdjoinRoot.mk f
  have zeroBase : (2:Ssc.D1.Scalars p)^(p+1) = 0 := by
    exact_mod_cast (ZMod.natCast_self (2^(p+1)))
  have zero : (2:AdjoinRoot f)^(p+1) = 0 := by
    simpa only [map_pow,map_ofNat,map_zero] using congrArg (AdjoinRoot.of f) zeroBase
  have reduced := congrArg U hv
  change U (g*b+h*f-1) = U (Polynomial.C 2*v) at reduced
  simp only [map_sub,map_add,map_mul,map_one,U,AdjoinRoot.mk_self,mul_zero,add_zero,AdjoinRoot.mk_C]
    at reduced
  have nil : IsNilpotent (U g * U b - 1) := by
    refine ⟨p+1,?_⟩
    rw [reduced,mul_pow,map_ofNat,zero,zero_mul]
  have unit : IsUnit (U g*U b) := by simpa only [add_sub_cancel] using nil.isUnit_one_add
  exact isUnit_of_mul_isUnit_right unit
