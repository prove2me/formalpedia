-- Prove2me | solution 1 for ssc_d1_rational_weight
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:18.025165+00:00
-- url     : https://prove2.me/submissions/1e221b74-a398-4e67-a9e7-a9293944b973

import Theorems.hex_05.hex_68.Thm_ssc_d1_rational_arithmetic
namespace RationalWeightProof
open Ssc.D1
private theorem gridProduct {M : Type} [CommMonoid M] {a : ℕ} (g : Grid a → M) :
    (Finset.range (2^(a+1))).prod (fun j => g (j:Grid a))=Finset.univ.prod g := by
  let e : Fin (2^(a+1)) ≃ Grid a := {
    toFun := fun j => (j.val:Grid a)
    invFun := fun j => ⟨j.val,j.val_lt⟩
    left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt)
    right_inv := fun j => ZMod.natCast_zmod_val j }
  rw [←Fin.prod_univ_eq_prod_range (fun j => g (j:Grid a)) (2^(a+1))]
  exact Fintype.prod_equiv e _ g (fun _ => rfl)

end RationalWeightProof

theorem solution {a : ℕ} (rep : Ssc.D1.Grid a → ℤ) (u h : ℕ) (t : Ssc.D1.Grid a) :
    Ssc.D1.RingCode.readPolynomial id (Ssc.D1.RationalJet.localWeight rep u h t)=Ssc.D1.localGridWeight rep u h t := by
  let read := Ssc.D1.RingCode.readPolynomial (id : ℚ → ℚ)
  let picked := (Finset.univ.erase (0:Ssc.D1.Grid a)).erase t
  let slope := fun q : Ssc.D1.Grid a => (2:ℚ)^(a+1)/((rep t:ℚ)-rep q)
  let multiplicity := fun q : Ssc.D1.Grid a => h*(u-Ssc.D1.gridLevel q)
  let f := fun q : Ssc.D1.Grid a => (1+Polynomial.C (slope q)*Polynomial.X)^(multiplicity q)
  let g := fun q : Ssc.D1.Grid a => if q ∈ picked then f q else 1
  let step := fun (j : ℕ) (xs : List ℚ) =>
    let q := (j:Ssc.D1.Grid a)
    if q=0 ∨ q=t then xs else
      Ssc.D1.RationalJet.mul (Ssc.D1.RationalJet.ops.power [1] [1,slope q] (multiplicity q)) xs
  have linear (x : ℚ) : read [1,x]=1+Polynomial.C x*Polynomial.X := by
    simp only [read,Ssc.D1.RingCode.readPolynomial,id_eq,map_one,mul_zero,add_zero]
    rw [mul_comm Polynomial.X]
  have encodeMul (x y) : read (Ssc.D1.RationalJet.mul x y)=read x*read y :=
    ssc_d1_rational_arithmetic.1.2.2.2 x y
  have pow (xs : List ℚ) (n : ℕ) : read (Ssc.D1.RationalJet.ops.power [1] xs n)=(read xs)^n :=
    ssc_d1_rational_arithmetic.2.1 xs n
  have member (q : Ssc.D1.Grid a) : q∈picked ↔ ¬(q=0 ∨ q=t) := by simp [picked,not_or,and_comm]
  have folder (js : List ℕ) : read (js.foldr step [1])=(js.map (fun j : ℕ => g (j:Ssc.D1.Grid a))).prod := by
    induction js with
    | nil => simp [read,Ssc.D1.RingCode.readPolynomial]
    | cons j js ih =>
      let q := (j:Ssc.D1.Grid a)
      rw [List.foldr_cons,List.map_cons,List.prod_cons]
      by_cases skip : q=0 ∨ q=t
      · have same (xs) : step j xs=xs := if_pos skip
        have nop : ¬q∈picked := fun mem => (member q).mp mem skip
        rw [same,show g q=1 from if_neg nop,one_mul,ih]
      · have same (xs) : step j xs=Ssc.D1.RationalJet.mul (Ssc.D1.RationalJet.ops.power [1] [1,slope q] (multiplicity q)) xs := if_neg skip
        rw [same,show g q=f q from if_pos ((member q).mpr skip),encodeMul,pow,linear,ih]
  have series := folder (List.range (2^(a+1)))
  rw [←List.prod_toFinset _ List.nodup_range,List.toFinset_range,RationalWeightProof.gridProduct] at series
  have left : Ssc.D1.RationalJet.localWeight rep u h t=(List.range (2^(a+1))).foldr step [1] := by rfl
  have right : Ssc.D1.localGridWeight rep u h t=picked.prod f := by rfl
  rw [left,right]
  exact series.trans (Fintype.prod_ite_mem picked f)
