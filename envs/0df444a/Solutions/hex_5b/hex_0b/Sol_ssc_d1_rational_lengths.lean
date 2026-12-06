-- Prove2me | solution 1 for ssc_d1_rational_lengths
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:53.452129+00:00
-- url     : https://prove2.me/submissions/e8af302f-2c11-4e25-a87a-b5efe0490784

import Definitions.hex_f6.hex_e6.Def_SscRationalRecovery
namespace RationalLengthProof
open Ssc.D1

private theorem add (xs ys : List ℚ) : (RationalJet.add xs ys).length=max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [RationalJet.add,RingCode.addCoefficients]
  | cons x xs ih =>
    cases ys with
    | nil => simp [RationalJet.add,RingCode.addCoefficients]
    | cons y ys =>
      change (RationalJet.add xs ys).length+1=max (xs.length+1) (ys.length+1)
      rw [ih]
      omega

private theorem mul (xs ys : List ℚ) : (RationalJet.mul xs ys).length≤xs.length+ys.length := by
  induction xs with
  | nil => simp [RationalJet.mul]
  | cons x xs ih =>
    rw [RationalJet.mul,add]
    simp only [List.length_map,List.length_cons]
    omega

private theorem linear (q : ℚ) (m : ℕ) : (RationalJet.ops.power [1] [1,q] m).length≤1+2*m := by
  induction m with
  | zero => simp [RingCode.power]
  | succ n ih =>
    apply (mul (RationalJet.ops.power [1] [1,q] n) [1,q]).trans
    simp only [List.length_cons,List.length_nil]
    omega

private theorem inverse (E : List ℚ) (n : ℕ) : (RationalJet.inverse E n).length≤1+n*(1+E.length) := by
  induction n with
  | zero => simp [RationalJet.inverse]
  | succ n ih =>
    rw [RationalJet.inverse,add]
    have prod := mul (RationalJet.ops.sub [1] E) (RationalJet.inverse E n)
    have sub : (RationalJet.ops.sub [1] E).length = max 1 E.length := by
      change (RationalJet.add [1] (E.map Neg.neg)).length=max 1 E.length
      rw [add,List.length_map]
      rfl
    rw [sub] at prod
    simp only [List.length_cons,List.length_nil,Nat.succ_mul]
    omega

end RationalLengthProof

theorem solution {a p : ℕ} (rep : Ssc.D1.Grid a → ℤ) (u h : ℕ) (t : Ssc.D1.Grid a) (data : ℕ → ZMod (2^p)) :
    let K := h*u
    let B := 1+2^(a+1)*(1+2*K)
    let order := h*(u-Ssc.D1.gridLevel t)
    (Ssc.D1.RationalJet.localWeight rep u h t).length ≤ B ∧
    (Ssc.D1.RationalJet.inverse (Ssc.D1.RationalJet.localWeight rep u h t) order).length ≤ 1+order*(1+B) ∧
    (Ssc.D1.RationalJet.quotientJet rep u h t data).length ≤ order+(1+order*(1+B)) := by
  let N := 2^(a+1)
  let B := 1+N*(1+2*(h*u))
  let E := Ssc.D1.RationalJet.localWeight rep u h t
  let m := h*(u-Ssc.D1.gridLevel t)
  let step := fun (j : ℕ) (xs : List ℚ) =>
    let q := (j:Ssc.D1.Grid a)
    if q=0 ∨ q=t then xs else
      Ssc.D1.RationalJet.mul (Ssc.D1.RationalJet.ops.power [1]
        [1,(2:ℚ)^(a+1)/((rep t:ℚ)-rep q)] (h*(u-Ssc.D1.gridLevel q))) xs
  have fold (js : List ℕ) : (js.foldr step [1]).length≤1+js.length*(1+2*(h*u)) := by
    induction js with
    | nil => simp
    | cons j js ih =>
      let q := (j:Ssc.D1.Grid a)
      let z := (2:ℚ)^(a+1)/((rep t:ℚ)-rep q)
      rw [List.foldr_cons,List.length_cons,Nat.succ_mul]
      by_cases skip : q=0 ∨ q=t
      · rw [show step j _=js.foldr step [1] from if_pos skip]
        omega
      · let order := h*(u-Ssc.D1.gridLevel q)
        rw [show step j _=Ssc.D1.RationalJet.mul (Ssc.D1.RationalJet.ops.power [1] [1,z] order) (js.foldr step [1]) from if_neg skip]
        apply (RationalLengthProof.mul _ _).trans
        have degree : order ≤ h*u := Nat.mul_le_mul_left _ (Nat.sub_le ..)
        have := RationalLengthProof.linear z order
        omega
  have len : E.length≤B := by
    change ((List.range N).foldr step [1]).length≤1+N*(1+2*(h*u))
    simpa only [List.length_range] using fold (List.range N)
  have inv := (RationalLengthProof.inverse E m).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left m (Nat.add_le_add_left len 1)) 1)
  refine ⟨len,inv,?_⟩
  apply (RationalLengthProof.mul (Ssc.D1.RationalJet.inputJet m data) (Ssc.D1.RationalJet.inverse E m)).trans
  simpa only [Ssc.D1.RationalJet.inputJet,List.length_map,List.length_range] using Nat.add_le_add_left inv m
