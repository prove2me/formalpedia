-- Prove2me | solution 1 for ssc_d1_hermite_jet_height
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:31.176455+00:00
-- url     : https://prove2.me/submissions/8d9fa267-2a5a-44a5-a7a7-ffca2f28e0ac

import Theorems.hex_cc.hex_b9.Thm_ssc_d1_hermite_weight_height
import Theorems.hex_d6.hex_6c.Thm_ssc_d1_fraction_operations
namespace JetHeightProof
open Ssc.D1 Ssc.D1.RationalJet

private theorem nonnegative (xs : List ℚ) : 0≤mass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact add_nonneg (abs_nonneg _) ih

private theorem negMass (xs : List ℚ) : mass (xs.map Neg.neg)=mass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mass,ih]

private theorem inverseBounds {D : ℕ} {H : ℚ} {E : List ℚ} (hD : common D E) (hH : mass E≤H)
    (m : ℕ) : common (D^m) (RationalJet.inverse E m) ∧ mass (RationalJet.inverse E m)≤(2+H)^m := by
  have good : 0≤H := (nonnegative _).trans hH
  have unit (B : ℕ) : common B [1] := by simp [common]
  have normUnit : mass [1]=1 := by simp [mass]
  have negDen : common D (E.map Neg.neg) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    simpa using hD v hv
  have subDen : common D (RationalJet.ops.sub [1] E) :=
    (ssc_d1_fraction_operations [1] (E.map Neg.neg) D D).1 (unit D) negDen
  have subMass : mass (RationalJet.ops.sub [1] E)≤1+H := by
    have z := (ssc_d1_fraction_operations [1] (E.map Neg.neg) D D).2.2.1
    rw [normUnit,negMass] at z
    exact z.trans (by linarith)
  induction m with
  | zero => simp [RationalJet.inverse,common,mass]
  | succ m ih =>
    let A := RationalJet.ops.sub [1] E
    let U := RationalJet.inverse E m
    have mm := ssc_d1_fraction_operations A U D (D^m)
    have aa := ssc_d1_fraction_operations [1] (RationalJet.mul A U) (D^(m+1)) 1
    have product : common (D^(m+1)) (RationalJet.mul A U) := by
      rw [pow_succ']
      exact mm.2.1 subDen ih.1
    refine ⟨aa.1 (unit _) product,?_⟩
    have mh : mass (RationalJet.mul A U)≤(1+H)*(2+H)^m :=
      mm.2.2.2.trans (mul_le_mul subMass ih.2 (nonnegative U) (by linarith))
    have growth : (1:ℚ)≤(2+H)^m := one_le_pow₀ (by linarith)
    change mass (RationalJet.add [1] (RationalJet.mul A U))≤_
    apply aa.2.2.1.trans
    rw [normUnit,pow_succ' (2+H) m]
    linarith

private theorem input {p : ℕ} (data : ℕ → ZMod (2^p)) (m : ℕ) :
    common 1 (inputJet m data) ∧ mass (inputJet m data)≤(m:ℚ)*(2:ℚ)^p := by
  have list (js : List ℕ) : common 1 (js.map fun i => ((data i).val:ℚ)) ∧
      mass (js.map fun i => ((data i).val:ℚ))≤(js.length:ℚ)*(2:ℚ)^p := by
    induction js with
    | nil => simp [common,mass]
    | cons j js ih =>
      refine ⟨?_,?_⟩
      · intro q hq
        change q∈(((data j).val:ℚ)::(js.map fun i => ((data i).val:ℚ))) at hq
        rcases List.mem_cons.mp hq with rfl|mem
        · exact (by simp only [Rat.den_natCast]; exact dvd_refl 1)
        · exact ih.1 _ mem
      · have bound : ((data j).val:ℚ)≤(2:ℚ)^p := by exact_mod_cast (data j).val_lt.le
        simp only [List.map_cons,mass,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) (data j).val),List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        linarith [ih.2]
  simpa [inputJet] using list (List.range m)

end JetHeightProof

theorem solution {a p : ℕ} (b t : Ssc.D1.Grid a) (u h : ℕ) (data : ℕ → ZMod (2^p)) :
    let N := 2^(a+1)
    let L := N*(h*u)
    let m := h*(u-Ssc.D1.gridLevel t)
    let D := N.factorial^L
    let H := ((N:ℚ)+1)^L
    let E := Ssc.D1.RationalJet.localWeight (Ssc.D1.centeredGridRep b) u h t
    let Q := Ssc.D1.RationalJet.quotientJet (Ssc.D1.centeredGridRep b) u h t data
    Ssc.D1.RationalJet.common (D^m) (Ssc.D1.RationalJet.inverse E m) ∧
      Ssc.D1.RationalJet.mass (Ssc.D1.RationalJet.inverse E m) ≤ (2+H)^m ∧
      Ssc.D1.RationalJet.common (D^m) Q ∧
      Ssc.D1.RationalJet.mass Q ≤ (m:ℚ)*(2:ℚ)^p*(2+H)^m := by
  let N := 2^(a+1)
  let L := N*(h*u)
  let D := N.factorial^L
  let H := ((N:ℚ)+1)^L
  let m := h*(u-Ssc.D1.gridLevel t)
  let E := Ssc.D1.RationalJet.localWeight (Ssc.D1.centeredGridRep b) u h t
  let J := Ssc.D1.RationalJet.inputJet m data
  obtain ⟨den,amp⟩ := ssc_d1_hermite_weight_height b t u h
  have inv := JetHeightProof.inverseBounds (E:=E) (D:=D) (H:=H) den amp m
  have inp := JetHeightProof.input data m
  have op := ssc_d1_fraction_operations J (Ssc.D1.RationalJet.inverse E m) 1 (D^m)
  refine ⟨inv.1,inv.2,?_,?_⟩
  · change Ssc.D1.RationalJet.common (D^m) (Ssc.D1.RationalJet.mul J (Ssc.D1.RationalJet.inverse E m))
    simpa only [one_mul] using op.2.1 inp.1 inv.1
  · exact op.2.2.2.trans (mul_le_mul inp.2 inv.2 (JetHeightProof.nonnegative _) (by positivity))
