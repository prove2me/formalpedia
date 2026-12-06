-- Prove2me | solution 1 for ssc_d1_modulus_search
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:42.565971+00:00
-- url     : https://prove2.me/submissions/95aeecbd-e2ec-455e-bf8e-9d4382c9157a

import Theorems.hex_39.hex_74.Thm_ssc_d1_word_polynomial
import Theorems.hex_c4.hex_a8.Thm_ssc_d1_binary_factor_match
import Theorems.hex_b9.hex_90.Thm_ssc_d1_extension_polynomial
import Mathlib.Algebra.Polynomial.FieldDivision
namespace BinaryModulusProof
open Ssc.D1

private theorem words (n : ℕ) : (RingCode.bitWords n).length=2^n ∧ ∀ w, w∈RingCode.bitWords n := by
  induction n with
  | zero =>
    refine ⟨rfl,fun w => ?_⟩
    have eq : w=Fin.elim0 := funext (fun i => Fin.elim0 i)
    simp [RingCode.bitWords,eq]
  | succ n ih =>
    refine ⟨by simp [RingCode.bitWords,ih.1,pow_succ,Nat.mul_two],fun w => ?_⟩
    cases h : w 0
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨Fin.tail w,ih.2 _,h ▸ Fin.cons_self_tail w⟩
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨Fin.tail w,ih.2 _,h ▸ Fin.cons_self_tail w⟩

private theorem digit (a : ZMod 2) : a=0 ∨ a=1 := by
  have bound := a.val_lt
  have h : a.val=0 ∨ a.val=1 := by omega
  rcases h with h|h
  · exact Or.inl (ZMod.val_injective 2 h)
  · exact Or.inr (ZMod.val_injective 2 h)

private theorem represent (f : Polynomial (ZMod 2)) (mon : f.Monic) (n : ℕ) (degree : f.natDegree=n) :
    ∃ w : Fin n → Bool, wordPolynomial w=f := by
  let w : Fin n → Bool := fun i => decide (f.coeff i.val=1)
  refine ⟨w,Polynomial.ext (fun i => ?_)⟩
  rw [(ssc_d1_word_polynomial (R:=ZMod 2) w).2.2]
  by_cases lo : i<n
  · rcases digit (f.coeff i) with h|h <;> simp [monicDigit,lo,w,h]
  · by_cases top : i=n
    · subst i
      simp [monicDigit,←degree,mon.coeff_natDegree]
    · have high := Polynomial.coeff_eq_zero_of_natDegree_lt (p:=f) (n:=i) (by omega)
      simp [monicDigit,lo,top,high]

private theorem nonconstant {a : Polynomial (ZMod 2)} (ne : a≠0) (nonunit : ¬IsUnit a) : 0<a.natDegree := by
  by_contra! small
  apply nonunit
  apply Polynomial.isUnit_iff_degree_eq_zero.mpr
  rw [Polynomial.degree_eq_natDegree ne,show a.natDegree=0 by omega]
  rfl

private theorem factorTest {n : ℕ} (positive : 0<n) (w : Fin n → Bool) :
    hasWordFactor w=false ↔ Irreducible (wordPolynomial (R:=ZMod 2) w) := by
  classical
  let f := wordPolynomial (R:=ZMod 2) w
  have F := ssc_d1_word_polynomial (R:=ZMod 2) w
  have nonunit : ¬IsUnit f := by
    intro h
    have z := Polynomial.natDegree_eq_zero_of_isUnit h
    change (wordPolynomial (R:=ZMod 2) w).natDegree=0 at z
    omega
  constructor
  · intro no
    refine ⟨nonunit,?_⟩
    intro a b product
    by_cases au : IsUnit a
    · exact Or.inl au
    by_cases bu : IsUnit b
    · exact Or.inr bu
    exfalso
    have an : a≠0 := by intro z; exact F.1.ne_zero (by simpa [z] using product)
    have bn : b≠0 := by intro z; exact F.1.ne_zero (by simpa [z] using product)
    have ad := nonconstant an au
    have bd := nonconstant bn bu
    have sum : n=a.natDegree+b.natDegree := by rw [←F.2.1,product,Polynomial.natDegree_mul an bn]
    let k := a.natDegree-1
    have klt : k<n-1 := by dsimp [k]; omega
    have am : a.Monic := (digit a.leadingCoeff).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr an)
    have bm : b.Monic := (digit b.leadingCoeff).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr bn)
    have da : a.natDegree=k+1 := by dsimp [k]; omega
    have db : b.natDegree=n-(k+1) := by omega
    obtain ⟨v,hv⟩ := represent a am _ da
    obtain ⟨u,hu⟩ := represent b bm _ db
    have test := (ssc_d1_binary_factor_match (by omega : (k+1)+(n-(k+1))=n) v u w).mpr (by rwa [hv,hu])
    have yes : hasWordFactor w=true := List.any_eq_true.mpr ⟨k,List.mem_range.mpr klt,
      List.any_eq_true.mpr ⟨v,(words _).2 _,List.any_eq_true.mpr ⟨u,(words _).2 _,test⟩⟩⟩
    simp [no] at yes
  · intro irr
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨k,hk,vlist⟩ := List.any_eq_true.mp yes
    obtain ⟨v,_,ulist⟩ := List.any_eq_true.mp vlist
    obtain ⟨u,_,mat⟩ := List.any_eq_true.mp ulist
    have kt := List.mem_range.mp hk
    have product := (ssc_d1_binary_factor_match (by omega : k+1+(n-(k+1))=n) v u w).mp mat
    rcases irr.isUnit_or_isUnit product with unit|unit
    · have z := Polynomial.natDegree_eq_zero_of_isUnit unit
      rw [(ssc_d1_word_polynomial (R:=ZMod 2) v).2.1] at z
      omega
    · have z := Polynomial.natDegree_eq_zero_of_isUnit unit
      rw [(ssc_d1_word_polynomial (R:=ZMod 2) u).2.1] at z
      omega

end BinaryModulusProof

theorem solution (e : ℕ) (positive : 0<e) :
    (∃ w : Fin e → Bool, Ssc.D1.selectModulus e=some w ∧
      let f := Ssc.D1.wordPolynomial (R:=ℤ) w
      f.Monic ∧ f.natDegree=e ∧ (∀ j, f.coeff j=0 ∨ f.coeff j=1) ∧ Irreducible (f.map (Int.castRingHom (ZMod 2)))) ∧
    (Ssc.D1.RingCode.bitWords e).length*((Finset.range (e-1)).sum (fun k =>
      (Ssc.D1.RingCode.bitWords (k+1)).length*(Ssc.D1.RingCode.bitWords (e-(k+1))).length))=(e-1)*(2^e)^2 := by
  classical
  have lengths (k : ℕ) := (BinaryModulusProof.words k).1
  have count (k : ℕ) (hk : k∈Finset.range (e-1)) :
      (Ssc.D1.RingCode.bitWords (k+1)).length*(Ssc.D1.RingCode.bitWords (e-(k+1))).length=2^e := by
    have := Finset.mem_range.mp hk
    rw [lengths,lengths,←pow_add,show k+1+(e-(k+1))=e by omega]
  refine ⟨?_,?_⟩
  · obtain ⟨f,mon,fd,_,irr⟩ := ssc_d1_extension_polynomial e positive
    let g := f.map (Int.castRingHom (ZMod 2))
    have gd : g.natDegree=e := (mon.natDegree_map _).trans fd
    obtain ⟨w,rep⟩ := BinaryModulusProof.represent g (mon.map _) e gd
    have good : Ssc.D1.hasWordFactor w=false := (BinaryModulusProof.factorTest positive w).mpr (rep ▸ irr)
    cases found : Ssc.D1.selectModulus e with
    | none =>
      have miss := (List.find?_eq_none.mp (show (Ssc.D1.RingCode.bitWords e).find? (fun a => !(Ssc.D1.hasWordFactor a))=none from found))
      exact False.elim (miss w ((BinaryModulusProof.words _).2 _) (by simp [good]))
    | some v =>
      have test := List.find?_some (p:=fun a => !(Ssc.D1.hasWordFactor a)) found
      have ir := (BinaryModulusProof.factorTest positive v).mp (by simpa using test)
      have V := ssc_d1_word_polynomial (R:=ℤ) v
      refine ⟨v,rfl,V.1,V.2.1,?_,?_⟩
      · intro j
        rw [V.2.2]
        unfold Ssc.D1.monicDigit
        split_ifs <;> simp
      · have reduce : (Ssc.D1.wordPolynomial (R:=ℤ) v).map (Int.castRingHom (ZMod 2))=Ssc.D1.wordPolynomial v := by
          ext j
          rw [Polynomial.coeff_map,V.2.2,(ssc_d1_word_polynomial (R:=ZMod 2) v).2.2]
          unfold Ssc.D1.monicDigit
          split_ifs <;> simp
        rwa [reduce]
  · rw [Finset.sum_congr rfl count,lengths]
    simp [pow_two,Nat.mul_left_comm]
