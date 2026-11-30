-- Prove2me | solution 1 for SparseRatInterp.lemma_2_5_zero_variables
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T16:21:16.353884+00:00
-- url     : https://prove2.me/submissions/56a7a4d6-27fe-49f6-9b67-31185fa13d5f

import Mathlib
import Definitions.hex_3f.hex_fb.Def_SparseRatInterp_Machine

open MvPolynomial SparseLowFactors.BoundedDeg

section -- SparseZeroVars


namespace SparseRatInterp

open MvPolynomial SparseLowFactors.BoundedDeg

/-- The zero-variable branch makes one query. Words 2–4 hold the output
list header and pointers. Words 5–8 hold two one-term constant polynomials. -/
def zeroVariableInterpProgram : List BInstr :=
  [.query 2 2 0 9,
   .base (.fone 1),
   .base (.one 5), .base (.one 7), .base (.one 8),
   .base (.add 2 5 5), .base (.add 3 2 2), .base (.add 3 3 5),
   .base (.add 4 3 2), .base (.add 0 2 6),
   .base .halt]

private theorem bitvec_nat_small {w k : ℕ} (h : k < 2^w) :
    (BitVec.ofNat w k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bitvec_int_small {w k : ℕ} (h : 2*k < 2^w) :
    (BitVec.ofNat w k).toInt = (k : ℤ) := by
  have hlt : k < 2^w := by omega
  rw [BitVec.toInt_eq_toNat_of_lt, bitvec_nat_small hlt]
  simpa [bitvec_nat_small hlt] using h

private theorem decodeZeroVariableConstant {K : Type} [Field K] {w : ℕ}
    (wm : ℤ → BitVec w) (fm : ℤ → K) (addr : ℤ) (hlen : (wm addr).toNat = 1) :
    decodePoly 0 wm fm addr = C (fm (wm (addr + 1)).toInt) := by
  rw [decodePoly,hlen,Finset.sum_range_one]
  simp only [Nat.cast_zero,zero_mul,add_zero]
  have hzero (g : Fin 0 → ℕ) : Finsupp.equivFunOnFinite.symm g = 0 := by
    ext i
    exact Fin.elim0 i
  rw [hzero,monomial_zero']

private theorem zeroVariableInterp_constants {K : Type} [Field K] (d w : ℕ) (hw : 4 ≤ w)
    (fac : FactorOracle K) (e : ℕ → K) (a b : K) (hb : b ≠ 0) :
    ∃ res : BResult K w,
      brun zeroVariableInterpProgram fac e (fracBox (fun _ : Fin 1 => (C a : MvPolynomial (Fin 0) K)) (C b)) 11
        (loadWords w [0,(d : ℤ)]) (loadFields ([] : List K)) = some res ∧
      res.facCalls = 0 ∧ res.queries.length = 1 ∧
      decodePolys 0 res.wm res.fm (outPtr res.wm) = [C (a / b), 1] := by
  classical
  have hcap : 16 ≤ 2^w := by
    simpa using (Nat.pow_le_pow_right (show 0 < 2 by decide) hw)
  have hn (k : ℕ) (hk : k < 16) : (BitVec.ofNat w k).toNat = k :=
    bitvec_nat_small (hk.trans_le hcap)
  have hi (k : ℕ) (hk : 2*k < 16) : (BitVec.ofNat w k).toInt = (k : ℤ) :=
    bitvec_int_small (hk.trans_le hcap)
  have hbox (pt : ℕ → K) :
      fracBox (fun _ : Fin 1 => (C a : MvPolynomial (Fin 0) K)) (C b) 0 pt = some (a/b) := by
    simp [fracBox,hb]
  let wm : ℤ → BitVec w := fun x =>
    if x = 0 then BitVec.ofNat w 2 else
    if x = 4 then BitVec.ofNat w 7 else
    if x = 3 then BitVec.ofNat w 5 else
    if x = 2 then BitVec.ofNat w 2 else
    if x = 8 then 1 else
    if x = 7 then 1 else
    if x = 5 then 1 else
    if x = 9 then 1 else loadWords w [0,(d : ℤ)] x
  let fm : ℤ → K := fun x => if x = 1 then 1 else if x = 0 then a/b else 0
  let res : BResult K w := ⟨wm,fm,0,0,[(0,fun _ => 0)]⟩
  refine ⟨res, ?_, rfl, rfl, ?_⟩
  · conv_lhs =>
      simp [brun,zeroVariableInterpProgram,bexec,loadWords,loadFields,hbox,← BitVec.ofNat_add]
    simp only [res, Option.some.injEq, BResult.mk.injEq, and_true]
    change _ = wm ∧ _ = fm
    refine ⟨?_, rfl⟩
    funext x
    by_cases hx : x = 3
    · subst x; rfl
    · simp [wm,loadWords,hx]
  · have hbase : outPtr wm = 2 := by simp (disch := decide) [outPtr,wm,hi]
    have hlen : (wm 2).toNat = 2 := by simp (disch := decide) [wm,hn]
    have hw3 : (wm 3).toInt = 5 := by simp (disch := decide) [wm,hi]
    have hw4 : (wm 4).toInt = 7 := by simp (disch := decide) [wm,hi]
    have h5 : (wm 5).toNat = 1 := by simp (disch := decide) [wm,hn]
    have h7 : (wm 7).toNat = 1 := by simp (disch := decide) [wm,hn]
    have h6 : (wm (5+1)).toInt = 0 := by
      change (0 : BitVec w).toInt = 0
      exact BitVec.toInt_zero
    have h8 : (wm (7+1)).toInt = 1 := by
      change (BitVec.ofNat w 1).toInt = 1
      exact hi 1 (by decide)
    have hleft : decodePoly 0 wm fm 5 = C (a/b) := by
      rw [decodeZeroVariableConstant wm fm 5 h5,h6]
      simp [fm]
    have hright : decodePoly 0 wm fm 7 = 1 := by
      rw [decodeZeroVariableConstant wm fm 7 h7,h8]
      simp [fm]
    change decodePolys 0 wm fm (outPtr wm) = _
    rw [hbase, decodePolys, hlen]
    change [decodePoly 0 wm fm (wm 3).toInt, decodePoly 0 wm fm (wm 4).toInt] = _
    rw [hw3,hw4,hleft,hright]


theorem zeroVariableInterp_brun {K : Type} [Field K] (d w : ℕ) (hw : 4 ≤ w)
    (fac : FactorOracle K) (e : ℕ → K) (f g : MvPolynomial (Fin 0) K) (hg : g ≠ 0) :
    ∃ res : BResult K w,
      brun zeroVariableInterpProgram fac e (fracBox (fun _ : Fin 1 => f) g) 11
        (loadWords w [0,(d : ℤ)]) (loadFields ([] : List K)) = some res ∧
      res.facCalls = 0 ∧ res.queries.length = 1 ∧
      ∃ p q : MvPolynomial (Fin 0) K,
        decodePolys 0 res.wm res.fm (outPtr res.wm) = [p,q] ∧
        q ≠ 0 ∧ p*g = f*q ∧ IsRelPrime p q := by
  obtain ⟨a,rfl⟩ : ∃ a, f = C a := ⟨f.coeff 0, f.eq_C_of_isEmpty⟩
  obtain ⟨b,rfl⟩ : ∃ b, g = C b := ⟨g.coeff 0, g.eq_C_of_isEmpty⟩
  have hb : b ≠ 0 := by simpa using hg
  obtain ⟨res,hr,hf,hq,hd⟩ := zeroVariableInterp_constants d w hw fac e a b hb
  refine ⟨res,hr,hf,hq,C (a/b),1,hd,one_ne_zero,?_,?_⟩
  · rw [mul_one,← map_mul,div_mul_cancel₀ _ hb]
  · exact isRelPrime_one_right

end SparseRatInterp

end

namespace SparseRatInterp

theorem _root_.solution :
    ∃ P : List BInstr,
      ∀ (K : Type) [Field K] (d w : ℕ), 4 ≤ w →
        ∀ (fac : FactorOracle K) (e : ℕ → K) (f g : MvPolynomial (Fin 0) K), g ≠ 0 →
        ∃ res : BResult K w,
          brun P fac e (fracBox (fun _ : Fin 1 => f) g) 11
            (loadWords w [0,(d : ℤ)]) (loadFields ([] : List K)) = some res ∧
          res.facCalls = 0 ∧ res.queries.length = 1 ∧
          ∃ p q : MvPolynomial (Fin 0) K,
            decodePolys 0 res.wm res.fm (outPtr res.wm) = [p,q] ∧
            q ≠ 0 ∧ p*g = f*q ∧ IsRelPrime p q := ⟨zeroVariableInterpProgram, fun K _ d w hw fac e f g hg => zeroVariableInterp_brun d w hw fac e f g hg⟩

end SparseRatInterp
