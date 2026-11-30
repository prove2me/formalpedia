-- Prove2me | solution 1 for HMBinPacking.normalized_block_query_machine
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:05:51.894546+00:00
-- url     : https://prove2.me/submissions/a5dfd4df-be0f-4de7-9f96-70ef49c32257

import Mathlib
import Definitions.hex_ef.hex_ba.Def_OAILP_QF_BitStackRationalDivision
import Definitions.hex_ed.hex_95.Def_OAILP_QF_BitStackWords
import Theorems.hex_f4.hex_6b.Thm_BinaryTM2_fold_self_delimiting_fields
import Theorems.hex_ce.hex_de.Thm_BinaryTM2_self_delimiting_arithmetic_codecs
import Theorems.hex_02.hex_6a.Thm_BinaryTM2_run_bitstack_procedure

open Function ExponomialAssortment.FPTAS OAI.ExactQuantumFactoring.BitStackProgram HMBinPacking
namespace PackingNormalization
noncomputable section

private theorem natLength (a : ℕ) : (encodeNat a).length = 2*a.size+1 := by
  simp [encodeNat,Nat.size_eq_bits_len]; omega

private theorem encLength (a : ℚ) : enc a = 2*a.num.natAbs.size+2*a.den.size+3 := by
  simp [enc,encodeRat,encodeInt,natLength]; omega

private theorem sizeMul (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self a) (Nat.lt_size_self b).le (by positivity)

private theorem encMul (a b : ℚ) : enc (a*b) ≤ enc a + enc b := by
  have hg : 0 < (a.num * b.num).natAbs.gcd (a.den*b.den) :=
    Nat.gcd_pos_of_pos_right _ (Nat.mul_pos a.den_pos b.den_pos)
  have hnum := congrArg Int.natAbs (Rat.num_mul_num_eq_num_mul_gcd a b)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hnum
  have hn : (a*b).num.natAbs ≤ a.num.natAbs*b.num.natAbs := by
    rw [hnum]; apply Nat.le_mul_of_pos_right; simpa only [Int.natAbs_mul] using hg
  have hd : (a*b).den ≤ a.den*b.den := Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.mul_den_dvd a b)
  have h₁ := (Nat.size_le_size hn).trans (sizeMul _ _)
  have h₂ := (Nat.size_le_size hd).trans (sizeMul _ _)
  simp only [encLength]; omega

private theorem encDiv (a b : ℚ) (hb : 0 < b) : enc (a/b) ≤ enc a + enc b := by
  have hn : 0 < b.num := Rat.num_pos.mpr hb
  have h : enc b⁻¹ = enc b := by
    simp [encLength,Rat.num_inv,Rat.den_inv,Int.sign_eq_one_of_pos hn,hn.ne']
    <;> omega
  simpa only [div_eq_mul_inv,h] using encMul a b⁻¹



private abbrev W := List Bool
private abbrev H := {q : ℚ // 0 < q}
private def E (h : H) := encodeRat h.1
private def raw (l : List ℚ) := l.flatMap encodeRat
private def st := prodCode E (id : W→W)
private def updateA (s : H×W) (z : ℚ) : H×W := (s.1,s.2++encodeRat (z/s.1.1))
private def scaledFields (h : H) (l : List ℚ) := l.flatMap (fun z=>encodeRat (z/h.1))
private lemma foldEq (h : H) (acc : W) (l : List ℚ) :
    l.foldl updateA (h,acc)=(h,acc++scaledFields h l) := by
  induction l generalizing acc with
  | nil => simp [scaledFields]
  | cons x xs ih => simpa [updateA,scaledFields,List.append_assoc] using ih (acc++encodeRat (x/h.1))

private lemma elemPos (a : ℚ) : 0 < (encodeRat a).length := by
  change 0 < enc a
  rw [encLength]; omega
private lemma countLe (l : List ℚ) : l.length ≤ (raw l).length := by
  induction l with
  | nil => simp [raw]
  | cons x xs ih =>
    change xs.length+1 ≤ (encodeRat x++raw xs).length
    rw [List.length_append]; have h:=elemPos x; omega

private lemma normLength (h : H) (l : List ℚ) :
    (scaledFields h l).length ≤ (raw l).length + l.length*(E h).length := by
  induction l with
  | nil => simp [raw,scaledFields]
  | cons x xs ih =>
    have hd := encDiv x h.1 h.2
    change (encodeRat (x/h.1)).length ≤ (encodeRat x).length+(E h).length at hd
    change (encodeRat (x/h.1)++scaledFields h xs).length ≤ (encodeRat x++raw xs).length + (xs.length+1)*(E h).length
    simp only [List.length_append,Nat.add_mul,Nat.one_mul]
    omega

private lemma growth (l : List ℚ) (s : H×W) (i : ℕ) :
    (st ((l.take i).foldl updateA s)).length ≤
      (Polynomial.X^2+3*Polynomial.X+1 : Polynomial ℕ).eval ((raw l).length+(st s).length) := by
  obtain ⟨h,acc⟩ := s
  rw [foldEq]
  let n := (raw l).length + (st (h,acc)).length
  have hb : (E h).length ≤ n := by simp [n,st,prodCode,pairBits_length]; omega
  have hl : (raw (l.take i)).length ≤ (raw l).length := by
    have hh:=congrArg (fun xs : List ℚ=>(raw xs).length) (List.take_append_drop i l)
    simp only [raw,List.flatMap_append,List.length_append] at hh ⊢
    omega
  have ht := normLength h (l.take i)
  have hc := countLe (l.take i)
  have hr : (raw l).length≤n := Nat.le_add_right _ _
  have hm:=Nat.mul_le_mul (hc.trans (hl.trans hr)) hb
  change (st (h,acc++scaledFields h (l.take i))).length ≤
        (Polynomial.X^2+3*Polynomial.X+1 : Polynomial ℕ).eval n
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_pow,pow_two]
  have hs : (st (h,acc++scaledFields h (l.take i))).length=(st (h,acc)).length+(scaledFields h (l.take i)).length := by
    simp [st,prodCode,pairBits_length]; omega
  rw [hs]
  have ha : (st (h,acc)).length≤n := Nat.le_add_left _ _
  omega

private def change {A B C D : Type} {ea : A→W} {eb : B→W} {ec : C→W} {ed : D→W}
    {f : A→B} (p : Procedure ea eb f) (g : C→A) (h : C→D)
    (hi : ∀ x, ea (g x)=ec x) (ho : ∀ x, eb (f (g x))=ed (h x)) : Procedure ec ed h :=
  (((p.precompose g).congrEncoding hi (fun _=>rfl)).result ho)

private theorem normalization : Nonempty (Procedure (fun t : H×List ℚ=>E t.1++raw t.2)
    (id : W→W) (fun t : H×List ℚ=>scaledFields t.1 t.2)) := by
  rcases BinaryTM2.self_delimiting_arithmetic_codecs with ⟨_,_,⟨⟨rd⟩,⟨wr⟩⟩,_⟩
  let reader : Procedure encodeRat ratCode id := change ((Procedure.first ratCode (id : W→W)).comp rd)
    (fun z : ℚ=>(z,([]:W))) (id : ℚ→ℚ) (fun _=>by simp) (fun _=>rfl)
  let writer : Procedure ratCode encodeRat id := (wr.comp ((Procedure.identity ratCode).pair (Procedure.constant ratCode (id : W→W) ([]:W)))).result
    (ec:=encodeRat) (h:=id) (fun _=>by simp [Function.comp_def])
  let rdRaw : Procedure (fun p : ℚ×W=>encodeRat p.1++p.2) (prodCode encodeRat (id : W→W)) id := ((writer.parallel (Procedure.identity (id : W→W))).comp rd).congrFun (g:=id) (fun _ => rfl)
  let fs := Procedure.first st encodeRat
  let arg := Procedure.second st encodeRat
  let height := (Procedure.first E (id : W→W)).comp fs
  let acc := (Procedure.second E (id : W→W)).comp fs
  let hread : Procedure E ratCode (fun h : H => h.1) := change reader Subtype.val Subtype.val (fun _=>rfl) (fun _=>rfl)
  let quot := writer.comp (Procedure.ratDiv.comp ((reader.comp arg).pair (hread.comp height)))
  let op := height.pair (Procedure.append.comp (acc.pair (quot.result (ec:=id) (fun _=>rfl))))
  have hstep : Procedure (prodCode st encodeRat) st (fun x : (H×W)×ℚ=>updateA x.1 x.2) :=
    op.congrFun (fun _=>rfl)
  obtain ⟨fold⟩ := BinaryTM2.fold_self_delimiting_fields encodeRat st 0 elemPos rdRaw updateA hstep
    (Polynomial.X^2+3*Polynomial.X+1) growth
  let start : Procedure (fun t : H×List ℚ=>E t.1++raw t.2) (prodCode E raw) id :=
    change rdRaw (fun x : H×List ℚ=>(x.1.1,raw x.2)) id (fun _=>rfl) (fun _=>rfl)
  let l := Procedure.second E raw
  let h := Procedure.first E raw
  let init := l.pair (h.pair (Procedure.constant (prodCode E raw) (id : W→W) ([]:W)))
  let run := (Procedure.second E (id : W→W)).comp (fold.comp (init.comp start))
  exact ⟨run.congrFun (by rintro ⟨h,xs⟩; change (xs.foldl updateA (h,[])).2 = _; simp [foldEq])⟩

end
end PackingNormalization

open PackingNormalization

theorem solution :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
      ∀ (n : ℕ) (h : ℚ), 0 < h → ∀ z : Fin n → ℚ,
        HMBinPacking.OutputsWithin M (encodeRat h ++ HMBinPacking.encVec z)
          (HMBinPacking.encVec (fun i => z i / h))
          (p.eval (encodeRat h ++ HMBinPacking.encVec z).length + 1) := by
  obtain ⟨P⟩ := normalization
  obtain ⟨m,hm⟩ := BinaryTM2.run_bitstack_procedure P
  refine ⟨m,P.bound,?_⟩
  intro n h hh z
  have H := hm ((⟨h,hh⟩ : {a : ℚ // 0<a}),List.ofFn z)
  simpa [E,raw,scaledFields,encVec,List.flatMap_def,List.map_ofFn,Function.comp_def] using H
