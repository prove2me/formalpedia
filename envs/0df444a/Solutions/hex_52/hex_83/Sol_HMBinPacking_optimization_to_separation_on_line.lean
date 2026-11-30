-- Prove2me | solution 1 for HMBinPacking.optimization_to_separation_on_line
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:41:01.850936+00:00
-- url     : https://prove2.me/submissions/939bafdd-280a-4588-95de-4995eb3c81b3

import Mathlib
import Definitions.hex_a7.hex_e9.Def_OAILP_QF_BitStackRationals
import Definitions.hex_ed.hex_95.Def_OAILP_QF_BitStackWords
import Definitions.hex_d9.hex_3f.Def_HMBinPacking_Oracles
import Theorems.hex_ce.hex_de.Thm_BinaryTM2_self_delimiting_arithmetic_codecs
import Theorems.hex_00.hex_0f.Thm_BinaryTM2_compile_adaptive_oracle_dialogue
import Theorems.hex_02.hex_6a.Thm_BinaryTM2_run_bitstack_procedure

open Function HMBinPacking ExponomialAssortment.FPTAS OAI.ExactQuantumFactoring.BitStackProgram
noncomputable section
namespace PackingLineOracle

private abbrev W := List Bool
private def tagged {A D : Type} (ea : A→W) (ed : D→W) : A⊕D→W
  | .inl a => false::ea a
  | .inr d => true::ed d

/-- Disjoint-input sum dispatch, adapted from the public finite code for
BitStackProgram.Procedure.chooseBit (OAI, Apache-2.0). -/
private def casesP {A B D : Type} {ea : A→W} {ed : D→W} {eb : B→W}
    {f : A→B} {g : D→B} (p : Procedure ea eb f) (q : Procedure ed eb g) :
    Procedure (tagged ea ed) eb (Sum.elim f g) where
  K:=(p.K ⊕ q.K) ⊕ Fin 2
  finiteK:=inferInstance
  decideK:=inferInstance
  input:=Sum.inr 0
  output:=Sum.inr 0
  program:=.cases (Sum.inr 0) .skip
    (p.shared.program.relabel (leftPublic p.K q.K))
    (q.shared.program.relabel (rightPublic p.K q.K))
  bound:=p.shared.bound+q.shared.bound+1
  runs x:=by
    cases x with
    | inl a =>
      have hpmono:=Procedure.eval_nat_mono p.shared.bound (Nat.le_succ (ea a).length)
      obtain ⟨c,hc,hd⟩:=p.shared.runs a
      have hh:=hd.relabel (leftPublic p.K q.K) (fun _=>[])
      simp only [overlay_singleton] at hh
      have he : leftPublic p.K q.K p.shared.input=Sum.inr 0:=rfl
      rw [he] at hh
      refine ⟨c+1,?_,?_⟩
      · rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
        exact Nat.add_le_add_right ((hc.trans hpmono).trans (Nat.le_add_right _ _)) 1
      · have hu : Function.update (singletonStore (Sum.inr 0 : (p.K⊕q.K)⊕Fin 2)
            (false::ea a)) (Sum.inr 0) (ea a)=singletonStore (Sum.inr 0) (ea a):=by
          simp [singletonStore]
        simpa only [tagged,hu] using Runs.cases_false (p:=Program.skip)
          (r:=q.shared.program.relabel (rightPublic p.K q.K))
          (xs:=ea a) (s:=singletonStore (Sum.inr 0) (false::ea a)) (by simp [singletonStore])
          (by rw [hu];exact hh)
    | inr a =>
      have hqmono:=Procedure.eval_nat_mono q.shared.bound (Nat.le_succ (ed a).length)
      obtain ⟨c,hc,hd⟩:=q.shared.runs a
      have hh:=hd.relabel (rightPublic p.K q.K) (fun _=>[])
      simp only [overlay_singleton] at hh
      have he : rightPublic p.K q.K q.shared.input=Sum.inr 0:=rfl
      rw [he] at hh
      refine ⟨c+1,?_,?_⟩
      · rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
        exact Nat.add_le_add_right ((hc.trans hqmono).trans (Nat.le_add_left _ _)) 1
      · have hu : Function.update (singletonStore (Sum.inr 0 : (p.K⊕q.K)⊕Fin 2)
            (true::ed a)) (Sum.inr 0) (ed a)=singletonStore (Sum.inr 0) (ed a):=by
          simp [singletonStore]
        simpa only [tagged,hu] using Runs.cases_true (p:=Program.skip)
          (q:=p.shared.program.relabel (leftPublic p.K q.K))
          (xs:=ed a) (s:=singletonStore (Sum.inr 0) (true::ed a)) (by simp [singletonStore])
          (by rw [hu];exact hh)



private def skipP {A : Type} (e : A→W) : (v : W)→Procedure (fun x=>v++e x) e id
  | [] => Procedure.identity e
  | b::v => ((skipP e v).comp (Procedure.unprefix (fun x=>v++e x) b)).congrFun (fun _=>rfl)
private def change {A B C D : Type} {ea : A→W} {eb : B→W} {ec : C→W} {ed : D→W}
    {f : A→B} (p : Procedure ea eb f) (g : C→A) (h : C→D)
    (hi : ∀ x,ea (g x)=ec x) (ho : ∀ x,eb (f (g x))=ed (h x)) : Procedure ec ed h :=
  (((p.precompose g).congrEncoding hi (fun _=>rfl)).result ho)
private def bits {A B : Type} {ea : A→W} {eb : B→W} {f : A→B}
    (q : Procedure ea eb f) : Procedure ea id (fun x=>eb (f x)) := q.result (fun _=>rfl)
private def pre (w : W) : Procedure (id : W→W) id (fun x=>w++x) := (Procedure.prepend id w).result (fun _=>rfl)
private def ask (u : ℚ) (b : Bool) (y : ℚ) : W := false::(quoteBits (encodeRat u)++b::encodeRat y)
private def reject (u a : ℚ) : W := false::(encodeRat u++encodeRat a)
private def high (p : ℚ×ℚ) := if p.2<p.1 then true::reject 1 p.2 else ask (-1) true p.1
private def low (p : ℚ×ℚ) := if p.1<p.2 then true::reject (-1) (-p.2) else [true,true]
private def raw (p : ℕ×ℚ) := encodeNat 1++(encodeNat p.1++encodeRat p.2)
private abbrev pairR := prodCode encodeRat encodeRat
private abbrev Phase := (ℕ×ℚ)⊕((ℚ×ℚ)⊕(ℚ×ℚ))
private def phaseCode : Phase→W := tagged raw (tagged pairR pairR)
private def reply : Phase→W := Sum.elim (fun p=>ask 1 false p.2) (Sum.elim high low)

private theorem runner : Nonempty (Procedure phaseCode (id : W→W) reply) := by
  rcases BinaryTM2.self_delimiting_arithmetic_codecs with ⟨⟨⟨nr⟩,_⟩,_,⟨⟨rr⟩,⟨wr⟩⟩,_⟩
  let rread : Procedure encodeRat ratCode id := change ((Procedure.first ratCode (id : W→W)).comp rr)
    (fun z : ℚ=>(z,([]:W))) id (fun _=>by simp) (fun _=>rfl)
  let rwrite : Procedure ratCode encodeRat id := (wr.comp ((Procedure.identity ratCode).pair
    (Procedure.constant ratCode (id : W→W) ([]:W)))).result (fun _=>by simp [Function.comp_def])
  let suffix : Procedure (fun a : ℕ×ℚ=>encodeNat a.1++encodeRat a.2) (id : W→W) (fun a=>encodeRat a.2) :=
    change ((Procedure.second Nat.bits (id : W→W)).comp nr) (fun p : ℕ×ℚ=>(p.1,encodeRat p.2)) _
      (fun _=>rfl) (fun _=>rfl)
  let ini : Procedure raw (id : W→W) (fun p : ℕ×ℚ=>ask 1 false p.2) :=
    ((pre (false::(quoteBits (encodeRat 1)++[false]))).comp
      (suffix.comp (skipP _ (encodeNat 1)))).congrFun (by intro p; simp [ask,Function.comp_def,List.append_assoc])
  let fst := Procedure.first encodeRat encodeRat
  let snd := Procedure.second encodeRat encodeRat
  let parts : Procedure ratCode (prodCode Procedure.boolCode Nat.bits) (fun q : ℚ=>intData q.num) :=
    Procedure.ratNum.result (fun _=>rfl)
  let sign : Procedure ratCode Procedure.boolCode (fun q : ℚ=>decide (q<0)) :=
    ((Procedure.first Procedure.boolCode Nat.bits).comp parts).congrFun (by
      intro q; change decide (q.num<0)=decide (q<0); simp [Rat.num_neg])
  let ltP : Procedure (prodCode ratCode ratCode) Procedure.boolCode (fun p : ℚ×ℚ=>decide (p.1<p.2)) :=
    (sign.comp Procedure.ratSub).congrFun (by simp [Function.comp_def,sub_neg])
  let ab := rread.parallel rread
  let decHi := ltP.comp ((Procedure.swap ratCode ratCode).comp ab)
  let decLo := ltP.comp ab
  let next := (pre (false::(quoteBits (encodeRat (-1))++[true]))).comp (bits fst)
  let cutHi := (pre (true::false::encodeRat 1)).comp (bits snd)
  let cutLo := (pre (true::false::encodeRat (-1))).comp (bits (rwrite.comp (Procedure.ratNeg.comp (rread.comp snd))))
  let yes := Procedure.constant pairR (id : W→W) [true,true]
  let hi : Procedure pairR (id : W→W) high :=
    ((Procedure.choose next cutHi).comp (decHi.pair (Procedure.identity pairR))).congrFun (by
      rintro ⟨y,z⟩; by_cases h : z<y <;> simp [high,ask,reject,decHi,Function.comp_def,h,List.append_assoc])
  let lo : Procedure pairR (id : W→W) low :=
    ((Procedure.choose yes cutLo).comp (decLo.pair (Procedure.identity pairR))).congrFun (by
      rintro ⟨y,z⟩; by_cases h : y<z <;> simp [low,reject,decLo,Function.comp_def,h])
  exact ⟨casesP ini (casesP hi lo)⟩


private lemma oneVec (v : Fin 1→ℚ) : encVec v=encodeRat (v 0) := by
  simp [encVec,List.ofFn_succ]
private lemma oneDot (a x : Fin 1→ℝ) : (∑ i,a i*x i)=a 0*x 0 := by simp
private lemma interval {Q : Set (Fin 1→ℝ)} (hQ : Convex ℝ Q) (a b y : Fin 1→ℚ)
    (ha : qCast a ∈ Q) (hb : qCast b ∈ Q) (hl : a 0≤ y 0) (hh : y 0≤ b 0) : qCast y∈Q := by
  have hs : (y 0:ℝ) ∈ segment ℝ (a 0:ℝ) (b 0:ℝ) :=
    Icc_subset_segment ⟨by exact_mod_cast hl,by exact_mod_cast hh⟩
  obtain ⟨u,v,hu,hv,hs,he⟩:=hs
  have hp := hQ ha hb hu hv hs
  have hvec : u • qCast a + v • qCast b = qCast y := by
    funext i; fin_cases i; simpa [qCast] using he
  rwa [hvec] at hp
private lemma encNeg (z : ℚ) : (encodeRat (-z)).length=(encodeRat z).length := by
  simp [encodeRat,encodeInt,Rat.num_neg_eq_neg_num]
private lemma upTime {M : Turing.TM2ComputableAux Bool Bool} {x y : W} {t s : ℕ} (h : OutputsWithin M x y t)
    (ht : t ≤ s) : OutputsWithin M x y s := by
  obtain ⟨w⟩:=h; exact ⟨{w with steps_le_m:=w.steps_le_m.trans ht}⟩

private theorem dialogue (p : Polynomial ℕ) (C : Turing.TM2ComputableAux Bool Bool)
    (hrun : ∀ z : Phase, OutputsWithin C (phaseCode z) (reply z) (p.eval (phaseCode z).length+1)) :
    let frame := fun (q st : W)=>quoteBits q++st
    ∃ OM : OracleMachine, ∀ (O : W→W) (v : ℕ) (y hi lo : ℚ),
      O (encodeRat 1)=encodeRat hi → O (encodeRat (-1))=encodeRat lo →
      let S := (raw (v,y)).length+(O (encodeRat 1)).length+(O (encodeRat (-1))).length+32
      let T := p.eval (4*S)+1
      ORunsWithin OM O (raw (v,y))
        (if hi<y then reject 1 hi else if y<lo then reject (-1) (-lo) else [true])
        (3*(T+3*7+4*S+12)+1) 7 := by
  intro fr
  obtain ⟨OM,hOM⟩:=BinaryTM2.compile_adaptive_oracle_dialogue C
  refine ⟨OM,?_⟩
  intro O v y hi lo hhi hlo
  let S := (raw (v,y)).length+(O (encodeRat 1)).length+(O (encodeRat (-1))).length+32
  let T := p.eval (4*S)+1
  let A : Phase:=.inl (v,y)
  let B : Phase:=.inr (.inl (y,hi))
  let D : Phase:=.inr (.inr (y,lo))
  let σ := fun k : ℕ=> if k=0 then phaseCode A else if k=1 then phaseCode B else phaseCode D
  let q := fun k : ℕ=> if k=0 then encodeRat 1 else encodeRat (-1)
  let st := fun k : ℕ=> (if k=0 then false else true)::encodeRat y
  let R := if hi<y then 1 else 2
  let out := if hi<y then reject 1 hi else if y<lo then reject (-1) (-lo) else [true]
  have ly : (encodeRat y).length≤(raw (v,y)).length := by simp [raw] <;> omega
  have sA : (phaseCode A).length≤4*S := by simp [phaseCode,A,tagged,S]; omega
  have sB : (phaseCode B).length≤4*S := by simp [phaseCode,B,tagged,pairR,prodCode,pairBits_length,S,hhi]; omega
  have sD : (phaseCode D).length≤4*S := by simp [phaseCode,D,tagged,pairR,prodCode,pairBits_length,S,hlo]; omega
  have exe (X : Phase) (hX : (phaseCode X).length≤4*S) : OutputsWithin C (phaseCode X) (reply X) T :=
    upTime (hrun X) (Nat.add_le_add_right (Procedure.eval_nat_mono p hX) 1)
  have bs (k) : (st k).length≤S := by simp [st,S]; omega
  have step0 : OutputsWithin C (σ 0) (false::(fr (q 0) (st 0))) T := exe A sA
  have step1 (h : ¬hi<y) : OutputsWithin C (σ 1) (false::(fr (q 1) (st 1))) T := by
    simpa only [σ,if_neg (by decide : (1:ℕ)≠0),if_true,B,reply,Sum.elim_inr,Sum.elim_inl,high,
      if_neg h,ask,fr,q,st] using exe B sB
  have nxt0 : σ 1=fr (st 0) (O (q 0)) := by
    change (true::false::(quoteBits (encodeRat y)++encodeRat hi))=quoteBits (false::encodeRat y)++O (encodeRat 1)
    rw [hhi]; rfl
  have nxt1 : σ 2=fr (st 1) (O (q 1)) := by
    change (true::true::(quoteBits (encodeRat y)++encodeRat lo))=quoteBits (true::encodeRat y)++O (encodeRat (-1))
    rw [hlo]; rfl
  have qr : ∀ i < R, OutputsWithin C (σ i) (false::fr (q i) (st i)) T ∧ (q i).length≤7 ∧
      (st i).length≤S ∧ (O (q i)).length≤S ∧ σ (i+1)=fr (st i) (O (q i)) := by
    intro i hi'
    have bound : R≤2 := by dsimp [R]; split <;> decide
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact ⟨step0,by decide,bs _,by dsimp [q,S]; omega,nxt0⟩
    · have hh : ¬hi<y := by intro hh; simp [R,hh] at hi'
      exact ⟨step1 hh,by decide,bs _,by dsimp [q,S]; omega,nxt1⟩
  have fin : OutputsWithin C (σ R) (true::out) T := by
    by_cases h : hi<y
    · simpa [σ,R,out,h,B,reply,high] using exe B sB
    · by_cases h' : y<lo <;> simpa [σ,R,out,h,h',D,reply,low] using exe D sD
  obtain ⟨m,hm,run,calls⟩ := hOM O (raw (v,y)) out R T 7 S σ q st rfl (by simpa [fr,quoteBits,List.append_assoc] using qr) fin
  refine ⟨m,hm.trans ?_,run,calls⟩
  change (R+1)*(T+3*7+4*S+12)+1≤3*(T+3*7+4*S+12)+1
  have hR : R+1≤3 := by dsimp [R]; split <;> decide
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hR) 1

end PackingLineOracle
open PackingLineOracle
theorem solution :
    ∃ (OM : HMBinPacking.OracleMachine) (p : Polynomial ℕ),
      ∀ (v : ℕ) (Q : Set (Fin 1 → ℝ)), Convex ℝ Q → ∀ O : List Bool → List Bool,
      (∀ u : Fin 1 → ℚ, HMBinPacking.IsOptAnswer Q u (O (HMBinPacking.encVec u))) →
      ∀ y : Fin 1 → ℚ,
        let input := encodeNat 1 ++ encodeNat v ++ HMBinPacking.encVec y
        let S := input.length + (O (encodeRat 1)).length + (O (encodeRat (-1))).length + 32
        ∃ w : List Bool, HMBinPacking.ORunsWithin OM O input w (p.eval S) 7 ∧
          HMBinPacking.IsSepAnswer Q y w ∧ w.length ≤ S := by
  obtain ⟨P⟩:=runner
  obtain ⟨C,hC⟩:=BinaryTM2.run_bitstack_procedure P
  obtain ⟨OM,hM⟩:=dialogue P.bound C hC
  let p : Polynomial ℕ := 3*(P.bound.comp (4*Polynomial.X)+1+3*7+4*Polynomial.X+12)+1
  refine ⟨OM,p,?_⟩
  intro v Q hQ O ho y
  let pos : Fin 1→ℚ := fun _=>1
  let neg : Fin 1→ℚ := fun _=> -1
  obtain ⟨hi,hhi,him,hmax⟩:=ho pos
  obtain ⟨lo,hlo,lom,hmin⟩:=ho neg
  have ihi : O (encodeRat 1)=encodeRat (hi 0) := by simpa [oneVec,pos] using hhi
  have ilo : O (encodeRat (-1))=encodeRat (lo 0) := by simpa [oneVec,neg] using hlo
  let S := (raw (v,y 0)).length+(O (encodeRat 1)).length+(O (encodeRat (-1))).length+32
  have inp : encodeNat 1++encodeNat v++encVec y=raw (v,y 0) := by simp [raw,oneVec,List.append_assoc]
  have hh := hM O v (y 0) (hi 0) (lo 0) ihi ilo
  let w := if hi 0<y 0 then reject 1 (hi 0) else if y 0<lo 0 then reject (-1) (-(lo 0)) else [true]
  refine ⟨w,?_,?_,?_⟩
  · rw [inp]; exact (by simpa [p,Polynomial.eval_comp] using hh)
  · change IsSepAnswer Q y w
    by_cases hu : hi 0<y 0
    · refine Or.inr ⟨pos,hi 0,by simp [w,hu,reject,oneVec,pos],?_,?_⟩
      · intro x hx; simpa [pos,oneDot] using hmax x hx
      · simp [pos,oneDot]; exact_mod_cast hu
    · by_cases hl : y 0<lo 0
      · refine Or.inr ⟨neg,-lo 0,by simp [w,hu,hl,reject,oneVec,neg],?_,?_⟩
        · intro x hx; simpa [neg,oneDot] using hmin x hx
        · simp [neg,oneDot]; exact_mod_cast hl
      · exact Or.inl ⟨by simp [w,hu,hl],interval hQ lo hi y lom him (le_of_not_gt hl) (le_of_not_gt hu)⟩
  · change w.length ≤ _
    rw [inp]
    have c1 : (encodeRat 1).length=7 := by decide
    have cm : (encodeRat (-1)).length=7 := by decide
    by_cases hu : hi 0<y 0
    · simp only [w,if_pos hu,reject,List.length_cons,List.length_append,c1,ihi]; omega
    · by_cases hl : y 0<lo 0
      · simp only [w,if_neg hu,if_pos hl,reject,List.length_cons,List.length_append,cm,encNeg,ilo]; omega
      · simp [w,hu,hl]

end
