-- Prove2me | solution 1 for HMBinPacking.clocked_oracle_simulation_on_encoded_instances
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T14:15:57.594214+00:00
-- url     : https://prove2.me/submissions/6725e23d-0195-4b9c-baff-8189f429a32d

import Mathlib
import Theorems.hex_ae.hex_9a.Thm_BinaryTM2_run_with_unary_timeout
import Theorems.hex_94.hex_86.Thm_BinaryTM2_scale_unary_clock_by_input_length
import Theorems.hex_f7.hex_fe.Thm_BinaryTM2_compose_outputs_within
import Theorems.hex_35.hex_68.Thm_BinaryTM2_inline_oracle_with_prefix
import Theorems.hex_7f.hex_be.Thm_HMBinPacking_prepare_clocked_oracle_input

open ExponomialAssortment.FPTAS (encodeNat encodeRat)
open HMBinPacking Turing Function

namespace BinPackingOracleSimulation
noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

lemma init_stk (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk = update (fun _ => []) tm.k₀ s := by
  funext k; by_cases h : k = tm.k₀
  · subst k; simp [initList]
  · simp [h, initList, update]

lemma halt_stk (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk = update (fun _ => []) tm.k₁ s := by
  funext k; by_cases h : k = tm.k₁
  · subst k; simp [haltList]
  · simp [h, haltList, update]

private def depth {K Λ σ : Type} {Γ : K → Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => depth q + 1
  | .pop _ _ q => depth q
  | .peek _ _ q => depth q
  | .load _ q => depth q
  | .branch _ q r => max (depth q) (depth r)
  | .goto _ | .halt => 0

private theorem stackBound {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (p : TM2.Stmt Γ Λ σ) (v : σ) (s : ∀ i, List (Γ i)) (i : K) :
    ((TM2.stepAux p v s).stk i).length ≤ (s i).length + depth p := by
  induction p generalizing v s with
  | push k f p ih =>
    simp only [TM2.stepAux,depth]
    refine (ih _ _).trans ?_
    by_cases h : i = k
    · subst i
      simp <;> omega
    · simp [Function.update_of_ne h] <;> omega
  | pop k f p ih =>
    simp only [TM2.stepAux,depth]
    refine (ih _ _).trans ?_
    by_cases h : i = k
    · subst i
      simp <;> omega
    · simp [Function.update_of_ne h]
  | peek k f p ih => exact ih _ _
  | load f p ih => exact ih _ _
  | branch f p q hp hq =>
    cases h : f v
    · simpa only [TM2.stepAux,h,cond_false,depth] using
        (hq v s).trans (Nat.add_le_add_left (le_max_right (depth p) (depth q)) _)
    · simpa only [TM2.stepAux,h,cond_true,depth] using
        (hp v s).trans (Nat.add_le_add_left (le_max_left (depth p) (depth q)) _)
  | goto => simp [TM2.stepAux,depth]
  | halt => simp [TM2.stepAux,depth]

private def growth (P : Turing.TM2ComputableAux Bool Bool) : ℕ :=
  ∑ l, depth (P.tm.m l)

private theorem outputLength (P : Turing.TM2ComputableAux Bool Bool) {q w : List Bool} {N : ℕ}
    (h : OutputsWithin P q w N) : w.length ≤ q.length + N * growth P := by
  classical
  obtain ⟨h⟩ := h
  let c₀ := initList P.tm (q.map P.inputAlphabet.symm)
  have atStep (j : ℕ) (c : P.tm.Cfg)
      (hr : (flip Option.bind P.tm.step)^[j] (some c₀) = some c) (i : P.tm.K) :
      (c.stk i).length ≤ q.length + j * growth P := by
    induction j generalizing c with
    | zero =>
      change some c₀ = some c at hr
      cases hr
      change ((initList P.tm (q.map P.inputAlphabet.symm)).stk i).length ≤ _
      rw [init_stk]
      by_cases hi : i = P.tm.k₀
      · subst i; simp
      · simp [Function.update_of_ne hi]
    | succ j ih =>
      rw [Function.iterate_succ_apply'] at hr
      cases hp : (flip Option.bind P.tm.step)^[j] (some c₀) with
      | none => rw [hp] at hr; contradiction
      | some b =>
        rw [hp] at hr
        change P.tm.step b = some c at hr
        rcases b with ⟨l,v,s⟩
        cases l with
        | none => contradiction
        | some l =>
          change some (TM2.stepAux (P.tm.m l) v s) = some c at hr
          cases hr
          have hdep : depth (P.tm.m l) ≤ growth P := Finset.single_le_sum
            (f := fun l => depth (P.tm.m l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
          have hprev := ih _ hp
          have ht := stackBound (P.tm.m l) v s i
          change (s i).length ≤ _ at hprev
          rw [Nat.succ_mul]
          omega
  have hout := atStep h.steps (haltList P.tm (w.map P.outputAlphabet.symm))
    h.evals_in_steps P.tm.k₁
  rw [halt_stk] at hout
  simp only [Function.update_self,List.length_map] at hout
  exact hout.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.steps_le_m) _)


private def selectCode : Bool → TM2.Stmt (fun _ : Unit => Bool) Bool (Bool × Bool)
  | false => .pop () (fun _ v => (v.getD false,false)) (.goto fun _ => true)
  | true => .pop () (fun s v => (s.1,v.isSome))
      (.branch (fun s => s.2) (.goto fun _ => true)
        (.push () (fun s => s.1) (.load (fun _ => (false,false)) .halt)))

private def select : TM2ComputableAux Bool Bool where
  tm := {
    K := Unit
    k₀ := ()
    k₁ := ()
    Γ := fun _ => Bool
    Λ := Bool
    main := false
    σ := Bool × Bool
    initialState := (false,false)
    m := selectCode }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

private def conf (l : Option Bool) (v : Bool × Bool) (w : List Bool) : select.tm.Cfg :=
  ⟨l,v,fun _ => w⟩

private lemma selectBound (w : List Bool) : OutputsWithin select w [w.headD false] (w.length+2) := by
  have clear (b : Bool) (q : List Bool) : ∀ v : Bool,
      (flip Option.bind select.tm.step)^[q.length+1] (some (conf (some true) (b,v) q)) =
        some (conf none (false,false) [b]) := by
    induction q with
    | nil =>
      intro v
      rfl
    | cons c q ih =>
      intro v
      have hs : select.tm.step (conf (some true) (b,v) (c::q)) = some (conf (some true) (b,true) q) := rfl
      rw [show (c::q).length+1=(q.length+1)+1 by simp,Function.iterate_succ_apply]
      exact ih _
  have hs : select.tm.step (initList select.tm (w.map select.inputAlphabet.symm)) =
      some (conf (some true) (w.headD false,false) w.tail) := by
    have hi : initList select.tm (w.map select.inputAlphabet.symm) = conf (some false) (false,false) w := by
      apply TM2.Cfg.mk.injEq .. |>.mpr
      refine ⟨rfl,rfl,funext fun j => ?_⟩
      cases j
      change w.map id = w
      simp
    rw [hi]
    cases w <;> rfl
  have hout : conf none (false,false) [w.headD false] =
      haltList select.tm ([w.headD false].map select.outputAlphabet.symm) := by rfl
  refine ⟨⟨⟨(w.tail.length+1)+1,?_⟩,by simp <;> omega⟩⟩
  rw [Function.iterate_succ_apply]
  change (flip Option.bind select.tm.step)^[w.tail.length+1]
    (select.tm.step (initList select.tm (w.map select.inputAlphabet.symm))) = _
  rw [hs,clear,hout]; rfl

private def extend {M : TM2ComputableAux Bool Bool} {x y : List Bool} {t u : ℕ}
    (h : OutputsWithin M x y t) (he : t ≤ u) : OutputsWithin M x y u := by
  obtain ⟨r⟩ := h
  exact ⟨⟨⟨r.steps,r.evals_in_steps⟩,r.steps_le_m.trans he⟩⟩

private theorem inputNonempty (I : Instance) : 1 ≤ inputLength I := by
  simpa [inputLength,encodeInstance,encodeNat,List.length_append] using
    (show 1 ≤ (List.replicate I.B.bits.length true ++ [false] ++ I.B.bits ++
       encodeNat I.d ++ encodeNatVec I.s ++ encodeNatVec I.a ++ encodeNat I.b).length by simp <;> omega)

private theorem absorb (A : ℕ) : ∀ B : ℕ, 2 ≤ B → A ≤ B^A := by
  intro B hB
  induction A with
  | zero => simp
  | succ A ih =>
    rw [pow_succ]
    have h₁ : 1 ≤ B^A := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left (B^A) hB]

private def Poly (f : ℕ → ℕ) := ∃ a : ℕ, ∀ n : ℕ, 2 ≤ n → f n ≤ n^a
private theorem polyId : Poly (fun n => n) := ⟨1,fun n _ => by simp⟩
private theorem polyConst (v : ℕ) : Poly (fun _ => v) := ⟨v,absorb v⟩
private theorem polyMul {f g : ℕ → ℕ} (p : Poly f) (q : Poly g) : Poly (fun n => f n*g n) := by
  obtain ⟨a,h⟩ := p
  obtain ⟨b,j⟩ := q
  exact ⟨a+b,fun n hn => by rw [pow_add]; exact Nat.mul_le_mul (h n hn) (j n hn)⟩
private theorem polyAdd {f g : ℕ → ℕ} (p : Poly f) (q : Poly g) : Poly (fun n => f n+g n) := by
  obtain ⟨a,h⟩ := p
  obtain ⟨b,j⟩ := q
  refine ⟨max a b+1,?_⟩
  intro n hn
  rw [pow_succ]
  have ha := (h n hn).trans (Nat.pow_le_pow_right (by omega) (le_max_left a b))
  have hb := (j n hn).trans (Nat.pow_le_pow_right (by omega) (le_max_right a b))
  exact (Nat.add_le_add ha hb).trans (by nlinarith [Nat.mul_le_mul_left (n^(max a b)) hn])
private theorem polyPow {f : ℕ → ℕ} (p : Poly f) (k : ℕ) : Poly (fun n => (f n)^k) := by
  obtain ⟨a,h⟩ := p
  exact ⟨a*k,fun n hn => (Nat.pow_le_pow_left (h n hn) k).trans_eq (pow_mul _ _ _).symm⟩

private theorem completion (A : OracleMachine) (S : TM2ComputableAux Bool Bool) (k : ℕ) :
    ∃ (M : TM2ComputableAux Bool Bool) (p : ℕ), ∀ I : Instance,
      let L := inputLength I
      let σ := D I + 2 * L + 7
      let cost := fun n : ℕ => 2 ^ (k * I.d ^ 3) * (L + n) ^ k
      ∃ O : List Bool → List Bool,
        (∀ q out, OutputsWithin S (encodeInstance I ++ q) out (cost q.length) → O q = out) ∧
        ∀ (w : List Bool) (t : ℕ),
          ORunsWithin A O (encodeNat (D I) ++ encodeRat (2 ^ L : ℚ) ++ encodeNat σ) w t t →
          OutputsWithin M (encodeInstance I) [w.headD false]
            ((t + 1) * (cost t + L + t + σ + 1) ^ p) := by
  obtain ⟨T,aT,out,hout,hT⟩ := BinaryTM2.run_with_unary_timeout S
  obtain ⟨P,aP,hP⟩ := BinaryTM2.scale_unary_clock_by_input_length k
  obtain ⟨Inner,inner⟩ := BinaryTM2.compose_outputs_within P T
  obtain ⟨C,aC,caller⟩ := BinaryTM2.inline_oracle_with_prefix A Inner
  obtain ⟨H,aH,bH,prep⟩ := HMBinPacking.prepare_clocked_oracle_input k
  obtain ⟨HC,compHC⟩ := BinaryTM2.compose_outputs_within H C
  obtain ⟨M,compM⟩ := BinaryTM2.compose_outputs_within HC select
  let prepT := fun B : ℕ => aH*(3*B+1)^bH
  let prepLen := fun B : ℕ => B + prepT B * growth H
  let innerT := fun B : ℕ => aP*(B+1)*(B+1)^(k+1) + aT*(2*B+1) + 2*(2*B+2)
  let callT := fun B : ℕ => aC*(B+1)*(innerT B+4*B+2)
  let hcT := fun B : ℕ => prepT B+callT B+2*(prepLen B+1)
  let wLen := fun B : ℕ => B + hcT B * growth HC
  let finish := fun B : ℕ => hcT B + (wLen B+2) + 2*(wLen B+1)
  have polyH : Poly prepT := polyMul (polyConst aH) (polyPow (polyAdd (polyMul (polyConst 3) polyId) (polyConst 1)) bH)
  have polyL : Poly prepLen := polyAdd polyId (polyMul polyH (polyConst (growth H)))
  have plusOne := polyAdd polyId (polyConst 1)
  have twice := polyMul (polyConst 2) polyId
  have polyI : Poly innerT := polyAdd (polyAdd (polyMul (polyMul (polyConst aP) plusOne) (polyPow plusOne (k+1)))
      (polyMul (polyConst aT) (polyAdd twice (polyConst 1)))) (polyMul (polyConst 2) (polyAdd twice (polyConst 2)))
  have polyC : Poly callT := polyMul (polyMul (polyConst aC) plusOne)
      (polyAdd (polyAdd polyI (polyMul (polyConst 4) polyId)) (polyConst 2))
  have polyHC : Poly hcT := polyAdd (polyAdd polyH polyC) (polyMul (polyConst 2) (polyAdd polyL (polyConst 1)))
  have polyW : Poly wLen := polyAdd polyId (polyMul polyHC (polyConst (growth HC)))
  obtain ⟨p,hp⟩ : Poly finish := polyAdd (polyAdd polyHC (polyAdd polyW (polyConst 2)))
    (polyMul (polyConst 2) (polyAdd polyW (polyConst 1)))
  refine ⟨M,p,?_⟩
  intro I
  let L := inputLength I
  let σ := D I+2*L+7
  let F := 2^(k*I.d^3)
  let cost := fun n : ℕ => F*(L+n)^k
  let x := encodeInstance I
  let s := List.replicate F true ++ false::x
  let h := encodeNat (D I) ++ encodeRat (2^L : ℚ) ++ encodeNat σ
  let z := s.flatMap (fun b => [true,b]) ++ false::h
  let O := fun q : List Bool => out (cost q.length) (x++q)
  refine ⟨O,fun q y hy => hout _ _ _ hy,?_⟩
  intro w t hw
  let B := cost t+L+t+σ+1
  have hL1 : 1 ≤ L := inputNonempty I
  have hf1 : 1 ≤ (L+t)^k := Nat.one_le_pow _ _ (by omega)
  have hf : F ≤ cost t := Nat.le_mul_of_pos_right _ hf1
  have hB2 : 2 ≤ B := by dsimp only [B] <;> omega
  have hL : L ≤ B := by dsimp only [B] <;> omega
  have ht : t ≤ B := by dsimp only [B] <;> omega
  have hF : F ≤ B := by dsimp only [B] <;> omega
  have hσ : σ ≤ B := by dsimp only [B] <;> omega
  have hct : cost t ≤ B := by dsimp only [B] <;> omega
  have hx : x.length=L := rfl
  have hs : s.length=F+1+L := by simp [s,hx] <;> omega
  have hrH : OutputsWithin H x z (prepT B) := extend (prep I) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change F+σ+L+1 ≤ 3*B+1 <;> omega) _))
  have hzl := outputLength H hrH
  have hz' : z.length ≤ prepLen B := hzl.trans (Nat.add_le_add_right (hx.le.trans hL) _)
  have oracleRun : ∀ q : List Bool, q.length ≤ t → OutputsWithin Inner (s++q) (O q) (innerT B) := by
    intro q hq
    let v := x++q
    have hv : v.length = L+q.length := by simp [v,hx]
    have hvb : v.length ≤ B := by dsimp only [B] <;> omega
    have hcq : cost q.length ≤ B := (Nat.mul_le_mul_left F (Nat.pow_le_pow_left (Nat.add_le_add_left hq L) k)).trans hct
    have hn : F*v.length^k = cost q.length := by rw [hv]
    have pad := hP F v
    rw [hn] at pad
    have total := inner _ _ _ _ _ pad (hT (cost q.length) v)
    have hi : (List.replicate F true ++ false::v) = s++q := by simp [s,v,List.append_assoc]
    rw [hi] at total
    apply extend total
    have lb : (List.replicate (cost q.length) true ++ false::v).length ≤ 2*B+1 := by simp <;> omega
    have boundP := Nat.mul_le_mul (Nat.mul_le_mul_left aP (Nat.add_le_add_right hF 1))
      (Nat.pow_le_pow_left (Nat.add_le_add_right hvb 1) (k+1))
    have boundT := Nat.mul_le_mul_left aT (show cost q.length+v.length+1 ≤ 2*B+1 by omega)
    dsimp only [innerT] <;> omega
  have cc := caller O s h w t t (innerT B) hw oracleRun
  have cc' : OutputsWithin C z w (callT B) := extend cc
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right ht 1)) (by rw [hs] <;> omega))
  have hc := compHC x z w _ _ hrH cc'
  have hrHC : OutputsWithin HC x w (hcT B) := extend hc (by dsimp only [hcT] <;> omega)
  have hwlen : w.length ≤ wLen B := (outputLength HC hrHC).trans (Nat.add_le_add_right (hx.le.trans hL) _)
  have doneM := compM _ _ _ _ _ hrHC (selectBound w)
  apply extend doneM
  calc
    _ ≤ finish B := by dsimp only [finish] <;> omega
    _ ≤ B^p := hp B hB2
    _ ≤ (t+1)*B^p := Nat.le_mul_of_pos_left _ (by omega)

end
end BinPackingOracleSimulation

theorem solution (A : OracleMachine) (S : Turing.TM2ComputableAux Bool Bool) (k : ℕ) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : ℕ), ∀ I : Instance,
      let L := inputLength I
      let σ := D I + 2 * L + 7
      let cost := fun n : ℕ => 2 ^ (k * I.d ^ 3) * (L + n) ^ k
      ∃ O : List Bool → List Bool,
        (∀ q out, OutputsWithin S (encodeInstance I ++ q) out (cost q.length) → O q = out) ∧
        ∀ (w : List Bool) (t : ℕ),
          ORunsWithin A O (encodeNat (D I) ++ encodeRat (2 ^ L : ℚ) ++ encodeNat σ) w t t →
          OutputsWithin M (encodeInstance I) [w.headD false]
            ((t + 1) * (cost t + L + t + σ + 1) ^ p) := by
  exact BinPackingOracleSimulation.completion A S k
