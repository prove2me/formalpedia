-- Prove2me | solution 1 for shared_boolean_division_certificate_and_gate_bound
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:19:30.143315+00:00
-- url     : https://prove2.me/submissions/0c996ef8-180e-4b2f-9f20-dba4e89a2a7c

import Definitions.hex_b5.hex_f4.Def_B66P0602
import Mathlib.Tactic.Ring

namespace SharedBooleanDivision

private theorem runMap {A B R J : Type*} [Zero A] [Zero B] (p : A → B) (p0 : p 0 = 0)
    (f : (ℕ → A) → Gate R J → A) (g : (ℕ → B) → Gate R J → B)
    (comm : ∀ r op, p (f r op) = g (fun i => p (r i)) op)
    (ops : List (Gate R J)) (regs : List A) :
    p (run f ops regs) = run g ops (regs.map p) := by
  induction ops generalizing regs with
  | nil => cases regs <;> simp [run,p0]
  | cons op ops ih =>
    rw [run,run,ih,List.map_cons,comm]
    congr 2
    congr 1
    funext i
    rw [List.getElem?_map]
    cases regs[i]? <;> simp [p0]

def Correct {R : Type*} [CommRing R] (x : R) (r : Registers R) : Prop :=
  r.orig=branch x r.lo r.hi+generator x*r.quot

private theorem stepCorrect {R J : Type*} [CommRing R] [DecidableEq J] (ρ : J → R) (v : J)
    (regs : ℕ → Registers R) (h : ∀ i,Correct (ρ v) (regs i)) (op : Gate R J) :
    Correct (ρ v) (step ρ v regs op) := by
  cases op with
  | scalar r => simp [Correct,step,branch,generator]; ring
  | «variable» i =>
    by_cases e : i=v <;> simp [Correct,step,e,branch,generator] <;> ring
  | add a b =>
    have ha := h a; have hb := h b
    simp only [Correct] at ha hb
    simp only [Correct,step]
    rw [ha,hb]; simp only [branch,generator]; ring
  | sub a b =>
    have ha := h a; have hb := h b
    simp only [Correct] at ha hb
    simp only [Correct,step]
    rw [ha,hb]; simp only [branch,generator]; ring
  | mul a b =>
    have ha := h a; have hb := h b
    simp only [Correct] at ha hb
    simp only [Correct,step]
    rw [ha,hb]; simp only [branch,generator]; ring

private theorem goodRun {R J : Type*} [CommRing R] [DecidableEq J] (ρ : J → R) (v : J)
    (ops : List (Gate R J)) (regs : List (Registers R))
    (h : ∀ i : ℕ, Correct (ρ v) (regs[i]?.getD 0)) :
    Correct (ρ v) (run (step ρ v) ops regs) := by
  induction ops generalizing regs with
  | nil => cases regs <;> simpa [run] using h 0
  | cons op ops ih =>
    rw [run]
    apply ih
    intro i
    cases i with
    | zero => simpa using stepCorrect ρ v (fun i => regs[i]?.getD 0) h op
    | succ i => simpa using h i

private theorem splitValue {R J : Type*} [CommRing R] [DecidableEq J] (ρ : J → R) (v : J)
    (ops : List (Gate R J)) :
    ordinary ρ ops = branch (ρ v) (ordinary (Function.update ρ v 0) ops)
      (ordinary (Function.update ρ v 1) ops) + generator (ρ v)*(convert ρ v ops).quot := by
  have ho : (convert ρ v ops).orig=ordinary ρ ops := by
    unfold convert ordinary
    apply runMap _ rfl
    intro r op
    cases op <;> simp [step] <;> split <;> rfl
  have hl : (convert ρ v ops).lo=ordinary (Function.update ρ v 0) ops := by
    unfold convert ordinary
    apply runMap _ rfl
    intro r op
    cases op <;> simp [step,Function.update_apply] <;> split <;> rfl
  have hh : (convert ρ v ops).hi=ordinary (Function.update ρ v 1) ops := by
    unfold convert ordinary
    apply runMap _ rfl
    intro r op
    cases op <;> simp [step,Function.update_apply] <;> split <;> rfl
  have he := goodRun ρ v ops [] (fun _ => by
    change (0:R)=branch (ρ v) 0 0 + generator (ρ v)*0
    simp [branch])
  change Correct (ρ v) (convert ρ v ops) at he
  simpa only [Correct,ho,hl,hh] using he

private theorem certBranch {R J : Type*} [CommRing R] [DecidableEq J] (ρ a b : J → R)
    (q : R) (v : J) (vs : List J) (hv : v∉vs) :
    branch (ρ v) (certificate (Function.update ρ v 0) a vs) (certificate (Function.update ρ v 1) b vs) =
      certificate ρ (fun j => if j=v then q else branch (ρ v) (a j) (b j)) vs := by
  induction vs with
  | nil => simp [certificate,branch]
  | cons j js ih =>
    have hj : j≠v := by intro e; exact hv (by simp [e])
    have hs : v∉js := fun he => hv (List.mem_cons_of_mem _ he)
    simp only [certificate,Function.update_of_ne hj,if_neg hj]
    rw [←ih hs]
    simp only [branch]
    ring

private theorem correct {R J : Type*} [CommRing R] [DecidableEq J] (ops : List (Gate R J))
    (vs : List J) (hv : vs.Nodup) (ρ : J → R) :
    ordinary ρ ops = (normalize ops vs ρ).1 + certificate ρ (normalize ops vs ρ).2 vs := by
  induction vs generalizing ρ with
  | nil => simp [normalize,certificate]
  | cons v vs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hv
    let l := normalize ops vs (Function.update ρ v 0)
    let h := normalize ops vs (Function.update ρ v 1)
    let q := (convert ρ v ops).quot
    let c0 := certificate (Function.update ρ v 0) l.2 vs
    let c1 := certificate (Function.update ρ v 1) h.2 vs
    calc
      ordinary ρ ops = branch (ρ v) (l.1+c0) (h.1+c1)+generator (ρ v)*q := by
        rw [splitValue ρ v ops, ih hd, ih hd]
      _ = branch (ρ v) l.1 h.1 + (generator (ρ v)*q + branch (ρ v) c0 c1) := by
        simp only [branch]; ring
      _ = _ := by
        change _ = branch (ρ v) l.1 h.1 +
          (generator (ρ v)*(if v=v then q else branch (ρ v) (l.2 v) (h.2 v)) +
            certificate ρ (fun j => if j=v then q else branch (ρ v) (l.2 j) (h.2 j)) vs)
        rw [if_pos rfl,←certBranch ρ l.2 h.2 q v vs hn]

private theorem costBound (s h : ℕ) : cost s h ≤ (15*(s+1)+8)*2^h := by
  have aux (t : ℕ) : cost s t+4*t+14*(s+1)+8≤(15*(s+1)+8)*2^t := by
    induction t with
    | zero => simp [cost]; omega
    | succ t ih =>
      simp only [cost,pow_succ]
      calc
        _ = 2*(cost s t+4*t+14*(s+1)+8) := by omega
        _ ≤ 2*((15*(s+1)+8)*2^t) := Nat.mul_le_mul_left 2 ih
        _ = _ := by ring
  exact (by omega : cost s h≤cost s h+4*h+14*(s+1)+8).trans (aux h)

end SharedBooleanDivision

open SharedBooleanDivision

theorem solution {R J : Type*} [CommRing R] [DecidableEq J] (ops : List (Gate R J))
    (vs : List J) (hv : vs.Nodup) (ρ : J → R) :
    ordinary ρ ops = (normalize ops vs ρ).1 + certificate ρ (normalize ops vs ρ).2 vs ∧
    cost ops.length vs.length ≤ (15*(ops.length+1)+8)*2^vs.length := by
  exact ⟨correct ops vs hv ρ,costBound _ _⟩
