-- Prove2me | solution 1 for DynApproxIdx.Main.RangeTree.RAM.read_point_arrays
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:48:00.422774+00:00
-- url     : https://prove2.me/submissions/f6b3d4b4-dcb8-4c14-a63f-b9bd70b6ac2c

import Definitions.hex_8a.hex_77.Def_DynApproxIdx_Main_RangeTreeProgram

namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

theorem cap_ge (σ : ℕ) : 128 < cap σ := by
  have := Nat.pow_le_pow_left (show 3 ≤ σ+3 by omega) 8
  norm_num at this
  exact lt_of_lt_of_le (by decide : 128 < 6561) this


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM

theorem while_bounded {R : ℕ} {a b : Expr} {body : Cmd}
    (I : NatState → Prop) (potential : NatState → ℕ)
    (test : ∀ s, I s → a.small R s.mem ∧ b.small R s.mem)
    (exitCost : ∀ s, I s → 0 < potential s)
    (advance : ∀ s, I s → a.eval s.mem < b.eval s.mem →
      ∃ n t, BEval R body s n t ∧ I t ∧ 1+n+potential t ≤ potential s)
    (s : NatState) (inv : I s) :
    BRun R (.whileLt a b body) s (potential s) (fun t => I t ∧ b.eval t.mem ≤ a.eval t.mem) := by
  by_cases lt : a.eval s.mem < b.eval s.mem
  · obtain ⟨n,t,he,ht,hp⟩ := advance s inv lt
    obtain ⟨k,q,hq,hk,post⟩ := while_bounded I potential test exitCost advance t ht
    exact ⟨1+n+k,q,.more (test s inv) lt he hq,by omega,post⟩
  · exact ⟨1,s,.stop (test s inv) (by omega), exitCost s inv,inv,by omega⟩
termination_by potential s
decreasing_by omega

@[simp] theorem eval_address (m : ℕ → ℕ) (f l b s : Expr) :
    (address f l b s).eval m = addr (f.eval m) (l.eval m) (b.eval m) (s.eval m) := rfl
@[simp] theorem eval_table (m : ℕ → ℕ) (f l b s : Expr) :
    (table f l b s).eval m = m (addr (f.eval m) (l.eval m) (b.eval m) (s.eval m)) := rfl
@[simp] theorem addr_external (f l b s : ℕ) : Outside 64 (addr f l b s) := Or.inr (by simp [addr])
@[simp] theorem small_address (R : ℕ) (m) (f l b s : Expr) :
    (address f l b s).small R m ↔
      128 < R ∧ f.small R m ∧ l.small R m ∧ b.small R m ∧ s.small R m := Iff.rfl
@[simp] theorem small_table (R : ℕ) (m) (f l b s : Expr) :
    (table f l b s).small R m ↔
      (address f l b s).small R m ∧ m (addr (f.eval m) (l.eval m) (b.eval m) (s.eval m)) < R := by
  simp only [table, Expr.small, eval_address, addr_external, true_and]

@[simp] theorem natPut_here (s : NatState) (i x : ℕ) : (s.put i x).mem i = x := by simp [NatState.put]
theorem natPut_other (s : NatState) (j i x : ℕ) (h : i ≠ j) : (s.put j x).mem i = s.mem i := by
  simp [NatState.put,Function.update_of_ne h]

/-- Counted loops test before the first and after the last iteration.
The body preserves the counter and provides the invariant for its successor. -/
theorem forUp_bounded {R r N C} {lo hi : Expr} {body : Cmd}
    (I : ℕ → NatState → Prop) (s : NatState)
    (localReg : r < 64) (endSmall : N < R) (loSmall : lo.small R s.mem)
    (bounded : ∀ i st, I i st → i ≤ N ∧ st.mem r = i ∧ hi.eval st.mem = N ∧ hi.small R st.mem)
    (start : I (lo.eval s.mem) (s.put r (lo.eval s.mem)))
    (advance : ∀ i st, I i st → i < N → ∃ n u, BEval R body st n u ∧ n ≤ C ∧
      u.mem r = i ∧ I (i+1) (u.put r (i+1))) :
    BRun R (forUp r lo hi body) s (2+(N-lo.eval s.mem)*(C+2)) (I N) := by
  let J := fun st => I (st.mem r) st
  let potential := fun st : NatState => 1+(N-st.mem r)*(C+2)
  have stJ : J (s.put r (lo.eval s.mem)) := by simpa [J] using start
  have work := while_bounded (R := R) (a := Expr.reg r) (b := hi) (body := .seq body (incr r))
    J potential (fun st hj => by
      obtain ⟨hle,_,_,small⟩ := bounded _ _ hj
      exact ⟨⟨Or.inl localReg, hle.trans_lt endSmall⟩,small⟩)
    (fun st _ => by dsimp [potential]; omega) (fun st hj lt => by
      let i := st.mem r
      obtain ⟨_,_,eq,_⟩ := bounded _ _ hj
      have inside : i < N := by simpa [i,Expr.eval,eq] using lt
      obtain ⟨n,u,he,hn,hu,hnew⟩ := advance i st hj inside
      have inc : BEval R (incr r) u 1 (u.put r (i+1)) := by
        have hx : ((Expr.reg r)+1).small R u.mem := ⟨⟨Or.inl localReg,by omega⟩,by change 1<R; omega⟩
        simpa [incr, Expr.eval, Op.nat, hu] using (Executes.set (testOK := fun s a b => a.small R s.mem ∧ b.small R s.mem)
          (check := fun s e => e.small R s.mem) (readOK := fun x => x < R) (r := r) hx)
      refine ⟨n+1,_, .seq he inc, ?_, ?_⟩
      · simpa [J] using hnew
      · simp only [potential,natPut_here]
        change _ ≤ 1+(N-i)*(C+2)
        rw [show N-i = N-(i+1)+1 by omega,Nat.add_mul]
        omega) _ stJ
  obtain ⟨n,t,ht,hcost,j,done⟩ := work
  obtain ⟨le,_,eq,_⟩ := bounded _ _ j
  have endEq : t.mem r = N := by change _ ≤ t.mem r at done; omega
  refine ⟨1+n,t,.seq (.set loSmall) ht, ?_, endEq ▸ j⟩
  simp only [potential,natPut_here] at hcost
  omega

end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM

@[simp] theorem addr_eq {f l b s g k a j : ℕ} :
    addr f l b s = addr g k a j ↔ f = g ∧ l = k ∧ b = a ∧ s = j := by simp [addr,Nat.pair_eq_pair]

theorem addr_ge (f l b s : ℕ) : 128 ≤ addr f l b s := by simp [addr]

theorem cap_gt_sigma (σ : ℕ) : σ < cap σ := by
  have pos : 0 < σ+3 := by omega
  have le : σ+3 ≤ (σ+3)^8 := by simpa using Nat.pow_le_pow_right pos (by decide : 1 ≤ 8)
  exact lt_of_lt_of_le (by omega : σ < σ+3) le

theorem words_point_le {pts : Points} {σ} (hw : BoundedWords (pointWords pts) σ) :
    pts.length ≤ σ ∧ ∀ p ∈ pts, p.1 ≤ σ ∧ p.2.1 ≤ σ ∧ p.2.2 ≤ σ := by
  refine ⟨hw _ (by simp [pointWords]),?_⟩
  intro p hp
  have inside (x : ℕ) (hx : x ∈ [p.1,p.2.1,p.2.2]) : x ≤ σ :=
    hw x (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,hp,hx⟩))
  exact ⟨inside _ (by simp),inside _ (by simp),inside _ (by simp)⟩

/-- After consuming i triples the untouched suffix is still pending. -/
private def pop (s : NatState) (x : ℕ) (tail : List ℕ) : NatState := {s.put 6 x with input := tail}

private theorem writeInputField {R : ℕ} (s : NatState) (f src : ℕ) (base : 128 < R)
    (hf : f < R) (hs : src < 64) (hi : s.mem 5 < R) (hv : s.mem src < R) :
    BEval R (setTable (.lit f) 0 0 (.reg 5) (.reg src)) s 1 (s.put (addr f 0 0 (s.mem 5)) (s.mem src)) := by
  apply Executes.store
  · exact ⟨base,hf,by change 0<R; omega,by change 0<R; omega,Or.inl (by decide),hi⟩
  · exact addr_external .. 
  · exact ⟨Or.inl hs,hv⟩

private theorem input_point_run {pts : Points} {σ : ℕ} (hw : BoundedWords (pointWords pts) σ)
    (s : NatState) (i : ℕ) (inv : InputPrefix pts i s) (inside : i < pts.length) :
    ∃ t, BEval (cap σ) inputPoint s 6 t ∧ t.mem 5 = i ∧ InputPrefix pts (i+1) (t.put 5 (i+1)) := by
  obtain ⟨_,hn,hi,hinput,hout,prev⟩ := inv
  let p := pts[i]
  let rest := (pts.drop (i+1)).flatMap (fun p => [p.1,p.2.1,p.2.2])
  have pending : s.input = p.1 :: p.2.1 :: p.2.2 :: rest := by
    rw [hinput, List.drop_eq_getElem_cons inside]; rfl
  obtain ⟨hN, values⟩ := words_point_le hw
  obtain ⟨h₁,h₂,h₃⟩ := values p (List.getElem_mem inside)
  have capS := cap_gt_sigma σ; have capC := cap_ge σ
  let rx := pop s p.1 (p.2.1 :: p.2.2 :: rest)
  let wx := rx.put (addr 0 0 0 i) p.1
  let ry := pop wx p.2.1 (p.2.2 :: rest)
  let wy := ry.put (addr 1 0 0 i) p.2.1
  let rv := pop wy p.2.2 rest
  let finish := rv.put (addr 7 0 0 i) i
  have r₁ : BEval (cap σ) (.read 6) s 1 rx := .read pending (by omega)
  have r₂ : BEval (cap σ) (.read 6) wx 1 ry := .read rfl (by omega)
  have r₃ : BEval (cap σ) (.read 6) wy 1 rv := .read rfl (by omega)
  have n05 : 5 ≠ addr 0 0 0 i := by have := addr_ge 0 0 0 i; omega
  have n15 : 5 ≠ addr 1 0 0 i := by have := addr_ge 1 0 0 i; omega
  have nrx : rx.mem 5 = i := by simp [rx,pop,NatState.put,hi]
  have nry : ry.mem 5 = i := by simp [ry,pop,wx,NatState.put,Function.update_of_ne n05,nrx]
  have nrv : rv.mem 5 = i := by simp [rv,pop,wy,NatState.put,Function.update_of_ne n15,nry]
  have xval : rx.mem 6 = p.1 := by simp [rx,pop]
  have yval : ry.mem 6 = p.2.1 := by simp [ry,pop]
  have w₁ := writeInputField rx 0 6 capC (by omega) (by decide) (by omega) (by omega)
  have w₂ := writeInputField ry 1 6 capC (by omega) (by decide) (by omega) (by omega)
  have w₃ := writeInputField rv 7 5 capC (by omega) (by decide) (by omega) (by omega)
  rw [nrx,xval] at w₁
  rw [nry,yval] at w₂
  rw [nrv] at w₃
  have result : BEval (cap σ) inputPoint s 6 finish :=
    .seq r₁ (.seq w₁ (.seq r₂ (.seq w₂ (.seq r₃ (.seq w₃ (.skip _))))))
  have unmod (a : ℕ) (h6 : a ≠ 6) (h0 : a ≠ addr 0 0 0 i)
      (h1 : a ≠ addr 1 0 0 i) (h7 : a ≠ addr 7 0 0 i) : finish.mem a = s.mem a := by
    simp [finish,rv,wy,ry,wx,rx,pop,NatState.put,Function.update_of_ne,h0,h1,h7,h6]
  have unchanged (a : ℕ) (h : a < 6) : finish.mem a = s.mem a := by
    apply unmod <;> first | omega | (have := addr_ge 0 0 0 i; omega) |
      (have := addr_ge 1 0 0 i; omega) | (have := addr_ge 7 0 0 i; omega)
  refine ⟨finish,result,(unchanged 5 (by decide)).trans hi,by omega,?_,natPut_here ..,rfl,hout,?_⟩
  · simpa [NatState.put] using (unchanged 4 (by decide)).trans hn
  · intro j hj
    have away (f : ℕ) : addr f 0 0 j ≠ 5 := by have := addr_ge f 0 0 j; omega
    simp only [natPut_other _ _ _ _ (away _)]
    by_cases hj' : j = i
    · subst j
      have neq6 (f : ℕ) : addr f 0 0 i ≠ 6 := by have := addr_ge f 0 0 i; omega
      simp [finish,rv,wy,ry,wx,rx,pop,NatState.put,neq6,
        point,List.getElem?_eq_getElem inside,p]
    · have stay (f : ℕ) : finish.mem (addr f 0 0 j) = s.mem (addr f 0 0 j) := by
        apply unmod
        · have := addr_ge f 0 0 j; omega
        all_goals simp [addr_eq, hj']
      simpa only [stay] using prev j (by omega)

theorem input_arrays_correct (pts : Points) (σ : ℕ) (hw : BoundedWords (pointWords pts) σ) :
    BRun (cap σ) inputArrays (zeroInput pts) (3+8*pts.length) (InputPrefix pts pts.length) := by
  let n := pts.length
  let after := ({(zeroInput pts).put 4 n with input := pts.flatMap (fun p => [p.1,p.2.1,p.2.2])} : NatState)
  have small : n < cap σ := (words_point_le hw).1.trans_lt (cap_gt_sigma σ)
  have rd : BEval (cap σ) (.read 4) (zeroInput pts) 1 after := .read rfl small
  have core := forUp_bounded (r := 5) (N := n) (C := 6) (lo := 0) (hi := .reg 4) (body := inputPoint)
    (InputPrefix pts) after (by decide) small (by change 0 < cap σ; omega)
    (fun i s h => ⟨h.1,h.2.2.1,h.2.1,Or.inl (by decide),h.2.1 ▸ small⟩)
    (by simp [InputPrefix,Expr.eval,after,NatState.put,zeroInput,n])
    (fun i s h lt => by obtain ⟨t,he,ht,hI⟩ := input_point_run hw s i h lt; exact ⟨6,t,he,le_rfl,ht,hI⟩)
  obtain ⟨k,t,hk,hl,post⟩ := core
  exact ⟨1+k,t,.seq rd hk,by change k ≤ 2+(n-0)*(6+2) at hl; dsimp [n] at hl; omega,post⟩

end DynApproxIdx.Main.RangeTree.RAM

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM

theorem solution : ∀ (pts : Points) (σ : ℕ), BoundedWords (pointWords pts) σ →
    BRun (cap σ) inputArrays (zeroInput pts) (3+8*pts.length) (InputPrefix pts pts.length) := by
  exact input_arrays_correct
