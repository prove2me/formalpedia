-- Prove2me | solution 1 for DynApproxIdx.Main.local_window_handlers
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-15T23:01:50.463585+00:00
-- url     : https://prove2.me/submissions/5992270d-ad2b-430d-b404-4c2877454480
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b6.hex_10.Thm_DynApproxIdx_Main_small_threshold_window_handlers
import Theorems.hex_5f.hex_e8.Thm_DynApproxIdx_Main_native_read_raw_query_pattern
import Theorems.hex_78.hex_13.Thm_DynApproxIdx_Main_IndexGeometry_maxLen_le_three_scale
import Theorems.hex_55.hex_76.Thm_DynApproxIdx_Main_exact_raw_query_answers
import Theorems.hex_81.hex_eb.Thm_DynApproxIdx_Main_native_exact_raw_query_search
import Theorems.hex_7b.hex_fb.Thm_DynApproxIdx_Main_native_count_cells_by_frame
import Theorems.hex_01.hex_6e.Thm_DynApproxIdx_Main_native_fallback_fits_bounded
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main
open DynApproxIdx.Main.RangeTree.RAM hiding Op
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

namespace DynApproxIdx.Main.FlatIndex

open DynApproxIdx.Main.FixedScaleController (Initialized observe)
open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc overhead Result)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Image Stable Invariant)
open DynApproxIdx.Main.NativeFallbackQueryOperation (machineOf hardPc)
open DynApproxIdx.Main.NativeGoodPathSupport (combined)
open DynApproxIdx.Main.NativeGoodHandlerCoreWindow (AfterGate slotPc Reentry Step)


private theorem samePut (u : NatState) (p x : ℕ) : (u.put p x).mem p = x :=
  Function.update_self _ _ _
private theorem diffPut (u : NatState) (p x j : ℕ) (h : j ≠ p) :
    (u.put p x).mem j = u.mem j := Function.update_of_ne h _ _

private theorem rightRun (R p n : ℕ) (u : NatState) (hp : u.mem 45 = p) (hn : u.mem 5 = n)
    (hpn : p ≤ n) (hr : 200+n < R)
    (hsmall : ∀ i, p ≤ i → i < n → u.mem (160+i) < R) :
    ∃ v, BEval R right u (3*(n-p)+1) v ∧ v.input = u.input ∧ v.output = u.output ∧
      (∀ j, j ≠ 5 → (j ≤ 160+p ∨ 160+n < j) → v.mem j = u.mem j) ∧
      (∀ i, p ≤ i → i < n → v.mem (160+(i+1)) = u.mem (160+i)) := by
  induction n generalizing u with
  | zero =>
    refine ⟨u, ?_, rfl, rfl, fun _ _ _ => rfl, by intros; omega⟩
    simp only [Nat.zero_sub, Nat.mul_zero, Nat.zero_add]
    apply Executes.stop <;> simp [Expr.small, Expr.eval, Outside, hp, hn] <;> omega
  | succ n ih =>
    by_cases hn' : p = n+1
    · refine ⟨u, ?_, rfl, rfl, fun _ _ _ => rfl, by intros; omega⟩
      rw [hn', Nat.sub_self, Nat.mul_zero, Nat.zero_add]
      apply Executes.stop <;> simp [Expr.small, Expr.eval, Outside, hp, hn] <;> omega
    have low : p ≤ n := by omega
    let m := u.put (160+(n+1)) (u.mem (160+n))
    let t := m.put 5 n
    have frame (j : ℕ) (h5 : j ≠ 5) (ha : j ≠ 160+(n+1)) : t.mem j = u.mem j := by
      unfold t m
      rw [diffPut _ _ _ _ h5, diffPut _ _ _ _ ha]
    have bod : BEval R (.seq (.store (160 + reg 5) (.load (159 + reg 5)))
        (.set 5 (reg 5 - 1))) u (1+1) t := by
      apply Executes.seq (u := m)
      · have val := hsmall n low (by omega)
        have hx : 159 + (n+1) = 160+n := by omega
        have e₁ : (160 + reg 5 : Expr).eval u.mem = 160+(n+1) := by
          simp [Expr.eval, RangeTree.RAM.Op.nat, hn]
        have e₂ : (Expr.load (159 + reg 5)).eval u.mem = u.mem (160+n) := by
          simp [Expr.eval, RangeTree.RAM.Op.nat, hn, hx]
        unfold m
        rw [← e₁, ← e₂]
        apply Executes.store <;> simp [Expr.small, Expr.eval, RangeTree.RAM.Op.nat, Outside, hn, hx] <;> omega
      · have hm : m.mem 5 = n+1 := by unfold m; rw [diffPut _ _ _ _ (by omega), hn]
        have ev : (reg 5 - 1 : Expr).eval m.mem = n := by change m.mem 5 - 1 = n; omega
        unfold t
        exact ev ▸ (Executes.set (s := m) (r := 5) (e := reg 5 - 1)
          (check := fun s e => e.small R s.mem) (by change (Outside 64 5 ∧ m.mem 5 < R) ∧ 1 < R; unfold Outside; omega))
    obtain ⟨v,hv,inp,out,keep,move⟩ := ih t (by rw [frame 45 (by decide) (by omega), hp]) (samePut _ _ _)
      low (by omega) (by intro i hi hj; rw [frame _ (by omega) (by omega)]; exact hsmall _ hi (by omega))
    refine ⟨v, ?_, inp, out, ?_, ?_⟩
    · rw [show 3*(n+1-p)+1 = 1+(1+1)+(3*(n-p)+1) by omega]
      exact Executes.more (by simp [Expr.small, Outside, hp, hn]; omega)
        (by simp [Expr.eval, hp, hn]; omega) bod hv
    · intro j h5 hj
      rw [keep j h5 (by omega), frame j h5 (by omega)]
    · intro i hi hj
      by_cases last : i = n
      · subst i
        rw [keep _ (by omega) (by omega)]
        unfold t m
        rw [diffPut _ _ _ _ (by omega), samePut]
      · rw [move i hi (by omega), frame _ (by omega) (by omega)]

private theorem leftRun (R n p : ℕ) (u : NatState) (hp : u.mem 45 = p) (hn : u.mem 5 = n)
    (hpn : p < n) (hr : 200+n < R)
    (hsmall : ∀ i, p < i → i < n → u.mem (160+i) < R) :
    ∃ v, BEval R left u (3*(n-(p+1))+1) v ∧ v.input = u.input ∧ v.output = u.output ∧
      (∀ j, j ≠ 45 → (j < 160+p ∨ 160+(n-1) ≤ j) → v.mem j = u.mem j) ∧
      (∀ i, p ≤ i → i+1 < n → v.mem (160+i) = u.mem (160+(i+1))) := by
  by_cases last : n = p+1
  · refine ⟨u, ?_, rfl, rfl, fun _ _ _ => rfl, by intros; omega⟩
    rw [last, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
    apply Executes.stop
    · change ((Outside 64 45 ∧ u.mem 45 < R) ∧ 1 < R) ∧ Outside 64 5 ∧ u.mem 5 < R
      unfold Outside; omega
    · change u.mem 5 ≤ u.mem 45 + 1; omega
  have hp' : p+1 < n := by omega
  let m := u.put (160+p) (u.mem (160+(p+1)))
  let t := m.put 45 (p+1)
  have frame (j : ℕ) (h45 : j ≠ 45) (ha : j ≠ 160+p) : t.mem j = u.mem j := by
    unfold t m
    rw [diffPut _ _ _ _ h45, diffPut _ _ _ _ ha]
  have bod : BEval R (.seq (.store (160 + reg 45) (.load (161 + reg 45)))
      (.set 45 (reg 45 + 1))) u (1+1) t := by
    apply Executes.seq (u := m)
    · have val := hsmall (p+1) (by omega) hp'
      have hx : 161 + p = 160+(p+1) := by omega
      have e₁ : (160 + reg 45 : Expr).eval u.mem = 160+p := by change 160 + u.mem 45 = _; omega
      have e₂ : (Expr.load (161 + reg 45)).eval u.mem = u.mem (160+(p+1)) := by
        change u.mem (161 + u.mem 45) = _; rw [hp, hx]
      unfold m
      rw [← e₁, ← e₂]
      apply Executes.store
      · change 160 < R ∧ Outside 64 45 ∧ u.mem 45 < R; unfold Outside; omega
      · change Outside 64 (160 + u.mem 45); unfold Outside; omega
      · change (161 < R ∧ Outside 64 45 ∧ u.mem 45 < R) ∧ Outside 64 (161+u.mem 45) ∧ u.mem (161+u.mem 45) < R
        rw [hp,hx]; unfold Outside; omega
    · have hm : m.mem 45 = p := by unfold m; rw [diffPut _ _ _ _ (by omega), hp]
      have ev : (reg 45 + 1 : Expr).eval m.mem = p+1 := by change m.mem 45 + 1 = _; omega
      unfold t
      exact ev ▸ (Executes.set (s := m) (r := 45) (e := reg 45 + 1)
        (check := fun s e => e.small R s.mem)
        (by change (Outside 64 45 ∧ m.mem 45 < R) ∧ 1 < R; unfold Outside; omega))
  obtain ⟨v,hv,inp,out,keep,move⟩ := leftRun R n (p+1) t (samePut _ _ _)
    (by rw [frame 5 (by decide) (by omega), hn]) hp' hr
    (by intro i hi hj; rw [frame _ (by omega) (by omega)]; exact hsmall _ (by omega) hj)
  refine ⟨v, ?_, inp, out, ?_, ?_⟩
  · rw [show 3*(n-(p+1))+1 = 1+(1+1)+(3*(n-(p+1+1))+1) by omega]
    refine Executes.more ?_ ?_ bod hv
    · change ((Outside 64 45 ∧ u.mem 45 < R) ∧ 1 < R) ∧ Outside 64 5 ∧ u.mem 5 < R
      unfold Outside; omega
    · change u.mem 45 + 1 < u.mem 5; omega
  · intro j h45 hj
    rw [keep j h45 (by omega), frame j h45 (by omega)]
  · intro i hi hj
    by_cases first : i = p
    · subst i
      rw [keep _ (by omega) (by omega)]
      unfold t m
      rw [diffPut _ _ _ _ (by omega), samePut]
    · rw [move i (by omega) hj, frame _ (by omega) (by omega)]
termination_by n-p
decreasing_by omega

private theorem newWords (T : List ℕ) (p x : ℕ) (u v : ℕ → ℕ)
    (hu : wordsAt u 160 T) (hp : p ≤ T.length)
    (front : ∀ i, i < p → v (160+i) = u (160+i)) (atp : v (160+p) = x)
    (back : ∀ i, p ≤ i → i < T.length → v (160+(i+1)) = u (160+i)) :
    wordsAt v 160 (T.take p ++ x :: T.drop p) := by
  have ht : (T.take p).length = p := by simp [min_eq_left hp]
  intro i hi
  rw [getElem!_pos (T.take p ++ x :: T.drop p) i hi]
  by_cases lt : i < p
  · rw [List.getElem_append_left (by omega), List.getElem_take, front i lt, hu i (by omega),
        getElem!_pos T i (by omega)]
  rw [List.getElem_append_right (by omega)]
  rcases Nat.exists_eq_add_of_le (show p ≤ i by omega) with ⟨j,rfl⟩
  cases j with
  | zero => simpa [ht] using atp
  | succ j =>
    have bound : p+j < T.length := by
      simp only [List.length_append, List.length_cons,List.length_drop,ht] at hi
      omega
    simp only [ht, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_drop]
    change v (160 + (p + j + 1)) = T[p+j]
    rw [back (p+j) (by omega) bound, hu _ bound, getElem!_pos T (p+j) bound]

private theorem lessWords (T : List ℕ) (p : ℕ) (u v : ℕ → ℕ)
    (hu : wordsAt u 160 T) (hp : p < T.length)
    (front : ∀ i, i < p → v (160+i) = u (160+i))
    (back : ∀ i, p ≤ i → i+1 < T.length → v (160+i) = u (160+(i+1))) :
    wordsAt v 160 (T.eraseIdx p) := by
  intro i hi
  have hi' := hi
  rw [List.length_eraseIdx_of_lt hp] at hi'
  rw [getElem!_pos (T.eraseIdx p) i hi, List.getElem_eraseIdx hi]
  split
  · rw [front i (by omega),hu i (by omega), getElem!_pos T i (by omega)]
  · rw [back i (by omega) (by omega),hu (i+1) (by omega), getElem!_pos T (i+1) (by omega)]

theorem editCorrect : EditSpec := by
  refine ⟨?_,?_⟩
  · simp [Cmd.room,Expr.need, editCmd, insertCmd,eraseCmd,right,left]
    decide
  intro R p T u o hr hu hsmall h131 h5 h45 hop
  have sm (i) (hi : i < T.length) : u.mem (160+i) < R := by
    rw [hu i hi, getElem!_pos T i hi]
    exact hsmall _ (List.getElem_mem hi)
  rcases hop with ⟨x,rfl,h4,h46,hx,hp⟩ | ⟨rfl,h4,hp⟩
  · obtain ⟨a,ha,ai,ao,af,ab⟩ :=
      rightRun R p T.length u h45 h5 hp hr (fun i _ h => sm i h)
    have a45 := (af 45 (by decide) (by omega)).trans h45
    have a46 := (af 46 (by decide) (by omega)).trans h46
    let b := a.put (160+p) x
    have ba : BEval R (.store (160 + reg 45) (reg 46)) a 1 b := by
      have e₁ : (160 + reg 45 : Expr).eval a.mem = 160+p := by
        change 160+a.mem 45 = _; omega
      have e₂ : (reg 46).eval a.mem = x := a46
      unfold b
      rw [← e₁, ← e₂]
      apply Executes.store <;> simp [Expr.small,Expr.eval,Outside,RangeTree.RAM.Op.nat,a45,a46] <;> omega
    have b131 : b.mem 131 = T.length := by
      unfold b
      rw [diffPut _ _ _ _ (by omega),af 131 (by decide) (by omega),h131]
    let v := b.put 131 (T.length + 1)
    have vb : BEval R (.store 131 (.load 131 + 1)) b 1 v := by
      have e : (Expr.load 131 + 1 : Expr).eval b.mem = T.length+1 := by
        change b.mem 131 + 1 = _; omega
      unfold v
      rw [← e]
      apply Executes.store <;> simp [Expr.small,Expr.eval,Outside,b131] <;> omega
    have va (j : ℕ) (h : j ≠ 131) (g : j ≠ 160+p) : v.mem j = a.mem j := by
      unfold v b
      rw [diffPut _ _ _ _ h, diffPut _ _ _ _ g]
    refine ⟨1 + ((3*(T.length-p)+1)+(1+1)),v,by omega,?_,ai,ao,?_,?_,?_⟩
    · refine Executes.yes ?_ ?_ (.seq ha (.seq ba vb))
      · simp [Expr.small,Outside,h4]; omega
      · change u.mem 4 < 1; omega
    · unfold v
      rw [samePut]
      simp [Op.apply, min_eq_left hp]; omega
    · apply newWords T p x u.mem v.mem hu hp
      · intro i hi
        rw [va _ (by omega) (by omega),af _ (by omega) (by omega)]
      · unfold v b
        rw [diffPut _ _ _ _ (by omega),samePut]
      · intro i h hi
        rw [va _ (by omega) (by omega),ab i h hi]
    · intro j hj g h
      rw [va _ g (by omega),af _ (by omega) (by omega)]
  · obtain ⟨a,ha,ai,ao,af,ab⟩ :=
      leftRun R T.length p u h45 h5 hp hr (fun i _ h => sm i h)
    have a131 := (af 131 (by decide) (by omega)).trans h131
    let v := a.put 131 (T.length-1)
    have va : BEval R (.store 131 (.load 131 - 1)) a 1 v := by
      have e : (Expr.load 131 - 1 : Expr).eval a.mem = T.length-1 := by
        change a.mem 131 - 1 = _; omega
      unfold v
      rw [← e]
      apply Executes.store
      · change 131 < R; omega
      · exact Or.inr (show 128 ≤ 131 by decide)
      · change (131 < R ∧ Outside 64 131 ∧ a.mem 131 < R) ∧ 1 < R
        unfold Outside; omega
    refine ⟨1 + ((3*(T.length-(p+1))+1)+1),v,by omega,?_,ai,ao,?_,?_,?_⟩
    · refine Executes.no ?_ ?_ (.seq ha va)
      · simp [Expr.small,Outside,h4]; omega
      · change 1 ≤ u.mem 4; omega
    · unfold v
      rw [samePut,Op.apply,List.length_eraseIdx_of_lt hp]
    · apply lessWords T p u.mem v.mem hu hp
      · intro i hi
        unfold v
        rw [diffPut _ _ _ _ (by omega),af _ (by omega) (by omega)]
      · intro i h hi
        unfold v
        rw [diffPut _ _ _ _ (by omega),ab i h hi]
    · intro j hj g h
      unfold v
      rw [diffPut _ _ _ _ g,af _ (by omega) (by omega)]

private theorem assign {R : ℕ} {s : NatState} {j x : ℕ} {e : Expr}
    (val : e.eval s.mem = x) (ok : e.small R s.mem) :
    BEval R (.set j e) s 1 (s.put j x) := by
  subst x
  exact Executes.set ok

private theorem runSetup (R m n k : ℕ) (κ : QKind) (u : NatState)
    (hr : 200+n+m < R) (hk : k < R) (h0 : u.mem 0 = m) (h4 : u.mem 4 = 2+κ.code)
    (h5 : u.mem 5 = n) (h6 : u.mem 6 = k) (h16 : u.mem 16 = 160+n) :
    ∃ v, BEval R setup u 7 v ∧ v.input = u.input ∧ v.output = u.output ∧
      (∀ j, 128 ≤ j → v.mem j = u.mem j) ∧ v.mem 16 = 160+n ∧ v.mem 17 = 160 ∧
      v.mem 31 = (if ShortWindow.canEdit κ then 1 else 0) ∧ v.mem 37 = 160+n+m ∧
      NativeRawSearch.Args v k m n (reportingKind κ) := by
  let a := u.put 17 160
  let b := a.put 31 ((2+κ.code)/4)
  let c := b.put 37 (160+n+m)
  let d := c.put 1 m
  let f := d.put 2 n
  let g := f.put 0 k
  let v := g.put 4 ((2+κ.code)%2)
  have hc : κ.code ≤ 3 := by cases κ <;> decide
  have a4 : a.mem 4 = 2+κ.code := by unfold a; rw [diffPut _ _ _ _ (by decide),h4]
  have b16 : b.mem 16 = 160+n := by simp [b,a,NatState.put,h16]
  have b0 : b.mem 0 = m := by simp [b,a,NatState.put,h0]
  have c0 : c.mem 0 = m := by simp [c,NatState.put,b0]
  have d5 : d.mem 5 = n := by simp [d,c,b,a,NatState.put,h5]
  have f6 : f.mem 6 = k := by simp [f,d,c,b,a,NatState.put,h6]
  have g4 : g.mem 4 = 2+κ.code := by simp [g,f,d,c,b,NatState.put,a4]
  refine ⟨v,?_,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · refine Executes.seq (u:=a) (m:=1) (n:=6) (assign rfl ?_) ?_
    · change 160 < R; omega
    refine Executes.seq (u:=b) (m:=1) (n:=5) (assign ?_ ?_) ?_
    · change a.mem 4 / 4 = _; rw [a4]
    · change (Outside 64 4 ∧ a.mem 4 < R) ∧ 4 < R; unfold Outside; omega
    refine Executes.seq (u:=c) (m:=1) (n:=4) (assign ?_ ?_) ?_
    · change b.mem 16 + b.mem 0 = _; rw [b16,b0]
    · change (Outside 64 16 ∧ b.mem 16 < R) ∧ Outside 64 0 ∧ b.mem 0 < R
      unfold Outside; omega
    refine Executes.seq (u:=d) (m:=1) (n:=3) (assign c0 ?_) ?_
    · change Outside 64 0 ∧ c.mem 0 < R; unfold Outside; omega
    refine Executes.seq (u:=f) (m:=1) (n:=2) (assign d5 ?_) ?_
    · change Outside 64 5 ∧ d.mem 5 < R; unfold Outside; omega
    refine Executes.seq (u:=g) (m:=1) (n:=1) (assign f6 ?_) (assign ?_ ?_)
    · change Outside 64 6 ∧ f.mem 6 < R; unfold Outside; omega
    · change g.mem 4 % 2 = _; rw [g4]
    · change (Outside 64 4 ∧ g.mem 4 < R) ∧ 2 < R; unfold Outside; omega
  · intro j hj
    unfold v g f d c b a
    repeat rw [diffPut _ _ _ _ (by omega)]
  · simp [v,g,f,d,c,NatState.put,b16]
  · simp [v,g,f,d,c,b,a,NatState.put]
  · simp [v,g,f,d,c,b,NatState.put]
    cases κ <;> rfl
  · simp [v,g,f,d,c,NatState.put]
  · constructor <;> simp [v,g,f,d,NatState.put]
    cases κ <;> rfl

theorem queryCorrect : QuerySpec := by
  refine ⟨?_,?_⟩
  · refine ⟨?_,native_read_raw_query_pattern.2,?_,native_exact_raw_query_search.1.2⟩
    all_goals simp [Cmd.room,Expr.need,stage,setup]
    all_goals decide
  intro R k P T κ u hr hk hpaths hP hT hu h0 h4 h5 h6 hin
  let a := u.put 16 (160+T.length)
  have st : BEval R stage u 1 a := by
    refine assign ?_ ?_
    · change 160+u.mem 5 = _; rw [h5]
    · change 160 < R ∧ Outside 64 5 ∧ u.mem 5 < R; unfold Outside; omega
  obtain ⟨b,hb,pat,_,bi,bo,bf⟩ :=
    native_read_raw_query_pattern.1 R (160+T.length) P [] a (by omega) (by omega)
      (samePut _ _ _) (by unfold a; rw [diffPut _ _ _ _ (by decide),h0])
      (by change u.input = _; rw [hin,List.append_nil]) hP
  have bu (j : ℕ) (h : j ≠ 16) (g : NativeRawPatternInput.preserves (160+T.length) P.length j) :
      b.mem j = u.mem j := by rw [bf j g]; exact diffPut _ _ _ _ h
  obtain ⟨c,hc,ci,co,cf,c16,c17,c31,c37,args⟩ := runSetup R P.length T.length k κ b hr hk
    ((bu 0 (by decide) (by unfold NativeRawPatternInput.preserves; omega)).trans h0)
    ((bu 4 (by decide) (by unfold NativeRawPatternInput.preserves; omega)).trans h4)
    ((bu 5 (by decide) (by unfold NativeRawPatternInput.preserves; omega)).trans h5)
    ((bu 6 (by decide) (by unfold NativeRawPatternInput.preserves; omega)).trans h6)
    ((bf 16 (by unfold NativeRawPatternInput.preserves; omega)).trans (samePut _ _ _))
  have ready : NativeRawApproximateStart.Ready R (160+T.length+P.length) (160+T.length) 160
      P T (ShortWindow.canEdit κ) c := by
    refine ⟨⟨c16,c17,c31,by omega,by omega,le_rfl,by omega,hP,hT,?_,?_⟩,c37⟩
    · intro i hi
      rw [cf _ (by omega),pat _ hi]
    · intro i hi
      rw [cf _ (by omega),bu _ (by omega) (by unfold NativeRawPatternInput.preserves; omega),hu _ hi]
  obtain ⟨t,v,ht,run,vi,vo,vf,_⟩ := native_exact_raw_query_search.1.1 R
    (160+T.length+P.length) (160+T.length) 160 k P T κ c (by omega) (by omega) hk hpaths ready args
  refine ⟨1 + ((4*P.length+2)+(7+t)),v,_,by omega,
    .seq st (.seq hb (.seq hc run)),vi.trans (ci.trans bi),?_,exact_raw_query_answers.2 k P T κ,?_⟩
  · rw [vo,co,bo]; rfl
  · intro j hj g
    have ns : j ∉ NativeRawSearch.scratch := by
      simp [NativeRawSearch.scratch,NativeRawApproximatePath.scratch]; omega
    rw [vf j ns (by omega),cf j hj,bu j (by omega) (by unfold NativeRawPatternInput.preserves; omega)]

section Layout

private theorem codeLength (x : Block) (pc : ℕ) : (x.code pc).length = x.size := by
  induction x generalizing pc <;>
    simp_all only [Block.code, Block.size, List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem splitCode {R a b : Program} {pc : ℕ} (h : At R pc (a ++ b)) :
    At R pc a ∧ At R (pc + a.length) b := by
  constructor
  · intro i hi
    exact (h i (by rw [List.length_append]; omega)).trans (List.getElem?_append_left hi)
  · intro i hi
    rw [Nat.add_assoc, h (a.length + i) (by rw [List.length_append]; omega),
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem atHead {R : Program} {pc : ℕ} {op : Instr}
    (h : At R pc [op]) : R[pc]? = some op :=
  h 0 (Nat.zero_lt_succ 0)

open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc commitPc frontPc machine routine decode increment)
open DynApproxIdx.Main.NativeFallbackQueryOperation (machineOf hardPc)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeInstallUpdateHandlers (updates goodEntry)
open DynApproxIdx.Main.NativeFallbackGate (accepted)
open DynApproxIdx.Main.NativeGoodHandlerCoreWindow (slotPc)

private theorem dispatchLayout (l p : ℕ) (u q : ℕ → Program) :
    let entry := startPc l p
    let edit := endPc entry
    let ask := edit + (u edit).length
    let R := machine l p u q
    R[entry]? = some (.read 0) ∧ At R edit (u edit) ∧ At R ask (q ask) := by
  let entry := startPc l p
  let edit := endPc entry
  let ask := edit + (u edit).length
  let init := (FixedScaleController.initProgram l p).emit
  let pre := init.code 0 ++ routine entry edit ask
  have hlen : pre.length = edit := by
    have front : (directQueryFront (frontPc entry) ask).length = 34 := rfl
    simp only [pre, routine, List.length_append, List.length_cons, List.length_nil,
      codeLength, front]
    change entry + _ = endPc entry
    simp only [endPc, commitPc, frontPc]
    omega
  have hall : At (machine l p u q) 0 (pre ++ u edit ++ q ask) := by
    intro i _
    rw [Nat.zero_add]
    rfl
  obtain ⟨hl, hq⟩ := splitCode hall
  obtain ⟨hp, hu⟩ := splitCode hl
  rw [Nat.zero_add, hlen] at hu
  rw [Nat.zero_add, List.length_append, hlen] at hq
  refine ⟨?_, hu, hq⟩
  have hr := (splitCode hp).2
  rw [Nat.zero_add, codeLength] at hr
  have hd := (splitCode (splitCode (splitCode (splitCode hr).1).1).1).1
  simp only [decode, Cmd.emit, Block.code, Prim.instr] at hd
  exact atHead (splitCode hd).1

private theorem gateLayout {R good tail : Program} {pc reject : ℕ}
    (h : At R pc (NativeFallbackGate.code flagCell pc reject ++ good ++ tail)) :
    At R (accepted flagCell pc) good := by
  have ha := (splitCode (splitCode h).1).2
  rw [NativeFallbackGate.code, List.length_append, codeLength, ← Nat.add_assoc] at ha
  exact ha

private theorem slotLayout (l p : ℕ) (ed qu : ℕ → Program) :
    let entry := startPc l p
    let edit := goodEntry (endPc entry)
    let ask := accepted flagCell (hardPc l p ed)
    let R := machineOf l p ed qu
    R[entry]? = some (.read 0) ∧ At R edit (ed edit) ∧ At R ask (qu ask) := by
  obtain ⟨hr, hu, hq⟩ := dispatchLayout l p
    (updates (commitPc (startPc l p)) ed)
    (fun hard => NativeFixedScaleResidualHandler.handler NativeFallbackEditFrame.base hard
      (commitPc (startPc l p)) qu)
  exact ⟨hr, gateLayout hu, gateLayout (splitCode hq).1⟩

private theorem wrapLayout {R : Program} {b : Bool} {entry pc : ℕ} {small : ℕ → Program}
    (h : At R pc (wrap b entry small pc)) :
    At R pc (guardCode (nextPc b entry pc)) ∧
    At R (pc+5) ((body b).emit.code (pc+5)) ∧
    R[pc+5+(body b).emit.size]? = some (.jmp entry) := by
  obtain ⟨hg, hb⟩ := splitCode (splitCode h).1
  obtain ⟨hc, hj⟩ := splitCode hb
  rw [codeLength] at hj
  exact ⟨hg, hc, atHead hj⟩

/-- The selected slot contains the guard, executable body and return jump at their
compiled addresses. The return target blocks on the first read of the next operation. -/
theorem layout (l p : ℕ) (u q : ℕ → Program) (o : Op) :
    let entry := startPc l p
    let ed := wrap false entry u
    let qu := wrap true entry q
    let R := machineOf l p ed qu
    let pc := slotPc l p ed o
    let skip := nextPc (isQuery o) entry pc
    R[entry]? = some (.read 0) ∧ At R pc (guardCode skip) ∧
    At R (pc+5) ((body (isQuery o)).emit.code (pc+5)) ∧
    R[pc+5+(body (isQuery o)).emit.size]? = some (.jmp entry) := by
  obtain ⟨hr, hu, hq⟩ := slotLayout l p
    (wrap false (startPc l p) u) (wrap true (startPc l p) q)
  refine ⟨hr, ?_⟩
  cases o with
  | ins _ _ | del _ => exact wrapLayout hu
  | qry _ _ => exact wrapLayout hq

end Layout

section Link

/-- Running the compiled block and its return jump reaches the next blocking read.
The jump adds one step and leaves all cells unchanged. -/
theorem blockRun {w : ℕ} (R : Program) (η : ℕ → BitVec w) (z : Config w)
    (cmd : Cmd) (pc entry sc n : ℕ) (v : NatState) (room : cmd.room)
    (wide : 8*(cmd.degree+1)*Nat.clog 2 (sc+3) ≤ w)
    (eval : BEval (cap sc) cmd (FixedScaleController.observe z) n v)
    (empty : v.input = []) (hz : z.pc = pc) (hread : R[entry]? = some (.read 0))
    (hcode : At R pc (cmd.emit.code pc)) (hjump : R[pc+cmd.emit.size]? = some (.jmp entry)) :
    ∃ t, t ≤ (cmd.emit.size+2)*n + 1 ∧
      (∀ j < t, ¬IsCompleted R (run R η z j)) ∧
      (∀ j ≤ t, usedCells (run R η z j) ≤ usedCells z + (j : ℕ∞)) ∧
      IsCompleted R (run R η z t) ∧ (run R η z t).pc = entry ∧
      Matches v (view (run R η z t)) := by
  obtain ⟨k, hk, hpc, hv, hbefore, hspace⟩ :=
    native_command_link cmd room sc w wide _ v n eval R η pc z hz hcode
      ⟨fun _ _ => rfl, rfl, rfl⟩
  have hj : R[(run R η z k).pc]? = some (.jmp entry) := hpc.symm ▸ hjump
  have hret : run R η z (k+1) = { run R η z k with pc := entry } := by
    have hs : run R η z (k+1) = step R η (run R η z k) :=
      Function.iterate_succ_apply' _ _ _
    rw [hs, step, hj]
  refine ⟨k+1, Nat.succ_le_succ hk, ?_, ?_, ?_⟩
  · intro j hjk
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk) with rfl | hlt
    · rintro ⟨⟨a, ha⟩, _⟩
      rw [hj] at ha
      cases ha
    · exact (hbefore j hlt).2.2
  · intro j hjk
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · rw [hret]
      exact (hspace k le_rfl).2.trans (add_le_add_right
        (ENat.natCast_le_natCast.mpr (Nat.le_succ k)) _)
    · exact (hspace j (Nat.lt_succ_iff.mp hlt)).2
  · rw [hret]
    exact ⟨⟨⟨0, hread⟩, hv.input.trans empty⟩, rfl, hv⟩

end Link

/-- The scan uses at most a constant times `s³ 3ᵏ` commands, including
the pattern read, the update allowance and the final instructions. -/
theorem scan_bound {k s m n : ℕ} (κ : QKind)
    (hks : 2^k ≤ s) (hn : n ≤ 4*s) (hm : m ≤ 4*s) :
    NativeRawSearch.work m n k κ + 4*m + 10 + 3*n + 5 ≤ 455 * (s^3 * 3^k) := by
  have hk : k+1 ≤ s := Nat.lt_two_pow_self.trans_le hks
  have hs : 1 ≤ s := by omega
  have hs2 : s ≤ s^2 := Nat.le_pow (by decide)
  have ht : 1 ≤ 3^k := Nat.one_le_pow _ _ (by decide)
  have hu : s ≤ s^2 * 3^k := hs2.trans (Nat.le_mul_of_pos_right _ ht)
  have hw : s ≤ s^3 * 3^k :=
    (Nat.le_pow (by decide : 0 < 3)).trans (Nat.le_mul_of_pos_right _ ht)
  have hp : NativeRawApproximatePath.work m k + 10 ≤ 49 * s^2 := by
    have ha := Nat.mul_le_mul (show 4*m+21 ≤ 37*s by omega) hk
    rw [mul_assoc, ← sq] at ha
    unfold NativeRawApproximatePath.work
    omega
  have hpaths : NativeApproximatePath.paths (ShortWindow.canEdit κ) k ≤ 3^k := by
    unfold NativeApproximatePath.paths
    split
    · exact le_rfl
    · exact ht
  have hstart : NativeRawApproximateStart.work m k (ShortWindow.canEdit κ) + 14 ≤
      82 * (s^2 * 3^k) := by
    have ha := Nat.mul_le_mul hp hpaths
    rw [mul_assoc] at ha
    unfold NativeRawApproximateStart.work
    omega
  have ha := Nat.mul_le_mul hstart (show n+1 ≤ 5*s by omega)
  rw [show 82 * (s^2 * 3^k) * (5*s) = 410 * (s^3 * 3^k) by ring] at ha
  unfold NativeRawSearch.work
  omega

/-- Controller and dispatch costs have coefficients independent of the scale. -/
theorem total_bound (l D : ℕ) {k s m n : ℕ} (κ : QKind)
    (hks : 2^k ≤ s) (hn : n ≤ 4*s) (hm : m ≤ 4*s) :
    let U := 200+8*s+5*FixedScaleController.levels l s
    let B := NativeRawSearch.work m n k κ + 4*m + 10 + 3*n + 5
    U + D * B + 6 + FixedScaleDispatch.overhead ≤
      (214 + 30*(l+16) + 455*D + FixedScaleDispatch.overhead) * (s^3 * 3^k) := by
  let w := s^3 * 3^k
  have hs : 1 ≤ s := (Nat.one_le_pow _ 2 (by decide)).trans hks
  have hw : s ≤ w :=
    (Nat.le_pow (by decide : 0 < 3)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have ht := hs.trans hw
  have hlog : Nat.clog 2 s ≤ w :=
    (Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)).trans hw
  have hlevels : 5 * FixedScaleController.levels l s ≤ 30*(l+16) * w := by
    unfold FixedScaleController.levels FixedScaleController.rounds
    rw [mul_assoc]
    have ha := Nat.mul_le_mul_left (l+16) hlog
    omega
  have hscan := Nat.mul_le_mul_left D (scan_bound κ hks hn hm)
  rw [← mul_assoc D 455, mul_comm D 455] at hscan
  have hdisp := Nat.le_mul_of_pos_right FixedScaleDispatch.overhead ht
  dsimp only [w] at hlevels hdisp
  dsimp only
  rw [add_mul, add_mul, add_mul]
  omega

theorem logb_bound {k s : ℕ} (hks : 2^k ≤ s) : (k : ℝ) ≤ Real.logb 2 s := by
  have hh : (2:ℝ)^k ≤ s := by exact_mod_cast hks
  have ht := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hh
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at ht

/-- For the short-scale branch the cubic scan fits in the exponential
factor, while the logarithmic power covers the factorial. -/
theorem absorb_scan {k s : ℕ} {c : ℝ} (hc : 192 ≤ c)
    (hks : 2^k ≤ s) (hsk : s ≤ 4^k) :
    ((s^3 * 3^k : ℕ) : ℝ) ≤ c^k * (Real.logb 2 s)^k / (Nat.factorial k : ℝ) := by
  have hb : (s^3 * 3^k : ℕ) ≤ 192^k := by
    calc
      _ ≤ (4^k)^3 * 3^k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsk 3)
      _ = (4^3 * 3)^k := by rw [← pow_mul, Nat.mul_comm k 3, pow_mul, mul_pow]
      _ = _ := by rfl
  have hb' : ((s^3 * 3^k : ℕ) : ℝ) ≤ (192:ℝ)^k := by exact_mod_cast hb
  have hlog := logb_bound hks
  have hfac : (Nat.factorial k : ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mpr
  exact mul_le_mul (hb'.trans (pow_le_pow_left₀ (by norm_num) hc k))
    (hfac.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hlog k))
    (Nat.cast_nonneg _) (pow_nonneg (by linarith) k)

theorem flatCost (l D : ℕ) (c : ℝ) (e : ℕ) (hc : 192 ≤ c) :
    ∃ A : ℝ, 0 < A ∧ ∀ (k s m n : ℕ) (κ : QKind),
      1 ≤ k → 2^k ≤ s → s ≤ 4^k → n ≤ 4*s → m ≤ 4*s →
      let F := c^k * (Real.logb 2 s)^k / (Nat.factorial k : ℝ)
      let U := 200+8*s+5*FixedScaleController.levels l s
      let B := NativeRawSearch.work m n k κ + 4*m + 10 + 3*n + 5
      ((U + D * B + 6 + FixedScaleDispatch.overhead : ℕ) : ℝ) ≤
        A * F * (Real.logb 2 s)^e := by
  let a := 214 + 30*(l+16) + 455*D + FixedScaleDispatch.overhead
  have ha : 0 < (a : ℝ) := Nat.cast_pos.mpr (by unfold a; omega)
  refine ⟨a, ha, ?_⟩
  intro k s m n κ hk hks hsk hn hm F U B
  have ht : U + D * B + 6 + FixedScaleDispatch.overhead ≤ a * (s^3 * 3^k) :=
    total_bound l D κ hks hn hm
  have hf : ((s^3 * 3^k : ℕ) : ℝ) ≤ F := absorb_scan hc hks hsk
  have hlog : (1 : ℝ) ≤ Real.logb 2 s :=
    (show (1:ℝ) ≤ k by exact_mod_cast hk).trans (logb_bound hks)
  apply (Nat.cast_le.mpr ht : ((_ : ℕ) : ℝ) ≤ _).trans
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hf ha.le).trans
    (le_mul_of_one_le_right (mul_nonneg ha.le ((Nat.cast_nonneg _).trans hf))
      (one_le_pow₀ hlog))

/-- Prefix a handler step by five silent instructions within the larger
space cap. The completed and re-entry cases preserve the same outputs. -/
theorem prependFive {w : ℕ} {R : Program} {η : ℕ → BitVec w}
    {I : ℕ → Config w → Prop} {bad good : Prop} {re : Config w → Prop}
    {i k : ℕ} {T : List ℕ} {o : Op} {S B S' B' : ℝ} {z : Config w}
    (hn : ∀ j < 5, ¬IsCompleted R (run R η z j))
    (hs : ∀ j ≤ 5, LeReal (usedCells (run R η z j)) S')
    (ho : (run R η z 5).output = z.output)
    (hS : S ≤ S') (hB : B + 5 ≤ B')
    (h : NativeGoodHandlerCoreWindow.Step R η I bad good re i k T o S B (run R η z 5)) :
    NativeGoodHandlerCoreWindow.Step R η I bad good re i k T o S' B' z := by
  obtain ⟨cost, hn', hs', hend⟩ := h
  have hrun (j : ℕ) : run R η z (j+5) = run R η (run R η z 5) j :=
    Function.iterate_add_apply _ _ _ _
  refine ⟨cost + 5, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hlt : j < 5
    · exact hn j hlt
    rw [show j = j-5+5 by omega, hrun]
    exact hn' _ (by omega)
  · intro j hj
    by_cases hle : j ≤ 5
    · exact hs j hle
    rw [show j = j-5+5 by omega, hrun]
    obtain ⟨m, hm, hms⟩ := hs' (j-5) (by omega)
    exact ⟨m, hm, hms.trans hS⟩
  · rw [hrun]
    rcases hend with ⟨out, hc, hi, hout, hop, hb⟩ | ⟨hbad, hout, hr⟩
    · rw [ho] at hout
      refine Or.inl ⟨out, hc, hi, hout, hop, ?_⟩
      intro hg
      push_cast
      exact (add_le_add_left (hb hg) 5).trans hB
    · exact Or.inr ⟨hbad, hout.trans ho, hr⟩

/-- Signed subtraction compares the two nonnegative operands correctly
because each fits strictly below the sign bit. -/
private theorem guardSign {w k s : ℕ} (a b : BitVec w)
    (ha : a.toNat = k) (hb : b.toNat = s) (h2 : 2^k ≤ s)
    (hw : 8 * Nat.clog 2 (s+3) ≤ w) :
    (((1 : BitVec w) <<< (a+a).toNat) - b).msb = true ↔ 4^k < s := by
  let m := Nat.clog 2 (s+3)
  have hc : s+3 ≤ 2^m := Nat.le_pow_clog (by decide) _
  have hm : 0 < m := by
    by_contra! h
    rw [show m = 0 by omega, pow_zero] at hc
    omega
  have hk : k ≤ m := by
    by_contra! h
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) h
    omega
  change 8*m ≤ w at hw
  have hs : 2*s < 2^w := calc
    2*s < 2^(m+1) := by rw [pow_succ]; omega
    _ ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : 2^(k+k) = 4^k := by rw [pow_add, ← mul_pow]; rfl
  have hsq : 2*4^k < 2^w := calc
    2*4^k = 2^(k+k+1) := by rw [pow_succ, hpow, Nat.mul_comm]
    _ < 2^w := Nat.pow_lt_pow_right (by decide) (by omega)
  have hx : ((1 : BitVec w) <<< (a+a).toNat).toNat = 4^k := by
    have hkw : k+k < 2^w := lt_trans (by omega : k+k < w) (Nat.lt_pow_self (by decide))
    have hone : (1 : BitVec w).toNat = 1 := BitVec.toNat_one (by omega : 0 < w)
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, ha, Nat.mod_eq_of_lt hkw,
      Nat.shiftLeft_eq, hpow, hone, one_mul, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.msb_eq_true_iff_two_mul_ge]
  by_cases h : s ≤ 4^k
  · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
    omega
  · rw [BitVec.toNat_sub_of_lt (BitVec.lt_def.mpr (by omega))]
    omega

private theorem guardAssign {w pc : ℕ} {u z : Config w}
    (h : NativeGoodHandlerCoreWindow.AfterGate u z pc) (i : ℕ) (v : BitVec w)
    (hi : i = 7 ∨ i = 8) :
    NativeGoodHandlerCoreWindow.AfterGate u (z.assign i v) (pc+1) := by
  refine ⟨congrArg (· + 1) h.pc, h.input, h.output, h.coins, ?_⟩
  intro j hj h7 h8
  change Function.update z.mem i v j = u.mem j
  rw [Function.update_of_ne (by omega : j ≠ i)]
  exact h.mem j hj h7 h8

/-- The guard uses only cells 7 and 8. It enters the adjacent block
exactly when the scale is at most the square of the lower scale bound. -/
theorem guardRun {w : ℕ} (P : Program) (η : ℕ → BitVec w) (u z : Config w)
    (pc skip k s : ℕ) (h : NativeGoodHandlerCoreWindow.AfterGate u z pc)
    (h6 : (u.mem 6).toNat = k) (h129 : (u.mem 129).toNat = s)
    (h2 : 2^k ≤ s) (_hs : 2 ≤ s) (hw : 8 * Nat.clog 2 (s+3) ≤ w)
    (hcode : At P pc (guardCode skip)) :
    (∀ j < 5, ¬IsCompleted P (run P η z j)) ∧
    (∀ j ≤ 5, NativeGoodHandlerCoreWindow.AfterGate u (run P η z j) (run P η z j).pc) ∧
    NativeGoodHandlerCoreWindow.AfterGate u (run P η z 5) (if s ≤ 4^k then pc+5 else skip) := by
  have rs (j : ℕ) : run P η z (j+1) = DynBrooks.step P η (run P η z j) :=
    Function.iterate_succ_apply' _ _ _
  have g0 : NativeGoodHandlerCoreWindow.AfterGate u (run P η z 0) pc := h
  have rz : run P η z 0 = z := rfl
  generalize heq : run P η z = f at rs g0 rz ⊢
  clear heq
  have c0 : P[(f 0).pc]? = some (.one 7) := by
    rw [g0.pc]; exact hcode 0 (by simp [guardCode])
  have r1 : f 1 = z.assign 7 1 := by
    change f (0+1) = _; rw [rs 0]; unfold DynBrooks.step; rw [c0]; simp only [rz]
  have g1 : NativeGoodHandlerCoreWindow.AfterGate u (f 1) (pc+1) := by
    rw [r1]; exact guardAssign h _ _ (.inl rfl)
  have c1 : P[(f 1).pc]? = some (.add 8 6 6) := by
    rw [g1.pc]; exact hcode 1 (by simp [guardCode])
  have r2 : f 2 = (f 1).assign 8 (u.mem 6 + u.mem 6) := by
    change f (1+1) = _; rw [rs 1]; unfold DynBrooks.step; rw [c1]
    simp only [g1.mem 6 (.inl (by decide)) (by decide) (by decide)]
  have g2 : NativeGoodHandlerCoreWindow.AfterGate u (f 2) (pc+2) := by
    rw [r2]; exact guardAssign g1 _ _ (.inr rfl)
  have c2 : P[(f 2).pc]? = some (.shl 7 7 8) := by
    rw [g2.pc]; exact hcode 2 (by simp [guardCode])
  let x : BitVec w := (1 : BitVec w) <<< (u.mem 6 + u.mem 6).toNat
  have r3 : f 3 = (f 2).assign 7 x := by
    have e7 : (f 2).mem 7 = 1 := by rw [r2, r1]; simp [Config.assign]
    have e8 : (f 2).mem 8 = u.mem 6 + u.mem 6 := by rw [r2]; simp [Config.assign]
    change f (2+1) = _; rw [rs 2]; unfold DynBrooks.step; rw [c2]
    simp only [e7, e8, x]
  have g3 : NativeGoodHandlerCoreWindow.AfterGate u (f 3) (pc+3) := by
    rw [r3]; exact guardAssign g2 _ _ (.inl rfl)
  have c3 : P[(f 3).pc]? = some (.sub 7 7 129) := by
    rw [g3.pc]; exact hcode 3 (by simp [guardCode])
  have r4 : f 4 = (f 3).assign 7 (x - u.mem 129) := by
    have e7 : (f 3).mem 7 = x := by rw [r3]; simp [Config.assign]
    change f (3+1) = _; rw [rs 3]; unfold DynBrooks.step; rw [c3]
    simp only [e7, g3.mem 129 (.inr (by decide)) (by decide) (by decide)]
  have g4 : NativeGoodHandlerCoreWindow.AfterGate u (f 4) (pc+4) := by
    rw [r4]; exact guardAssign g3 _ _ (.inl rfl)
  have c4 : P[(f 4).pc]? = some (.bltz 7 skip) := by
    rw [g4.pc]; exact hcode 4 (by simp [guardCode])
  let dst := if s ≤ 4^k then pc+5 else skip
  have r5 : f 5 = { f 4 with pc := dst } := by
    have e7 : (f 4).mem 7 = x - u.mem 129 := by rw [r4]; simp [Config.assign]
    have sign : (x - u.mem 129).msb = true ↔ 4^k < s := guardSign (u.mem 6) (u.mem 129) h6 h129 h2 hw
    change f (4+1) = _; rw [rs 4]; unfold DynBrooks.step; rw [c4]
    by_cases hle : s ≤ 4^k
    · simp [e7, sign, not_lt.mpr hle, g4.pc, dst, hle]
    · simp [e7, sign, lt_of_not_ge hle, dst, hle]
  have g5 : NativeGoodHandlerCoreWindow.AfterGate u (f 5) dst := by
    rw [r5]; exact ⟨rfl, g4.input, g4.output, g4.coins, g4.mem⟩
  refine ⟨?_, ?_, g5⟩
  · intro j hj
    interval_cases j <;> simp [IsCompleted, c0, c1, c2, c3, c4]
  · have cur {y : Config w} {p : ℕ} (hy : NativeGoodHandlerCoreWindow.AfterGate u y p) :
        NativeGoodHandlerCoreWindow.AfterGate u y y.pc := by rw [hy.pc]; exact hy
    intro j hj
    interval_cases j
    · exact cur g0
    · exact cur g1
    · exact cur g2
    · exact cur g3
    · exact cur g4
    · exact cur g5

private def span (l s : ℕ) := 200+8*s+5*FixedScaleController.levels l s

private def Live (U s : ℕ) (T : List ℕ) (m : ℕ → ℕ) : Prop :=
  m 129 = s ∧ m 140 = 0 ∧ wordsAt m 160 T ∧ ∀ j, U ≤ j → m j = 0

private def image (w U s : ℕ) : Image w :=
  fun _ T _ m => Live U s T (fun j => (m j).toNat)

private theorem flatStable (w l s : ℕ) : Stable (image w (span l s) s) := by
  intro es T coins a b ha keep
  obtain ⟨hs,hf,hw,hz⟩ := ha
  have keep' (j : ℕ) (hj : 128 ≤ j) (hne : j ≠ 130) : b j = a j := keep j hj hne
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only; rw [keep' 129 (by decide) (by decide)]; exact hs
  · dsimp only; rw [keep' 140 (by decide) (by decide)]; exact hf
  · intro j hj
    dsimp only; rw [keep' (160+j) (by omega) (by omega)]
    exact hw j hj
  · intro j hj
    have hu : 200 ≤ span l s := by unfold span; omega
    dsimp only; rw [keep' j (by omega) (by omega)]
    exact hz j hj

private theorem flatInit {w l p k s : ℕ} (z : Config w)
    (hi : Initialized l p k s (observe (initConfig w [k,s])) (observe z)) :
    image w (span l s) s [] [] 0 z.mem := by
  refine ⟨hi.2.2.1 ⟨1,by decide⟩,hi.2.2.1 ⟨12,by decide⟩,?_,?_⟩
  · intro j hj; simp at hj
  · intro j hj
    unfold span at hj
    have e := hi.2.2.2.2 j (Or.inr (by omega)) (by omega)
      (Or.inr (show 128+13 ≤ j by omega)) (Or.inr (show 160+_ ≤ j by omega))
    exact e.trans BitVec.toNat_zero

private theorem cells {w U : ℕ} (z : Config w) (hz : ∀ j, U ≤ j → (z.mem j).toNat = 0) :
    usedCells z ≤ (U : ℕ∞) := by
  have h : {a | z.mem a ≠ 0} ⊆ (↑(Finset.range U) : Set ℕ) := by
    intro j hj
    exact Finset.mem_range.mpr (lt_of_not_ge (fun h => hj (BitVec.eq_of_toNat_eq
      ((hz j h).trans (show (0 : BitVec w).toNat = 0 from BitVec.toNat_zero).symm))))
  simpa only [usedCells,Set.encard_coe_eq_coe_finsetCard,Finset.card_range] using Set.encard_mono h

private theorem nextText {σ : List Op} {i : ℕ} {o : Op} (ho : σ[i]? = some o) :
    textAt σ (i+1) = o.apply (textAt σ i) := by
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp ho
  unfold textAt
  rw [List.take_succ_eq_append_getElem h,List.foldl_append]; rfl

private theorem residual {k n : ℕ} {P : List ℕ} {κ : QKind}
    (h : directCount k n P.length κ = none) : P.length ≤ n+k := by
  cases κ <;> simp [directCount] at h <;> split_ifs at h <;> simp_all <;> omega

private def effort (k m n : ℕ) (κ : QKind) :=
  NativeRawSearch.work m n k κ + 4*m + 10 + 3*n + 5

private theorem runPart {w l s sc k i e upd hard M : ℕ} {σ : List Op} {o : Op}
    {v u z : Config w} {pc : ℕ} (editOK : EditSpec) (queryOK : QuerySpec)
    (fit : NativeFallbackFitsBounded.Fits sc w M σ.length k σ i o)
    (hM : M ≤ 4*s+1) (hr : 200 + 8*s < cap sc)
    (letters : ∀ x ∈ textAt σ i, x < cap sc)
    (inv : Invariant (image w (span l s) s) σ k e i v)
    (hd : Result e upd hard o k i (textAt σ i) [] (feed v o.words) u)
    (hn : ∀ κ P, o = .qry κ P → directCount k (textAt σ i).length P.length κ = none)
    (gate : AfterGate u z pc) :
    ∃ (m : ℕ) (κ : QKind) (t : ℕ) (b : NatState) (out : List ℕ),
      m ≤ 4*s ∧ t+1 ≤ effort k m (textAt σ i).length κ ∧
      BEval (cap sc) (if isQuery o then queryCmd else editCmd) (observe z) t b ∧
      b.input = [] ∧ b.output = z.output ++ out ∧ NativeRestrictedTrace.OperationResult k (textAt σ i) o out ∧
      b.mem 128 = k ∧ b.mem 130 = i ∧ b.mem 131 = (textAt σ (i+1)).length ∧
      Live (span l s) s (textAt σ (i+1)) b.mem := by
  let T := textAt σ i
  have nT : T.length ≤ 4*s := Nat.le_of_lt_succ (fit.lengths.1.trans_le hM)
  have tail : 200 + 8*s ≤ span l s := by unfold span; omega
  have frame (j : ℕ) (hj : 128 ≤ j) : (observe z).mem j = (v.mem j).toNat := by
    change (z.mem j).toNat = _
    rw [gate.mem j (Or.inr hj) (by omega) (by omega)]
    have h := hd.2.2.2
    cases o with
    | ins p x => rw [h.2.2.2.2.2 j hj]; rfl
    | del p => rw [h.2.2.2.2 j hj]; rfl
    | qry κ P =>
      simp only [hn κ P rfl] at h
      rw [h.2.2.2.2 j hj]; rfl
  have low (j : ℕ) (hj : j < 64) (h7 : j ≠ 7) (h8 : j ≠ 8) :
      (observe z).mem j = (u.mem j).toNat :=
    congrArg BitVec.toNat (gate.mem j (Or.inl hj) h7 h8)
  have h4 := (low 4 (by decide) (by decide) (by decide)).trans hd.1
  have h5 := (low 5 (by decide) (by decide) (by decide)).trans hd.2.1
  have h6 := (low 6 (by decide) (by decide) (by decide)).trans hd.2.2.1
  have h128 := (frame 128 le_rfl).trans inv.2.2.1.1
  have h130 := (frame 130 (by decide)).trans inv.2.2.1.2.2
  have h131 := (frame 131 (by decide)).trans inv.2.2.1.2.1
  obtain ⟨hl,hf,hw,hz⟩ := inv.2.2.2
  have live : Live (span l s) s T (observe z).mem := by
    refine ⟨(frame 129 (by decide)).trans hl,(frame 140 (by decide)).trans hf,?_,?_⟩
    · intro j hj; rw [frame _ (by omega)]; exact hw j hj
    · intro j hj; rw [frame _ (by omega)]; exact hz j hj
  rw [nextText fit.index.1]
  have dispatch := hd.2.2.2
  have hd' := fit.valid
  have hP := fit.query
  have hnext := fit.letters
  rw [nextText fit.index.1] at hnext
  by_cases q : ∃ κ P, o = .qry κ P
  · obtain ⟨κ,P,rfl⟩ := q
    have nd := hn κ P rfl
    simp only [nd] at dispatch
    obtain ⟨hp,hpaths,limit⟩ := hP κ P rfl
    have m := Nat.le_of_lt_succ ((limit (residual nd)).trans_le hM)
    have h0 := (low 0 (by decide) (by decide) (by decide)).trans dispatch.2.1
    have input : (observe z).input = P := gate.input.trans (dispatch.2.2.1.trans (List.append_nil P))
    obtain ⟨t,b,out,ht,run,bi,bo,ans,fr⟩ :=
      queryOK.2 (cap sc) k P T κ (observe z) (by omega) fit.threshold.1 hpaths hp letters
        live.2.2.1 h0 h4 h5 h6 input
    have keep (j : ℕ) (h : 128 ≤ j) (g : j < 160+T.length ∨ span l s ≤ j) :=
      fr j h (by omega)
    refine ⟨P.length,κ,t,b,out,m,?_,run,bi,bo,ans,?_,?_,?_,?_,?_,?_,?_⟩
    · change t+1 ≤ effort k P.length T.length κ
      unfold effort; omega
    · exact (keep 128 le_rfl (by omega)).trans h128
    · exact (keep 130 (by decide) (by omega)).trans h130
    · exact (keep 131 (by decide) (by omega)).trans h131
    · exact (keep 129 (by decide) (by omega)).trans live.1
    · exact (keep 140 (by decide) (by omega)).trans live.2.1
    · intro j hj
      rw [keep _ (by omega) (Or.inl (Nat.add_lt_add_left hj _))]
      exact live.2.2.1 j hj
    · intro j hj
      rw [keep _ (by omega) (Or.inr hj)]
      exact live.2.2.2 _ hj
  · obtain ⟨pos,h45,hop,empty,tag,triv⟩ : ∃ p, (observe z).mem 45 = p ∧
        ((∃ x, o = .ins p x ∧ (observe z).mem 4 = 0 ∧ (observe z).mem 46 = x ∧ x < cap sc ∧ p ≤ T.length) ∨
          (o = .del p ∧ (observe z).mem 4 = 1 ∧ p < T.length)) ∧ (observe z).input = [] ∧
        isQuery o = false ∧ NativeRestrictedTrace.OperationResult k T o [] := by
      have g := low 45 (by decide) (by decide) (by decide)
      cases o with
      | ins p x =>
        have hx := hnext x (by simp [Op.apply])
        have hsc : sc < cap sc := lt_of_lt_of_le (by omega : sc < sc+3)
          (Nat.le_self_pow (by decide : 8 ≠ 0) _)
        exact ⟨p,g.trans dispatch.2.1,Or.inl ⟨x,rfl,h4,
          (low 46 (by decide) (by decide) (by decide)).trans dispatch.2.2.1,
          hx.trans_lt hsc,hd'⟩,gate.input.trans dispatch.2.2.2.1,rfl,True.intro⟩
      | del p =>
        exact ⟨p,g.trans dispatch.2.1,Or.inr ⟨rfl,h4,hd'⟩,gate.input.trans dispatch.2.2.1,rfl,True.intro⟩
      | qry κ P => exact (q ⟨κ,P,rfl⟩).elim
    obtain ⟨t,b,ht,run,bi,bo,len,bw,fr⟩ := editOK.2 (cap sc) pos T (observe z) o
      (by omega) live.2.2.1 letters h131 h5 h45 hop
    refine ⟨0,.oneH,t,b,[],by omega,?_,?_,bi.trans empty,?_,triv,?_,?_,len,?_,?_,bw,?_⟩
    · change t+1 ≤ effort k 0 T.length .oneH
      unfold effort; omega
    · rw [tag]; exact run
    · rw [List.append_nil]; exact bo
    · exact (fr 128 le_rfl (by decide) (by omega)).trans h128
    · exact (fr 130 (by decide) (by decide) (by omega)).trans h130
    · exact (fr 129 (by decide) (by decide) (by omega)).trans live.1
    · exact (fr 140 (by decide) (by decide) (by omega)).trans live.2.1
    · intro j hj
      rw [fr j (by omega) (by omega) (by omega)]
      exact live.2.2.2 _ hj

private theorem countOp {R U s i : ℕ} {T : List ℕ} {b : NatState}
    (hi : b.mem 130 = i) (hU : 200 ≤ U) (num : i+1 < R) (big : 200 < R)
    (live : Live U s T b.mem) :
    ∃ d, BEval R finish b 1 d ∧ d.input = b.input ∧ d.output = b.output ∧
      d.mem 128 = b.mem 128 ∧ d.mem 130 = i+1 ∧ d.mem 131 = b.mem 131 ∧
      Live U s T d.mem := by
  refine ⟨b.put 130 (i+1),?_,rfl,rfl,diffPut _ _ _ _ (by decide),samePut _ _ _,
    diffPut _ _ _ _ (by decide),?_,?_,?_,?_⟩
  · have e : (Expr.load 130 + 1 : Expr).eval b.mem = i+1 := by
      change b.mem 130 + 1 = _; rw [hi]
    rw [← e]
    apply Executes.store
    · change 130 < R; omega
    · exact Or.inr (show 128 ≤ 130 by decide)
    · change (130 < R ∧ Outside 64 130 ∧ b.mem 130 < R) ∧ 1 < R
      unfold Outside; omega
  · rw [diffPut _ _ _ _ (by decide)]; exact live.1
  · rw [diffPut _ _ _ _ (by decide)]; exact live.2.1
  · intro j hj
    rw [diffPut _ _ _ _ (by omega)]; exact live.2.2.1 j hj
  · intro j hj
    rw [diffPut _ _ _ _ (by omega)]; exact live.2.2.2 _ hj

private theorem recover {w l s k entry i : ℕ} {σ : List Op} {v : Config w} {d : NatState}
    (h : Matches d (view v)) (hempty : d.input = []) (hpc : v.pc = entry)
    (h128 : d.mem 128 = k) (h130 : d.mem 130 = i) (h131 : d.mem 131 = (textAt σ i).length)
    (live : Live (span l s) s (textAt σ i) d.mem) :
    Invariant (image w (span l s) s) σ k entry i v := by
  have eq (j) (hj : 128 ≤ j) : (v.mem j).toNat = d.mem j := h.mem _ (Or.inr hj)
  refine ⟨hpc,h.input.trans hempty,⟨(eq 128 le_rfl).trans h128,
    (eq 131 (by decide)).trans h131,(eq 130 (by decide)).trans h130⟩,
    (eq 129 (by decide)).trans live.1,(eq 140 (by decide)).trans live.2.1,?_,?_⟩
  · intro j hj
    exact (eq (160+j) (by omega)).trans (live.2.2.1 j hj)
  · intro j hj
    exact (eq j (by unfold span at hj; omega)).trans (live.2.2.2 j hj)

private theorem active {w k e upd hard i : ℕ} {o : Op} {T : List ℕ} {u v : Config w}
    (hd : Result e upd hard o k i T [] (feed v o.words) u)
    (hn : ∀ κ P, o = .qry κ P → directCount k T.length P.length κ = none) :
    ∀ j, 128 ≤ j → u.mem j = v.mem j := by
  have h := hd.2.2.2
  cases o with
  | ins p x => exact h.2.2.2.2.2
  | del p => exact h.2.2.2.2
  | qry κ P =>
    simp only [hn κ P rfl] at h
    exact h.2.2.2.2

private theorem traceCells {w : ℕ} {j U : ℕ} {S : ℝ} {a b : Config w}
    (ha : usedCells a ≤ (U : ℕ∞)) (hb : usedCells b ≤ usedCells a + (j : ℕ∞))
    (hS : ((U+j : ℕ) : ℝ) ≤ S) : LeReal (usedCells b) S := by
  have g : usedCells b ≤ ((U+j : ℕ) : ℕ∞) :=
    hb.trans (by rw [Nat.cast_add]; exact add_le_add_left ha _)
  generalize usedCells b = n at *
  lift n to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) g
  exact ⟨n,rfl,le_trans (by exact_mod_cast (show n ≤ U+j by exact_mod_cast g) :
    (n : ℝ) ≤ ((U+j : ℕ) : ℝ)) hS⟩

private theorem chargePos (k : ℕ) (σ : List Op) (i : ℕ) : 0 ≤ queryCharge k σ i := by
  unfold queryCharge
  split
  · split <;> positivity
  · exact le_rfl

private theorem bodyRoom (a : EditSpec) (b : QuerySpec) (q : Bool) : (body q).room := by
  have endOK : finish.room := by simp [finish,Cmd.room,Expr.need]
  cases q
  · exact ⟨a.1,endOK⟩
  · exact ⟨b.1,endOK⟩

private def dilation := max ((body true).emit.size+2) ((body false).emit.size+2)
private def width := max (max 8 NativeFallbackFits.fallbackWidth)
  (max (8*((body true).degree+1)) (8*((body false).degree+1)))

private theorem dil (q : Bool) : (body q).emit.size+2 ≤ dilation := by
  cases q
  · exact le_max_right _ _
  · exact le_max_left _ _

private theorem wid (q : Bool) : 8*((body q).degree+1) ≤ width := by
  apply le_trans _ (le_max_right _ _)
  cases q
  · exact le_max_right _ _
  · exact le_max_left _ _

private theorem capRoom (s sc : ℕ) (h : s ≤ sc) (hs : 2 ≤ s) : 200 + 8*s < cap sc := by
  have sm : 5 ≤ sc+3 := by omega
  have hh : 5^3 ≤ (sc+3)^3 := Nat.pow_le_pow_left sm _
  have g : (sc+3)^4 ≤ cap sc := Nat.pow_le_pow_right (by omega : 0 < sc+3) (by decide : 4 ≤ 8)
  apply lt_of_lt_of_le _ g
  rw [show (sc+3)^4 = (sc+3)^3 * (sc+3) from pow_succ _ _]
  have z := Nat.mul_le_mul_right (sc+3) hh
  omega

private theorem beforeLetters (k s : ℕ) (σ : List Op) (w d : ℕ) (hk : 1 ≤ k)
    (hseq : RestrictedSeq k s σ) (hd : NativeFallbackFits.fallbackWidth ≤ d)
    (hw : d * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (i : ℕ) (hi : i < σ.length) :
    ∀ x ∈ textAt σ i, x < cap (s + maxLen k σ + maxWord σ) := by
  cases i with
  | zero => simp [textAt]
  | succ i =>
    have h := native_fallback_fits_bounded k s σ w d hk hseq hd hw i _
      (List.getElem?_eq_getElem (by omega : i < σ.length))
    intro x hx
    apply lt_of_le_of_lt (h.letters x hx)
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
      (Nat.le_self_pow (by decide : 8 ≠ 0) _)

private theorem flatStep {w l s sc k i e upd hard M X E N C : ℕ} {σ : List Op} {o : Op}
    {v u z : Config w} {pc : ℕ} {R : Program} {η : ℕ → BitVec w} {re : Config w → Prop}
    {S B : ℝ} {bad good : Prop}
    (editOK : EditSpec) (queryOK : QuerySpec)
    (fit : NativeFallbackFitsBounded.Fits sc w M σ.length k σ i o)
    (hM : M ≤ 4*s+1) (hr : 200 + 8*s < cap sc)
    (letters : ∀ x ∈ textAt σ i, x < cap sc)
    (inv : Invariant (image w (span l s) s) σ k e i v)
    (hd : Result e upd hard o k i (textAt σ i) [] (feed v o.words) u)
    (hn : ∀ κ P, o = .qry κ P → directCount k (textAt σ i).length P.length κ = none)
    (gate : AfterGate u z pc) (wide : width * Nat.clog 2 (sc+3) ≤ w)
    (hread : R[e]? = some (.read 0)) (hcode : At R pc ((body (isQuery o)).emit.code pc))
    (hjump : R[pc+(body (isQuery o)).emit.size]? = some (.jmp e))
    (bound : ∀ m κ, m ≤ 4*s →
      ((span l s + dilation * effort k m (textAt σ i).length κ + 6 : ℕ) : ℝ) ≤ min S (B+5)) :
    Step R η (Invariant (combined (image w (span l s) s) bad sc M X E N C) σ k e)
      bad good re i k (textAt σ i) o S B z := by
  obtain ⟨m,κ,t,b,out,hm,ht,runPart',bi,bo,ans,h128,h130,h131,live⟩ :=
    runPart editOK queryOK fit hM hr letters inv hd hn gate
  have num : i+1 < cap sc := by
    have low := fit.index.2.1
    have high := fit.index.2.2
    omega
  obtain ⟨d,hd',di,do',d128,d130,d131,dl⟩ :=
    countOp h130 (by unfold span; omega) num (by omega) live
  have dmem : BEval (cap sc) (body (isQuery o)) (observe z) (t+1) d :=
    .seq runPart' hd'
  obtain ⟨r,hcost,pre,space,done,hpc,match'⟩ := blockRun R η z (body (isQuery o)) pc e sc (t+1) d
    (bodyRoom editOK queryOK _)
    ((Nat.mul_le_mul_right _ (wid _)).trans wide) dmem (di.trans bi) gate.pc hread hcode hjump
  have price := hcost.trans (Nat.add_le_add_right (Nat.mul_le_mul (dil _) ht) 1)
  have both : ((span l s + r + 5 : ℕ) : ℝ) ≤ min S (B+5) :=
    le_trans (by exact_mod_cast (show span l s + r + 5 ≤
      span l s + dilation * effort k m (textAt σ i).length κ + 6 by omega)) (bound m κ hm)
  have ini : usedCells z ≤ (span l s : ℕ∞) := by
    apply cells
    intro j hj
    have hu : 128 ≤ j := by unfold span at hj; omega
    rw [gate.mem j (Or.inr hu) (by omega) (by omega),active hd hn j hu]
    exact inv.2.2.2.2.2.2 _ hj
  refine ⟨r,pre,?_,Or.inl ⟨out,done,?_,match'.output.trans (do'.trans bo),ans,?_⟩⟩
  · intro j hj
    apply traceCells ini (space j hj)
    exact le_trans (by exact_mod_cast (show span l s+j ≤ span l s+r+5 by omega))
      (le_trans both (min_le_left _ _))
  · have post := recover (σ:=σ) match' (di.trans bi) hpc (d128.trans h128) d130 (d131.trans h131) dl
    exact ⟨post.1,post.2.1,post.2.2.1,Or.inl post.2.2.2⟩
  · intro _
    have bound' := both.trans (min_le_right _ _)
    push_cast at bound'
    linarith only [bound',Nat.cast_nonneg (α:=ℝ) (span l s)]

private theorem scale {c : ℝ} {k s : ℕ} (hc : 1 < c) (hk : 1 ≤ k) (hks : 2^k ≤ s) :
    1 ≤ Real.logb 2 s ∧ 1 ≤ c^k * (Real.logb 2 s)^k / (Nat.factorial k : ℝ) := by
  have sp : 0 < (s : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 2^k) hks)
  have hL : (k : ℝ) ≤ Real.logb 2 s := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) sp).2
    rw [Real.rpow_natCast]
    exact_mod_cast hks
  have h1 : (1 : ℝ) ≤ Real.logb 2 s := le_trans (by exact_mod_cast hk) hL
  refine ⟨h1, (one_le_div (by exact_mod_cast Nat.factorial_pos k : (0:ℝ) < k.factorial)).2 ?_⟩
  calc
    (k.factorial : ℝ) ≤ (k : ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    _ ≤ (Real.logb 2 s)^k := pow_le_pow_left₀ (by positivity) hL k
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (by linarith) _) (one_le_pow₀ hc.le)

private theorem addCells {x y : ℕ∞} {a b : ℝ} {n : ℕ}
    (hx : LeReal x a) (hy : y ≤ x + (n : ℕ∞)) (hb : a + n ≤ b) :
    LeReal y b := by
  obtain ⟨m, hm, ha⟩ := hx
  rw [hm, ← Nat.cast_add] at hy
  lift y to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) hy
  refine ⟨y, rfl, le_trans ?_ hb⟩
  have hmn : y ≤ m + n := by exact_mod_cast hy
  exact le_trans (by exact_mod_cast hmn : (y : ℝ) ≤ ↑m + ↑n) (add_le_add_left ha _)

private theorem guardCells {w : ℕ} {u z v : Config w} {pc : ℕ} {S S' : ℝ}
    (hv : LeReal (usedCells v) S) (hs : S+128 ≤ S')
    (hh : ∀ j, 128 ≤ j → u.mem j = v.mem j) (hz : AfterGate u z pc) :
    LeReal (usedCells z) S' := by
  have frame := native_count_cells_by_frame.1 w v.mem z.mem Set.univ (Finset.range 128)
    (fun j hj => by
      have h := Nat.le_of_not_gt (fun hlt => hj (Finset.mem_range.mpr hlt))
      rw [hz.mem _ (Or.inr h) (by omega) (by omega),hh _ h])
  apply addCells (n:=128) hv _ (by simpa using hs)
  simpa only [NativeCellCountFrame.cellsIn, Set.mem_univ, true_and, Finset.card_range,
    Nat.cast_ofNat, usedCells] using frame

private theorem reserve {A B x y : ℝ} (hb : 0 ≤ B) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    A*x*y + 128 ≤ (A+B+128)*x*y := by
  have h := le_mul_of_one_le_right (by linarith : 0 ≤ B + 128) (one_le_mul_of_one_le_of_one_le hx hy)
  linarith only [h,hb]

private theorem largeSpace {A B s F H : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : 1 ≤ s) (hf : 1 ≤ F) (hy : 1 ≤ H) :
    B*F*H ≤ (A+B+128)*s*F*H := by
  have hh : B ≤ (A+B+128)*s := by
    exact le_trans (by linarith : B ≤ A+B+128) (le_mul_of_one_le_right (by linarith) hs)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by linarith)) (by linarith)

private theorem largeTime {A B q F H : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hq : 0 ≤ q) (hf : 1 ≤ F) (hy : 1 ≤ H) :
    B*F*H ≤ (A+B+128)*(F+q)*H := by
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith) (by linarith)
    (by linarith)) (by linarith)

set_option maxHeartbeats 3200000 in
theorem joinScales (edOK : EditSpec) (quOK : QuerySpec) (c a A : ℝ) (e l p d : ℕ)
    (ed qu : ℕ → Program) (hc : 192 ≤ c) (small : Small c e a l p ed qu A d) :
    ∃ B : ℝ, LocalWindowHandlers.Local c e a l p (wrap false (startPc l p) ed)
      (wrap true (startPc l p) qu) B (max d width) := by
  obtain ⟨B,hB,bounds⟩ := flatCost l dilation c e hc
  obtain ⟨hA,sm⟩ := small
  refine ⟨A+B+128,by positivity,?_⟩
  intro k hk s σ hseq w hw
  let entry := startPc l p
  let edit := wrap false entry ed
  let query := wrap true entry qu
  let R := machineOf l p edit query
  let L := Real.logb 2 s
  let F := c^k * L^k / (Nat.factorial k : ℝ)
  let S := (A+B+128)*s*F*L^e
  let sc := s + maxLen k σ + maxWord σ
  have hw' : width * Nat.clog 2 (sc+3) ≤ w :=
    le_trans (Nat.mul_le_mul_right _ (le_max_right _ _)) hw
  have h8 : 8 * Nat.clog 2 (s+3) ≤ w :=
    le_trans (Nat.mul_le_mul (le_trans (le_max_left _ _) (le_max_left _ _))
      (Nat.clog_mono_right 2 (by unfold sc; omega))) hw'
  have h2 := hseq.2.1
  have hks : k < s := (show k < 2 ^ k from Nat.lt_two_pow_self).trans_le h2
  have hs : 2 ≤ s := by omega
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  obtain ⟨hL,hF⟩ := scale (by linarith : 1 < c) hk h2
  have hH : 1 ≤ L^e := one_le_pow₀ hL
  by_cases large : s ≤ 4^k
  · have fd : NativeFallbackFits.fallbackWidth ≤ width :=
      (le_max_right _ _).trans (le_max_left _ _)
    have room := capRoom s sc (by unfold sc; omega) hs
    have length : maxLen k σ+k+1 ≤ 4*s+1 := by
      have := IndexGeometry.maxLen_le_three_scale k s σ hseq
      omega
    have big : B*F*L^e ≤ S := largeSpace hA.le hB.le hs1 hF hH
    have simple := (bounds k s 0 0 .oneH hk h2 large (by omega) (by omega)).trans big
    have sp : (span l s : ℝ) ≤ S := le_trans (by
      apply Nat.cast_le.mpr
      exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) simple
    refine ⟨0,0,overhead,fun _ => ∅,fun _ => image w (span l s) s,?_,le_rfl,?_,
      fun _ => flatStable w l s,fun _ z h _ => flatInit z h,fun _ _ _ _ _ h => h.2.1,?_⟩
    · simp only [Nat.mul_zero,Nat.zero_add]
      exact le_trans (Nat.cast_le.mpr (Nat.le_add_left _ _)) simple
    · intro i hi; simp
    intro η i o v hi hv
    have fit := native_fallback_fits_bounded k s σ w width hk hseq fd hw' i o hi
    have letters := beforeLetters k s σ w width hk hseq fd hw' i fit.index.2.1
    have hlen : (textAt σ i).length ≤ 4*s := Nat.le_of_lt_succ (fit.lengths.1.trans_le length)
    have used : ∀ y : Config w, (∀ j, 128 ≤ j → y.mem j = v.mem j) → LeReal (usedCells y) S := by
      intro y keep
      have cnt : usedCells y ≤ (span l s : ℕ∞) := by
        apply cells
        intro j hj
        rw [keep j (by unfold span at hj; omega)]
        exact hv.2.2.2.2.2.2 j hj
      exact traceCells (a:=y) (j:=0) cnt (by simp) (by simpa using sp)
    refine ⟨used v (fun _ _ => rfl),?_⟩
    intro u hd _ hn z hz
    obtain ⟨hread,hguard,hcode,hjump⟩ := layout l p ed qu o
    have keep := active hd hn
    have h129 : (u.mem 129).toNat = s := by
      rw [keep _ (by decide)]
      exact hv.2.2.2.1
    obtain ⟨pre,frames,after⟩ := guardRun R η u z _ _ k s hz hd.2.2.1 h129 h2 hs h8 hguard
    rw [if_pos large] at after
    let T := (A+B+128)*(F+queryCharge k σ i)*L^e
    refine prependFive (B:=T-5) (S:=S) pre ?_ (after.output.trans hz.output.symm)
      le_rfl (by exact le_of_eq (sub_add_cancel T 5)) ?_
    · intro j hj
      apply used
      intro x hx
      rw [(frames j hj).mem x (Or.inr hx) (by omega) (by omega),keep x hx]
    · refine flatStep edOK quOK fit length room letters hv hd hn after hw' hread hcode hjump ?_
      intro m κ hm
      have price := bounds k s m (textAt σ i).length κ hk h2 large hlen hm
      have allow : ((span l s + dilation * effort k m (textAt σ i).length κ + 6 : ℕ) : ℝ)
          ≤ B*F*L^e := le_trans (Nat.cast_le.mpr (Nat.le_add_right _ _)) price
      rw [sub_add_cancel]
      exact le_min (allow.trans big) (allow.trans (largeTime hA.le hB.le (chargePos _ _ _) hF hH))
  · have hwsm := (Nat.mul_le_mul_right _ (le_max_left d width)).trans hw
    obtain ⟨X,E,C,fault,img,ledger,hC,tail,stable,init,flag,act⟩ :=
      sm k hk s σ hseq (lt_of_not_ge large) w hwsm
    have hS : A*s*F*L^e + 128 ≤ S := by
      have h := reserve (A:=A) hB.le (one_le_mul_of_one_le_of_one_le hs1 hF) hH
      unfold S F L at *
      simpa only [← mul_assoc] using h
    have hS' : A*s*F*L^e ≤ S := by linarith only [hS]
    refine ⟨X,E,C,fault,img,ledger.trans hS',hC,tail,stable,init,
      fun η es ts coins m h => (flag η es ts coins m h).1,?_⟩
    intro η i o v hi hv
    obtain ⟨cell,act'⟩ := act η i o v hi hv
    refine ⟨?_,?_⟩
    · obtain ⟨m,hm,le⟩ := cell
      exact ⟨m,hm,le.trans hS'⟩
    intro u hd coin hn z hz
    have keep := active hd hn
    have h129 : (u.mem 129).toNat = s := by
      rw [keep _ (by decide)]
      exact (flag η _ _ _ _ hv.2.2.2).2
    have hguard := (layout l p ed qu o).2.1
    obtain ⟨pre,frames,after⟩ := guardRun R η u z _ _ k s hz hd.2.2.1 h129 h2 hs h8 hguard
    rw [if_neg large] at after
    refine prependFive pre (fun j hj => guardCells cell hS keep (frames j hj))
      (after.output.trans hz.output.symm) hS' ?_ (act' u hd coin hn _ after)
    have hfq : 1 ≤ F + queryCharge k σ i := le_add_of_le_of_nonneg hF (chargePos _ _ _)
    exact le_trans (add_le_add_right (by norm_num : (5:ℝ) ≤ 128) _) (reserve hB.le hfq hH)

end DynApproxIdx.Main.FlatIndex

open DynApproxIdx.Main.FlatIndex

theorem solution : LocalWindowHandlers.Spec := by
  obtain ⟨c,hc,e,H⟩ := small_threshold_window_handlers
  refine ⟨c,by linarith,e,?_⟩
  intro a ha
  obtain ⟨l,p,ed,qu,A,d,h⟩ := H a ha
  obtain ⟨B,hB⟩ := joinScales editCorrect queryCorrect c a A e l p d ed qu hc h
  exact ⟨l,p,_,_,B,_,hB⟩
