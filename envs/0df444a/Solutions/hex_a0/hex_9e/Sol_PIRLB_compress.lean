-- Prove2me | solution 1 for PIRLB.compress
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:08:10.641829+00:00
-- url     : https://prove2.me/submissions/32a4f843-8c03-43e6-bb17-e2b3a0386101

import Definitions.hex_f3.hex_64.Def_PIRLB


namespace PIRLB.Compression.Count
open Finset
noncomputable section

def mean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := (∑ i, f i) / Fintype.card α

def indicator (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

theorem prob_mean {α : Type*} [Fintype α] (p : α → Prop) :
    prob p = mean (fun i => indicator (p i)) := by
  classical
  simp [prob, mean, indicator]

theorem mean_congr {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ i, f i = g i) :
    mean f = mean g := congrArg mean (funext h)

theorem mean_le {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ i, f i ≤ g i) :
    mean f ≤ mean g := div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem mean_nonneg {α : Type*} [Fintype α] (f : α → ℝ) (h : ∀ i, 0 ≤ f i) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg fun i _ => h i) (by positivity)

theorem prob_nonneg {α : Type*} [Fintype α] (p : α → Prop) : 0 ≤ prob p := by
  unfold prob
  positivity

theorem prob_le_of_imp {α : Type*} [Fintype α] (p q : α → Prop) (h : ∀ i, p i → q i) : prob p ≤ prob q := by
  classical
  rw [prob_mean, prob_mean]
  apply mean_le
  intro i
  by_cases hp : p i
  · simp [indicator, hp, h i hp]
  · simp [indicator,hp]; split <;> norm_num

theorem mean_const {α : Type*} [Fintype α] [Nonempty α] (b : ℝ) : mean (fun _ : α => b) = b := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, hc]

theorem mean_mul {α : Type*} [Fintype α] (f : α → ℝ) (b : ℝ) :
    mean (fun i => f i * b) = mean f * b := by
  simp only [mean, ← sum_mul]
  ring

theorem mean_mul_left {α : Type*} [Fintype α] (f : α → ℝ) (b : ℝ) :
    mean (fun i => b * f i) = b * mean f := by simp only [mul_comm b, mean_mul]

theorem mean_sum {α β : Type*} [Fintype α] (S : Finset β) (f : α → β → ℝ) :
    mean (fun i => ∑ j ∈ S, f i j) = ∑ j ∈ S, mean (fun i => f i j) := by
  unfold mean
  simp only [← sum_div]
  rw [sum_comm]

theorem mean_product {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    mean f = mean (fun i : α => mean (fun j : β => f (i,j))) := by
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div, div_div,
    mul_comm (Fintype.card β : ℝ) (Fintype.card α : ℝ)]

theorem mean_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    mean (fun i => mean (f i)) = mean (fun j => mean (fun i => f i j)) := by
  simp only [mean, ← sum_div, div_div, mul_comm (Fintype.card β : ℝ) (Fintype.card α : ℝ)]
  rw [sum_comm]

theorem sum_partition {α ι : Type*} [Fintype α] (key : α → ι) (S : Finset ι)
    (hkey : ∀ a, key a ∈ S) (p : α → Prop) :
    (∑ i ∈ S, prob (fun a => key a = i ∧ p a)) = prob p := by
  classical
  simp only [prob_mean, ← mean_sum]
  apply mean_congr
  intro a
  by_cases h : p a <;> simp [indicator, h, hkey, eq_comm]

theorem sum_key {α ι : Type*} [Fintype α] [Nonempty α] (key : α → ι) (S : Finset ι)
    (hkey : ∀ a, key a ∈ S) : (∑ i ∈ S, prob (fun a => key a = i)) = 1 := by
  simpa [prob_mean, indicator, mean_const] using sum_partition key S hkey (fun _ => True)

theorem mix {α β ι : Type*} [Fintype α] [Fintype β] (key : α → ι) (S : Finset ι)
    (hkey : ∀ a, key a ∈ S) (p : ι → β → Prop) :
    (∑ i ∈ S, prob (fun a => key a = i) * prob (p i)) =
      prob (fun x : β × α => p (key x.2) x.1) := by
  classical
  rw [prob_mean, mean_product, mean_swap]
  simp only [prob_mean, ← mean_mul, ← mean_sum]
  apply mean_congr
  intro a
  simp only [indicator, ite_mul, one_mul, zero_mul, sum_ite_eq'] 
  simp [hkey]

theorem guessing {O S C U : Type*} [Fintype O] [Fintype S] [Fintype C] [Fintype U]
    [Nonempty S] [Nonempty U] (st : O → S → U) (ev : O → U → C → Prop) :
    prob (fun h : O × S × C => ev h.1 (st h.1 h.2.1) h.2.2) ≤
    (Fintype.card U : ℝ) * prob (fun a : O × U × C => ev a.1 a.2.1 a.2.2) := by
  classical
  let f (o : O) (u : U) := mean (fun c : C => indicator (ev o u c))
  have h0 (o : O) (u : U) : 0 ≤ f o u := mean_nonneg _ (fun c => by
    dsimp [indicator]; split <;> norm_num)
  have hr :
      prob (fun h : O × S × C => ev h.1 (st h.1 h.2.1) h.2.2) =
        mean (fun o => mean (fun s => f o (st o s))) := by
    rw [prob_mean,mean_product]
    exact mean_congr fun o => mean_product _
  have hg :
      prob (fun a : O × U × C => ev a.1 a.2.1 a.2.2) =
        mean (fun o => mean (f o)) := by
    rw [prob_mean,mean_product]
    exact mean_congr fun o => mean_product _
  rw [hr,hg,← mean_mul_left]
  apply mean_le
  intro o
  have hc : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [show (Fintype.card U : ℝ) * mean (f o) = ∑ u, f o u by unfold mean; field_simp]
  rw [← mean_const (α := S) (∑ u, f o u)]
  exact mean_le (fun s => single_le_sum (fun u _ => h0 o u) (mem_univ (st o s)))

theorem guessing_exact {O S C U : Type*} [Fintype O] [Fintype S] [Fintype C] [Fintype U]
    [Nonempty S] [Nonempty U] [Subsingleton U] (st : O → S → U) (ev : O → U → C → Prop) :
    prob (fun h : O × S × C => ev h.1 (st h.1 h.2.1) h.2.2) =
    prob (fun a : O × U × C => ev a.1 a.2.1 a.2.2) := by
  classical
  let u : U := Classical.choice ‹Nonempty U›
  rw [prob_mean, prob_mean, mean_product, mean_product (α := O) (β := U × C)]
  apply mean_congr
  intro o
  rw [mean_product,mean_product (α := U) (β := C)]
  change mean (fun s : S => mean (fun c => indicator (ev o (st o s) c))) =
    mean (fun i : U => mean (fun c => indicator (ev o i c)))
  have h1 (s : S) : st o s = u := Subsingleton.elim _ _
  calc
    _ = mean (fun _ : S => mean (fun c => indicator (ev o u c))) :=
      mean_congr (fun s => by rw [h1 s])
    _ = mean (fun c => indicator (ev o u c)) := mean_const _
    _ = mean (fun _ : U => mean (fun c => indicator (ev o u c))) := (mean_const _).symm
    _ = _ := mean_congr (fun i => by rw [Subsingleton.elim i u])

end
end PIRLB.Compression.Count



namespace PIRLB.Compression
open Scheme

/-- Evaluate an oracle tree while passing its query/answer history to the continuation. -/
def traceThen {X Y α β : Type} (c : OComp X Y α) (hist : List (X × Y))
    (next : α → List (X × Y) → OComp X Y β) : OComp X Y β :=
  match c with
  | .ret a => next a hist
  | .query x f => .query x fun y => traceThen (f y) (hist ++ [(x,y)]) next

private def qa {X Y α : Type} (O : X → Y) (c : OComp X Y α) : List (X × Y) :=
  (c.queries O).map fun x => (x,O x)

private theorem traceThen_eval {X Y α β : Type} (O : X → Y) (c : OComp X Y α)
    (hist : List (X × Y)) (next : α → List (X × Y) → OComp X Y β) :
    (traceThen c hist next).eval O = (next (c.eval O) (hist ++ qa O c)).eval O := by
  induction c generalizing hist with
  | ret a => simp [traceThen, OComp.eval, qa, OComp.queries]
  | query x f ih =>
    simp [traceThen, OComp.eval, qa, OComp.queries, ih, List.append_assoc]

private theorem traceThen_queries {X Y α β : Type} (O : X → Y) (c : OComp X Y α)
    (hist : List (X × Y)) (next : α → List (X × Y) → OComp X Y β) :
    (traceThen c hist next).queries O =
      c.queries O ++ (next (c.eval O) (hist ++ qa O c)).queries O := by
  induction c generalizing hist with
  | ret a => simp [traceThen, OComp.eval, qa, OComp.queries]
  | query x f ih =>
    simp [traceThen, OComp.eval, qa, OComp.queries, ih, List.append_assoc]

/-- An oracle query algorithm with an explicit worst-case budget. -/
def truncate {X Y α : Type} (fallback : α) : ℕ → OComp X Y α → OComp X Y α
  | _, .ret a => .ret a
  | 0, .query _ _ => .ret fallback
  | b+1, .query x f => .query x fun y => truncate fallback b (f y)

private theorem truncate_bounded {X Y α : Type} (fallback : α) (q : ℕ)
    (c : OComp X Y α) : (truncate fallback q c).QueryBounded q := by
  intro O
  induction q generalizing c with
  | zero => cases c <;> simp [truncate, OComp.queries]
  | succ q ih =>
    cases c with
    | ret a => simp [truncate, OComp.queries]
    | query x f => simpa [truncate, OComp.queries] using Nat.succ_le_succ (ih (f (O x)))

private theorem truncate_preserves {X Y α : Type} (fallback : α) (q : ℕ)
    (c : OComp X Y α) (O : X → Y) (h : (c.queries O).length ≤ q) :
    (truncate fallback q c).eval O = c.eval O := by
  induction q generalizing c with
  | zero => cases c <;> simp_all [truncate, OComp.queries, OComp.eval]
  | succ q ih =>
    cases c with
    | ret a => rfl
    | query x f => exact ih (f (O x)) (by simpa [OComp.queries] using h)

variable {n k s : ℕ}
abbrev RunExec (P : Scheme n k s) := Scheme.Exec P.X P.Y

def emptyExec (P : Scheme n k s) : RunExec P := ⟨[], [], []⟩

/-- Extend a server execution with the given client message. -/
def serverStep (P : Scheme n k s) (e : P.E) (O : P.X → P.Y)
    (x : RunExec P) (c : Bits) : RunExec P :=
  let cs := x.cmsgs ++ [c]
  let srv := P.server e cs x.srvQA
  ⟨cs, x.smsgs ++ [srv.eval O], x.srvQA ++ qa O srv⟩

/-- Replay the claimed client messages against the actual server oracle. -/
def replay (P : Scheme n k s) (e : P.E) (O : P.X → P.Y)
    (cs : List Bits) : RunExec P :=
  cs.foldl (serverStep P e O) (emptyExec P)

/-- Oracle algorithm computing a test on the result of the replay. -/
private def replayTree (P : Scheme n k s) (e : P.E)
    (g : RunExec P → Bool) (cs : List Bits) (x : RunExec P) : OComp P.X P.Y Bool :=
  match cs with
  | [] => .ret (g x)
  | c :: tl =>
    let acc := x.cmsgs ++ [c]
    traceThen (P.server e acc x.srvQA) x.srvQA
      fun msg hist => replayTree P e g tl ⟨acc, x.smsgs ++ [msg], hist⟩

private theorem replayTree_eval (P : Scheme n k s) (e : P.E)
    (g : RunExec P → Bool) (O : P.X → P.Y) (cs : List Bits) (x : RunExec P) :
    (replayTree P e g cs x).eval O = g (cs.foldl (serverStep P e O) x) := by
  induction cs generalizing x with
  | nil => rfl
  | cons c tl ih => simp only [replayTree, List.foldl_cons, traceThen_eval, ih]; rfl

private theorem replayTree_queries (P : Scheme n k s) (e : P.E)
    (g : RunExec P → Bool) (O : P.X → P.Y) (cs : List Bits) (x : RunExec P) :
    x.srvQA.length + ((replayTree P e g cs x).queries O).length =
      (cs.foldl (serverStep P e O) x).srvQA.length := by
  induction cs generalizing x with
  | nil => simp [replayTree, OComp.queries]
  | cons c tl ih =>
    simp only [replayTree, traceThen_queries, List.length_append, List.foldl_cons]
    rw [← ih]
    simp [serverStep, qa, Nat.add_assoc]

private theorem replay_iterate (P : Scheme n k s) (O : P.X → P.Y) (e : P.E)
    (st : Fin (2 ^ s)) (Q : Batch n k) (ωC : P.ΩC) (r : ℕ) :
    let x := (P.step O st Q ωC e)^[r] (emptyExec P)
    replay P e O x.cmsgs = x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply'] at *
    change replay P e O (_ ++ [_]) = _
    unfold replay at *
    rw [List.foldl_append, ih]
    rfl

theorem replay_exec (P : Scheme n k s) (O : P.X → P.Y) (e : P.E)
    (st : Fin (2 ^ s)) (Q : Batch n k) (ωC : P.ΩC) :
    replay P e O (P.exec O st Q ωC e).cmsgs = P.exec O st Q ωC e :=
  replay_iterate P O e st Q ωC P.rounds

/-- A bounded deterministic privacy test of the reconstructed server execution. -/
def srvTest (P : Scheme n k s) (q : ℕ) (g : P.E → RunExec P → Bool)
    (τ : List Bits × List Bits) (e : P.E) : OComp P.X P.Y Bool :=
  truncate false q (replayTree P e (g e) τ.1 (emptyExec P))

theorem srvTest_bounded (P : Scheme n k s) (q : ℕ) (g : P.E → RunExec P → Bool)
    (τ : List Bits × List Bits) (e : P.E) : (srvTest P q g τ e).QueryBounded q :=
  truncate_bounded _ _ _

theorem srvTest_honest (P : Scheme n k s) (q : ℕ) (g : P.E → RunExec P → Bool)
    (hq : P.SrvQueries q) (D : DB n) (Q : Batch n k) (ω : P.Coins) :
    let x := P.run D Q ω
    (srvTest P q g (x.cmsgs,x.smsgs) (P.enc D ω)).eval (P.oracle ω.1) = g (P.enc D ω) x := by
  let x := P.run D Q ω
  let e := P.enc D ω
  let O := P.oracle ω.1
  have hr : replay P e O x.cmsgs = x := replay_exec P O e _ _ _
  have hlen := replayTree_queries P e (g e) O x.cmsgs (emptyExec P)
  change 0 + _ = (replay P e O x.cmsgs).srvQA.length at hlen
  rw [zero_add, hr] at hlen
  change (truncate false q (replayTree P e (g e) x.cmsgs (emptyExec P))).eval O = g e x
  rw [truncate_preserves _ _ _ _ (hlen.trans_le (hq D Q ω)), replayTree_eval]
  exact congrArg (g e) hr

end PIRLB.Compression

namespace PIRLB.Compression
variable {n k s : ℕ}

/-- The client messages generated by replaying a list of server messages. -/
def clientMsgs (P : Scheme n k s) (O : P.X → P.Y) (st : Fin (2^s))
    (Q : Batch n k) (ωC : P.ΩC) (ss : List Bits) : List Bits :=
  (List.range ss.length).map fun i => (P.client st Q ωC (ss.take i)).eval O

private theorem clientMsgs_snoc (P : Scheme n k s) (O : P.X → P.Y) (st : Fin (2^s))
    (Q : Batch n k) (ωC : P.ΩC) (ss : List Bits) (b : Bits) :
    clientMsgs P O st Q ωC (ss ++ [b]) =
      clientMsgs P O st Q ωC ss ++ [(P.client st Q ωC ss).eval O] := by
  unfold clientMsgs
  simp only [List.length_append, List.length_singleton, List.range_succ, List.map_append,
    List.map_cons, List.map_nil, List.take_append_length]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.take_append_of_le_length (Nat.le_of_lt (List.mem_range.mp hi))]

private theorem replay_snoc (P : Scheme n k s) (O : P.X → P.Y) (e : P.E)
    (cs : List Bits) (c : Bits) :
    replay P e O (cs ++ [c]) = serverStep P e O (replay P e O cs) c := by
  simp [replay, List.foldl_append]

private theorem replay_lengths (P : Scheme n k s) (O : P.X → P.Y) (e : P.E)
    (cs : List Bits) : (replay P e O cs).cmsgs = cs ∧
      (replay P e O cs).smsgs.length = cs.length := by
  induction cs using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl⟩
  | append_singleton cs c ih => simp [replay_snoc, serverStep, ih.1, ih.2]

private theorem client_honest_iterate (P : Scheme n k s) (O : P.X → P.Y) (e : P.E)
    (st : Fin (2 ^ s)) (Q : Batch n k) (ωC : P.ΩC) (r : ℕ) :
    let x := (P.step O st Q ωC e)^[r] (emptyExec P)
    x.smsgs.length = r ∧ clientMsgs P O st Q ωC x.smsgs = x.cmsgs := by
  induction r with
  | zero => exact ⟨rfl,rfl⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [Scheme.step]
    rw [clientMsgs_snoc, ih.2]
    simp [ih.1]

private theorem honest_of_replay (P : Scheme n k s) (O : P.X → P.Y) (e : P.E)
    (st : Fin (2 ^ s)) (Q : Batch n k) (ωC : P.ΩC) (cs : List Bits)
    (h : clientMsgs P O st Q ωC (replay P e O cs).smsgs = cs) :
    (P.step O st Q ωC e)^[cs.length] (emptyExec P) = replay P e O cs := by
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton cs c ih =>
    rw [replay_snoc] at h ⊢
    change clientMsgs _ _ _ _ _ ((replay P e O cs).smsgs ++ [_]) = _ at h
    rw [clientMsgs_snoc] at h
    have hpre : clientMsgs P O st Q ωC (replay P e O cs).smsgs = cs := by
      simpa [List.dropLast_append_cons] using congrArg List.dropLast h
    rw [hpre] at h
    have hlast : (P.client st Q ωC (replay P e O cs).smsgs).eval O = c :=
      List.cons.inj (List.append_cancel_left h) |>.1
    simp only [List.length_append, List.length_singleton, Function.iterate_succ_apply', ih hpre]
    change serverStep P e O _ _ = serverStep P e O _ _
    rw [hlast]

theorem exec_eq_iff (P : Scheme n k s) (O : P.X → P.Y) (e : P.E)
    (st : Fin (2^s)) (Q : Batch n k) (ωC : P.ΩC) (x : RunExec P) :
    P.exec O st Q ωC e = x ↔ x.smsgs.length = P.rounds ∧
      clientMsgs P O st Q ωC x.smsgs = x.cmsgs ∧ replay P e O x.cmsgs = x := by
  constructor
  · rintro rfl
    have h := client_honest_iterate P O e st Q ωC P.rounds
    exact ⟨h.1, h.2, replay_exec P O e st Q ωC⟩
  · rintro ⟨hlen,hc,hr⟩
    have hrlen := (replay_lengths P O e x.cmsgs).2
    rw [hr, hlen] at hrlen
    have h := honest_of_replay P O e st Q ωC x.cmsgs (by simpa [hr] using hc)
    rwa [← hrlen, hr] at h

/-- The candidate oracle is consistent with all server query answers in a view. -/
def agrees {X Y : Type} (O : X → Y) (x : Scheme.Exec X Y) : Prop :=
  ∀ v ∈ x.srvQA, O v.1 = v.2

private theorem qa_agrees {X Y α : Type} (O : X → Y) (c : OComp X Y α) :
    ∀ v ∈ qa O c, O v.1 = v.2 := by
  intro v hv
  rcases List.mem_map.mp hv with ⟨i,_,rfl⟩
  rfl

private theorem qa_match {X Y α : Type} (O₀ O : X → Y) (c : OComp X Y α)
    (h : ∀ v ∈ qa O₀ c, O v.1 = v.2) :
    c.eval O = c.eval O₀ ∧ qa O c = qa O₀ c := by
  induction c with
  | ret a => exact ⟨rfl,rfl⟩
  | query x f ih =>
    have hx := h (x, O₀ x) (by simp [qa, OComp.queries])
    change O x = O₀ x at hx
    have ht := ih (O₀ x) (fun v hv => h v (by simp_all [qa, OComp.queries]))
    simp [qa, OComp.eval, OComp.queries, hx, ht.1] at *
    exact ht

theorem replay_agrees (P : Scheme n k s) (e : P.E) (O : P.X → P.Y) (cs : List Bits) :
    agrees O (replay P e O cs) := by
  induction cs using List.reverseRecOn with
  | nil => simp [agrees, replay, emptyExec]
  | append_singleton cs c ih =>
    rw [replay_snoc]
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ih v hv
    · exact qa_agrees O _ v hv

private theorem replay_match (P : Scheme n k s) (e : P.E) (O₀ O : P.X → P.Y)
    (cs : List Bits) (h : agrees O (replay P e O₀ cs)) :
    replay P e O cs = replay P e O₀ cs := by
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton cs c ih =>
    rw [replay_snoc] at h
    rw [replay_snoc, replay_snoc, ih (fun v hv => h v (List.mem_append_left _ hv))]
    let z := replay P e O₀ cs
    let srv := P.server e (z.cmsgs ++ [c]) z.srvQA
    have hs := qa_match O₀ O srv (fun v hv => h v (List.mem_append_right _ hv))
    change Scheme.Exec.mk _ (_ ++ [srv.eval O]) (_ ++ qa O srv) =
        Scheme.Exec.mk _ (_ ++ [srv.eval O₀]) (_ ++ qa O₀ srv)
    rw [hs.1, hs.2]

theorem replay_eq_iff_agrees (P : Scheme n k s) (e : P.E) (O : P.X → P.Y)
    (x : RunExec P) (h : ∃ O₀, replay P e O₀ x.cmsgs = x) :
    replay P e O x.cmsgs = x ↔ agrees O x := by
  constructor
  · intro he
    simpa [he] using replay_agrees P e O x.cmsgs
  · intro ha
    obtain ⟨O₀,h₀⟩ := h
    exact (replay_match P e O₀ O x.cmsgs (by simpa [h₀] using ha)).trans h₀

theorem exec_eq_iff_agrees (P : Scheme n k s) (O : P.X → P.Y) (e : P.E)
    (st : Fin (2^s)) (Q : Batch n k) (ωC : P.ΩC) (x : RunExec P)
    (h : ∃ O₀, replay P e O₀ x.cmsgs = x) :
    P.exec O st Q ωC e = x ↔ x.smsgs.length = P.rounds ∧
      clientMsgs P O st Q ωC x.smsgs = x.cmsgs ∧ agrees O x := by
  rw [exec_eq_iff, replay_eq_iff_agrees P e O x h]

end PIRLB.Compression



namespace PIRLB.Compression

noncomputable section
open Finset
open scoped BigOperators

/-- The uniform expectation on a nondependent finite sample space, interpreted as zero
on the empty type. -/
def mean {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

theorem mean_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (f : A → ℝ) (g : B → ℝ) (h : ∀ a, f a = g (e a)) :
    mean f = mean g := by
  unfold mean
  rw [Fintype.sum_equiv e f g h, Fintype.card_congr e]

theorem mean_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (f : A → ℝ) :
    mean (fun x : A × B => f x.1) = mean f := by
  have hB : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_prod, Nat.cast_mul]
  rw [mul_comm (Fintype.card A : ℝ)]
  exact mul_div_mul_left _ _ hB

/-- A uniform dependent product gives an exactly uniform draw from each coordinate. -/
theorem mean_eval {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [(i : I) → Fintype (X i)] [(i : I) → Nonempty (X i)] (i : I) (f : X i → ℝ) :
    mean (fun table : ∀ j, X j => f (table i)) = mean f := by
  classical
  let B := (j : {j : I // j ≠ i}) → X j
  calc
    _ = mean (fun p : X i × B => f p.1) :=
      mean_equiv (Equiv.piSplitAt i X) _ _ (fun _ => rfl)
    _ = _ := mean_fst f

/-- A uniform table answering every nonempty constraint by an admissible value. -/
abbrev SamplerTable (A : Type*) := (S : {S : Finset A // S.Nonempty}) → ↥S.val

instance sampler_nonempty {A : Type*} : Nonempty (SamplerTable A) :=
  ⟨fun S => ⟨S.property.choose, S.property.choose_spec⟩⟩

noncomputable instance sampler_fintype {A : Type*} [Fintype A] : Fintype (SamplerTable A) := by
  classical
  unfold SamplerTable
  infer_instance

/-- A draw with an explicit fallback makes selection a total function for every constraint. -/
def sample {A : Type*} (r : SamplerTable A) (S : Finset A) (fallback : A) : A := by
  classical
  exact if h : S.Nonempty then (r ⟨S,h⟩).val else fallback

@[simp] theorem sample_empty {A : Type*} (r : SamplerTable A) (fallback : A) :
    sample r ∅ fallback = fallback := by classical simp [sample]

theorem sample_mem {A : Type*} (r : SamplerTable A) {S : Finset A} (hS : S.Nonempty)
    (fallback : A) : sample r S fallback ∈ S := by classical simp [sample, hS]

theorem mean_sample {A : Type*} [Fintype A] (S : Finset A) (hS : S.Nonempty)
    (fallback : A) (f : A → ℝ) :
    mean (fun r : SamplerTable A => f (sample r S fallback)) =
      mean (fun x : ↥S => f x.val) := by
  classical
  letI : (s : {s : Finset A // s.Nonempty}) → Nonempty ↥s.val :=
    fun s => ⟨s.property.choose,s.property.choose_spec⟩
  simpa only [sample, dif_pos hS] using
    (mean_eval (X := fun s : {s : Finset A // s.Nonempty} => ↥s.val) ⟨S,hS⟩
      (fun x => f x.val))

theorem mean_subtype {A : Type*} (S : Finset A) (f : A → ℝ) :
    mean (fun x : ↥S => f x.val) = (∑ x ∈ S, f x) / S.card := by
  classical
  simp only [mean, Fintype.card_coe, Finset.univ_eq_attach, Finset.sum_attach S f]


/-- Finite-event probability and averaging use the same normalization. -/
theorem prob_eq_mean {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] :
    prob P = mean (fun a => if P a then 1 else 0) := by
  classical
  unfold prob mean
  rw [Finset.sum_boole]
  congr 3
  ext a
  simp

theorem prob_not {A : Type*} [Fintype A] [Nonempty A] (P : A → Prop) :
    prob (fun a => ¬P a) = 1 - prob P := by
  classical
  have hc : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [prob_eq_mean, prob_eq_mean]
  have step (a : A) : (if ¬P a then (1:ℝ) else 0) = 1 - (if P a then 1 else 0) := by
    by_cases h : P a <;> simp [h]
  simp only [mean, step, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, sub_div, div_self hc]

theorem mean_iid_product {A : Type*} [Fintype A] (L : ℕ) (f : A → ℝ) :
    mean (fun t : Fin L → A => ∏ i, f (t i)) = (mean f)^L := by
  classical
  have e := Fintype.prod_sum (fun (_ : Fin L) (a : A) => f a)
  simp only [prod_const, card_univ, Fintype.card_fin] at e
  simp only [mean, div_pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, e]

theorem prob_iid_all {A : Type*} [Fintype A] (L : ℕ) (P : A → Prop) :
    prob (fun t : Fin L → A => ∀ i, P (t i)) = (prob P)^L := by
  classical
  rw [prob_eq_mean, prob_eq_mean, ← mean_iid_product]
  congr 1
  funext t
  rw [Fintype.prod_boole]
  by_cases h : ∀ i, P (t i) <;> simp [h]

theorem prob_iid_any {A : Type*} [Fintype A] [Nonempty A] (L : ℕ) (P : A → Prop) :
    prob (fun t : Fin L → A => ∃ i, P (t i)) = 1 - (1-prob P)^L := by
  classical
  calc
    _ = prob (fun t : Fin L → A => ¬∀ i, ¬ P (t i)) := by simp
    _ = 1 - prob (fun t : Fin L → A => ∀ i, ¬P (t i)) := prob_not _
    _ = _ := by rw [prob_iid_all L (fun a => ¬P a), prob_not]

/-- The probability of a successful conditional draw, with the convention used by
the totalized sampler on an empty set. -/
def sampleMass {A : Type*} (S : Finset A) (fallback : A) (hit : A → Prop) : ℝ := by
  classical
  exact if S.Nonempty then ((S.filter hit).card : ℝ) / S.card
    else if hit fallback then 1 else 0

theorem prob_sample {A : Type*} [Fintype A] (S : Finset A) (fallback : A) (hit : A → Prop) :
    prob (fun r : SamplerTable A => hit (sample r S fallback)) = sampleMass S fallback hit := by
  classical
  by_cases hS : S.Nonempty
  · rw [prob_eq_mean]
    have h := mean_sample S hS fallback (fun x => if hit x then (1:ℝ) else 0)
    rw [h, mean_subtype S (fun x => if hit x then (1:ℝ) else 0), Finset.sum_boole]
    simp only [sampleMass, if_pos hS]
  · have hc : (Fintype.card (SamplerTable A) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    by_cases hx : hit fallback
    · have h (r : SamplerTable A) : hit (sample r S fallback) := by simpa [sample, hS] using hx
      have ht : (univ.filter (fun r : SamplerTable A => hit (sample r S fallback))) = univ := by
        ext r
        simp [h r]
      unfold prob
      rw [ht, Finset.card_univ, div_self hc]
      simp [sampleMass,hS,hx]
    · simp [prob, sample, sampleMass, hS, hx]

theorem sample_iid_hit {A : Type*} [Fintype A] (L : ℕ) (S : Finset A)
    (fallback : A) (hit : A → Prop) :
    prob (fun rs : Fin L → SamplerTable A => ∃ i, hit (sample (rs i) S fallback)) =
      1 - (1 - sampleMass S fallback hit)^L := by
  rw [prob_iid_any L (fun r : SamplerTable A => hit (sample r S fallback)), prob_sample]

theorem sampleMass_eq {A : Type*} (S : Finset A) (hS : S.Nonempty)
    (fallback : A) (hit : A → Prop) [DecidablePred hit] :
    sampleMass S fallback hit = ((S.filter hit).card : ℝ) / S.card := by
  classical
  simp only [sampleMass, if_pos hS]
  congr 3
  ext a
  simp

theorem sampleMass_nonneg {A : Type*} (S : Finset A) (fallback : A) (hit : A → Prop) :
    0 ≤ sampleMass S fallback hit := by
  classical
  unfold sampleMass
  split
  · positivity
  · split <;> norm_num

theorem sampleMass_le_one {A : Type*} (S : Finset A) (fallback : A) (hit : A → Prop) :
    sampleMass S fallback hit ≤ 1 := by
  classical
  unfold sampleMass
  split
  · rename_i h
    apply (div_le_one (by exact_mod_cast h.card_pos : (0:ℝ)<S.card)).mpr
    exact_mod_cast Finset.card_filter_le S hit
  · split <;> norm_num

theorem sampleMass_ge_ratio {A : Type*} (S : Finset A) (fallback : A)
    (hit : A → Prop) [DecidablePred hit] :
    ((S.filter hit).card : ℝ) / S.card ≤ sampleMass S fallback hit := by
  classical
  by_cases h : S.Nonempty
  · exact (sampleMass_eq S h fallback hit).ge
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simpa using sampleMass_nonneg (∅ : Finset A) fallback hit

end
end PIRLB.Compression



namespace PIRLB.ListDecoding

/-- The probability of seeing no successes, multiplied by one plus the expected
number of successes, is at most one.  This version has no denominator. -/
theorem miss_mul_le_one (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) (L : ℕ) :
    (1 - z)^L * (1 + (L : ℝ) * z) ≤ 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      _ = (1 - z)^L * (1 + (L : ℝ)*z) -
          (1 - z)^L * ((L : ℝ) + 1) * z^2 := by ring
      _ ≤ _ := by
        have h : 0 ≤ (1 - z)^L * ((L : ℝ) + 1) * z^2 :=
          mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hz') L) (by positivity))
            (sq_nonneg _)
        linarith

/-- Honest success mass in one cell is covered, up to its weighted proposal
mass divided by the list length.  All masses can have a common arbitrary scale. -/
theorem one_cell {p g q M z : ℝ} {L : ℕ}
    (hL : 0 < L) (hM : 0 ≤ M) (hq : 0 ≤ q)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hgp : g ≤ p) (hgq : g ≤ M*q*z) :
    g ≤ p * (1 - (1-z)^L) + (M / (L : ℝ)) * q := by
  have hy : 0 ≤ (1-z)^L := pow_nonneg (sub_nonneg.mpr hz') L
  have hy' : (1-z)^L ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hz') (by linarith)
  have hweight : z * (1-z)^L * (L : ℝ) ≤ 1 := by
    nlinarith only [miss_mul_le_one z hz hz' L, hy]
  have hloss : g * (1-z)^L ≤ M*q / (L : ℝ) := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hL)).2
    calc
      _ ≤ M*q*z * (1-z)^L * (L : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgq hy) (by positivity)
      _ = (M*q) * (z * (1-z)^L * (L : ℝ)) := by ring
      _ ≤ (M*q) * 1 := mul_le_mul_of_nonneg_left hweight (mul_nonneg hM hq)
      _ = _ := mul_one _
  calc
    g = g*(1-(1-z)^L) + g*(1-z)^L := by ring
    _ ≤ p*(1-(1-z)^L) + M*q/(L : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_right hgp (sub_nonneg.mpr hy')) hloss
    _ = _ := by ring

/-- Sum the cell bound.  A common scaling of all three masses is allowed. -/
theorem weighted_list_bound {C : Type*} [Fintype C] (p g q z : C → ℝ)
    {M W : ℝ} {L : ℕ} (hL : 0 < L) (hM : 0 ≤ M)
    (hq : ∀ c, 0 ≤ q c) (hz : ∀ c, 0 ≤ z c ∧ z c ≤ 1)
    (hgp : ∀ c, g c ≤ p c) (hgq : ∀ c, g c ≤ M * q c * z c)
    (hweight : ∑ c, q c ≤ W) :
    (∑ c, g c) - (M / (L : ℝ)) * W ≤ ∑ c, p c * (1 - (1 - z c)^L) := by
  classical
  apply sub_le_iff_le_add.mpr
  calc
    _ ≤ ∑ c, (p c * (1 - (1-z c)^L) + (M/(L:ℝ))*q c) := by
      apply Finset.sum_le_sum
      intro c _
      exact one_cell hL hM (hq c) (hz c).1 (hz c).2 (hgp c) (hgq c)
    _ = (∑ c, p c * (1 - (1-z c)^L)) + (M/(L:ℝ))*(∑ c, q c) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left hweight (div_nonneg hM (by positivity))) _

/-- For a singleton list, exact sampling of the honest conditional law gives
the original honest success with no additive loss. -/
theorem singleton_list_bound {C : Type*} [Fintype C] (p g z : C → ℝ)
    (hexact : ∀ c, g c ≤ p c * z c) :
    (∑ c, g c) ≤ ∑ c, p c * (1 - (1 - z c)^1) := by
  apply Finset.sum_le_sum
  intro c _
  simpa using hexact c

end PIRLB.ListDecoding

namespace PIRLB.ListDecoding

/-- The finite-list loss in the mission's parametrization is at most its
allowed state-dependent error. -/
theorem hint_loss_le (s : ℕ) :
    (2:ℝ)^s / (2:ℝ)^(3*s) ≤ (2:ℝ) ^ (1 - (s : ℤ)) := by
  have hp : 0 < (2:ℝ)^s := by positivity
  rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, zpow_natCast]
  rw [show 3*s=s+s+s by omega, pow_add, pow_add]
  apply (div_le_div_iff₀ (by positivity) hp).2
  have hp1 : 1 ≤ (2:ℝ)^s := one_le_pow₀ (by norm_num)
  calc
    (2:ℝ)^s * (2:ℝ)^s = ((2:ℝ)^s*(2:ℝ)^s)*1 := by ring
    _ ≤ ((2:ℝ)^s*(2:ℝ)^s)*((2:ℝ)^s) :=
      mul_le_mul_of_nonneg_left hp1 (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hp.le hp.le) hp.le]

end PIRLB.ListDecoding



namespace PIRLB.Compression
open Finset
noncomputable section
variable {n k s : ℕ}

abbrev Raw (P : Scheme n k s) := P.ΩO × Fin (2^s) × P.ΩC
abbrev HC (P : Scheme n k s) := P.ΩO × P.ΩS × P.ΩC
abbrev Rows (P : Scheme n k s) := Fin (2^(3*s)) → SamplerTable (Raw P)

def honestRaw (P : Scheme n k s) (e : P.E) (w : HC P) : Raw P :=
  (w.1, P.setup (P.oracle w.1) e w.2.1, w.2.2)

def rawExec (P : Scheme n k s) (e : P.E) (Q : Batch n k) (a : Raw P) : RunExec P :=
  P.exec (P.oracle a.1) a.2.1 Q a.2.2 e

def honestExec (P : Scheme n k s) (e : P.E) (Q : Batch n k) (w : HC P) : RunExec P :=
  rawExec P e Q (honestRaw P e w)

def replayOutput (P : Scheme n k s) (Q : Batch n k) (x : RunExec P) (a : Raw P) : Fin k → Bool :=
  (P.output a.2.1 Q a.2.2 x.smsgs).eval (P.oracle a.1)

def honestAnswer (P : Scheme n k s) (e : P.E) (Q : Batch n k) (w : HC P) : Fin k → Bool :=
  replayOutput P Q (honestExec P e Q w) (honestRaw P e w)

def proposals (P : Scheme n k s) (Q : Batch n k) (x : RunExec P) : Finset (Raw P) := by
  classical
  exact univ.filter fun a => x.smsgs.length = P.rounds ∧
    clientMsgs P (P.oracle a.1) a.2.1 Q a.2.2 x.smsgs = x.cmsgs ∧ agrees (P.oracle a.1) x

def fallbackRaw (P : Scheme n k s) : Raw P := Classical.choice inferInstance

def hintOutput (P : Scheme n k s) (Q : Batch n k) (x : RunExec P)
    (rs : Rows P) (i : Fin (2^(3*s))) : Fin k → Bool :=
  replayOutput P Q x (sample (rs i) (proposals P Q x) (fallbackRaw P))

def hit (P : Scheme n k s) (Q : Batch n k) (x : RunExec P)
    (y : Fin k → Bool) (rs : Rows P) : Prop := ∃ i, hintOutput P Q x rs i = y

private theorem proposals_eq (P : Scheme n k s) (e : P.E) (Q : Batch n k) (x : RunExec P)
    (hx : ∃ a, rawExec P e Q a = x) :
    ∀ a, a ∈ proposals P Q x ↔ rawExec P e Q a = x := by
  classical
  obtain ⟨b, hb⟩ := hx
  have hrep : ∃ O₀, replay P e O₀ x.cmsgs = x := by
    refine ⟨P.oracle b.1, ?_⟩
    rw [← hb]
    exact replay_exec .. 
  intro a
  simpa only [proposals, mem_filter, mem_univ, true_and, rawExec] using
    (exec_eq_iff_agrees P (P.oracle a.1) e a.2.1 Q a.2.2 x hrep).symm

private theorem guess_general (P : Scheme n k s) (e : P.E) (E : Raw P → Prop) :
    prob (fun w : HC P => E (honestRaw P e w)) ≤ (2 : ℝ)^s * prob E := by
  simpa [honestRaw] using Count.guessing
    (fun o σ => P.setup (P.oracle o) e σ) (fun o u c => E (o,u,c))

private theorem guess_general_zero (P : Scheme n k s) (e : P.E) (E : Raw P → Prop) (hs : s=0) :
    prob (fun w : HC P => E (honestRaw P e w)) = prob E := by
  subst s
  let _ : Subsingleton (Fin (2^0)) := inferInstanceAs (Subsingleton (Fin 1))
  exact Count.guessing_exact
    (fun o σ => P.setup (P.oracle o) e σ) (fun o u c => E (o,u,c))

private def cellMass (P : Scheme n k s) (Q : Batch n k) (x : RunExec P) (y : Fin k → Bool) : ℝ :=
  sampleMass (proposals P Q x) (fallbackRaw P) (fun a => replayOutput P Q x a = y)

private theorem raw_joint (P : Scheme n k s) (e : P.E) (Q : Batch n k) (x : RunExec P)
    (y : Fin k → Bool) (hx : ∃ a, rawExec P e Q a = x) :
    prob (fun a => rawExec P e Q a = x ∧ replayOutput P Q x a = y) =
      prob (fun a => rawExec P e Q a = x) * cellMass P Q x y := by
  classical
  have hh := proposals_eq P e Q x hx
  obtain ⟨b,hb⟩ := hx
  have hS : (proposals P Q x).Nonempty := ⟨b, (hh b).mpr hb⟩
  have hS0 : ((proposals P Q x).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hS).ne'
  have hraw : (univ.filter fun a : Raw P => rawExec P e Q a = x) = proposals P Q x := by
    ext a; simpa using (hh a).symm
  unfold cellMass
  rw [sampleMass_eq _ hS]
  simp only [prob,hraw]
  field_simp
  norm_cast
  congr 1
  ext a
  simp [hh]

private theorem honest_joint (P : Scheme n k s) (e : P.E) (Q : Batch n k) (x : RunExec P)
    (y : Fin k → Bool) :
    prob (fun w => honestExec P e Q w = x ∧ honestAnswer P e Q w = y) =
      prob (fun w => rawExec P e Q (honestRaw P e w) = x ∧
                   replayOutput P Q x (honestRaw P e w) = y) := by
  congr 1
  funext w
  apply propext
  change (honestExec P e Q w = x ∧
    replayOutput P Q (honestExec P e Q w) (honestRaw P e w) = y) ↔
    (honestExec P e Q w = x ∧ replayOutput P Q x (honestRaw P e w) = y)
  constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨h,by simpa [h] using h'⟩

theorem self_hit (P : Scheme n k s) (e : P.E) (Q : Batch n k) (y : Fin k → Bool) :
    prob (fun w : HC P => honestAnswer P e Q w = y) -
      (if s=0 then 0 else (2:ℝ)^s / (2:ℝ)^(3*s)) ≤
      prob (fun rw : Rows P × HC P => hit P Q (honestExec P e Q rw.2) y rw.1) := by
  classical
  let Xs := univ.image (rawExec P e Q)
  let p (x : RunExec P) := prob (fun w => honestExec P e Q w = x)
  let g (x : RunExec P) := prob (fun w => honestExec P e Q w = x ∧ honestAnswer P e Q w = y)
  let q (x : RunExec P) := prob (fun a => rawExec P e Q a = x)
  let loss := if s=0 then 0 else (2:ℝ)^s / (2:ℝ)^(3*s)
  have hrawmem (a : Raw P) : rawExec P e Q a ∈ Xs := mem_image_of_mem _ (mem_univ a)
  have hhonmem (w : HC P) : honestExec P e Q w ∈ Xs := hrawmem _
  have hcell (x : RunExec P) (hx : x ∈ Xs) :
      g x ≤ p x * prob (hit P Q x y) + loss * q x := by
    have hx' : ∃ a, rawExec P e Q a = x := by simpa [Xs] using hx
    let z := cellMass P Q x y
    have hz := raw_joint P e Q x y hx'
    change _ = q x * z at hz
    have hprob : prob (hit P Q x y) = 1-(1-z)^(2^(3*s)) := 
      sample_iid_hit (2^(3*s)) (proposals P Q x) (fallbackRaw P) (fun a => replayOutput P Q x a = y)
    by_cases hs : s=0
    · have hpq : p x = q x := guess_general_zero P e (fun a => rawExec P e Q a=x) hs
      have hgq : g x = q x * z := by
        rw [← hz]
        exact (honest_joint P e Q x y).trans <|
          guess_general_zero P e (fun a => rawExec P e Q a=x ∧ replayOutput P Q x a=y) hs
      simp [loss,hs,hprob,hpq,hgq]
    · rw [hprob]
      have hgq : g x ≤ (2:ℝ)^s * q x * z := by
        rw [mul_assoc, ← hz]
        exact (honest_joint P e Q x y).trans_le <|
          guess_general P e (fun a => rawExec P e Q a=x ∧ replayOutput P Q x a=y)
      have hgp : g x ≤ p x := Count.prob_le_of_imp _ _ fun _ h => h.1
      have h := PIRLB.ListDecoding.one_cell (p := p x) (g := g x) (q := q x)
        (M := (2:ℝ)^s) (L := 2^(3*s)) (z := z)
        (by positivity) (by positivity) (Count.prob_nonneg _)
        (sampleMass_nonneg ..) (sampleMass_le_one ..) hgp hgq
      simpa [loss,hs] using h
  have htot := Finset.sum_le_sum hcell
  have hg : ∑ x ∈ Xs, g x = prob (fun w : HC P => honestAnswer P e Q w = y) :=
    Count.sum_partition _ Xs hhonmem _
  have hq : ∑ x ∈ Xs, q x = 1 := Count.sum_key _ Xs hrawmem
  have hh : ∑ x ∈ Xs, p x * prob (hit P Q x y) =
      prob (fun rw : Rows P × HC P => hit P Q (honestExec P e Q rw.2) y rw.1) :=
    Count.mix _ Xs hhonmem (fun x => hit P Q x y)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hq,mul_one,hh,hg] at htot
  exact sub_le_iff_le_add.mpr htot

end
end PIRLB.Compression



namespace PIRLB.Compression

noncomputable section

theorem finite_range_code {A B : Type*} [Fintype A] (fallback : B)
    (f : A → B) (t : ℕ) (ht : (Set.range f).ncard ≤ 2^t) :
    ∃ enc : A → Fin (2^t), ∃ dec : Fin (2^t) → B, ∀ a, dec (enc a) = f a := by
  classical
  letI : Fintype (Set.range f) := Fintype.ofFinite _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Set.range f) (β := Fin (2^t)) (by simpa using ht)
  let unpack (i : Fin (2^t)) : B :=
    if h : ∃ x : Set.range f, e x = i then (Classical.choose h).val else fallback
  refine ⟨fun a => e ⟨f a, a, rfl⟩, unpack, ?_⟩
  intro a
  let x : Set.range f := ⟨f a,a,rfl⟩
  have hx : ∃ y, e y = e x := ⟨x,rfl⟩
  change unpack (e x) = x.val
  simpa only [unpack, dif_pos hx] using congrArg Subtype.val (e.injective (Classical.choose_spec hx))

private theorem round_answers {n k s : ℕ} (P : Scheme n k s) (O : P.X → P.Y)
    (st : Fin (2^s)) (Q : Batch n k) (wc : P.ΩC) (e : P.E) (m : ℕ) :
    ∀ z ∈ ((P.step O st Q wc e)^[m] ⟨[],[],[]⟩).srvQA, z.2 = O z.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    intro z hz
    simp only [Scheme.step, List.mem_append, List.mem_map] at hz
    rcases hz with h | ⟨a,_,rfl⟩
    · exact ih z h
    · rfl

private def unpackView {X Y : Type} (O : X → Y) (v : List Bits × List Bits × List X) :
    Scheme.Exec X Y := ⟨v.1,v.2.1,v.2.2.map fun i => (i,O i)⟩

private theorem unpack_run {n k s : ℕ} (P : Scheme n k s) (D : DB n) (Q : Batch n k)
    (w : P.Coins) : unpackView (P.oracle w.1) (P.view (P.run D Q w)) = P.run D Q w := by
  let x := P.run D Q w
  have hp : ∀ z ∈ x.srvQA, z.2 = P.oracle w.1 z.1 :=
    round_answers P _ _ _ _ _ _
  change unpackView _ (P.view x) = x
  generalize x = u at hp ⊢
  rcases u with ⟨cs,ss,qa⟩
  simp only [unpackView, Scheme.view, List.map_map, Scheme.Exec.mk.injEq, true_and]
  calc
    _ = qa.map id := List.map_congr_left (l := qa) (f := (fun i => (i,P.oracle w.1 i)) ∘ Prod.fst)
      (g := id) (fun z hz => Prod.ext rfl (hp z hz).symm)
    _ = _ := List.map_id qa

theorem view_code {n k s t : ℕ} (P : Scheme n k s) (hview : P.ViewBits t)
    (Q₀ : Batch n k) :
    ∃ enc : P.Coins → DB n → Fin (2^t),
    ∃ dec : P.Coins → Fin (2^t) → Scheme.Exec P.X P.Y,
      ∀ w d, dec w (enc w d) = P.run d Q₀ w := by
  classical
  let f (o : P.ΩO) (a : DB n × Batch n k × P.ΩI × P.ΩS × P.ΩC) :=
    P.view (P.run a.1 a.2.1 (o,a.2.2))
  have hx (o : P.ΩO) := finite_range_code ([],[],[]) (f o) t (hview o)
  choose enc dec hc using hx
  refine ⟨fun w d => enc w.1 (d,Q₀,w.2),
    fun w a => unpackView (P.oracle w.1) (dec w.1 a), ?_⟩
  intro w d
  change unpackView (P.oracle w.1) (dec w.1 (enc w.1 (d,Q₀,w.2))) = _
  rw [hc]
  exact unpack_run P d Q₀ w

end
end PIRLB.Compression



namespace PIRLB.Compression
open Finset

noncomputable def uniformMean {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

theorem prob_slice {A B : Type*} [Fintype A] [Fintype B] (f : A × B → Prop) :
    prob f = uniformMean (fun a => prob (fun b => f (a,b))) := by
  classical
  simp only [uniformMean, prob, ← Finset.sum_boole (R := ℝ), Fintype.sum_prod_type,
    ← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul, mul_comm]

theorem prob_reindex {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → Prop) :
    prob (fun a => f (e a)) = prob f := by
  classical
  simp only [prob, ← Finset.sum_boole (R := ℝ), Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem mean_mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)

theorem mean_minus {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (u : ℝ) :
    uniformMean (fun a => f a-u) = uniformMean f-u := by
  unfold uniformMean
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_sub_distrib, sub_div, h]

theorem mean_const' {A : Type*} [Fintype A] [Nonempty A] (v : ℝ) :
    uniformMean (fun _ : A => v) = v := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniformMean,h]

private def separateInit {n k s : ℕ} (P : Scheme n k s) :
    P.Coins ≃ P.ΩI × (P.ΩO × P.ΩS × P.ΩC) :=
  ⟨fun w => (w.2.1,w.1,w.2.2),fun w => (w.2.1,w.1,w.2.2),fun _ => rfl,fun _ => rfl⟩

private def separateInitR {n k s : ℕ} (P : Scheme n k s) (R : Type) :
    (R × P.Coins) ≃ P.ΩI × (R × (P.ΩO × P.ΩS × P.ΩC)) :=
  ⟨fun w => (w.2.2.1,w.1,w.2.1,w.2.2.2),fun w => (w.2.1,w.2.2.1,w.1,w.2.2.2),
    fun _ => rfl,fun _ => rfl⟩

set_option maxHeartbeats 600000 in
theorem lift_init {n k s : ℕ} (P : Scheme n k s) {R : Type} [Fintype R]
    (hfree : P.OracleFree) (D : DB n) (loss : ℝ)
    (a : P.E → P.ΩO × P.ΩS × P.ΩC → Prop)
    (b : R → P.E → P.ΩO × P.ΩS × P.ΩC → Prop)
    (h : ∀ e, prob (a e) - loss ≤ prob (fun w : R × (P.ΩO × P.ΩS × P.ΩC) =>
      b w.1 e w.2)) :
    prob (fun w : P.Coins => a (P.enc D w) (w.1,w.2.2)) - loss ≤
    prob (fun w : R × P.Coins => b w.1 (P.enc D w.2) (w.2.1,w.2.2.2)) := by
  classical
  let E (u : P.ΩI) := P.init (P.oracle (Classical.arbitrary P.ΩO)) u D
  have he (w : P.Coins) : P.enc D w = E w.2.1 := hfree _ _ _ _
  simp_rw [he]
  have ha : prob (fun w : P.Coins => a (E w.2.1) (w.1,w.2.2)) =
      prob (fun v : P.ΩI × (P.ΩO × P.ΩS × P.ΩC) => a (E v.1) v.2) :=
    prob_reindex (separateInit P) (fun v => a (E v.1) v.2)
  have hb : prob (fun w : R × P.Coins => b w.1 (E w.2.2.1) (w.2.1,w.2.2.2)) =
      prob (fun v : P.ΩI × (R × P.ΩO × P.ΩS × P.ΩC) => b v.2.1 (E v.1) v.2.2) :=
    prob_reindex (separateInitR P R) (fun v => b v.2.1 (E v.1) v.2.2)
  rw [ha,hb]
  rw [prob_slice, prob_slice (fun v : P.ΩI × (R × P.ΩO × P.ΩS × P.ΩC) => b v.2.1 (E v.1) v.2.2), ← mean_minus]
  exact mean_mono fun i => h (E i)

theorem average_inputs {n k : ℕ} {R : Type} [Fintype R] (hn : 0<n)
    (z : ℝ) (good : R → DB n → Batch n k → Prop)
    (h : ∀ d q, z ≤ prob (fun r => good r d q)) :
    z ≤ prob (fun w : R × DB n × Batch n k => good w.1 w.2.1 w.2.2) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have he : prob (fun w : R × DB n × Batch n k => good w.1 w.2.1 w.2.2) =
      prob (fun w : (DB n × Batch n k) × R => good w.2 w.1.1 w.1.2) :=
    prob_reindex (Equiv.prodComm R (DB n × Batch n k)) (fun w => good w.2 w.1.1 w.1.2)
  rw [he, prob_slice, ← mean_const' (A := DB n × Batch n k) z]
  exact mean_mono (fun w => h w.1 w.2)

end PIRLB.Compression



namespace PIRLB.ListDecoding

/-- A list of candidate reconstructions becomes a dual PIR with a hint that
specifies a correct list entry whenever one exists. -/
theorem list_to_dual {n k t h : ℕ} {R : Type} [Fintype R] [Nonempty R]
    (adv : R → DB n → Fin (2^t))
    (outs : R → Batch n k → Fin (2^t) → Fin (2^h) → Fin k → Bool) :
    ∃ T : DualPIR n k t h, T.success = prob (fun w : R × DB n × Batch n k =>
      ∃ i, outs w.1 w.2.2 (adv w.1 w.2.1) i = read w.2.1 w.2.2) := by
  classical
  let choose (r : R) (d : DB n) (q : Batch n k) (a : Fin (2^t)) : Fin (2^h) :=
    if e : ∃ i, outs r q a i = read d q then Classical.choose e else 0
  let T : DualPIR n k t h :=
    { R := R, advice := adv, hint := choose, recon := outs }
  refine ⟨T, ?_⟩
  change prob (fun w : R × DB n × Batch n k =>
    outs w.1 w.2.2 (adv w.1 w.2.1) (choose w.1 w.2.1 w.2.2 (adv w.1 w.2.1)) =
      read w.2.1 w.2.2) = _
  apply congrArg prob
  funext w
  apply propext
  constructor
  · exact fun hw => ⟨_, hw⟩
  · intro he
    simpa only [choose, dif_pos he] using Classical.choose_spec he

end PIRLB.ListDecoding



open Finset
namespace PIRLB

private theorem prob_uniform_pair {A B : Type*} [Fintype A] [Fintype B]
    (event : A × B → Prop) :
    prob event = (∑ a, prob fun b => event (a,b)) / Fintype.card A := by
  classical
  simp only [prob, ← Finset.sum_boole (R := ℝ), Fintype.sum_prod_type,
    ← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul, mul_comm]

private theorem prob_false_eq_compl {B : Type*} [Fintype B] [Nonempty B]
    (f : B → Bool) :
    prob (fun b => f b = false) = 1 - prob (fun b => f b = true) := by
  classical
  have hc : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let a := fun b : B => if f b = true then (1:ℝ) else 0
  have he : prob (fun b => f b = false) = (∑ b, (1-a b)) / Fintype.card B := by
    unfold prob
    rw [← Finset.sum_boole (R := ℝ)]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : f b = false <;> simp [a,hb, Bool.eq_true_of_not_eq_false, Bool.eq_false_of_not_eq_true]
  calc
    _ = (∑ b, (1-a b)) / Fintype.card B := he
    _ = 1 - (∑ b, a b) / Fintype.card B := by
      simp [Finset.sum_sub_distrib, sub_div, hc]
    _ = _ := by
      simp [prob,a, Finset.sum_boole]
      congr 1
      ext b
      simp

private theorem prob_uniform_challenge {B : Type*} [Fintype B] [Nonempty B]
    (f₀ f₁ : B → Bool) :
    prob (fun x : Bool × B => (if x.1 then f₁ x.2 else f₀ x.2) = x.1) =
      (1 + prob (fun b => f₁ b = true) - prob (fun b => f₀ b = true)) / 2 := by
  rw [prob_uniform_pair, Fintype.sum_bool]
  change (prob (fun b => f₁ b = true) + prob (fun b => f₀ b = false)) / (Fintype.card Bool : ℝ) = _
  rw [Fintype.card_bool]
  push_cast
  rw [prob_false_eq_compl]
  ring

namespace Scheme
variable {n k s : ℕ} (P : Scheme n k s)

/-- The Boolean verdict of a server-side test on one online execution. -/
def testOut (A : List Bits × List Bits → P.E → OComp P.X P.Y Bool)
    (D : DB n) (Q : Batch n k) (ω : P.Coins) : Bool :=
  let x := P.run D Q ω
  (A (x.cmsgs, x.smsgs) (P.enc D ω)).eval (P.oracle ω.1)

/-- Converting the uniform challenge game into an additive bound on an event. -/
theorem private_test {δ : ℝ} {q : ℕ} (hp : P.Private δ q)
    (D : DB n) (Q₀ Q₁ : Batch n k)
    (A : List Bits × List Bits → P.E → OComp P.X P.Y Bool)
    (hb : ∀ τ e, (A τ e).QueryBounded q) :
    prob (fun ω => P.testOut A D Q₁ ω = true) ≤
      prob (fun ω => P.testOut A D Q₀ ω = true) + 2 * δ := by
  have h := hp D Q₀ Q₁ A hb
  have he : prob (fun x : Bool × P.Coins =>
      (if x.1 then P.testOut A D Q₁ x.2 else P.testOut A D Q₀ x.2) = x.1) ≤
      1 / 2 + δ := by
    convert h using 1
    congr 1
    funext ⟨b,ω⟩
    cases b <;> rfl
  rw [prob_uniform_challenge] at he
  linarith

/-- Privacy transfer for an independent finite random choice of a q-query test. -/
theorem private_random_test {R : Type*} [Fintype R] [Nonempty R]
    {δ : ℝ} {q : ℕ} (hp : P.Private δ q)
    (D : DB n) (Q₀ Q₁ : Batch n k)
    (A : R → List Bits × List Bits → P.E → OComp P.X P.Y Bool)
    (hb : ∀ r τ e, (A r τ e).QueryBounded q) :
    prob (fun x : R × P.Coins => P.testOut (A x.1) D Q₁ x.2 = true) ≤
      prob (fun x : R × P.Coins => P.testOut (A x.1) D Q₀ x.2 = true) + 2 * δ := by
  classical
  rw [prob_uniform_pair, prob_uniform_pair]
  have hc : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ (∑ r : R, (prob (fun ω => P.testOut (A r) D Q₀ ω = true) + 2 * δ)) / Fintype.card R :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun r _ => P.private_test hp D Q₀ Q₁ (A r) (hb r)) (by positivity)
    _ = _ := by simp [Finset.sum_add_distrib, add_div, hc]

/-- Randomized event tests of the honest server view. The hypothesis exposes exactly
the replay property needed to apply this lemma to a post-processing of that view. -/
theorem private_view_event {R : Type*} [Fintype R] [Nonempty R]
    {δ : ℝ} {q : ℕ} (hp : P.Private δ q)
    (D : DB n) (Q₀ Q₁ : Batch n k)
    (g : R → P.E → Exec P.X P.Y → Bool)
    (A : R → List Bits × List Bits → P.E → OComp P.X P.Y Bool)
    (hb : ∀ r τ e, (A r τ e).QueryBounded q)
    (ha : ∀ r Q ω, P.testOut (A r) D Q ω = g r (P.enc D ω) (P.run D Q ω)) :
    prob (fun x : R × P.Coins => g x.1 (P.enc D x.2) (P.run D Q₁ x.2) = true) ≤
      prob (fun x : R × P.Coins => g x.1 (P.enc D x.2) (P.run D Q₀ x.2) = true) +
      2 * δ := by
  simpa only [ha] using P.private_random_test hp D Q₀ Q₁ A hb

end Scheme
end PIRLB



open Finset
namespace PIRLB

/-- An additive bound tested by every Boolean function on an observation also bounds
the expectation of every function with values in [0,1]. The observation type can
be infinite: only its finite support on the two experiments enters the calculation. -/
theorem finite_score_transfer {Ω Y : Type*} [Fintype Ω] (v₀ v₁ : Ω → Y) (η : ℝ)
    (hb : ∀ F : Y → Prop, prob (fun w => F (v₁ w)) ≤ prob (fun w => F (v₀ w)) + η)
    (g : Y → ℝ) (h₀ : ∀ y, 0 ≤ g y) (h₁ : ∀ y, g y ≤ 1) :
    (∑ w, g (v₁ w)) / Fintype.card Ω ≤ (∑ w, g (v₀ w)) / Fintype.card Ω + η := by
  classical
  let S := univ.image v₀ ∪ univ.image v₁
  let m (v : Ω → Y) (y : Y) := prob (fun w => v w = y)
  have partition (f : Y → ℝ) (v : Ω → Y) (hv : ∀ w, v w ∈ S) :
      ∑ y ∈ S, m v y * f y = (∑ w, f (v w)) / Fintype.card Ω := by
    calc
      _ = ∑ y ∈ S, (∑ w, if v w = y then f y else 0) / Fintype.card Ω := by
        apply sum_congr rfl
        intro y _
        simp only [m, prob, ← Finset.sum_boole (R := ℝ), div_mul_eq_mul_div, Finset.sum_mul]
        congr 1
        apply sum_congr rfl
        intro w _
        by_cases he : v w = y <;> simp [he]
      _ = _ := by
        rw [← Finset.sum_div, Finset.sum_comm]
        congr 1
        exact sum_congr rfl (fun w _ => by simp [hv w])
  have hm₀ (w : Ω) : v₀ w ∈ S := by simp [S]
  have hm₁ (w : Ω) : v₁ w ∈ S := by simp [S]
  let H (y : Y) := m v₀ y ≤ m v₁ y
  let f (y : Y) := if H y then (1:ℝ) else 0
  have event (v : Ω → Y) : prob (fun w => H (v w)) = (∑ w, f (v w)) / Fintype.card Ω := by
    unfold prob
    rw [← Finset.sum_boole (R := ℝ)]

  have b := hb H
  rw [event, event, ← partition f v₀ hm₀, ← partition f v₁ hm₁] at b
  rw [← partition g v₁ hm₁, ← partition g v₀ hm₀]
  have h : (∑ y ∈ S, m v₁ y * g y) - (∑ y ∈ S, m v₀ y * g y) ≤
      (∑ y ∈ S, m v₁ y * f y) - (∑ y ∈ S, m v₀ y * f y) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply sum_le_sum
    intro y _
    rw [← sub_mul, ← sub_mul]
    by_cases hy : H y
    · simpa [f, hy] using mul_le_mul_of_nonneg_left (h₁ y) (sub_nonneg.mpr hy)
    · simpa [f, hy] using mul_le_mul_of_nonpos_left (h₀ y) (sub_nonpos.mpr (le_of_not_ge hy))
  linarith

end PIRLB



open Finset
namespace PIRLB.Scheme
open Compression
variable {n k s : ℕ} (P : Scheme n k s)

/-- For each database and pair of batches, a randomized test observes the complete
honest server execution, including its ordered list of oracle query/answer pairs.
The random tape for interpreting the view is independent of the protocol coins. -/
theorem private_replay_event {R : Type*} [Fintype R] [Nonempty R]
    {δ : ℝ} {q : ℕ} (hp : P.Private δ q) (hq : P.SrvQueries q)
    (D : DB n) (Q₀ Q₁ : Batch n k)
    (g : R → P.E → Exec P.X P.Y → Bool) :
    prob (fun x : R × P.Coins => g x.1 (P.enc D x.2) (P.run D Q₁ x.2) = true) ≤
      prob (fun x : R × P.Coins => g x.1 (P.enc D x.2) (P.run D Q₀ x.2) = true) + 2*δ :=
  P.private_view_event hp D Q₀ Q₁ g (fun r => srvTest P q (g r))
    (fun r => srvTest_bounded P q (g r))
    (fun r Q ω => srvTest_honest P q (g r) hq D Q ω)

/-- The event-probability specialization uses only deterministic post-processing. -/
theorem private_replay_pred {δ : ℝ} {q : ℕ} (hp : P.Private δ q) (hq : P.SrvQueries q)
    (D : DB n) (Q₀ Q₁ : Batch n k)
    (F : P.E × Exec P.X P.Y → Prop) :
    prob (fun ω => F (P.enc D ω, P.run D Q₁ ω)) ≤
      prob (fun ω => F (P.enc D ω, P.run D Q₀ ω)) + 2*δ := by
  classical
  let g : P.E → Exec P.X P.Y → Bool := fun e x => decide (F (e,x))
  have h := P.private_test hp D Q₀ Q₁ (srvTest P q g) (srvTest_bounded P q g)
  have he (Q : Batch n k) (ω : P.Coins) : P.testOut (srvTest P q g) D Q ω =
      decide (F (P.enc D ω,P.run D Q ω)) := srvTest_honest P q g hq D Q ω
  simpa only [he, decide_eq_true_eq] using h

/-- The same privacy loss controls an arbitrary [0,1]-valued score. Its entire
oracle dependence is through the actual server query/answer record in the view. -/
theorem private_replay_score {δ : ℝ} {q : ℕ} (hp : P.Private δ q) (hq : P.SrvQueries q)
    (D : DB n) (Q₀ Q₁ : Batch n k)
    (g : P.E → Exec P.X P.Y → ℝ) (g₀ : ∀ e x, 0 ≤ g e x) (g₁ : ∀ e x, g e x ≤ 1) :
    (∑ ω : P.Coins, g (P.enc D ω) (P.run D Q₁ ω)) / Fintype.card P.Coins ≤
      (∑ ω : P.Coins, g (P.enc D ω) (P.run D Q₀ ω)) / Fintype.card P.Coins + 2*δ :=
  finite_score_transfer
    (fun ω => (P.enc D ω, P.run D Q₀ ω)) (fun ω => (P.enc D ω, P.run D Q₁ ω)) _
    (P.private_replay_pred hp hq D Q₀ Q₁) (fun z => g z.1 z.2)
    (fun z => g₀ z.1 z.2) (fun z => g₁ z.1 z.2)

end PIRLB.Scheme



open PIRLB PIRLB.Compression

/-- Finite-list compression with its exact sampling loss. -/
private theorem compress_finite_list {n k s : ℕ} (hn : 0 < n)
    (P : Scheme n k s) (t q : ℕ) (ε δ : ℝ) (hfree : P.OracleFree)
    (hview : P.ViewBits t) (hq : P.SrvQueries q) (hcor : P.Correct ε)
    (hpriv : P.Private δ q) :
    ∃ T : DualPIR n k t (3*s),
      ε - 2*δ - (if s=0 then 0 else (2:ℝ)^s / (2:ℝ)^(3*s)) ≤ T.success := by
  classical
  let Q₀ : Batch n k := fun _ => ⟨0,hn⟩
  obtain ⟨encode,decode,hcode⟩ := view_code P hview Q₀
  let loss := if s=0 then 0 else (2:ℝ)^s / (2:ℝ)^(3*s)
  let R := Rows P × P.Coins
  let adv (r : R) (d : DB n) := encode r.2 d
  let outs (r : R) (Q : Batch n k) (a : Fin (2^t)) :=
    hintOutput P Q (decode r.2 a) r.1
  obtain ⟨T,hT⟩ := ListDecoding.list_to_dual adv outs
  refine ⟨T, ?_⟩
  rw [hT]
  apply average_inputs hn
    (ε - 2*δ - loss) (fun r : R => fun d Q =>
      ∃ i, outs r Q (adv r d) i = read d Q)
  intro d Q
  let y := read d Q
  let H (r : Rows P) (x : Scheme.Exec P.X P.Y) := hit P Q x y r
  have hself := lift_init P (R := Rows P) hfree d loss
    (fun e w => honestAnswer P e Q w = y)
    (fun r e w => H r (honestExec P e Q w))
    (fun e => self_hit P e Q y)
  change prob (fun w : P.Coins => P.answer d Q w = y) - loss ≤
    prob (fun r : R => H r.1 (P.run d Q r.2)) at hself
  have htransfer := P.private_replay_event hpriv hq d Q₀ Q
    (fun (r : Rows P) _ x => decide (H r x))
  simp only [decide_eq_true_eq] at htransfer
  change ε - 2*δ - loss ≤ prob (fun w : R =>
    ∃ i, hintOutput P Q (decode w.2 (encode w.2 d)) w.1 i = y)
  simp only [hcode]
  change ε - 2*δ - loss ≤ prob (fun w : R => H w.1 (P.run d Q₀ w.2))
  linarith only [hcor d Q, hself, htransfer]

theorem solution {n k s : ℕ} (hn : 0 < n) (P : Scheme n k s) (t q : ℕ) (ε δ : ℝ)
    (hfree : P.OracleFree) (hview : P.ViewBits t) (hq : P.SrvQueries q)
    (hcor : P.Correct ε) (hpriv : P.Private δ q) :
    ∃ T : DualPIR n k t (3 * s),
      ε - 2 * δ - (if s = 0 then (2 : ℝ) ^ (2 - (n : ℤ))
        else (2 : ℝ) ^ (1 - (s : ℤ)) + (2 : ℝ) ^ (1 - (n : ℤ))) ≤ T.success := by
  obtain ⟨T,h⟩ := compress_finite_list hn P t q ε δ hfree hview hq hcor hpriv
  refine ⟨T, le_trans ?_ h⟩
  apply sub_le_sub_left
  by_cases hs : s=0
  · simp only [if_pos hs]; positivity
  · simp only [if_neg hs]
    exact (ListDecoding.hint_loss_le s).trans (le_add_of_nonneg_right (by positivity))

