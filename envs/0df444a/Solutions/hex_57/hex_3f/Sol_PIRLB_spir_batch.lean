-- Prove2me | solution 1 for PIRLB.spir_batch
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:07:22.833193+00:00
-- url     : https://prove2.me/submissions/8fd759f3-6e36-4075-8030-7a80dca31ecf

import Definitions.hex_f3.hex_64.Def_PIRLB

open PIRLB
namespace PIRLB.Spiral

noncomputable section
def post {X Y α β : Type} (f : α → β) : OComp X Y α → OComp X Y β
  | .ret a => .ret (f a)
  | .query x k => .query x (fun y => post f (k y))

@[simp] theorem post_eval {X Y α β : Type} (O : X → Y) (f : α → β) (c : OComp X Y α) :
    (post f c).eval O = f (c.eval O) := by induction c <;> simp_all [post, OComp.eval]

@[simp] theorem post_queries {X Y α β : Type} (O : X → Y) (f : α → β) (c : OComp X Y α) :
    (post f c).queries O = c.queries O := by induction c <;> simp_all [post, OComp.queries]

def collect {X Y : Type} : List X → OComp X Y (List Y)
  | [] => .ret []
  | x :: xs => .query x (fun y => post (List.cons y) (collect xs))

@[simp] theorem collect_eval {X Y : Type} (O : X → Y) (xs : List X) :
    (collect xs).eval O = xs.map O := by induction xs <;> simp_all [collect, OComp.eval]

@[simp] theorem collect_queries {X Y : Type} (O : X → Y) (xs : List X) :
    (collect xs).queries O = xs := by induction xs <;> simp_all [collect,OComp.queries]

theorem fingerprint {X Y Ω : Type} [Fintype Ω] [Nonempty Ω] (O : Ω → X → Y) :
    ∃ (q : ℕ) (identify : OComp X Y (X → Y)), identify.QueryBounded q ∧
        ∀ ω, identify.eval (O ω) = O ω := by
  classical
  let I := {p : Ω × Ω // O p.1 ≠ O p.2}
  have hex (p : I) : ∃ x, O p.1.1 x ≠ O p.1.2 x := by
    by_contra! hf
    exact p.2 (funext hf)
  let coord (p : I) := Classical.choose (hex p)
  let xs := Finset.univ.toList.map coord
  have hinj (i j : Ω) (h : xs.map (O i) = xs.map (O j)) : O i = O j := by
    by_contra hg
    let p : I := ⟨(i,j),hg⟩
    have hm : coord p ∈ xs := List.mem_map.mpr ⟨p,by simp,rfl⟩
    exact (Classical.choose_spec (hex p)) (List.map_eq_map_iff.mp h _ hm)
  let lookup (a : List Y) : X → Y := if h : ∃ ω, xs.map (O ω) = a then O h.choose else O (Classical.ofNonempty)
  refine ⟨xs.length, post lookup (collect xs), ?_, ?_⟩
  · intro O'; simp
  · intro ω
    simp only [post_eval,collect_eval,lookup]
    rw [dif_pos (show ∃ i, xs.map (O i) = xs.map (O ω) from ⟨ω,rfl⟩)]
    exact hinj _ _ (Classical.choose_spec (show ∃ i, xs.map (O i) = xs.map (O ω) from ⟨ω,rfl⟩))

end
end PIRLB.Spiral

open Finset
namespace PIRLB.Spiral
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

theorem prob_uniform_challenge {B : Type*} [Fintype B] [Nonempty B]
    (f₀ f₁ : B → Bool) :
    prob (fun x : Bool × B => (if x.1 then f₁ x.2 else f₀ x.2) = x.1) =
      (1 + prob (fun b => f₁ b = true) - prob (fun b => f₀ b = true)) / 2 := by
  rw [prob_uniform_pair, Fintype.sum_bool]
  change (prob (fun b => f₁ b = true) + prob (fun b => f₀ b = false)) / (Fintype.card Bool : ℝ) = _
  rw [Fintype.card_bool]
  push_cast
  rw [prob_false_eq_compl]
  ring


noncomputable section
variable {n k s : ℕ} (P : SPIR n k s)

/-- A test of the offline messages, online messages and actual oracle. -/
def marginal (test : (P.X → P.Y) → Bits → (List Bits × List Bits) → Prop)
    (d : DB n) (q : Batch n k) : ℝ :=
  prob fun ω : P.Coins =>
    let x := P.run d q ω
    test (P.oracle ω.1) (P.offline d ω).2 (x.cmsgs,x.smsgs)

theorem marginal_query_le (hp : ∀ r, P.Private 0 r)
    (test : (P.X → P.Y) → Bits → (List Bits × List Bits) → Prop)
    (d : DB n) (q₀ q₁ : Batch n k) : marginal P test d q₁ ≤ marginal P test d q₀ := by
  classical
  obtain ⟨r,c,hbound,he⟩ := fingerprint P.oracle
  let A := fun (_ : P.ΩR) (f : Bits) (τ : List Bits × List Bits) =>
    post (fun O => decide (test O f τ)) c
  have hb : ∀ R f τ, (A R f τ).QueryBounded r := by
    intro R f τ O; simpa [A] using hbound O
  let F := fun q (ω : P.Coins) =>
    let x := P.run d q ω
    decide (test (P.oracle ω.1) (P.offline d ω).2 (x.cmsgs,x.smsgs))
  have h : prob (fun x : Bool × P.Coins =>
      (if x.1 then F q₁ x.2 else F q₀ x.2) = x.1) ≤ 1/2 + 0 := by
    convert hp r d q₀ q₁ A hb using 1
    congr 1; funext ⟨b,ω⟩; cases b <;> simp [F,A,he]
  rw [prob_uniform_challenge] at h
  simpa [marginal,F] using (show prob (fun ω => F q₁ ω = true) ≤ prob (fun ω => F q₀ ω = true) by linarith)

theorem marginal_database_le (hd : ∀ r, P.DataPrivate 0 r)
    (test : (P.X → P.Y) → Bits → (List Bits × List Bits) → Prop)
    (d₀ d₁ : DB n) (q : Batch n k) (hread : read d₀ q = read d₁ q) :
    marginal P test d₁ q ≤ marginal P test d₀ q := by
  classical
  obtain ⟨r,c,hbound,he⟩ := fingerprint P.oracle
  let A := fun (_ : Fin (2^s)) (f : Bits) (τ : List Bits × List Bits) =>
    post (fun O => decide (test O f τ)) c
  have hb : ∀ st f τ, (A st f τ).QueryBounded r := by
    intro st f τ O; simpa [A] using hbound O
  let F := fun d (ω : P.Coins) =>
    let x := P.run d q ω
    decide (test (P.oracle ω.1) (P.offline d ω).2 (x.cmsgs,x.smsgs))
  have h : prob (fun x : Bool × P.Coins =>
      (if x.1 then F d₁ x.2 else F d₀ x.2) = x.1) ≤ 1/2 + 0 := by
    convert hd r q d₀ d₁ hread A hb using 1
    congr 1; funext ⟨b,ω⟩; cases b <;> simp [F,A,he]
  rw [prob_uniform_challenge] at h
  simpa [marginal,F] using (show prob (fun ω => F d₁ ω = true) ≤ prob (fun ω => F d₀ ω = true) by linarith)

/-- At least two coordinates suffice because a uniform batch may be replaced by a
constant batch for either coordinate. The distribution of the observable
transcript and oracle has no dependence on the input database or the batch. -/
theorem marginal_eq (hn : 2 ≤ n) (hp : ∀ r, P.Private 0 r) (hd : ∀ r, P.DataPrivate 0 r)
    (test : (P.X → P.Y) → Bits → (List Bits × List Bits) → Prop)
    (d d' : DB n) (q q' : Batch n k) :
    marginal P test d q = marginal P test d' q' := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hji : j ≠ i := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have compare (d d' : DB n) (q q' : Batch n k) :
      marginal P test d q ≤ marginal P test d' q' := by
    let mid := fun x => if x=i then d i else d' x
    calc
      marginal P test d q ≤ marginal P test d (fun _ => i) := marginal_query_le P hp _ _ _ _
      _ ≤ marginal P test mid (fun _ => i) :=
        marginal_database_le P hd _ _ _ _ (by funext b; simp [read,mid])
      _ ≤ marginal P test mid (fun _ => j) := marginal_query_le P hp _ _ _ _
      _ ≤ marginal P test d' (fun _ => j) :=
        marginal_database_le P hd _ _ _ _ (by funext b; simp [read,mid,hji])
      _ ≤ marginal P test d' q' := marginal_query_le P hp _ _ _ _
  exact le_antisymm (compare d d' q q') (compare d' d q' q)

end
end PIRLB.Spiral

open Finset PIRLB PIRLB.Spiral
noncomputable section
set_option maxHeartbeats 1500000

private theorem prob_le_of_imp {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) :
    prob P ≤ prob Q := by
  classical
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (show univ.filter P ⊆ univ.filter Q by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩)

-- A uniformly random output label belongs to an M-element list with probability ≤ M/N.
private theorem sum_hit_prob_le {Ω S A : Type*} [Fintype Ω] [Nonempty Ω] [Fintype S] [Fintype A]
    (f : Ω → S → A) : (∑ a, prob (fun ω => ∃ s, f ω s = a)) ≤ Fintype.card S := by
  classical
  have h (ω : Ω) :
      (∑ a : A, if ∃ s, f ω s = a then (1:ℝ) else 0) ≤ Fintype.card S := by
    rw [Finset.sum_boole]
    have hset : (Finset.univ.filter fun a : A => ∃ s, f ω s = a) = univ.image (f ω) := by ext a; simp
    rw [hset]
    exact_mod_cast (show (univ.image (f ω)).card ≤ Fintype.card S by simpa using (Finset.card_image_le (s:=univ) (f:=f ω)))
  unfold prob
  simp_rw [← Finset.sum_boole (R:=ℝ)]
  rw [← Finset.sum_div, Finset.sum_comm]
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card Ω)).2
  apply le_trans (b := ∑ _ω : Ω, (Fintype.card S : ℝ))
  · apply sum_le_sum
    intro ω _
    apply le_trans _ (h ω)
    apply le_of_eq
    apply sum_congr rfl
    intro a _
    by_cases hit : ∃ s, f ω s = a <;> simp [hit]
  · simp [mul_comm]

theorem solution {n k s : ℕ} (hn : 2 ≤ n) (_hsk : s < k) (hkn : k ≤ n) (ε : ℝ)
    (hε : (2 : ℝ) ^ ((s : ℤ) - k) < ε) (P : SPIR n k s) (hdet : Subsingleton P.ΩC)
    (hcor : P.Correct ε) (hpriv : ∀ q, P.Private 0 q) (hdata : ∀ q, P.DataPrivate 0 q) :
    False := by
  classical
  let I : Batch n k := Fin.castLE hkn
  let embed (y : Fin k → Bool) (x : Fin n) := if h : x.val < k then y ⟨x.val,h⟩ else false
  have hread (y : Fin k → Bool) : read (embed y) I = y := by funext i; simp [PIRLB.read,embed,I]
  let d₀ : DB n := fun _ => false
  let c : P.ΩC := Classical.ofNonempty
  let test (y : Fin k → Bool) (O : P.X → P.Y) (_ : Bits) (τ : List Bits × List Bits) :=
    ∃ st, (P.output st I c τ.2).eval O = y
  have lower (y : Fin k → Bool) : ε ≤ marginal P (test y) d₀ I := by
    rw [← marginal_eq P hn hpriv hdata (test y) (embed y) d₀ I I]
    apply (hcor (embed y) I).trans
    apply prob_le_of_imp
    intro ω h
    refine ⟨(P.offline (embed y) ω).1, ?_⟩
    rw [hread] at h
    rw [show c = ω.2.2.2.1 from hdet.elim _ _]
    exact h
  have upper := sum_hit_prob_le (fun (ω : P.Coins) (st : Fin (2^s)) =>
    (P.output st I c (P.run d₀ I ω).smsgs).eval (P.oracle ω.1))
  have both := le_trans (sum_le_sum (s := (univ : Finset (Fin k → Bool))) fun y _ => lower y) upper
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at both
  rw [zpow_sub₀ (by norm_num : (2:ℝ)≠0), zpow_natCast, zpow_natCast] at hε
  have hf := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^k)).1 hε
  linarith only [hf,both]
