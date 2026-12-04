-- Prove2me | solution 1 for CoarseMatching.LowerBound.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T09:53:46.074606+00:00
-- url     : https://prove2.me/submissions/1a274d2e-f1dd-47c7-897f-c37036dc2d0c

import Theorems.hex_44.hex_73.Thm_CoarseMatching_LowerBound_lemma_4_1

section
open MeasureTheory Filter
open scoped ENNReal

namespace CoarseMatching.LowerBound.Dev.L42
noncomputable section
open CoarseMatching.LowerBound
open scoped Classical

/-! ### Finite product PMFs -/

section Pi
variable {ι β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Fintype γ]

def piP (q : ι → PMF β) : PMF (ι → β) :=
  PMF.ofFintype (fun f => ∏ i, q i (f i)) (by
    rw [← Fintype.prod_sum (fun i b => q i b)]
    refine Finset.prod_eq_one (fun i _ => ?_)
    rw [← tsum_fintype (L := .unconditional β)]
    exact (q i).tsum_coe)

lemma piP_apply (q : ι → PMF β) (f : ι → β) : piP q f = ∏ i, q i (f i) := rfl

lemma map_apply_fin {α δ : Type} [Fintype α] (p : PMF α) (f : α → δ) (d : δ) :
    p.map f d = ∑ a, if d = f a then p a else 0 := by
  rw [PMF.map_apply, tsum_fintype]

lemma piP_map (q : ι → PMF β) (φ : ι → β → γ) :
    (piP q).map (fun f i => φ i (f i)) = piP (fun i => (q i).map (φ i)) := by
  ext g
  rw [map_apply_fin, piP_apply]
  simp only [map_apply_fin]
  rw [Fintype.prod_sum (fun i b => if g i = φ i b then q i b else 0)]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [Fintype.prod_ite_zero, piP_apply]
  simp only [funext_iff]

lemma piP_map_update (q : ι → PMF β) (a : ι) (y : β) :
    (piP q).map (fun f => Function.update f a y) = piP (Function.update q a (PMF.pure y)) := by
  have h := piP_map q (fun i b => if i = a then y else b)
  have e1 : (fun f : ι → β => Function.update f a y) =
      (fun f i => if i = a then y else f i) := by
    funext f i
    rw [Function.update_apply]
  have e2 : (Function.update q a (PMF.pure y)) =
      (fun i => (q i).map (fun b => if i = a then y else b)) := by
    funext i
    rw [Function.update_apply]
    split_ifs with hi
    · exact (PMF.map_const (q i) y).symm
    · exact (PMF.map_id (q i)).symm
  rw [e1, e2, h]

lemma piP_bind_update (q : ι → PMF β) (a : ι) (r : PMF β) :
    r.bind (fun y => piP (Function.update q a (PMF.pure y))) = piP (Function.update q a r) := by
  ext g
  have key : ∀ s : PMF β, piP (Function.update q a s) g =
      s (g a) * ∏ i ∈ Finset.univ.erase a, q i (g i) := by
    intro s
    rw [piP_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [PMF.bind_apply, key, tsum_fintype]
  simp only [key, PMF.pure_apply]
  rw [Finset.sum_eq_single (g a)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma piP_resample (q : ι → PMF β) (a : ι) :
    (q a).bind (fun y => (piP q).map (fun f => Function.update f a y)) = piP q := by
  simp only [piP_map_update]
  rw [piP_bind_update, Function.update_eq_self]

lemma piP_bind_resample {δ : Type} (q : ι → PMF β) (a : ι) (G : (ι → β) → PMF δ) :
    (piP q).bind G = (q a).bind (fun y => (piP q).bind (fun f => G (Function.update f a y))) := by
  conv_lhs => rw [← piP_resample q a]
  rw [PMF.bind_bind]
  congr 1
  funext y
  rw [PMF.bind_map]
  rfl

lemma piP_marginal (q : ι → PMF β) (a : ι) : (piP q).map (fun f => f a) = q a := by
  conv_lhs => rw [← piP_resample q a]
  rw [PMF.map_bind]
  have : ∀ y, ((piP q).map (fun f => Function.update f a y)).map (fun f => f a) = PMF.pure y := by
    intro y
    rw [PMF.map_comp]
    have : ((fun f : ι → β => f a) ∘ fun f => Function.update f a y) = Function.const _ y := by
      funext f
      simp
    rw [this, PMF.map_const]
  simp only [this, PMF.bind_pure]

end Pi

lemma iid_eq_piP {α : Type} [Fintype α] (q : PMF α) (d : α) (n : ℕ) :
    (iid q n).map (fun bs (i : Fin n) => bs[i.val]?.getD d) = piP (fun _ : Fin n => q) := by
  induction n with
  | zero =>
    simp only [iid, PMF.pure_map]
    ext g
    rw [piP_apply]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, PMF.pure_apply]
    rw [if_pos (Subsingleton.elim _ _)]
  | succ n ih =>
    have cons : piP (fun _ : Fin (n+1) => q) =
        q.bind (fun x => (piP (fun _ : Fin n => q)).map (fun f => Fin.cons x f)) := by
      ext g
      rw [PMF.bind_apply, piP_apply, tsum_eq_single (g 0)]
      · rw [map_apply_fin, Finset.sum_eq_single (Fin.tail g)]
        · rw [if_pos (Fin.cons_self_tail g).symm, piP_apply, Fin.prod_univ_succ]
          rfl
        · intro f _ hf
          rw [if_neg]
          intro h
          apply hf
          rw [h, Fin.tail_cons]
        · simp
      · intro x hx
        rw [map_apply_fin, Finset.sum_eq_zero, mul_zero]
        intro f _
        rw [if_neg]
        intro h
        apply hx
        rw [h, Fin.cons_zero]
    rw [cons, ← ih]
    simp only [iid, PMF.map_bind, PMF.map_comp]
    congr 1
    funext x
    congr 1
    funext xs i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp

/-! ### Running pre-sampled transition tables -/

section Run
variable {K M U : Type} [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]
  [Fintype U] [DecidableEq U]

def run (TA TB : K × M × U → M) (l : List (Bool × K × U)) (s : M) : M :=
  l.foldl (fun s e => (if e.1 then TB else TA) (e.2.1, s, e.2.2)) s

def dfold (q : K × M × U → PMF M) (l : List (Bool × K × U)) (d : PMF M) : PMF M :=
  l.foldl (fun d e => d.bind (fun s => q (e.2.1, s, e.2.2))) d

lemma dfold_bind (q : K × M × U → PMF M) (l : List (Bool × K × U)) (d : PMF M) :
    dfold q l d = d.bind (fun s => dfold q l (PMF.pure s)) := by
  induction l generalizing d with
  | nil => simp [dfold]
  | cons e l ih =>
    have h : ∀ d : PMF M, dfold q (e :: l) d =
        dfold q l (d.bind (fun s => q (e.2.1, s, e.2.2))) := fun d => rfl
    rw [h, ih, PMF.bind_bind]
    congr 1
    funext s
    rw [h, PMF.pure_bind, ← ih]

lemma run_update (TA TB : K × M × U → M) (l : List (Bool × K × U)) (s : M) (k : K) (s₀ : M)
    (u : U) (y : M) (h : (k, u) ∉ l.map Prod.snd) :
    run (Function.update TA (k, s₀, u) y) TB l s = run TA TB l s ∧
    run TA (Function.update TB (k, s₀, u) y) l s = run TA TB l s := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons e l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : ∀ t : M, (e.2.1, t, e.2.2) ≠ (k, s₀, u) := by
      intro t ht
      apply h.1
      simp only [Prod.mk.injEq] at ht
      exact Prod.ext ht.1.symm ht.2.2.symm
    have hc : ∀ TA TB : K × M × U → M, run TA TB (e :: l) s =
        run TA TB l ((if e.1 then TB else TA) (e.2.1, s, e.2.2)) := fun _ _ => rfl
    simp only [hc]
    have e1 : (if e.1 then TB else Function.update TA (k, s₀, u) y) (e.2.1, s, e.2.2)
        = (if e.1 then TB else TA) (e.2.1, s, e.2.2) := by
      split_ifs
      · rfl
      · rw [Function.update_of_ne (hne s)]
    have e2 : (if e.1 then Function.update TB (k, s₀, u) y else TA) (e.2.1, s, e.2.2)
        = (if e.1 then TB else TA) (e.2.1, s, e.2.2) := by
      split_ifs
      · rw [Function.update_of_ne (hne s)]
      · rfl
    rw [e1, e2]
    exact ⟨(ih _ h.2).1, (ih _ h.2).2⟩

lemma run_law (q : K × M × U → PMF M) (l : List (Bool × K × U))
    (hl : (l.map Prod.snd).Nodup) (s : M) :
    ((piP q).bind fun TA => (piP q).map fun TB => run TA TB l s)
      = dfold q l (PMF.pure s) := by
  induction l generalizing s with
  | nil =>
    have : ∀ TA : K × M × U → M, (fun TB : K × M × U → M => run TA TB [] s) = Function.const _ s :=
      fun _ => rfl
    simp only [this, PMF.map_const, PMF.bind_const]
    rfl
  | cons e l ih =>
    obtain ⟨o, k, u⟩ := e
    rw [List.map_cons, List.nodup_cons] at hl
    have hr : dfold q ((o, k, u) :: l) (PMF.pure s)
        = (q (k, s, u)).bind (fun y => dfold q l (PMF.pure y)) := by
      have : dfold q ((o, k, u) :: l) (PMF.pure s)
          = dfold q l ((PMF.pure s).bind (fun s => q (k, s, u))) := rfl
      rw [this, PMF.pure_bind, dfold_bind]
    rw [hr]
    simp only [← ih hl.2]
    have hc : ∀ TA TB : K × M × U → M, run TA TB ((o, k, u) :: l) s =
        run TA TB l ((if o then TB else TA) (k, s, u)) := fun _ _ => rfl
    simp only [hc]
    cases o
    · simp only [Bool.false_eq_true, if_false]
      rw [piP_bind_resample q (k, s, u)]
      congr 1
      funext y
      congr 1
      funext TA
      simp only [Function.update_self]
      congr 1
      funext TB
      exact (run_update TA TB l y k s u y hl.1).1
    · simp only [if_true]
      have : ∀ TA : K × M × U → M, ((piP q).map fun TB => run TA TB l (TB (k, s, u)))
          = (q (k, s, u)).bind (fun y => (piP q).map fun TB => run TA TB l y) := by
        intro TA
        simp only [← PMF.bind_pure_comp]
        rw [piP_bind_resample q (k, s, u)]
        congr 1
        funext y
        congr 1
        funext TB
        simp only [Function.comp, Function.update_self]
        exact congrArg PMF.pure (run_update TA TB l y k s u y hl.1).2
      simp only [this]
      exact PMF.bind_comm _ _ _

end Run

/-! ### Fixed-speaker trees -/

def mkTree : List Bool → BitTree
  | [] => .leaf
  | false :: l => .alice (mkTree l) (mkTree l)
  | true :: l => .bob (mkTree l) (mkTree l)

lemma speakers_mkTree (l : List Bool) (a b : List Bool → Bool) (h : List Bool) :
    BitTree.speakers (mkTree l) a b h = l := by
  induction l generalizing h with
  | nil => rfl
  | cons c l ih =>
    cases c <;> simp [mkTree, BitTree.speakers, ih]

lemma execute_mkTree (l w : List Bool) (a b : List Bool → Bool) (h : List Bool)
    (hlen : w.length = l.length)
    (hw : ∀ i (hi : i < l.length),
      (if l[i] then b (h ++ w.take i) else a (h ++ w.take i)) = w[i]'(hlen ▸ hi)) :
    (mkTree l).execute a b h = h ++ w := by
  induction l generalizing w h with
  | nil =>
    have : w = [] := List.length_eq_zero_iff.mp hlen
    subst this
    simp [mkTree, CaiZhuInfo.Matrix.CommunicationTree.execute]
  | cons c l ih =>
    cases w with
    | nil => simp at hlen
    | cons x w =>
      have h0 := hw 0 (by simp)
      simp only [List.getElem_cons_zero, List.take_zero, List.append_nil] at h0
      have hlen' : w.length = l.length := by simpa using hlen
      have hrec : (mkTree l).execute a b (h ++ [x]) = (h ++ [x]) ++ w := by
        refine ih w (h ++ [x]) hlen' (fun i hi => ?_)
        have := hw (i+1) (by simpa using hi)
        simpa [List.append_assoc] using this
      have final : (h ++ [x]) ++ w = h ++ x :: w := by simp
      rw [← final, ← hrec]
      cases c
      · simp only [Bool.false_eq_true, if_false] at h0
        simp only [mkTree, CaiZhuInfo.Matrix.CommunicationTree.execute, h0]
        cases x <;> simp
      · simp only [if_true] at h0
        simp only [mkTree, CaiZhuInfo.Matrix.CommunicationTree.execute, h0]
        cases x <;> simp

def spk (S : ℕ) : ℕ → List Bool
  | 0 => [false]
  | p+1 => List.replicate S false ++ (List.replicate S true ++ spk S p)

lemma spk_length (S p : ℕ) : (spk S p).length = 2*S*p+1 := by
  induction p with
  | zero => simp [spk]
  | succ p ih =>
    simp only [spk, List.length_append, List.length_replicate, ih]
    ring

lemma spk_get (S p i : ℕ) (hi : i < (spk S p).length) :
    (spk S p)[i] = if i < 2*S*p then decide (S ≤ i % (2*S)) else false := by
  induction p generalizing i with
  | zero =>
    simp only [spk, List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    simp [spk]
  | succ p ih =>
    have hm : 2*S*(p+1) = 2*S*p + 2*S := by ring
    simp only [spk]
    rw [List.getElem_append]
    split_ifs with h1 h2 h2
    · simp only [List.length_replicate] at h1
      rw [List.getElem_replicate, Nat.mod_eq_of_lt (by omega)]
      symm
      rw [decide_eq_false_iff_not]
      omega
    · simp
    all_goals
      simp only [List.length_replicate] at h1
      rw [List.getElem_append]
      split_ifs with h3
    · simp only [List.length_replicate] at h3
      rw [List.getElem_replicate, Nat.mod_eq_of_lt (by omega)]
      symm
      rw [decide_eq_true_iff]
      omega
    · simp only [List.length_replicate] at h3
      rw [ih]
      simp only [List.length_replicate]
      have hmod : (i - S - S) % (2*S) = i % (2*S) := by
        have : i = (i - S - S) + 2*S := by omega
        conv_rhs => rw [this, Nat.add_mod_right]
      rw [hmod]
      have : i - S - S < 2*S*p := by omega
      rw [if_pos this]
    · simp only [List.length_replicate] at h3
      omega
    · simp only [List.length_replicate] at h3
      rw [ih]
      simp only [List.length_replicate]
      have : ¬ i - S - S < 2*S*p := by omega
      rw [if_neg this]

lemma segments_replicate (b : Bool) (n : ℕ) (hn : 1 ≤ n) (rest : List Bool)
    (hr : ∀ c ∈ (segments rest).head?, c.1 ≠ b) :
    segments (List.replicate n b ++ rest) = (b, n) :: segments rest := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [List.replicate_one, List.singleton_append, segments]
    cases hs : segments rest with
    | nil => rfl
    | cons c cs =>
      obtain ⟨c1, c2⟩ := c
      have : c1 ≠ b := hr (c1, c2) (by simp [hs])
      simp [Ne.symm this]
  | succ n _ ih =>
    rw [List.replicate_succ, List.cons_append, segments, ih]
    simp

def prof (S : ℕ) : ℕ → List (Bool × ℕ)
  | 0 => [(false, 1)]
  | p+1 => (false, S) :: (true, S) :: prof S p

lemma segments_spk (S p : ℕ) (hS : 1 ≤ S) : segments (spk S p) = prof S p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hhead : ∀ c ∈ (prof S p).head?, c.1 = false := by
      cases p <;> simp [prof]
    have h1 : segments (List.replicate S true ++ spk S p) = (true, S) :: prof S p := by
      rw [segments_replicate true S hS, ih]
      intro c hc
      rw [ih] at hc
      rw [hhead c hc]
      simp
    rw [spk, segments_replicate false S hS, h1]
    · rfl
    · intro c hc
      rw [h1] at hc
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
      subst hc
      simp

lemma prof_length (S p : ℕ) : (prof S p).length = 2*p+1 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [prof, List.length_cons, ih]
    omega

lemma prof_le (S p : ℕ) (hS : 1 ≤ S) : ∀ c ∈ prof S p, c.2 ≤ S := by
  induction p with
  | zero => simpa [prof] using hS
  | succ p ih =>
    intro c hc
    simp only [prof, List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact le_rfl
    · exact le_rfl
    · exact ih c hc

/-! ### The graph stream -/

section Stream
variable {N : ℕ}

def header (N : ℕ) (mode : Arrival) : List (Update (N+N)) :=
  match mode with
  | .edge => []
  | .vertex => (List.finRange N).map (fun u => Sum.inr (left u, ∅))

def block (mode : Arrival) (i : Fin N) (L : Finset (Fin N)) : List (Update (N+N)) :=
  match mode with
  | .edge => (L.sort (· ≤ ·)).map (fun u => Sum.inl (left u, right i))
  | .vertex => [Sum.inr (right i, L.image left)]

lemma hardStream_eq (mode : Arrival) (B : NeighborLists N) :
    hardStream mode B = header N mode ++ (List.finRange N).flatMap (fun i => block mode i (B i)) := by
  cases mode
  · rfl
  · simp only [hardStream, header, block, List.map_eq_flatMap]

def preS (mode : Arrival) (i : Fin N) (B : NeighborLists N) : List (Update (N+N)) :=
  header N mode ++ ((List.finRange N).take i.val).flatMap (fun j => block mode j (B j))

def sufS (mode : Arrival) (i : Fin N) (B : NeighborLists N) : List (Update (N+N)) :=
  ((List.finRange N).drop (i.val+1)).flatMap (fun j => block mode j (B j))

lemma hardStream_split (mode : Arrival) (i : Fin N) (B : NeighborLists N) (y : Finset (Fin N)) :
    hardStream mode (Function.update B i y)
      = preS mode i B ++ block mode i y ++ sufS mode i B := by
  have hsplit : List.finRange N
      = (List.finRange N).take i.val ++ i :: (List.finRange N).drop (i.val+1) := by
    conv_lhs => rw [← List.take_append_drop i.val (List.finRange N)]
    rw [List.drop_eq_getElem_cons (by simp)]
    simp
  have hnd : (List.finRange N).Nodup := List.nodup_finRange N
  rw [hsplit, List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hnd
  have hcong : ∀ l : List (Fin N), i ∉ l →
      l.flatMap (fun j => block mode j (Function.update B i y j))
        = l.flatMap (fun j => block mode j (B j)) := by
    intro l hl
    simp only [List.flatMap_def]
    congr 1
    refine List.map_congr_left (fun j hj => ?_)
    rw [Function.update_of_ne]
    rintro rfl
    exact hl hj
  rw [hardStream_eq]
  conv_lhs => rw [hsplit]
  rw [List.flatMap_append, List.flatMap_cons, hcong _ hnd.1.1, hcong _ hnd.1.2,
    Function.update_self]
  simp only [preS, sufS, List.append_assoc]

lemma left_inj : Function.Injective (left (N := N)) := by
  intro a b h
  simpa [left, Fin.ext_iff] using h

lemma right_inj : Function.Injective (right (N := N)) := by
  intro a b h
  simpa [right, Fin.ext_iff] using h

lemma left_ne_right (a b : Fin N) : left a ≠ right b := by
  intro h
  have := congrArg Fin.val h
  simp only [left, right, Fin.val_castAdd, Fin.val_natAdd] at this
  have := a.isLt
  omega

lemma hardStream_nodup (mode : Arrival) (B : NeighborLists N) : (hardStream mode B).Nodup := by
  cases mode
  · simp only [hardStream]
    rw [List.nodup_flatMap]
    constructor
    · intro i _
      refine List.Nodup.map ?_ (Finset.sort_nodup _ _)
      intro a b h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact left_inj h.1
    · refine List.Pairwise.imp ?_ (List.nodup_finRange N)
      intro a b hab
      simp only [Function.onFun]
      intro z h1 h2
      rw [List.mem_map] at h1 h2
      obtain ⟨u, _, rfl⟩ := h1
      obtain ⟨v, _, h⟩ := h2
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact hab (right_inj h.2).symm
  · simp only [hardStream]
    refine List.Nodup.append ?_ ?_ ?_
    · refine List.Nodup.map ?_ (List.nodup_finRange N)
      intro a b h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact left_inj h.1
    · refine List.Nodup.map ?_ (List.nodup_finRange N)
      intro a b h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact right_inj h.1
    · intro z h1 h2
      rw [List.mem_map] at h1 h2
      obtain ⟨u, _, rfl⟩ := h1
      obtain ⟨v, _, h⟩ := h2
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact left_ne_right u v h.1.symm

end Stream

/-! ### The protocol -/

section Proto
variable {N S : ℕ} (A : Estimator (N+N) S) (mode : Arrival) (p : ℕ) (θ : ℝ)
  (i : Fin N) (side : Finset (Fin N) → Fin N → PMF (Finset (Fin N)))

abbrev Table (N S p : ℕ) := Fin p × Memory S × Update (N+N) → Memory S

def qstep : Fin p × Memory S × Update (N+N) → PMF (Memory S) :=
  fun a => A.step (hardColor N) a.1.val a.2.1 a.2.2

def bern (s : Memory S) : PMF Bool :=
  PMF.ofFintype (fun b => if b then (A.output (hardColor N) s : Measure ℝ) (Set.Ioi θ)
      else (A.output (hardColor N) s : Measure ℝ) (Set.Ioi θ)ᶜ) (by
    haveI : IsProbabilityMeasure (A.output (hardColor N) s : Measure ℝ) :=
      (A.output (hardColor N) s).prop
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
    exact prob_add_prob_compl measurableSet_Ioi)

/-- Alice's private tape: the other lists (for every core), initial state,
transition table, output bits. -/
abbrev TapeA (N S p : ℕ) :=
  (Finset (Fin N) → NeighborLists N) × Memory S × Table N S p × (Memory S → Bool)

def lawA : PMF (TapeA N S p) :=
  (piP (fun C => piP (side C))).bind fun Z =>
    (A.initial (hardColor N)).bind fun s0 =>
      (piP (qstep A p)).bind fun T =>
        (piP (bern A θ)).map fun bits => (Z, s0, T, bits)

def lawB : PMF (Table N S p) := piP (qstep A p)

/-- Run one segment of pass `k` with a table. -/
def seg (T : Table N S p) (l : List (Update (N+N))) (k : ℕ) (s : Memory S) : Memory S :=
  if h : k < p then l.foldl (fun s u => T (⟨k, h⟩, s, u)) s else s

def code (S : ℕ) : Memory S ≃ (Fin S → Bool) := Fintype.equivOfCardEq (by simp)

def bit (s : Memory S) (r : ℕ) : Bool := if h : r < S then code S s ⟨r, h⟩ else false

def dec (h : List Bool) (start : ℕ) : Memory S :=
  (code S).symm (fun r => h.getD (start + r.val) false)

def aStart (x : Finset (Fin N)) (a : TapeA N S p) (j : ℕ) (h : List Bool) : Memory S :=
  if j = 0 then a.2.1
  else seg p a.2.2.1 (sufS mode i (a.1 x)) (j-1) (dec h (2*S*(j-1)+S))

def sA (x : Finset (Fin N)) (a : TapeA N S p) (h : List Bool) : Bool :=
  if h.length < 2*S*p then
    bit (seg p a.2.2.1 (preS mode i (a.1 x)) (h.length/(2*S))
      (aStart mode p i x a (h.length/(2*S)) h)) (h.length % (2*S))
  else a.2.2.2 (aStart mode p i x a p h)

def sB (y : Finset (Fin N)) (T : Table N S p) (h : List Bool) : Bool :=
  bit (seg p T (block mode i y) (h.length/(2*S)) (dec h (2*S*(h.length/(2*S)))))
    (h.length % (2*S) - S)

/- The honest states -/
def passF (x y : Finset (Fin N)) (a : TapeA N S p) (T : Table N S p) (s : Memory S) (k : ℕ) :
    Memory S :=
  seg p a.2.2.1 (sufS mode i (a.1 x)) k
    (seg p T (block mode i y) k (seg p a.2.2.1 (preS mode i (a.1 x)) k s))

def σ (x y : Finset (Fin N)) (a : TapeA N S p) (T : Table N S p) (j : ℕ) : Memory S :=
  (List.range j).foldl (passF mode p i x y a T) a.2.1

def stA (x y : Finset (Fin N)) (a : TapeA N S p) (T : Table N S p) (j : ℕ) : Memory S :=
  seg p a.2.2.1 (preS mode i (a.1 x)) j (σ mode p i x y a T j)

def stB (x y : Finset (Fin N)) (a : TapeA N S p) (T : Table N S p) (j : ℕ) : Memory S :=
  seg p T (block mode i y) j (stA mode p i x y a T j)

def wbit (x y : Finset (Fin N)) (a : TapeA N S p) (T : Table N S p) (n : ℕ) : Bool :=
  if n < 2*S*p then
    (if n % (2*S) < S then bit (stA mode p i x y a T (n/(2*S))) (n % (2*S))
     else bit (stB mode p i x y a T (n/(2*S))) (n % (2*S) - S))
  else a.2.2.2 (σ mode p i x y a T p)

def word (x y : Finset (Fin N)) (a : TapeA N S p) (T : Table N S p) : List Bool :=
  (List.range (2*S*p+1)).map (wbit mode p i x y a T)

lemma dec_take (x y : Finset (Fin N)) (a : TapeA N S p) (T : Table N S p)
    (n start : ℕ) (hn : n ≤ 2*S*p+1) (hs : start + S ≤ n) (s : Memory S)
    (hbit : ∀ r : Fin S, wbit mode p i x y a T (start + r.val) = code S s r) :
    dec ((word mode p i x y a T).take n) start = s := by
  unfold dec
  rw [Equiv.symm_apply_eq]
  funext r
  rw [← hbit r]
  have hr := r.isLt
  have h1 : start + r.val < n := by omega
  have h2 : start + r.val < 2*S*p+1 := by omega
  simp [word, List.getD_eq_getElem?_getD, h1, h2]

lemma idx_div (S k r : ℕ) (hr : r < 2*S) : (2*S*k + r) / (2*S) = k ∧ (2*S*k+r) % (2*S) = r := by
  constructor
  · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

lemma block_lt (S k p : ℕ) (hk : k < p) : 2*S*k + 2*S ≤ 2*S*p := by
  have := Nat.mul_le_mul_left (2*S) (Nat.succ_le_of_lt hk)
  rwa [Nat.mul_succ] at this

lemma dec_A (x y : Finset (Fin N)) (a : TapeA N S p) (T : Table N S p)
    (n k : ℕ) (hk : k < p) (hn : n ≤ 2*S*p+1) (hs : 2*S*k + S ≤ n) :
    dec ((word mode p i x y a T).take n) (2*S*k) = stA mode p i x y a T k := by
  apply dec_take mode p i x y a T n _ hn hs
  intro r
  have hr := r.isLt
  have hb := block_lt S k p hk
  obtain ⟨h1, h2⟩ := idx_div S k r.val (by omega)
  have h3 : 2*S*k + r.val < 2*S*p := by omega
  unfold wbit
  rw [if_pos h3, h1, h2, if_pos hr]
  simp [bit, hr]

lemma dec_B (x y : Finset (Fin N)) (a : TapeA N S p) (T : Table N S p)
    (n k : ℕ) (hk : k < p) (hn : n ≤ 2*S*p+1) (hs : 2*S*k + S + S ≤ n) :
    dec ((word mode p i x y a T).take n) (2*S*k+S) = stB mode p i x y a T k := by
  apply dec_take mode p i x y a T n _ hn hs
  intro r
  have hr := r.isLt
  have hb := block_lt S k p hk
  obtain ⟨h1, h2⟩ := idx_div S k (S + r.val) (by omega)
  have h3 : 2*S*k + S + r.val < 2*S*p := by omega
  unfold wbit
  rw [if_pos h3, Nat.add_assoc, h1, h2, if_neg (by omega), Nat.add_sub_cancel_left]
  simp [bit, hr]

lemma aStart_eq (x y : Finset (Fin N)) (a : TapeA N S p) (T : Table N S p)
    (n j : ℕ) (hj : j ≤ p) (hn : n ≤ 2*S*p+1) (hs : 2*S*j ≤ n) :
    aStart mode p i x a j ((word mode p i x y a T).take n) = σ mode p i x y a T j := by
  unfold aStart
  cases j with
  | zero => simp [σ]
  | succ k =>
    have h2 : 2*S*(k+1) = 2*S*k + S + S := by ring
    rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel,
      dec_B mode p i x y a T n k (by omega) hn (by omega)]
    simp only [σ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl

lemma history_word (x y : Finset (Fin N)) (a : TapeA N S p) (T : Table N S p) (hS : 1 ≤ S) :
    (mkTree (spk S p)).execute (sA mode p i x a) (sB mode p i y T) []
      = word mode p i x y a T := by
  have hlen : (word mode p i x y a T).length = (spk S p).length := by
    simp [word, spk_length]
  have := execute_mkTree (spk S p) (word mode p i x y a T) (sA mode p i x a) (sB mode p i y T) []
    hlen (fun n hn => ?_)
  · simpa using this
  rw [spk_length] at hn
  have hwl : (word mode p i x y a T).length = 2*S*p+1 := by simp [word]
  have htl : ((word mode p i x y a T).take n).length = n := by
    rw [List.length_take, hwl]; omega
  have hget : (word mode p i x y a T)[n]'(hwl ▸ hn) = wbit mode p i x y a T n := by
    simp [word]
  rw [hget, spk_get, List.nil_append]
  unfold wbit
  by_cases h1 : n < 2*S*p
  · simp only [if_pos h1]
    have hk : n/(2*S) < p := Nat.div_lt_of_lt_mul h1
    have hdm := Nat.div_add_mod n (2*S)
    have hr : n % (2*S) < 2*S := Nat.mod_lt _ (by omega)
    by_cases h2 : n % (2*S) < S
    · have h3 : ¬ S ≤ n % (2*S) := by omega
      simp only [h3, decide_false, Bool.false_eq_true, if_false, if_pos h2]
      unfold sA
      rw [htl, if_pos h1, aStart_eq mode p i x y a T n _ hk.le (by omega) (by omega)]
      rfl
    · have h3 : S ≤ n % (2*S) := by omega
      simp only [h3, decide_true, if_true, if_neg h2]
      unfold sB
      rw [htl, dec_A mode p i x y a T n _ hk (by omega) (by omega)]
      rfl
  · simp only [if_neg h1, Bool.false_eq_true, if_false]
    unfold sA
    rw [htl, if_neg h1, aStart_eq mode p i x y a T n p le_rfl (by omega) (by omega)]

/-! Distribution of the final state -/

def keys (Bs : NeighborLists N) (y : Finset (Fin N)) : List (Bool × Fin p × Update (N+N)) :=
  (List.finRange p).flatMap fun k =>
    (preS mode i Bs).map (fun u => (false, k, u)) ++ (block mode i y).map (fun u => (true, k, u))
      ++ (sufS mode i Bs).map (fun u => (false, k, u))

lemma keys_nodup (Bs : NeighborLists N) (y : Finset (Fin N)) :
    ((keys mode p i Bs y).map Prod.snd).Nodup := by
  have h : (keys mode p i Bs y).map Prod.snd
      = (List.finRange p) ×ˢ (hardStream mode (Function.update Bs i y)) := by
    change _ = (List.finRange p).flatMap
      (fun k => (hardStream mode (Function.update Bs i y)).map (Prod.mk k))
    rw [keys, List.map_flatMap]
    congr 1
    funext k
    simp only [hardStream_split, List.map_append, List.map_map]
    rfl
  rw [h]
  exact (List.nodup_finRange p).product (hardStream_nodup _ _)

lemma run_keys (x y : Finset (Fin N)) (a : TapeA N S p) (T : Table N S p) :
    run a.2.2.1 T (keys mode p i (a.1 x) y) a.2.1 = σ mode p i x y a T p := by
  unfold σ
  rw [← List.map_coe_finRange_eq_range, List.foldl_map]
  unfold run keys
  rw [List.foldl_flatMap]
  congr 1
  funext s k
  simp only [passF, seg, dif_pos k.isLt, Fin.eta, List.foldl_append, List.foldl_map,
    Bool.false_eq_true, if_false, if_true]

lemma dfold_keys (Bs : NeighborLists N) (y : Finset (Fin N)) :
    dfold (qstep A p) (keys mode p i Bs y) (A.initial (hardColor N))
      = A.states p (hardColor N) (hardStream mode (Function.update Bs i y)) := by
  unfold StreamingMachine.states
  rw [← List.map_coe_finRange_eq_range]
  erw [List.foldl_map]
  unfold dfold keys
  rw [List.foldl_flatMap]
  congr 1
  funext d k
  simp only [hardStream_split, List.foldl_append, List.foldl_map]
  rfl

def accLaw (Bs : NeighborLists N) : PMF Bool :=
  (A.states p (hardColor N) (hardStream mode Bs)).bind (bern A θ)

lemma output_law (x y : Finset (Fin N)) :
    ((lawA A p θ side).bind fun a => (lawB A p).map fun T =>
        a.2.2.2 (σ mode p i x y a T p))
      = (piP (side x)).bind fun Bs => accLaw A mode p θ (Function.update Bs i y) := by
  conv_rhs => rw [← piP_marginal (fun C => piP (side C)) x]
  rw [PMF.bind_map]
  unfold lawA
  rw [PMF.bind_bind]
  congr 1
  funext Z
  simp only [Function.comp, accLaw]
  rw [← dfold_keys, dfold_bind, PMF.bind_bind, PMF.bind_bind]
  congr 1
  funext s0
  rw [← run_law (qstep A p) _ (keys_nodup mode p i (Z x) y), PMF.bind_bind, PMF.bind_bind]
  congr 1
  funext TA
  rw [PMF.bind_map, PMF.bind_map]
  simp only [Function.comp_def]
  have e : ∀ (bits : Memory S → Bool) (T : Table N S p),
      σ mode p i x y (Z, s0, TA, bits) T p = run TA T (keys mode p i (Z x) y) s0 :=
    fun bits T => (run_keys mode p i x y (Z, s0, TA, bits) T).symm
  simp only [e, lawB]
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  rw [PMF.bind_comm]
  congr 1
  funext T
  rw [← piP_marginal (bern A θ) (run TA T (keys mode p i (Z x) y) s0),
    ← PMF.bind_pure_comp]
  rfl

/-! Packaging -/

def srcOfPMF {α : Type} (q : PMF α) : CaiZhuInfo.Matrix.RandomSource :=
  letI : MeasurableSpace α := ⊤
  { Carrier := α
    measurable := ⊤
    law := q.toMeasure
    probability := inferInstance }

lemma meas_unit_prod {α β : Type} [Countable α] [MeasurableSpace β]
    (f : (srcOfPMF (PMF.pure ())).Carrier × α → β) [m : MeasurableSpace α] (hm : m = ⊤) :
    Measurable f := by
  subst hm
  letI : MeasurableSpace Unit := ⊤
  letI : MeasurableSpace α := ⊤
  haveI : MeasurableSingletonClass Unit := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  exact measurable_of_countable (α := Unit × α) f

def proto : Protocol (Finset (Fin N)) (Finset (Fin N)) where
  shared := srcOfPMF (PMF.pure ())
  privateA := srcOfPMF (lawA A p θ side)
  privateB := srcOfPMF (lawB A p)
  tree := fun _ => mkTree (spk S p)
  sendA := fun x _ a h => sA mode p i x a h
  sendB := fun y _ T h => sB mode p i y T h
  out := fun _ _ _ h => h.getLast?.getD false
  tree_measurable := by
    letI : MeasurableSpace Unit := ⊤
    exact measurable_const
  sendA_measurable := fun x h =>
    meas_unit_prod (α := TapeA N S p) (m := ⊤) (fun u => sA mode p i x u.2 h) rfl
  sendB_measurable := fun y h =>
    meas_unit_prod (α := Table N S p) (m := ⊤) (fun u => sB mode p i y u.2 h) rfl
  out_measurable := fun _ _ => measurable_const

lemma proto_history (hS : 1 ≤ S) (x y : Finset (Fin N)) (c : (proto A mode p θ i side).Coins) :
    (proto A mode p θ i side).history x y c = word mode p i x y c.2.1 c.2.2 :=
  history_word mode p i x y c.2.1 c.2.2 hS

lemma word_getLast (x y : Finset (Fin N)) (a : TapeA N S p) (T : Table N S p) :
    (word mode p i x y a T).getLast? = some (a.2.2.2 (σ mode p i x y a T p)) := by
  unfold word
  rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat]
  simp [wbit]

lemma proto_output (hS : 1 ≤ S) (x y : Finset (Fin N)) (c : (proto A mode p θ i side).Coins) :
    (proto A mode p θ i side).output x y c = c.2.1.2.2.2 (σ mode p i x y c.2.1 c.2.2 p) := by
  change ((proto A mode p θ i side).history x y c).getLast?.getD false = _
  refine (congrArg (fun h : List Bool => h.getLast?.getD false)
    (proto_history A mode p θ i side hS x y c)).trans ?_
  exact congrArg (fun o : Option Bool => o.getD false) (word_getLast mode p i x y c.2.1 c.2.2)

lemma proto_determined : (proto A mode p θ i side).TranscriptDetermined := by
  refine ⟨fun t => t.2.getLast?.getD false, ?_, fun x y => Filter.EventuallyEq.rfl⟩
  exact meas_unit_prod (α := List Bool) (m := CaiZhuInfo.Matrix.historyMeasurableSpace)
    (fun t => t.2.getLast?.getD false) rfl

lemma proto_outputSent (hS : 1 ≤ S) (D : Finset (Fin N) → Finset (Fin N) → Prop) :
    OutputSentOn D (proto A mode p θ i side) := by
  intro x y _ c
  refine (congrArg List.getLast? (proto_history A mode p θ i side hS x y c)).trans ?_
  refine (word_getLast mode p i x y c.2.1 c.2.2).trans ?_
  exact congrArg some (proto_output A mode p θ i side hS x y c).symm

lemma proto_messages (hS : 1 ≤ S) (x y : Finset (Fin N)) (c : (proto A mode p θ i side).Coins) :
    messages (proto A mode p θ i side) x y c = prof S p := by
  unfold messages
  have : (proto A mode p θ i side).tree c.1 = mkTree (spk S p) := rfl
  rw [this, speakers_mkTree, segments_spk S p hS]

lemma proto_starts (hS : 1 ≤ S) (D : Finset (Fin N) → Finset (Fin N) → Prop) :
    StartsWithOn D (proto A mode p θ i side) false := by
  intro x y _ c
  rw [proto_messages A mode p θ i side hS]
  cases p <;> rfl

lemma proto_profile (hS : 1 ≤ S) (D : Finset (Fin N) → Finset (Fin N) → Prop) :
    ProfileOn D (proto A mode p θ i side) (List.replicate (2*p+1) S) := by
  intro x y _ c
  simp only
  rw [proto_messages A mode p θ i side hS]
  refine ⟨by simp [prof_length], fun n => ?_⟩
  by_cases hn : n < 2*p+1
  · have hn' : n < (prof S p).length := by rwa [prof_length]
    rw [List.getElem?_eq_getElem hn', List.getElem?_replicate, if_pos hn]
    exact prof_le S p hS _ (List.getElem_mem hn')
  · have hn' : (prof S p).length ≤ n := by rw [prof_length]; omega
    rw [List.getElem?_eq_none hn']
    simp

/-- Joint PMF of all coins. -/
def coinsPMF : PMF (Unit × (TapeA N S p × Table N S p)) :=
  (lawA A p θ side).bind fun a => (lawB A p).map fun T => ((), (a, T))

lemma coinsPMF_apply (a : TapeA N S p) (T : Table N S p) :
    coinsPMF A p θ side ((), (a, T)) = lawA A p θ side a * lawB A p T := by
  unfold coinsPMF
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [map_apply_fin, Finset.sum_eq_single T]
    · simp
    · intro T' _ h
      rw [if_neg]
      simp [Ne.symm h]
    · simp
  · intro a' ha
    rw [map_apply_fin, Finset.sum_eq_zero, mul_zero]
    intro T' _
    rw [if_neg]
    simp [Ne.symm ha]

lemma proto_prob (hS : 1 ≤ S) (x y : Finset (Fin N)) :
    (proto A mode p θ i side).coinsLaw {c | (proto A mode p θ i side).output x y c = true}
      = ((piP (side x)).bind fun Bs => accLaw A mode p θ (Function.update Bs i y)) true := by
  letI m1 : MeasurableSpace Unit := ⊤
  letI m2 : MeasurableSpace (TapeA N S p) := ⊤
  letI m3 : MeasurableSpace (Table N S p) := ⊤
  haveI : MeasurableSingletonClass Unit := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass (TapeA N S p) := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass (Table N S p) := ⟨fun _ => trivial⟩
  have hlaw : ((PMF.pure ()).toMeasure.prod
      ((lawA A p θ side).toMeasure.prod (lawB A p).toMeasure))
      = (coinsPMF A p θ side).toMeasure := by
    refine Measure.ext_of_singleton (fun c => ?_)
    obtain ⟨u, a, T⟩ := c
    have : ({(u, a, T)} : Set (Unit × TapeA N S p × Table N S p))
        = {u} ×ˢ ({a} ×ˢ {T}) := by
      rw [Set.singleton_prod_singleton, Set.singleton_prod_singleton]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), coinsPMF_apply, this,
      Measure.prod_prod, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp
  have hset : {c | (proto A mode p θ i side).output x y c = true}
      = (fun c : Unit × TapeA N S p × Table N S p =>
          c.2.1.2.2.2 (σ mode p i x y c.2.1 c.2.2 p)) ⁻¹' {true} := by
    ext c
    change (proto A mode p θ i side).output x y c = true ↔ _
    rw [proto_output A mode p θ i side hS]
    rfl
  rw [← output_law A mode p θ i side x y]
  change ((PMF.pure ()).toMeasure.prod
      ((lawA A p θ side).toMeasure.prod (lawB A p).toMeasure)) _ = _
  rw [hlaw, hset]
  have hmap : (coinsPMF A p θ side).map (fun c : Unit × TapeA N S p × Table N S p =>
        c.2.1.2.2.2 (σ mode p i x y c.2.1 c.2.2 p))
      = (lawA A p θ side).bind fun a => (lawB A p).map fun T =>
        a.2.2.2 (σ mode p i x y a T p) := by
    unfold coinsPMF
    rw [PMF.map_bind]
    congr 1
    funext a
    rw [PMF.map_comp]
    rfl
  rw [← hmap, ← PMF.toMeasure_apply_singleton _ true (measurableSet_singleton _),
    PMF.toMeasure_map_apply]
  · exact measurable_of_countable _
  · exact measurableSet_singleton _

lemma proto_acceptance (hS : 1 ≤ S) (h d : ℕ) (R : CountLaw d)
    (hyb : Finset (Fin N) → Fin N → PMF (Finset (Fin N)))
    (hi : ∀ C, hyb C i = R.bind (fun z => neighborLaw C d z.val))
    (hne : ∀ C j, j ≠ i → hyb C j = side C j) :
    acceptance (proto A mode p θ i side) (hiddenLaw h d R)
      = (((subsetLaw (Finset.univ : Finset (Fin N)) h).bind fun C =>
          (piP (hyb C)).bind (accLaw A mode p θ)) true).toReal := by
  have key : (hiddenLaw h d R).bind (fun xy =>
        (piP (side xy.1)).bind fun Bs => accLaw A mode p θ (Function.update Bs i xy.2))
      = (subsetLaw (Finset.univ : Finset (Fin N)) h).bind fun C =>
          (piP (hyb C)).bind (accLaw A mode p θ) := by
    unfold hiddenLaw
    rw [PMF.bind_bind]
    congr 1
    funext C
    have hmapeq : ∀ B, (piP (side C)).map (fun f => Function.update f i B)
        = (piP (hyb C)).map (fun f => Function.update f i B) := by
      intro B
      rw [piP_map_update, piP_map_update]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, hne C j hj]
    conv_rhs => rw [← piP_resample (hyb C) i, hi C]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    congr 1
    funext z
    congr 1
    funext B
    have := congrArg (fun q => q.bind (accLaw A mode p θ)) (hmapeq B)
    simpa only [PMF.bind_map, Function.comp_def] using this
  rw [← key, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · unfold acceptance
    refine Finset.sum_congr rfl (fun xy _ => ?_)
    rw [ENNReal.toReal_mul, proto_prob A mode p θ i side hS]
  · intro xy _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

lemma accLaw_true (B : NeighborLists N) :
    (accLaw A mode p θ B true).toReal
      = ((A.law p (hardColor N) (hardStream mode B)) (Set.Ioi θ) : ℝ) := by
  have h : accLaw A mode p θ B true
      = (A.law p (hardColor N) (hardStream mode B) : Measure ℝ) (Set.Ioi θ) := by
    change _ = ((A.states p (hardColor N) (hardStream mode B)).toMeasure.bind
      (fun st => (A.output (hardColor N) st : Measure ℝ))) (Set.Ioi θ)
    rw [Measure.bind_apply measurableSet_Ioi (measurable_of_countable _).aemeasurable,
      lintegral_fintype]
    unfold accLaw
    rw [PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]
    congr 1
  rw [h, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]

end Proto

end
end CoarseMatching.LowerBound.Dev.L42

namespace CoarseMatching.LowerBound
open Dev.L42

theorem chk_lemma_4_2 (F : (N : ℕ) → GraphParameters N) (hF : Admissible F) :
    ∀ᶠ N in atTop, ∀ (p S : ℕ) (A : Estimator (N+N) S) (mode : Arrival),
      1 ≤ p → 1 ≤ S → Correct A mode p (F N).c true →
      ∃ τ : Protocol (Finset (Fin N)) (Finset (Fin N)),
        τ.TranscriptDetermined ∧ OutputSentOn (HiddenInputs (F N).h (F N).d) τ ∧
        StartsWithOn (HiddenInputs (F N).h (F N).d) τ false ∧
        ProfileOn (HiddenInputs (F N).h (F N).d) τ (List.replicate (2*p+1) S) ∧
        1/(4*(N : ℝ)) ≤ hiddenGap (F N).h (F N).d (F N).P₀ (F N).P₁ τ := by
  filter_upwards [(lemma_4_1 F hF).2.2, eventually_ge_atTop 1] with N h41 hN
  intro p S A mode hp hS hcor
  have hgap := h41 p S A mode hp hcor
  set G := F N with hG
  set θ : ℝ := (N : ℝ)/(8*G.c) with hθ
  let Q : CountLaw G.d → Finset (Fin N) → PMF (Finset (Fin N)) :=
    fun R C => R.bind (fun z => neighborLaw C G.d z.val)
  let H : ℕ → Finset (Fin N) → Fin N → PMF (Finset (Fin N)) :=
    fun m C j => if j.val < m then Q G.P₁ C else Q G.P₀ C
  let law : (Finset (Fin N) → Fin N → PMF (Finset (Fin N))) → PMF (NeighborLists N) :=
    fun hyb => (subsetLaw (Finset.univ : Finset (Fin N)) G.h).bind fun C => piP (hyb C)
  let v : ℕ → ℝ := fun m => (((law (H m)).bind (accLaw A mode p θ)) true).toReal
  have hgraph : ∀ (R : CountLaw G.d),
      graphAcceptance G R A mode p
        = (((law (fun C _ => Q R C)).bind (accLaw A mode p θ)) true).toReal := by
    intro R
    have hl : graphLaw N G.h G.d R = law (fun C _ => Q R C) := by
      unfold graphLaw
      simp only [law]
      congr 1
      funext C
      exact iid_eq_piP (Q R C) ∅ N
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · unfold graphAcceptance
      refine Finset.sum_congr rfl (fun B _ => ?_)
      rw [ENNReal.toReal_mul, hl, accLaw_true]
    · intro B _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  have h0 : graphAcceptance G G.P₀ A mode p = v 0 := by
    rw [hgraph]
    have : H 0 = fun C _ => Q G.P₀ C := by
      funext C j
      simp [H]
    simp only [v, this]
  have h1 : graphAcceptance G G.P₁ A mode p = v N := by
    rw [hgraph]
    have : H N = fun C _ => Q G.P₁ C := by
      funext C j
      simp [H, j.isLt]
    simp only [v, this]
  have hsum : 1/4 ≤ ∑ m ∈ Finset.range N, |v (m+1) - v m| := by
    refine le_trans ?_ (Finset.abs_sum_le_sum_abs _ _)
    rw [Finset.sum_range_sub, ← h0, ← h1]
    exact hgap
  have hex : ∃ m ∈ Finset.range N, 1/(4*(N : ℝ)) ≤ |v (m+1) - v m| := by
    refine Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr (by omega)) ?_
    have hN' : (N : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      positivity
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (N : ℝ) * (1/(4*(N : ℝ))) = 1/4 := by field_simp
    rw [this]
    exact hsum
  obtain ⟨m, hm, hmgap⟩ := hex
  rw [Finset.mem_range] at hm
  let i : Fin N := ⟨m, hm⟩
  refine ⟨proto A mode p θ i (H m), proto_determined _ _ _ _ _ _,
    proto_outputSent _ _ _ _ _ _ hS _, proto_starts _ _ _ _ _ _ hS _,
    proto_profile _ _ _ _ _ _ hS _, ?_⟩
  have a0 : acceptance (proto A mode p θ i (H m)) (hiddenLaw G.h G.d G.P₀) = v m := by
    rw [proto_acceptance A mode p θ i (H m) hS G.h G.d G.P₀ (H m)
      (fun C => by simp [H, i, Q]) (fun C j _ => rfl)]
    simp only [v, law, PMF.bind_bind]
  have a1 : acceptance (proto A mode p θ i (H m)) (hiddenLaw G.h G.d G.P₁) = v (m+1) := by
    rw [proto_acceptance A mode p θ i (H m) hS G.h G.d G.P₁ (H (m+1))
      (fun C => by simp [H, i, Q]) (fun C j hj => by
        have : j.val ≠ m := fun h => hj (Fin.ext h)
        have e : (j.val < m+1) = (j.val < m) := propext (by omega)
        simp only [H, e])]
    simp only [v, law, PMF.bind_bind]
  unfold hiddenGap gap
  rw [a0, a1]
  exact hmgap

end CoarseMatching.LowerBound
end

theorem solution : type_of% @CoarseMatching.LowerBound.chk_lemma_4_2 := @CoarseMatching.LowerBound.chk_lemma_4_2
