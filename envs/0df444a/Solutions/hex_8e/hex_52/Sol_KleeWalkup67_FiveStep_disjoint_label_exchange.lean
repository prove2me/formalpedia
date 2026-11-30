-- Prove2me | solution 1 for KleeWalkup67.FiveStep.disjoint_label_exchange
-- status  : ACCEPTED   (prove)
-- author  : @Igor Valuev
-- created : 2026-11-27T11:17:28.067581+00:00
-- url     : https://prove2.me/submissions/9ca6f82b-5d50-4495-9a7d-9cac55a3805f

import Mathlib

namespace FiveSAT

/-- Positive and negative literals, represented as two bit sets. -/
abbrev Clause := Nat × Nat
def Holds (v : Nat → Prop) (c : Clause) : Prop :=
  ∃ i, (c.1.testBit i = true ∧ v i) ∨ (c.2.testBit i = true ∧ ¬ v i)

def submask (a b : Nat) : Bool := a &&& b == a

theorem submask_mem {a b i : Nat} (h : submask a b) (hi : a.testBit i) : b.testBit i := by
  have h' : a &&& b = a := beq_iff_eq.mp h
  have := congrArg (fun x : Nat => x.testBit i) h'
  simpa [hi] using this

def Known (v : Nat → Prop) (yes no : Nat) : Prop :=
  (∀ i, yes.testBit i → v i) ∧ (∀ i, no.testBit i → ¬ v i)

theorem initial {v : Nat → Prop} {c : Clause} (h : ¬ Holds v c) : Known v c.2 c.1 := by
  classical
  exact ⟨fun i hi => by by_contra hn; exact h ⟨i,Or.inr ⟨hi,hn⟩⟩,
    fun i hi hv => h ⟨i,Or.inl ⟨hi,hv⟩⟩⟩

theorem must_pos {v : Nat → Prop} {yes no j : Nat} {c : Clause} (hc : Holds v c)
    (h : Known v yes no) (hp : submask c.1 (no ||| (2^j))) (hn : submask c.2 yes) :
    Known v (yes ||| (2^j)) no := by
  refine ⟨?_,h.2⟩
  intro k hk
  rcases (show yes.testBit k = true ∨ j = k by simpa [Nat.testBit_two_pow] using hk) with hk | rfl
  · exact h.1 _ hk
  obtain ⟨i,⟨hi,hv⟩|⟨hi,hv⟩⟩ := hc
  · rcases (show no.testBit i = true ∨ j = i by
      simpa [Nat.testBit_two_pow] using submask_mem hp hi) with he | rfl
    · exact (h.2 _ he hv).elim
    · exact hv
  · exact (hv (h.1 _ (submask_mem hn hi))).elim

theorem must_neg {v : Nat → Prop} {yes no j : Nat} {c : Clause} (hc : Holds v c)
    (h : Known v yes no) (hp : submask c.1 no) (hn : submask c.2 (yes ||| (2^j))) :
    Known v yes (no ||| (2^j)) := by
  refine ⟨h.1,?_⟩
  intro k hk
  rcases (show no.testBit k = true ∨ j = k by simpa [Nat.testBit_two_pow] using hk) with hk | rfl
  · exact h.2 _ hk
  obtain ⟨i,⟨hi,hv⟩|⟨hi,hv⟩⟩ := hc
  · exact (h.2 _ (submask_mem hp hi) hv).elim
  · rcases (show yes.testBit i = true ∨ j = i by
      simpa [Nat.testBit_two_pow] using submask_mem hn hi) with he | rfl
    · exact (hv (h.1 _ he)).elim
    · exact hv

theorem conflict {v : Nat → Prop} {yes no : Nat} {c : Clause} (hc : Holds v c)
    (h : Known v yes no) (hp : submask c.1 no) (hn : submask c.2 yes) : False := by
  obtain ⟨i,⟨hi,hv⟩|⟨hi,hv⟩⟩ := hc
  · exact h.2 _ (submask_mem hp hi) hv
  · exact hv (h.1 _ (submask_mem hn hi))

/-- Each hint gives a previous clause number and a literal forced by that clause.
    Literal zero ends the trace at a conflict. Other literals use an index and a sign. -/
def propagate (db : Nat → Clause) (limit : Nat) : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => false
  | (i,lit)::rest, yes, no =>
    if i < limit then
      let c := db i
      if lit = 0 then submask c.1 no && submask c.2 yes
      else
        let j := (lit-1)/2
        let bit := 2^j
        if (lit-1)%2 = 0 then
          submask c.1 (no ||| bit) && submask c.2 yes && propagate db limit rest (yes ||| bit) no
        else submask c.1 no && submask c.2 (yes ||| bit) && propagate db limit rest yes (no ||| bit)
    else false

theorem propagate_sound (db : Nat → Clause) (lim : Nat) (v : Nat → Prop)
    (valid : ∀ i < lim, Holds v (db i)) (steps : List (Nat × Nat)) (yes no : Nat)
    (h : Known v yes no) (check : propagate db lim steps yes no = true) : False := by
  induction steps generalizing yes no with
  | nil => simp [propagate] at check
  | cons pair rest ih =>
    obtain ⟨i,lit⟩ := pair
    simp only [propagate] at check
    by_cases hi : i < lim
    · simp only [if_pos hi] at check
      by_cases hz : lit = 0
      · simp only [if_pos hz,Bool.and_eq_true] at check
        exact conflict (valid i hi) h check.1 check.2
      · simp only [if_neg hz] at check
        split at check
        · simp only [Bool.and_eq_true] at check
          exact ih _ _ (must_pos (valid i hi) h check.1.1 check.1.2) check.2
        · simp only [Bool.and_eq_true] at check
          exact ih _ _ (must_neg (valid i hi) h check.1.1 check.1.2) check.2
    · simp [hi] at check

theorem rup (db : Nat → Clause) (lim : Nat) (v : Nat → Prop)
    (valid : ∀ i < lim, Holds v (db i)) (steps : List (Nat × Nat))
    (check : propagate db lim steps (db lim).2 (db lim).1 = true) : Holds v (db lim) := by
  classical
  by_contra hn
  exact propagate_sound db lim v valid steps _ _ (initial hn) check

theorem empty_clause {v : Nat → Prop} : ¬ Holds v (0,0) := by simp [Holds]

end FiveSAT

namespace FiveAbstract
abbrev Label := Fin 10
abbrev Face := Finset Label
abbrev Family := Finset Face

def Walk (F : Family) (u : Face) (L : Nat) (v : Face) : Prop :=
  ∃ w : Nat → Face, w 0 = u ∧ w L = v ∧ (∀ k ≤ L, w k ∈ F) ∧
    ∀ k < L, (w k \ w (k+1)).card ≤ 1

structure System (F : Family) : Prop where
  card : ∀ s ∈ F, s.card = 5
  partner : ∀ s ∈ F, ∀ i ∈ s, ∃! t : Face, t ∈ F ∧ t ≠ s ∧ s.erase i ⊆ t
  links : ∀ s ∈ F, ∀ t ∈ F, ∃ (L : Nat) (w : Nat → Face),
    w 0 = s ∧ w L = t ∧ (∀ k ≤ L, w k ∈ F ∧ s ∩ t ⊆ w k) ∧
    ∀ k < L, (w k \ w (k+1)).card ≤ 1

theorem start {F : Family} {s : Face} (hs : s ∈ F) : Walk F s 0 s := by
  exact ⟨fun _ => s,rfl,rfl,fun _ _ => hs,by omega⟩

theorem advance {F : Family} {u s t : Face} {k : Nat} (old : Walk F u k s)
    (ht : t ∈ F) (hstep : (s \ t).card ≤ 1) : Walk F u (k+1) t := by
  obtain ⟨w,h0,hk,hm,hs⟩ := old
  let v := fun i => if i ≤ k then w i else t
  refine ⟨v,by simp [v,h0],by simp [v],?_,?_⟩
  · intro i hi
    by_cases h : i ≤ k <;> simp [v,h,hm,ht]
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | rfl
    · simpa [v,hil.le,show i+1 ≤ k by omega] using hs i hil
    · simpa [v,hk] using hstep

theorem other_completion {F : Family} (M : System F) {s : Face} (hs : s ∈ F) {i : Label} (hi : i ∈ s) :
    ∃ j : Label, j ∉ s ∧ insert j (s.erase i) ∈ F := by
  obtain ⟨t,⟨ht,hne,sub⟩,-⟩ := M.partner s hs i hi
  have hlt : (s.erase i).card < t.card := by rw [Finset.card_erase_of_mem hi,M.card s hs,M.card t ht]; decide
  obtain ⟨j,hjt,hjn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have sub' : insert j (s.erase i) ⊆ t := Finset.insert_subset hjt sub
  have eq : insert j (s.erase i) = t := Finset.eq_of_subset_of_card_le sub' (by
    rw [Finset.card_insert_of_notMem hjn,Finset.card_erase_of_mem hi,M.card s hs,M.card t ht])
  refine ⟨j,?_,eq ▸ ht⟩
  intro hj
  have e : j = i := by by_contra h; exact hjn (Finset.mem_erase.mpr ⟨h,hj⟩)
  subst j
  exact hne (eq.symm.trans (Finset.insert_erase hi))

theorem simplex_closed {F : Family} (M : System F) (R T : Face) (hT : T.Nonempty)
    (hdis : Disjoint R T) (hbd : ∀ i ∈ T, R ∪ T.erase i ∈ F) (z : Face) (hz : z ∈ F)
    (hR : R ⊆ z) : ∃ i ∈ T, z = R ∪ T.erase i := by
  obtain ⟨i,hi⟩ := hT
  let B := fun j : Label => R ∪ T.erase j
  obtain ⟨L,w,h0,hL,hm,hs⟩ := M.links (B i) (hbd i hi) z hz
  have stay : ∀ k ≤ L, ∃ j ∈ T, w k = B j := by
    intro k hk
    induction k with
    | zero => exact ⟨i,hi,h0⟩
    | succ k ih =>
      obtain ⟨j,hj,he⟩ := ih (by omega)
      by_cases ee : w (k+1) = B j
      · exact ⟨j,hj,ee⟩
      have hk' : k < L := by omega
      let t := w (k+1)
      have ht : t ∈ F := (hm _ hk).1
      have hle : (B j \ t).card ≤ 1 := he ▸ hs k hk'
      have hn : (B j \ t).Nonempty := by
        by_contra emp
        have sub : B j ⊆ t := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp emp)
        exact ee (Finset.eq_of_subset_of_card_le sub (by rw [M.card _ ht,M.card _ (hbd j hj)])).symm
      have hc : (B j \ t).card = 1 := by have := Finset.card_pos.mpr hn; omega
      obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hc
      have hin : p ∈ B j \ t := hp ▸ Finset.mem_singleton_self p
      have hpB := (Finset.mem_sdiff.mp hin).1
      have hpt := (Finset.mem_sdiff.mp hin).2
      have hpR : p ∉ R := by
        intro hpR
        exact hpt ((hm (k+1) hk).2 (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hpR,hR hpR⟩))
      have hpT := Finset.mem_erase.mp ((Finset.mem_union.mp hpB).resolve_left hpR)
      have hjR : j ∉ R := fun h => Finset.disjoint_left.mp hdis h hj
      have hjn : j ∉ B j := by simp [B,hjR]
      have hjp : j ∈ B p := Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hpT.1.symm,hj⟩)
      have hpb : B p ≠ B j := fun eq => hjn (eq ▸ hjp)
      have st : (B j).erase p ⊆ t := by
        intro q hq
        by_contra hqn
        have H := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hq).2,hqn⟩
        rw [hp,Finset.mem_singleton] at H
        exact (Finset.mem_erase.mp hq).1 H
      have sb : (B j).erase p ⊆ B p := by
        intro q hq
        obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hq
        rcases Finset.mem_union.mp hmem with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne,(Finset.mem_erase.mp h).2⟩)
      have uniq := M.partner (B j) (hbd j hj) p hpB
      exact ⟨p,hpT.2,uniq.unique ⟨ht,ee,st⟩ ⟨hbd p hpT.2,hpb,sb⟩⟩
  simpa [hL,B] using stay L le_rfl

def bits : List Nat → Nat
  | [] => 0
  | i::is => 2^i ||| bits is

theorem bits_mem (l : List Nat) (i : Nat) : (bits l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons j l ih =>
    simp only [bits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    tauto

def decode (n : Nat) : Face := Finset.univ.filter (fun i => n.testBit i.val)
def encode (s : Face) : Nat := bits (((List.finRange 10).filter fun i => i ∈ s).map Fin.val) % 1024

theorem encode_lt (s : Face) : encode s < 1024 := Nat.mod_lt _ (by decide)
theorem decode_encode (s : Face) : decode (encode s) = s := by
  apply Finset.ext
  intro i
  rw [decode,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,encode]
  change (_ % (2^10)).testBit i.val = true ↔ _
  rw [Nat.testBit_mod_two_pow]
  have hi : i.val < 10 := i.isLt
  simp [hi,bits_mem]
  constructor
  · rintro ⟨a,ha,e⟩; exact Fin.ext e ▸ ha
  · exact fun h => ⟨i,h,rfl⟩

def atom (k : Nat) (s : Face) : Nat := 1024*k + encode s
def valuation (F : Family) (x : Face) (i : Nat) : Prop :=
  if i/1024 = 0 then decode (i%1024) ∈ F else Walk F x (i/1024-1) (decode (i%1024))

theorem value_mem (F : Family) (x s : Face) : valuation F x (atom 0 s) ↔ s ∈ F := by
  simp [valuation,atom,Nat.mod_eq_of_lt (encode_lt s),Nat.div_eq_of_lt (encode_lt s),decode_encode]

theorem value_walk (F : Family) (x s : Face) (k : Nat) :
    valuation F x (atom (k+1) s) ↔ Walk F x k s := by
  have hl := encode_lt s
  have h1 : atom (k+1) s / 1024 = k+1 := by dsimp [atom]; omega
  have h2 : atom (k+1) s % 1024 = encode s := by dsimp [atom]; omega
  simp [valuation,h1,h2,decode_encode]

end FiveAbstract

namespace FiveAbstract
open FiveSAT

abbrev Raw := List Nat × List Nat
def TrueAt (v : Nat → Prop) (c : Raw) : Prop :=
  (∃ i ∈ c.1, v i) ∨ (∃ i ∈ c.2, ¬ v i)

def trivialClause : Raw := ([0],[0])
theorem valid_trivial (v : Nat → Prop) : TrueAt v trivialClause := by
  classical
  by_cases h : v 0 <;> simp [TrueAt, trivialClause,h]

def cX : Face := decode 31
def cY (h : Nat) : Face := decode (31*2^h)
def cP : Face := decode 62
def cQ : Face := decode 930

structure Bad (F : Family) (x y : Face) : Prop where
  system : System F
  left : x ∈ F
  right : y ∈ F
  far : ¬ Walk F x 5 y

inductive Rule where
  | left | right | beginWalk | endWalk | firstShoulder | secondShoulder | fourthShoulder
  | ridge (s i : Nat)
  | three (s t u i : Nat)
  | step (k s t : Nat)
  | boundary (r t z : Nat)

def seed (h : Nat) : Rule → Raw
  | .left => ([atom 0 cX],[])
  | .right => ([atom 0 (cY h)],[])
  | .beginWalk => ([atom 1 cX],[])
  | .endWalk => ([],[atom 6 (cY h)])
  | .firstShoulder => if h=5 then ([atom 0 cP],[]) else trivialClause
  | .secondShoulder => if h=5 then ([atom 0 cQ],[]) else trivialClause
  | .fourthShoulder => if h=4 then ([atom 0 cP],[]) else trivialClause
  | .ridge m a =>
    let s := decode m
    let i : Label := Fin.ofNat 10 a
    if i ∈ s then
      (((List.finRange 10).filter (fun j => j ∉ s)).map (fun j => atom 0 (insert j (s.erase i))),[atom 0 s])
    else trivialClause
  | .three m n l a =>
    let s := decode m
    let t := decode n
    let u := decode l
    let i : Label := Fin.ofNat 10 a
    if i ∈ s ∧ t ≠ s ∧ u ≠ s ∧ t ≠ u ∧ s.erase i ⊆ t ∧ s.erase i ⊆ u then
      ([],[atom 0 s,atom 0 t,atom 0 u])
    else trivialClause
  | .step k m n =>
    let s := decode m
    let t := decode n
    if (s \ t).card ≤ 1 then ([atom (k+2) t],[atom (k+1) s,atom 0 t]) else trivialClause
  | .boundary m n l =>
    let R := decode m
    let T := decode n
    let z := decode l
    if T.Nonempty ∧ Disjoint R T ∧ R ⊆ z ∧ (∀ i ∈ T, z ≠ R ∪ T.erase i) then
      ([],atom 0 z :: (((List.finRange 10).filter (· ∈ T)).map fun i => atom 0 (R ∪ T.erase i)))
    else trivialClause

theorem seed_ok {F : Family} (h : Nat) (B : Bad F cX (cY h))
    (ep4 : h=4 → cP ∈ F) (shoulders : h = 5 → cP ∈ F ∧ cQ ∈ F) (tag : Rule) :
    TrueAt (valuation F cX) (seed h tag) := by
  cases tag with
  | left => exact Or.inl ⟨_,by simp [seed],(value_mem ..).mpr B.left⟩
  | right => exact Or.inl ⟨_,by simp [seed],(value_mem ..).mpr B.right⟩
  | beginWalk => exact Or.inl ⟨_,by simp [seed],(value_walk F cX cX 0).mpr (start B.left)⟩
  | endWalk => exact Or.inr ⟨_,by simp [seed],fun hw => B.far ((value_walk F cX (cY h) 5).mp hw)⟩
  | firstShoulder =>
    by_cases hh : h = 5
    · exact Or.inl ⟨_,by simp [seed,hh],(value_mem ..).mpr (shoulders hh).1⟩
    · simpa [seed,hh] using valid_trivial (valuation F cX)
  | secondShoulder =>
    by_cases hh : h = 5
    · exact Or.inl ⟨_,by simp [seed,hh],(value_mem ..).mpr (shoulders hh).2⟩
    · simpa [seed,hh] using valid_trivial (valuation F cX)
  | fourthShoulder =>
    by_cases hh : h = 4
    · exact Or.inl ⟨_,by simp [seed,hh],(value_mem ..).mpr (ep4 hh)⟩
    · simpa [seed,hh] using valid_trivial (valuation F cX)
  | ridge m a =>
    simp only [seed]
    split
    next hi =>
      by_cases hs : decode m ∈ F
      · obtain ⟨j,hj,hf⟩ := other_completion B.system hs hi
        refine Or.inl ⟨_,List.mem_map.mpr ⟨j,?_,rfl⟩,(value_mem ..).mpr hf⟩
        simp [hj]
      · exact Or.inr ⟨_,by simp,fun e => hs ((value_mem ..).mp e)⟩
    next => exact valid_trivial _
  | three m n l a =>
    simp only [seed]
    split
    next hh =>
      rcases hh with ⟨hi,ht,hu,hne,st,su⟩
      by_contra hn
      have yes : ∀ i ∈ [atom 0 (decode m),atom 0 (decode n),atom 0 (decode l)], valuation F cX i :=
        fun i hi => Classical.byContradiction fun hn' => hn (Or.inr ⟨i,hi,hn'⟩)
      have hm := (value_mem F cX (decode m)).mp (yes _ (by simp))
      have hn' := (value_mem F cX (decode n)).mp (yes _ (by simp))
      have hl := (value_mem F cX (decode l)).mp (yes _ (by simp))
      exact hne ((B.system.partner _ hm _ hi).unique ⟨hn',ht,st⟩ ⟨hl,hu,su⟩)
    next => exact valid_trivial _
  | step k m n =>
    simp only [seed]
    split
    next hh =>
      by_cases hr : Walk F cX k (decode m)
      · by_cases ht : decode n ∈ F
        · exact Or.inl ⟨_,by simp,(value_walk F cX _ (k+1)).mpr (advance hr ht hh)⟩
        · exact Or.inr ⟨_,by simp,fun e => ht ((value_mem ..).mp e)⟩
      · exact Or.inr ⟨_,by simp,fun e => hr ((value_walk ..).mp e)⟩
    next => exact valid_trivial _
  | boundary m n l =>
    simp only [seed]
    split
    next hh =>
      rcases hh with ⟨hn,hd,hs,hout⟩
      by_contra hbad
      have hz : decode l ∈ F := by
        by_contra h
        exact hbad (Or.inr ⟨_,List.mem_cons_self,fun e => h ((value_mem ..).mp e)⟩)
      have hbd : ∀ i ∈ decode n, decode m ∪ (decode n).erase i ∈ F := by
        intro i hi
        by_contra he
        apply hbad
        refine Or.inr ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,?_,rfl⟩),?_⟩
        · simp [hi]
        · exact fun e => he ((value_mem ..).mp e)
      obtain ⟨i,hi,he⟩ := simplex_closed B.system _ _ hn hd hbd _ hz hs
      exact hout i hi he
    next => exact valid_trivial _

end FiveAbstract

namespace FiveAbstract
open FiveSAT

/- A literal in a geometric rule must occur in the corresponding SAT clause with its sign. -/
def covers (fromVar toVar : Nat → Nat) (c : Clause) (r : Raw) : Bool :=
  r.1.all (fun i => fromVar (toVar i) == i && c.1.testBit (toVar i)) &&
  r.2.all (fun i => fromVar (toVar i) == i && c.2.testBit (toVar i))

theorem covers_sound {fromVar toVar : Nat → Nat} {c : Clause} {r : Raw}
    {v : Nat → Prop} (hc : covers fromVar toVar c r) (hr : TrueAt v r) :
    Holds (v ∘ fromVar) c := by
  simp only [covers,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at hc
  obtain ⟨i,hi,hv⟩|⟨i,hi,hv⟩ := hr
  · obtain ⟨eq,hm⟩ := hc.1 i hi
    exact ⟨toVar i,Or.inl ⟨hm,by simpa [Function.comp_def,eq] using hv⟩⟩
  · obtain ⟨eq,hm⟩ := hc.2 i hi
    exact ⟨toVar i,Or.inr ⟨hm,by simpa [Function.comp_def,eq] using hv⟩⟩

def unpack (refs lits : Nat) : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | n+1, x, y => (x % refs,y % lits) :: unpack refs lits n (x / refs) (y / lits)

structure Certificate where
  nroot : Nat
  bank : Nat → Clause
  fromVar : Nat → Nat
  toVar : Nat → Nat
  rule : Nat → Rule
  hints : Nat → List (Nat × Nat)

def Certificate.check (C : Certificate) (h i : Nat) : Bool :=
  if i < C.nroot then covers C.fromVar C.toVar (C.bank i) (seed h (C.rule i))
  else propagate C.bank i (C.hints (i-C.nroot)) (C.bank i).2 (C.bank i).1

def Checked (f : Nat → Bool) (lo hi : Nat) : Prop := ∀ i, lo ≤ i → i < hi → f i = true

theorem by_table (f : Nat → Bool) (lo hi : Nat)
    (ok : ((List.range' lo (hi-lo)).all f) = true) : Checked f lo hi := by
  intro i hl hh
  apply List.all_eq_true.mp ok i
  rw [List.mem_range'_1]
  omega

theorem by_halves {f : Nat → Bool} {lo mid hi : Nat}
    (a : Checked f lo mid) (b : Checked f mid hi) : Checked f lo hi := by
  intro i hl hh
  by_cases h : i < mid
  · exact a i hl h
  · exact b i (by omega) hh

theorem rule_out (h : Nat) (C : Certificate) (last : Nat)
    (checked : Checked (C.check h) 0 (last+1)) (ends : C.bank last = (0,0))
    {F : Family} (B : Bad F cX (cY h)) (ep4 : h=4 → cP ∈ F) (ep : h=5 → cP ∈ F ∧ cQ ∈ F) : False := by
  let v := valuation F cX ∘ C.fromVar
  have good : ∀ i, i ≤ last → Holds v (C.bank i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hl
      have ok := checked i (Nat.zero_le _) (by omega)
      by_cases hir : i < C.nroot
      · exact covers_sound (by simpa [Certificate.check,hir] using ok) (seed_ok h B ep4 ep (C.rule i))
      · apply rup C.bank i v (fun j hj => ih j hj (by omega)) (C.hints (i-C.nroot))
        simpa [Certificate.check,hir] using ok
  exact empty_clause (ends ▸ good last le_rfl)

end FiveAbstract
open FiveSAT FiveAbstract
namespace KWCase5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 65536


/-- Consecutive 16-bit offsets locate each unsigned integer in a block. -/
private def field (offsets data j : Nat) : Nat :=
  let l := (offsets >>> (16*j)) % 65536
  let u := (offsets >>> (16*(j+1))) % 65536
  (data >>> l) % (1 <<< (u-l))

private def clauseFrom (width : Nat) : Nat → Nat → Clause
  | 0,_ => (0,0)
  | k+1,n =>
    let pair := clauseFrom width k (n >>> width)
    let lit := n % (1 <<< width)
    let bit := 1 <<< (lit/2)
    if lit%2 = 0 then (pair.1 ||| bit,pair.2) else (pair.1,pair.2 ||| bit)

private def hintFrom (r l : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | k+1,n => ((n % (1 <<< r)),(n >>> r) % (1 <<< l)) :: hintFrom r l k (n >>> (r+l))

private def unpackRule (n : Nat) : Rule :=
  let a := (n >>> 4) % 1024
  let b := (n >>> 14) % 1024
  let c := (n >>> 24) % 1024
  let d := (n >>> 34) % 1024
  match n % 16 with
  | 0 => .left
  | 1 => .right
  | 2 => .beginWalk
  | 3 => .endWalk
  | 4 => .firstShoulder
  | 5 => .secondShoulder
  | 6 => .fourthShoulder
  | 7 => .ridge a b
  | 8 => .three a b c d
  | 9 => .step a b c
  | _ => .boundary a b c

private def packedClauses (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (if g < 29 then (if g < 14 then (if g < 7 then (if g < 3 then (if g < 1 then (field 0x5c305a205810560053f051e04fd04be048004440422040003de03bc037c033c02fc02bc027c0240021b01f601d101ac01870162013d011800f300b10076003b0000 0x74170340f60b81a07d06c0303d82e0181ec0d00c0f20680607d068180580c0081b41c068180580206c1c068180580c06ec3900c0f90dc0303e42b00c0f70ac0303ec380d8340a80206e43a0d8340a80206dc3a0e0340a80206d43a0e0360a80206ac3a0e0360d00206c3a0e0360d02a0686a167e81c35093f40e16849fa070d41cfd0384a0e7e81c34fd00c0e167e80607093f40303839fa0181fea1885210830040d02808018040081a0a0240801c06034320c02e0b02a06 j) else (if g < 2 then (field 0x5c605a30580055d053a051704f404d104ae046d042c03eb03ab036d0348032302fe02d902b4028f026a0245020301c401850146010600c700870065004300210000 0x298a21681d514c0f03aa2881e074c5103c0e789a1581cf1242b039a1581a072c2b0340e789825090150180d344e128480a80c0696270982405406035627098250900603689c26094240540d2147cfd0390a3a7e81c7d1d3f40e428d9fa071d46cfd03909fa0681c74fd0340e367e81a07fa9023c8e23406037428098220500a06d85012040090100d30a0240801a0201b9118420f8300201b2130480f02003036e220841e05c0303461080a07083e0281fe1e80a07d0640d03 j) else (field 0x63f061c05f905b805790554052f050a04e504c0049b04760451042c040703e203bd03980373033002ed02aa0267022401e501a40164012300e300a4006300230000 0x5d0d41703921a82e077460178480d01606b8c02f0b8240680d334c51b0399a5e8d81cc52f46c0e6698a0e07334bd070398a5e8381ccd1b41c0e628da0e073346c170398a360b81cbd1b05c0e668382e073141c170397a0e0b81ccd304b91a418160698a64972348302c0d2f4c930469060581a36992609720c0b0341d324c12e4681606ba649825c8d20c0d3c5a160540c81406cc5a1605413814069a2d0ac290600903622d0ac2909809034c5a158521303006962c0ac2805c08035e2c0ac2809408035514c2d03 j))) else (if g < 5 then (if g < 4 then (field 0x59a057705540531050e04eb04c804a50464042303e203a3037e03590334030f02cc02890246020301c00181015e013b011800f500d200af008c0069004600230000 0x328ba0c81e31741903ca25832078c4b0640f286e0c81e30dc1903ba1b832078c641704a0d81806ba320c42506c0c034b19062170360601b2320c42e0941b034bd1d4240e6e97832072f47419039aa120c81cdd344b91c42018069aa6c97238840300d2f4d934471080601a3a9b268972100c03425364d12e4701806ca6c9a25c8e2100d845f1240f08ba2481e117c3503be2e86a0784490d40ee8921a81e117c1703c22e82e07844905c0ee8920b81e10d41703 j) else (field 0x59a0557051804f504d204af048c046904460423040003dd03ba039703740351031002cf02aa02850260021d01da01970154011100d200af008c0069004600230000 0x21a9c26c992400e0375384d9324810c06ce318be079c5f1340f18be2681e718c3903ce2f872078c4d0e40f38be0d81e317c1b03ce26836078c4d06c0ef89a0d81e70e41b03c61c836079c621784c0e01a06c6330bc260700d034c51f42c0e728f836073147c1b039ca689823c850340d354e1304790a0681a629c2688f2140d0347d384d1304281a0685a709a2608f0340db4e1344c11e4281b18ba2581e31743703ca2586e078c4b0dc0ee8961b81e518c1903 j)) else (if g < 6 then (field 0x5e505a2055f051f04fa04d504b0048b04660441041c03f703b50392036f034c0329030602e302c0029d027a0257023401f301b201710131010c00c9008600430000 0x14356958559060d01a0ead2b0ab2841a036aad2b0ab2848303525473f40e92a19fa074750cfd03a2a867e81d24fd0ac0e8e7e85607453f42b03a19fa1581fea90a3288a10540d9c650ec0f38c21d81e51843b03ce2787607944f0ec0f28c20e81e713c1d03ca2783a07844f0740f28760e81e10ec1d03ce320c0270740e0365198601383a0701b08cc3209c1d0380dd8cc320c0270380d334850d039ca6c99240860380d374e1324810c0701a669c26c902180e03485384d9324301c06 j) else (field 0x65c0637061205cf058c0549050604c30483045e041b03d803950352030f02cf02aa02850260023b021601f101cc01a70182015d0138011300ee00c9008600430000 0xaeab21c81d1d0b0e40ec2ae2b0a32141c0357560561464283806acac0ae28c850700d475815c5610a0e01a16b02b8ac28c1c0372b02b8ac28c8503575450dc0ebeae2aca22101b035755e559444203606ababcae2888406c0d455795c559080d81a12af2b8ab2881b036eaf2b8ab288840356d5955c0eb6aca86075b55d4303adab28381d6d5741c0eb2aba0e075b55c3503acaae1a81d6d430d40eb2a186a075750c3503ada0e1a81d65070d40eae8386a075b56156509060d01ab2ad2aca120c1a0355d5a561424183406 j)))) else (if g < 10 then (if g < 8 then (field 0x60305de05b90594056f054a0525050004db04b60491046c0447040403c1037e033b02f802b70292026d0248022301fe01bb0178013500f200af006f004a00250000 0x5bd6d46c0edeb5a36076d5ad1b03b6a868d81db56b1240edea1892076d50c4903b5a862481dbd1b1240eda8d892076b46c4903a1a362481dbd6c5a9424684806b6adcb52848d0900d6b5b96c5091a1201a86b72d8b5234240346d6e5b16a508480692b72d8b52848d035855b4340ec2af876076156c3b03afab61d81d250d0ec0ec2af2b4a42181d0357d60569484303a06adac0af290860740d495815e5690c0e81a1ab02bcad2901d0376b02bcad29086035855951c0ebaaca8e075951d0b03 j) else (if g < 9 then (field 0x6b60673063005ed05aa05670526050104dc04b70492046d0448042303fe03bb0378033502f202af026e0249022401e1019e015b011800d50094006f004a00250000 0x2eab92dca424027035cd745b9484804e06b7ae8b92909009c0d495d1725b9201381a42ba2e4b729027034f5d1725b9484801aeab8ada07715b54703b6a8e8f81dd5711340eeab689a07715b44d03baa8e2681db5471340eeab82d8a323c26035c5745b1464784c06b6ae8b828c8f0980d475d1705b11e1301a3eba2e0b628c26034d5d1705b1464781ae6b8ad6076b5151d03b9ae0b52888e0940d715c96a5111c1281ad6b92e0a22382503515725c16a4704a068eae4b82d4a20940d2d725c16a5111c06b7adab581dbd6d50c0edeb5a86076d5ad4303 j) else (field 0x65a061705d405910550052c050804e404bf049a04750450042b040603e1039e035b031802d50292026e0249022401ff01bc0179013600f300b0006f004a00250000 0x302c12dcad26430035bd826015a4c8600699b04c02dcad0c00d85826016e5693206f3384a503f3334a503e1334a503c1afeb681e0d7f5640f06bfa62077f5b53103bfab29881e0d5917c0efeac8be07835f96c561301781afec12d8ac2602f035b5825f9584c05e06acb04bf2d8980bc0d316097e5b1581781b7ccb28c0f02bfad607815fd5703c0afe9781e057e5a9564b85c06bfb00b52ac970b80d6b6017e5592e1701aaec02fcb525c2e034bd805f96a5585c06bac02fcb52ac97035cd6f5240ee6b7a4207755bc4f03 j))) else (if g < 12 then (if g < 11 then (field 0x51604f104cc04890464043f041a03f503d003ab03860361033c031702d402b0028c02670242021d01f801d301ae01890164013f00fc00d700b2008d006800430000 0x30ac18ce07854e46703c2b04ba2c09c0cc0d856057303c2b02af81e157357c0f0ac0a6e07855cd3703c2abe9b81e15811940f0ab98ca078557c6503c2a6e3281e15805c95e4d86406f33946303f32a46303c2afeb881e157f5740f0ab8aba07855fd3503c2ae29a81e155d4d40f0abf8c607855c46303c2a6a3181e157e5c15c4d06206c1adead81e0d5b4cc0f06b78c2078356c6103c1a663081e0d805b95a4c86006 j) else (field 0x68406730672064d0628060305de05b905940551050e04cb04880445040203bf037c033902f602b30270022d01ea01a70164012100de00b90094006f004a00250000 0xfb00feef9b0a07f772d8503fbbe27b81fdde73dc0feee49ee07f760cf703fbbe0f3390c11ec0df77b9e4719803d01beef63c4e22fc79037c5f2761ba5d0e806dbbe4f63a8b81c80ded7c1d06c96c3801adaf83d8e836470037bdec739b05a8de06f6bdce7360b51bc0d59799e27419e3301aaef23c4e73386503725ca6e9a64e0ac06dbb94e23449a1500dc9711b2679302901b8ae4364cf26052034c5c8711b2678a40697b8ce2360ce1440d1f6e9b66c98c2481b0ac1aea078560d6103c2aeab081e15834e40f0abaa7207855853903 j)) else (if g < 13 then (field 0x480045a0434040e03e803c2039c03760351032c030702e202bd02980273024e0229020401df01ba01950170014b0126010100dc00b70092006d0048002300110000 0x8141b8480e050661003814178380e030ee320380c1d8500e010e630038041b8480ffe1bc5c07ff0661003fd8771901fec398c00ff61bc5c07fb0d62c03fd83b0a01fec1b8480ff60cc2007fb05e0e03fc9fb7a01fe4338a80ff218c5007f90be2603fc8571101fe4158300ff209c1407f90460803fc81b0201fe40b8080ff204c0007f901dfe03fc806fd01fde03f801 j) else (field 0x4c0049a0474044e0428040203dc03b60390036a0344031e02f802d202ac02860260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0x84c679780e1318e5a0384537cb80e114d72c038452fc980e111965c03844639680e11176540383d33ca80e0f4c7280383d2fc980e0f186580383c5f9580e0f17654038344f9180e0d0a62003834278780e0d076140382c5b9480e0b15e4e0382c4d9100e0b0a6200382c258700e0b06e1203824579380e0912e4203824198400e0513e46038144d9100e0512e4203814499000e050761403 j))))) else (if g < 21 then (if g < 17 then (if g < 15 then (field 0x4c0049a0474044e0428040203dc03b60390036a0344031e02f802d202ac02860260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0x8ac5b9480e2b16650038ac4f9180e2b11e3e038a45b9480e2915e4e038a44d9100e290e6300389c599400e2715e4e0389c4b9080e270de2e0388c4f9180e23136440388c4b9080e23126400388c3b8c80e230e6300388c378b80e230d62c0388539cc00e2119e5e0387c659700e1d4d72c0385539cc00e154df2e0385533ca80e1519e5e03854659700e15186580384d39cc00e134d72c03 j) else (if g < 16 then (field 0x4c0049a0474044e0428040203dc03b60390036a0344031e02f802d202ac02860260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0x90c639680e4317654039056fd980e415b764039056bd880e4118658039045f9580e4117654038fd61d600e3358758038cd5fd580e3319e5e038cc659700e3318658038c561d600e3157754038c559d400e3119e5e038c4639680e3117e56038bd5fd580e2f57754038bd57d380e2f1965c038bc639680e2f17654038b55bd480e2d56750038b557d380e2d18658038b45f9580e2d1765403 j) else (field 0x4c0049a0474044e0428040203dc03b60390036a0344031e02f802d202ac02860260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0xbd509c000ef541efe0397d85df00e5d6177c0396d85df00e5960f7a0396581de00e5760f7a0395d7fdd80e5560778039557fdd80e535d76c0394c679780e515cf6a03944659700e4f5c7680393c639680e475d76c0391d73da80e475bf660391c679780e471965c0391c619600e455d76c0391571da00e455b76403914679780e4518e5a0390d73da80e435c7680390d6bd880e431965c03 j))) else (if g < 19 then (if g < 18 then (field 0x4c0049a0474044e0428040203dc03b60390036a0344031e02f802d202ac02860260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0xc1537cb80f054cf2a03c0d61d600f035775403c0d59d400f034e73003c0d35cb00f034c72803c055fd580f015775403c0557d380f014df2e03c0535cb00f014bf2603bfd9fe580eff56f5203bfd59d400eff55f4e03bfd33ca80eff4c72803bfd2fc980ef56378403bd549d000ef551f3e03bd545cf00ef550f3a03bd521c600ef547f1603bd51dc500ef546f1203bd50dc100ef542f0203 j) else (field 0x4c0049a0474044e0428040203dc03b60390036a0344031e02f802d202ac02860260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0xc6575db00f195cf6a03c656fd980f194e73003c6537cb80f194cf2a03c5dbbec80f176cfaa03c5d75db00f175c76803c5d6dd900f174e73003c5d35cb00f174c72803c55b1ea00f155cf6a03c5571da00f155af6203c5537cb80f154d72c03c552fc980f136c7a803c4d6fd980f135b76403c4d6bd880f134cf2a03c4d31ca00f134bf2603c1561d600f0557f5603c155bd480f054e73003 j)) else (if g < 20 then (field 0x4c0049a0474044e0428040203dc03b60390036a0344031e02f802d202ac02860260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0xcfd6dd900f3f5875803cfd5dd500f3f5675003cf5cff180f3d5cf6a03cf571da00f3d5af6203cf55fd580f3d5775403cf557d380f3b747c803cedcff180f3b5bf6603ced6dd900f3b5af6203ced5bd480f3b5675003ced57d380f316177c03cbd85df00f2d6177c03cad83de80f2b6077803ca5c9f000f29717bc03ca583de80f295ff7603c9dc7ef80f27717bc03c9d81de00f275ff7603 j) else (field 0x4c0049a0474044e0428040203dc03b60390036a0344031e02f802d202ac02860260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0xd9d83de80f676077803d95f1fa00f657b7e403d9583de80f655ff7603d8deff980f637b7e403d8d81de00f635ff7603d6585df00f576177c03d5585df00f5360f7a03d4d81de00f5179fde03d45e3f680f5160f7a03d457fdd80f4f797dc03d3de3f680f4f6077803d3d7fdd80f415d76c03d0573da80f415bf6603d0561d600f4157f5603d055bd480f3f747c803cfd75db00f3f5c76803 j)))) else (if g < 25 then (if g < 23 then (if g < 22 then (field 0x4c0049a0474044e0428040203dc03b60390036a0344031e02f802d202ac02860260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0xf95f7fb80fdf7dfee03f75f7fb80fdb7dfee03f25f1fa00fc97b7e403f25e7f780fc77bfe603f1dedf900fc17dfee03efdf7fb80fbd7dfee03ecdf1fa00fb3727c003eadf1fa00fab7b7e403eadc9f000fab717bc03ea5eff980fa97b7e403e5dc9f000f97717bc03e15d1f200f8567f9603df5f7fb80f7b7dfee03de5f7fb80f777dfee03db585df00f6b6177c03da585df00f677bfe603 j) else (field 0x58a055d0530050304d604a9047c044f042203f503c8039b036e0341031402e702ba028d02600233020601d901ac017f0152012600fa00ce00a20077004c00260000 0x3386e0e8360994390741904c6278360c82630ec1b0641318560d83209744f0740d04ba2683606825f12c190341258760c81a098c3b0740304c21c83601824b0e41b00c12f86e0c80609943505c0304c61a82e0182670ac0d00c13285606806098c2b0340304b62789a00825913c4b00412b89a2580209342d03c0104961681e0082430e4370041390b4050041370b4050041270741900412506c190041360780a0082640f0140104fa5f7fb80fe77dfee03 j)) else (if g < 24 then (field 0x5b105820553052404f504c604970468043a040c03de03b103840357032a02fd02d002a302760249021c01ef01c201950168013b010e00e100b40087005a002d0000 0x1313f41b05c125e7e8320b824e4fd03403049b9fa0680609353f40d00c12667e81a01824bcfd0340304f3394e106c13cce919c4d04f32b46706c1328b2278160994450dc1104ce308be0682651845d00c1318be2e81a098c5f1740304ce2789a1b826713c4d00c13289e2587209944f12c1b04ca278960182631344b0ec13189a25806099c4b0ec3904ce1d8720682650ec370341318721b81a09944d0e42b04be2586e158263124350ac12486a1583a099c4b0741b04 j) else (field 0x5e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000 0xb09fa1d872095f3f43b0dc12ba7e8721b8256cfd0ec3504ac9fa1c86a09613f42b00c12be7e8560182574fd0ac0304ad9fa1580609593f42b00c12ae7e85601824e5374d40d049ca6e9a80609394cd313f4126e99a5e7e824dd334bc0d049aa62979fa09354c52f034126a98a5e01824bd21434fd0490a1a7e836093347d0b3f412728ea127e824cd1d424fd0498a3a849fa091d424fd05c12728da0e7e824dd1b41cfd049aa36839fa091b41cfd07412727e83a0d824ccfd0741704 j))) else (if g < 27 then (if g < 26 then (field 0x5e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000 0xb6a8a8e9fa0945474fd13c128a8e9fa24825d54346cfd04b9a868d9fa097150d1b3f412ea7e89e26825ccfd13c4b04b79fa27892096d3f44d12412ea7e85606825ccfd0ac0d04b89fa1581a096f3f42b03412d67e85606825855f574fd04b0abeae806096156d593f412beadaae7e8257d5b55c0304aeab2ab9fa095d5655700c12b2a4a1a7e8255d49434fd04ada8e859fa0961515093f412b6a2a127e8256545424fd04a2a127e86a096150d073f412bea1a0e7e825754341cfd04 j) else (field 0x5e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000 0xc1aae97a0e098150d1b41c12fea1a36838250d1b41c6104c1a36308be098341c6117c1302988c22e82605071845d04bfa862f8ba097f46c5f17412fe838be2e8260d431243504c0a862486a097f50c490d41286998921a825fd331841704bfa362482e095b46c4905c13068386a0b825fd070d41704baae6b89fa09755bd6d3f412eab7ada15825cd6f5acfd04b8adab59fa09715b56b03412e2a4a427e825b549484fd04b5a92909fa0949484fd13412dea3a3e7e825d545474fd04 j)) else (if g < 28 then (field 0x5e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000 0xc0a3a25832097f4744b064130a8486e0c825fd090dc1904b9a121b83209835bd6d41c1306b7ada0b826056f5ad0704bfadab5a0e097f5b56b1841306adab20b826055b55c1704bfadeacaae097f565574cc12feacaae8d825fd5955c6104bfab2ab892096f56d434bc12daaca8699825b55950d2f04c0ab299a5e097f5bd3346c12deaca668d825b55b4c51b04c1ad697a36096b5652f46c12feada6683825b55b4cd0704b5ab699a0e095b4cd0712412deaca6283825ad594c50704 j) else (field 0x5e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000 0xc1a161c836097f42c3906c130ac0afea282615815fd1d04c2b02bfa1209856057f12c130ac0afe1b82615815fc1904c2ae6b8a5e09855cd71424130aafaba97826155f5751d04c2abeae8ba098557d5d064130ab5aaea2825ad575146304c2a8a9ba6a09855ad2f474130aaba5e848255d2f4246304c0a8a8ea12097f5151d424128a8ea122e826156b1946304c2a8a328c609854bc6518c130a8e8ca3182615091946304c2a8a2586e09815144b0dc12fea28961b826151d12c1904 j)))))) else (if g < 44 then (if g < 36 then (if g < 32 then (if g < 30 then (field 0x5e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000 0xc2b06bf872098560d7f06c130abaae2ac82615755c50b04c2aeab883609855b561574130ab0aba8f82615615744d04c2ac2ae83609855b55951c12daaca8e3382615594e53504c2ada98a3e09855653142c12b298a1626826154747d0b04bfa8e8fa16094747d0b17c130ab68ce31826154719c6304c2a62338c6098547c6718c130a858ce3182615471343904c1a8e26872097f51c4d0e4128e9889a1c826151f1341b04c1a3e26836097f47c4d06c12b28f89a0d826150b0e41b04 j) else (if g < 31 then (field 0x5e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000 0xc2b06c0a42098560d81434130ac1b021d82615755cd0d04c2ac2afa6609855855f484130ab0abe27826156f56d4904c2a929ca6e09855bd33484130aada66868256d334344f04c2a9290a1a0983525214341302a4a428682525214346104c2ade338ca098556c67194130aa48ce32826153319c6504c2a42338ca098543467194130ab78c227826054913c3b04a4a6e2787609854844f07413029089e0e826050d0ec1d04b9a1a1d83a098560d7f51c130ac1afe8f82615835fd0b04 j) else (field 0x59b05850570055c054b053b050204c904900457041e03e503ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000 0x4c0005dfe02dfa02c200fe00e15836057f3f4170ac1b02bf8060b8550d1b41cfd05a1a36839fa3282e14fd19c6518c170a7e856068060b833f42b0340305eab6ed18c609f77c5ed4c413eee4b8aac827ddd15b55904e8adaac9ee09f76cd6d4c413eecfab2988267d594c4f704fbada7b9e609f7564f73cc13ee989ee79827dd9d55d2f04fbaae7a9e609f74bcf53cc13e2ecba226827c51f24c4d04e4b4ecf83609c947c9306c138ecfa628382615836054904 j))) else (if g < 34 then (if g < 33 then (field 0x30802e502c2029f027d025b0239021701f601d501c301b1019f018d017b01690157014501330121010f00fd00eb00d100b900a100890071005a0043002c00160000 0x9a1681e072c2d03c0e18721b81f21680a07b85a0281ce0e8320728360c81ec0f0140f20780a07f480fce03f280fbe03ee80fb603e080f7e03de80efa03bd80ef203bb80fede8059c54058c50057c4c055c440558300a70501460802d8100ae0202 j) else (field 0x40f03880345030c02fa02e802d602c402b202a0028e027c026a02580246023402230212020001db01b60191016c0147012200fd00d800b3008e0069004600230000 0x6700d805c95e4e1364c91e4711a430340d9ca64982348302c0d39035304181605db4076b01da4075901d5c075501cc4072f01cb4065f01974065b01f980f2c06f401f8bda9881f25c55640fa2b6ab207b35b53103cfab29881db4f73cc0eb27b9e607313dcf303ceaae9781d5cf53cc0e5e7a9e6076c4f1340ec89e2581d71344b03 j)) else (if g < 35 then (field 0xc320bef0ba20b550b1c0ad90a8c0a3f0a1009c3098a09470918086707f2078706b805ff05bc056f050e044b041203b3036603230274023b01ee015300fc00a50000 0x2fe83ab4a12648d035fd436016e569324681e739464c9a2648d20c0f394bf2646906059ca68992608d20c0d7f46d826016e5693207bfa3624b04c02b49903dfd6d1257404bfa8624b00ad2648d03dd449901424681687b26c4b723424035fd590d56004bfca8c1300ba2dcb02b4a1270992608d20c300901a08d5f50d3a305815c56942431060d02edbb26c5222e8b82dca123424055fe54609805d16e5b16056956509384c9304b91a418601203414cf08300b02b49c2689926097234862148420c300901a095fd096016a5592e06bfa3a848bab52bcab03dfd0b17d60561384c038068273c20c02c0ad2709b2689926097234862148420c300901a09d8403561420d01738cabf2e0a1268862148304c3467601745b9384c81e12c02fcab25c8e036760160569384c9304b91c4690c42908418601203411afac0ad2181d02c2c675f960561384c01f3b00b92bc9c2649825c8e234862148420c1a07c2c675f960561384c11e0884b00bf2e4af2ac97238119d805c95e4e1324c12e4791c4690c429084183410 j) else (field 0xc4d0b740b090a620a0109c80971092e08e1089e083307e607ad076a070906c6068d065e05f305ce056d0516048303e6034902fc0269020801b1010a009700540000 0x181036585f9745b96a56146511424e1324b92042906178480681615ab85606ea5162b0a12148420c15811740d961745b946511424e1324805e1201a0584302a48ba06ae8b72709924013814757e4d12e05c0a86b72d8b52b08d20c11815151d5f9344b81aeab92dcb628c8f2340f815bd6c5191e4681ade27c8cb6290a32849023c8d0551d825f9584e1344281f02bfcb0c12340b1fca1384d10a0681afeb78369c264972348520c133106d324b91a4181afeb7a16c12700b815fd33468126601c290726c902388d2180c056057f56c0eb6acea0af2b8a42188420c13815fe586096e569324682302bfc8d204651642907304b72b49923483076057f91a408ca2c8520e6096e569424c91a4183f02bfc8d204650a41cc12dcad28499234830681f7f42c39609605613807868c319304b92dcb02bcad288a12709b2641d0d8c9605795a521465114209a3a1a30b04b02bcad27011815fc6191a408ca148395a509324690c429060d043085601c8d200c8250740e0300b05d855c561424183406d62c521465090c4290608 j)))) else (if g < 40 then (if g < 38 then (if g < 37 then (field 0x923090808e208bd088e0869081b07ec07a90784075f0744071f070406df06ba06950666063705df05a60558052804e5046603dd034a02ad026001eb019400d90000 0x47d0a02d451f4280e3e31a14071f18f50428123e0da1407a8adaaca3e31836c103c7c6706d0a04aeab3a828c850040d8347d0a03a3a3e8501dfd1f02bfa3e8581c7cf7028f9ee0d81dfd5947c0e3e7bafc071f3dd7e5b012ba8f9eebf026778bab2989eee22fcb6045b55d47cf75f81717bfd6d564f75f93007c5d0b6097e048fb04bf2d8ac2140d81961825b1584e1304690a4185e06833032c304b62b09c2608f2348520c2f0341b81961825b1584e1324c11e4690a4185e0683b032c304b62b09c2649825c8f2348520c2f0341f81525216096e4e13207c0a42c12e8b7290a3288a12709905e056b485745b96c5191a08c0cb0bf2d8ac28c9c2689925c9023c8d214830bc0d02c2581036585f9745b96c5a958519384d1324b9204690a4185e0681615 j) else (field 0x8e1089e085107fa07ad076006ff06b20665063605fd0588056304ee0483042e03af03760329030e02e902ba028b025201f101a40161010000d10083004a00110000 0x17f4e5825b1584681afe9ca0ec12d8ac2340f7f609745b1605613846822fe988ce0db009b2340f2119c1b601364290607bfb04ba2d8b02b09c2608d04cdd2f4e1304711a4181efea48cf073008d0340f815fd8246812fe8eae4af0c80b7f19c5f5d16c521465091a0e01a0bbfa8a8e81dfc67901745b148519424711a0302efe338be06a90a3284260700d05670ac0d8b0600e01a05822fe33c80ba2e4b6290a32848e23406065fd455c93619016fea3ae8b62c0ac2140f0b4680a16bf234070b18d7e4681216bf2b08d0242d825f95846816e2a1ca5232e88d098180541373919745b9484711a0785b04bf2e0ac2340d7593a425c9704684c0c02a098589abf2b00981ae29889ac12fcac03c2c4d5f9584c017068589abf2b00b1f01 j)) else (if g < 39 then (field 0xa1809c109920959090c08c90868082f07e2079f072a06dd06ae064d060a05d105a2055504fe046b043203db0348028d01f001b701880159010c00b5008600430000 0xaca5e86832ba26c8e234117f5d16c46812feba2d8972340b7f565745b92e4682a079ba68972388d20c0d7f565805c9564d92e4282a09908cac12e8b002dfd455c9564d91c4201efeb7ae8b625c8d035642b8c22c5715651942429084182efeb7ae8b62408e2340f7f5bd5952412feb7ae8b92d8a42408d05413735bd465091c4681afeba2d8ac2340b835fd2f4681306bfae8b72b0972340f835fd745b9584b91a4302306bfae8b92dcac2849b264972188520c0b075cd745b91c46816feab806ac2848420c1c0460d7f00d745c96e559424d93243108060160ec1806c02e8b92dcae2aca3288a126c99218840340c02c2583194035d1725b946511424d9324301a060160fbfa12c026c9702dfd1d6012e04c1afe99a34097f4cd2f4e1204690c07bfa87b36a4c02b08d20c11835fd0746812fec12e8b62b08d035fd61425804682a06 j) else (field 0x78307490724070906e406bf0690066b063c060d05d405910544051f04f004b704880459041603f103c2038c035302e802af0276021f01aa014900f200a500610000 0x62abfa8601b000b7f4752e03ba806057518c0303baaba0181dd42b5c97004ba8068e01dd57146c2b04ba8068e0540975514034702a05baa8a8d8069a2380d755151b00d7e4d11c07baab20181dd5594740304baab201abc8e02dd40d5c02a04b0ab201abc095951c5f5d1384d01a6e01a3407735d16c4681370ad5e5590805b0abcad2181d02d7d59569565090c420380d0020aaf86e1c0680102d755e559080d816729b268992609021885044bc630dd805f974579564d91c4682eb297afcba26c9a2348420c13594bd1d00d7e4d93442022beaca3a01afc9a2100f08a3ac02fc9b2680d594bd744d9344711a4210609 j))) else (if g < 42 then (if g < 41 then (field 0x82307e007a70778073e070506d6069d066405f905b60587054e051f04db04980455041203cf038c033f02fb02a4024d020a01e501ab0167013700df007d00440000 0x5855f05c035c13406b9a36a428c1502c6c1d00d3604c4c1b00d704d0166e01a68972380b2f00d704d0125e01ae09b2680b2f00d704d11a05aea3a01b00b82d4ac26c0c018152f00d704d11c4681afe01ae09a025fc035c1344b816feadab20182676bfab68db0097035fd6f56d1b00d2e06bfab601ae08e2340d7f00d70569344b81afe8d806ad25c30035fd3346d805686006bf8c201ae0ad2689703e76bfa36c130097035fc6100d704d12e4681608bfa36c13009825c2f0b8117f1841700d5a4b81b02bf806078aafe01ae09a02e2abf806c02e00c0362abfa8a840262abf806c02e0b02880c0462abf806c02c0ab28825030137f51c035815805c557f56c036015606 j) else (field 0x5f505da05bf05a40589056e05530524050904ee04d304b8049d04820467044c041303df03aa0374033b02dc02ad0274023101d401690144010100c00087004e0000 0x1214740a428d814751b029081a051d0340a3606814811c4680c0486a16050b4240a1a8381425070286806050b00c0a12018141c0302862148420c0102d010030080102d0120400e0301720c02e0b02a05a28cabf2e09a02e500d7058148511424d02a098d806b8268091b00d704d06405b9a3601ae0ad2680d700d7052144509340e82a09ada360b806bf2c09c26c970c8155f00d60038d8ca01b00b82680d9c6500d704d03406ad8ca01ac09c02d851b00d704d0171383d8156c175f92e07 j)) else (if g < 43 then (field 0x4e004c504aa048f04740459043e040503ea03cf03b40399037e03630348032d02f402bb02820249021001d901be01a30188016d0152011900e000a7006e00350000 0xc0a6e05734dc0b0232815cc6502af8ca05371940b00b92bc9b0c80b7f5c40afeae815c55d02bfa6a05714d40aba9a815c463029a8c6057e5c15c4d06205baae0b628c2602dc5745b14613016daba2e0a30980b475d1705b04c059aba2e0b628c0b4750c0a8aa1815242b02a385605450ac0a90a3288a10540b394d1304281a059aa70982140d02cc5384d10a06816169c268980340bb4e1344c10a05 j) else (field 0x3e903cd03b103950379035d03410325030902ed02d102b50299027d026102450229020d01d4019b01620147012c011100f600db00c000a5008a00510036001b0000 0x1178c60510a7205108ce050f8ca050ea6a050aa72050aa6e050a8ce050a8ca0509a720509a6a05098ce05098c60508a6e0508a6a05088ca05088c605f0799c8608f605f73c8e33007a02fb1e27117e3c81706ba8160d6102baac205834e40aea9c815853902c18ce053919c0b04ba2c09c0cc0b815cc0b02af815cd5f02 j))))) else (if g < 51 then (if g < 47 then (if g < 45 then (field 0x38003640348032c031002f402d802bc02a002840268024c0230021401f801dc01c001a40188016c01500134011800fc00e000c400a8008c007000540038001c0000 0x9658302965810295d8302955810294c67029457302944650293d710293c630291d730291c670291c6502915750291571029146702914630290d730290d710290c650290c63028fd61028cd61028cd5f028cc67028cc65028c561028c55d028c467028c463028bd5f028bd5d028bc6502 j) else (if g < 46 then (field 0x3750359033d0321030502e902cd02b102950279025d02410225020901ed01d101b50199017d016101450129010e00f300d800bd00a20087006c00510036001b0000 0x193afe058caea058cae6058ca72058ca6e058aae6058aae2058aa6e058aa6a0582ac20582abe0582a720582a6e0581ac20581aba0581a720581a6a0580abe0580aba0580a6e0580a6a0549d000a8f9f015173c02a1e740521c600a3b8a0146f120286e08050bc080a13800141efe02 j) else (field 0x38003640348032c031002f402d802bc02a002840268024c0230021401f801dc01c001a40188016c01500134011800fc00e000c400a8008c007000540038001c0000 0xd8ded02d8d8102d8d7f02d4d8302d4d8102d458302d457f02d3de502d3de302d3d8102d3d7f02d057502d057302d056102d055f02cfd7502cfd7102cfd6102cfd5d02cf57302cf57102cf55f02cf55d02cad8302cad8102ca5c902ca5c502ca58302ca57f02c9dc702c9dc502c9d8102 j))) else (if g < 49 then (if g < 48 then (field 0x42b040603e103bc03970372034d0328030302de02b90294026f024a0225020001db01b60191016c01500134011800fc00e000c400a8008c007000540038001c0000 0x5754341c0ec21d872075f0ec3703ae8721b81d842b00c0ebe1580607590ac03039ca669881cdd334bc0e6a98a5e0739475090399a3a8481ce51b41c0e6e8da0e073546d07038da0e0e81ce40d00c0e6a0680607330340303f25e702f1def02f1ded02ea5ef02ea5ed02d9def02d9d8302d9d8102d95f102d95ed02d958302d957f02d8def02 j) else (field 0x4a0047b04560431040c03e703c2039d03780353032e030902e402bf029a02750250022b020601e101bc01970172014d0128010300de00b90094006f004a00250000 0xaba5e8481dac6518c0e8a328c6071d1946303848ca3181d144b0dc0e3a2583207090dc1903baae6b881dd56f5b40ee6b7ad607715b56b03b8a929081d151d13c0eeaa1a36077350d1b03b8a868d81dcc4f12c0eda2689207750ac0d03b98560681dc42b0340ede1581a076b0ac0d03b0abeae81d855b5640ebeadaae075b51d0b03b0a8a8481d6d454240ec2a1a0e075f50d0703 j)) else (if g < 50 then (field 0x4a0047b04560431040c03e703c2039d03780353032e030902e402bf029a02750250022b020601e101bc01970172014d0128010300de00b90094006f004a00250000 0xa4a729b81dbd334840eb699a1a07494850d03b78ce3281d6c671940e92338ca073319c6503868ce3281dbc6113c0e422783a07835fd4703c1afe8581dd57142c0edab0aba07615741b03b6ab2a381d65394d40eda338c6074719c6303988ce3181c2c6718c0e8e26872070b0e41b03c0afe8481dcd714240ebeaea5e075f5751d03afaba2e81d7d5d0640e8a9ba6a076b4bd1d03 j) else (field 0x6a3067e0659063b05d005850559053404f804b504680439040003d103a4036d032a02f102a40261021e01db017a01550130010100de00b90094006f004a00250000 0x4d53100c0e6a01a3407ae09a01d0c035f960561564e1341981a0ace31806af2b08d0c80f5806b8268095d00d6003d70571424d02a06a48c601ac09b0c80d455795c4d9081903607b0806b8268096150c035c13405b0abaa18060994035c13404ca01ae0b02680b43194035c1604d01aba01ac0ac28c0b4319c6500d7058134079c8ca01ac08e2340d49194035811c4681aeab92dcb628c8d035bc4f9196c52146509204682706c0afe074346d0703a1a36838ca099c6518c0f06c0a9207836052103c1b028681dd5734340ec2afa42076157c4f03 j)))) else (if g < 55 then (if g < 53 then (if g < 52 then (field 0x72706bc0683065405df0588054f051604c9049a0461042803c7035c02fb02ae026b022801e501db01c001a50173014d0132011700f200cd0094006f0040001b0000 0x60c65185745b96c569484810c0ab8ae8b62909002e0d0b1856c04c18ca30ae8b82dcb62b4a12188505e0c651857e5c16c4310a08b8ae8b6290a102e0d071857e5b0161a32ae8b72c09c2400f21195724e01306908ca0eae40b61484655c93805b0ab6908ca0ead8a12702704d855b48465075705b1424e04e0ab0ab6a2a423283abf2e09c04dbd6d5855b485725781ec2908ca27ae49c03585334846513d6c06b0a86908ca27ad80d80d7c0302b980605ae4af2703202c0a01ae4074900c0a36018146c6500c0e3615806074946c034d86405af806a101cdd1b00c1a049ca360181cd40302 j) else (field 0xa3709ea09b1095a090d08d408910862080b07b4078f0738070106c00687063a05e50586054304f804c8043503f203a5033002bb0250022101a2010f00cc00610000 0x5d4655c9344810c4281eeab8ae4b70540b7542c655b95a4c9200a8221a3289eb02909c2400f755bc655c92005baade32ae49a2400d750ad7248012eab78cab92b89a24015045d4655c970571344802a08bfa3ac001dd4655f970571344802a08caba2e4b02700b95745c96e5813806c1ab6848ca1502ccc655d1604e1204301f2ae8b92dcb02b49c264119c655f970581424810c070266a838cb092400e03671957e5c1424310607c0d7e5c06204a18cb09304ba2e0b72d8ad26490218310381d435f970431061881a86bf2e086214830c40f43196125d1705b1204690c1881c0bb68ce32ae8b92dcb02b4992408605db6445f9745c15c51920468620aaea8686214096d19c655d1725b960569424c92043032da32c88c12e8b82dcad290a32849924086075c56d909725214206c18caba2e4b72c0ad26490218156d136445b948519424811a09 j)) else (if g < 54 then (field 0x8d3087c07f307a6075806ed06b3065c060f05c205a905660537051404c7049a04560401038c031902b702740251022201cb0192015b012200d8009f0066002d0000 0x5ac0d5c948511424704a08c0a0ec12fcb92709b25c902388d2180c06e056b41c0d5c91c4681e05425724d9344b91c07c1ae49b268972408e234862141502b0683a5c8d02c7572581364d12e4310a089cae4b026c9a25c8603ce51b5c9364d12e4301f2ae405394bd1b4d9344801afe84b009b02655c90803aeab683ac0af2148403e55c94842012054e6144d9344801b2ae4ad290a3288a121011745c16e57148519424d120468620bca31857092ac90234840cc270741711aba83ac0af28c852101b04dbd07195725694806cab92700709195724e012e2a1ae8b9290a22402504585091943b480172ae4b72708402d6c655c93842016b8c15e559080e83407b0a3a32a688402c1c65075724e0166a32a40862140b95725813804 j) else (field 0x8d90878083f07fc07af074e071506c80653060605d7059e053d050404b70491046c043d040403d5039c036d0348031902e002a7026402030198015500e0006b0000 0x1475d1705b1424711a4310a09b8ae8b9290a102dcd076017e4710a06b9a3683afcb52388503dcd1b12d7e5d1384d13042826eab9ad4a12380b735ad076017e4710a07b9a36c12fcba2dcb62709a2608505e0d076017e5b96c4c81ee6b5a388d02425805f91c42816e6b5a5e8dafc9b2688505413096017e4b91c05bac88b82d8a4288a103e02c02e407814310a03c0a0e862140981485824c90c05c0a3abf25c0983605074310a05c0a3683afc097f4310a03bfb0086214097f5cd070351c05bfa6e8e2188502dfd805c9364310a06b92c09b268972408d2188504df972581364d12e4811a4310a0aafaba83ac0862140d5f41c0d5f9705815c55934431080baf8ba06b00bf2e4ab284972388405d7d5741d825f9604e1344310a0a j))) else (if g < 57 then (if g < 56 then (field 0xa0509cb097409130894085b082c07e907a60768072006dd06ae0675063205e505ac055704ff04b2045b03fa0399032e02d7026201fa0198014100ef00ae00570000 0x19eb00b92188502dc148511424811c4282a08a3a1ab8290a22408e2141504dcd0d601745c160521444c9204702a0cc0ac0a42408502e01724290604a3a0eb82408e2140d715c948511424801b55c4811c4310a06d5c15c4811c4310a079cab890238862140d375710c428126eae270862140b5d4e1204710c4281aba06a7090238862140f5f575074310a05c6ba2e09c2408e234860440a9b8c69c2408e218840450c0d5c1204710c4281ee8b5290a12388d21885045d16a521465091c4690c42826e8b5290a12408e2348621413745a95c521424811c4690c4282a8ac02fcb92e0b52388d045c16a52146511424711a4310a1302eb5c1464811c4690c4284c1282a23575464811c4690c4281809aea5c902388d2188503011ab82b890238862143104630ac0d1904c1281a7206ae0ae2408e21885044e53541c0d4811c4310808 j) else (field 0x4a8048d04680443041e040303f703e503d403c303b203a10390037f036e035d034b033a0329030e02f302ce02a90284020f01e001a70178013500e8009100390000 0xba2e0057e5d17003c0ae2ba01dfc676080f02a481680e240321018e80d8406ba0339019a80c680612038100c34061403484280b008501601424280ee615ae807804310a03a3a4283ae4b02b8a42848e2188505e01204310a04b0b00902188502c75804310a04c02c0a4240862140d80581484811c4310a07c02e0b029090238862141111b00b02bca32388621411436011c4310a05 j)) else (if g < 58 then (field 0x25b024a0239022c021d020b01fa01df01cd01bb01a9019a018901770166015501440135011a010900f800e700d500c300b1009f008e007d006c0051002c001b0000 0x5cc06be03201ca03a000d20069209014a6032380c260398070603b200dac06de036c019a03591340a8e034501a180e7e039e80c9e032180dfc06e0037501baafc05755b57e03c080e057402 j) else (field 0x6f006f005e004d00400032002300110000 0x4c006b403b01ec06700c14033601 j)))))))

private def fromVar (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (if g < 8 then (if g < 4 then (if g < 2 then (if g < 1 then (Nat.shiftRight 0xa5832c45612b05581ac43611b04d816c076307143861c48e147063889c24e0a7033885c22e09702b80dc41e10f047813c05e01f (j*13) % 8192) else (Nat.shiftRight 0x9682b40da21d08e82740ba03d1c18d0c5861c31918a8c3462630b1838c6262930c9894c2a60d311984cc1660731858a2c31624b (j*13) % 8192)) else (if g < 3 then (Nat.shiftRight 0x6c88e42720b903c8e1468a2c50e28c9454a1a513285941ca31514a86544aa15506a88d426a0b503a8c3451a18d126853419a22d (j*13) % 8192) else (Nat.shiftRight 0x2f00f87823a11b08b843c23911a88b443a233115886c44e21710788e246922c90e48ca45521a913485a41d231914c86644b2159 (j*13) % 8192))) else (if g < 6 then (if g < 5 then (Nat.shiftRight 0x1a30b1838c32615306984cc1660730c5852c19612b05581ac23609b02d80ec30e147063849c14e06708b825c0ae037087823c09e (j*13) % 8192) else (Nat.shiftRight 0xf10e486a42d20e90cc85641b213905c81e438a1a50b2839432a15506a84d416a0750c6853419a12d05681b423a09d02e80f4386 (j*13) % 8192)) else (if g < 7 then (Nat.shiftRight 0x16a07506682b40da09d02e80f41c60d305981cc1960ab035826c0b603b063829c0ce09702b80dc11e04f017807c1e10e886c42e2 (j*13) % 8192) else (Nat.shiftRight 0x447a13d05e41f1f00f4076037017807c07903a81b40ba03d03981ac0b603b033815c06e04f017807c0f107483641720790728354 (j*13) % 8192)))) else (if g < 12 then (if g < 10 then (if g < 9 then (Nat.shiftRight 0x785ba2db16e4b6a5b32dc56d2b655b1ad43691b44da16d076f07743b61dc8ed47663b89da4eca7633a85d22e89742ba0dd41e90f (j*13) % 8192) else (Nat.shiftRight 0x726b53599ae2d696b2b58daa1d48ea2750ba83d9c1cd0e5871c3991ca8e3472638b1c38de26e936c9b94daa6cd3719b4cd966c73 (j*13) % 8192)) else (if g < 11 then (Nat.shiftRight 0x74cb665cb2d5966cb8e5a72cb963cce1668b2c58e2cc9654b1a5932c5961caf1574ab655caad5566ab8d5a6acb563abc35d1ad8d (j*13) % 8192) else (Nat.shiftRight 0x637287923c89e42f20faf837a1bb0db86bc33919a8cb463a3331958c6c64e3171878ce266932c98e4cca65531a9934c5a61d2f19 (j*13) % 8192))) else (if g < 14 then (if g < 13 then (Nat.shiftRight 0x69d32e98f53869a34b1a38d326953469a4cd1668733c59d2cd9672b35599ace3669b32d98ecf0e7473639c9cd4e66738b9a5ccae (j*13) % 8192) else (Nat.shiftRight 0xbe15e8aec56e2af14e4a6a52d28e94cca5651b293945ca1e538a9a54b2a39532a95546aa4d516a8753c69d34d9a72d35699b4e3a (j*13) % 8192)) else (if g < 15 then (Nat.shiftRight 0xb72579272935496a47526692b48da49d22e90f49c64d325991cc9964ab235926c8b643b1e38e9c6ce3971ab8cdc71e34f1978c7c (j*13) % 8192) else (Nat.shiftRight 0xdf05f42f61770b7857c2f917a8bb45ba2bd13989ac4b623b133895c46e24f117887c5f12f49764 (j*13) % 8192)))))

private def toVar (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (if g < 112 then (if g < 56 then (if g < 28 then (if g < 14 then (if g < 7 then (if g < 3 then (if g < 1 then 0 else (if g < 2 then (Nat.shiftRight 0x1f870000a8000000030000000000000000008000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x1fc72000b0000000038000000000000000010000000000000000000000000000000000 (j*9) % 512))) else (if g < 5 then (if g < 4 then (Nat.shiftRight 0xc400284b600002348e001200000000020c7a000d0000000058000000000000000 (j*9) % 512) else (Nat.shiftRight 0x20074000b8000000040000000000000000018000000000000000000000000000000000 (j*9) % 512)) else (if g < 6 then (Nat.shiftRight 0xc500288b800002389000128000000002107c000d8000000060000000000000000 (j*9) % 512) else (Nat.shiftRight 0xc800294be000024496001400000000021c82000f0000000078000000000000000 (j*9) % 512)))) else (if g < 10 then (if g < 8 then (Nat.shiftRight 0xe70000000d8002d4de000000000ce002acca000025ca200170000000 (j*9) % 512) else (if g < 9 then (Nat.shiftRight 0x20476000c0000000048000000000000000020000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0xc60028cba000023c9200130000000002147e000e0000000068000000000000000 (j*9) % 512))) else (if g < 12 then (if g < 11 then (Nat.shiftRight 0xc900298c0000024898001480000000022084000f8000000080000000000000000 (j*9) % 512) else (Nat.shiftRight 0xe80000000d9002d8e0000000000cf002b0cc0000260a400178000000 (j*9) % 512)) else (if g < 13 then (Nat.shiftRight 0xcb002a0c400002509c00158000000002288800108000000090000000000000000 (j*9) % 512) else (Nat.shiftRight 0xea0000000db002e0e4000000000d1002b8d00000268a800188000000 (j*9) % 512))))) else (if g < 21 then (if g < 17 then (if g < 15 then (Nat.shiftRight 0xed0000000de002ecea000000000d4002c4d60000274ae001a0000000 (j*9) % 512) else (if g < 16 then (Nat.shiftRight 0xf60000000000000000f10000000e2002fcf200 (j*9) % 512) else (Nat.shiftRight 0x20878000c8000000050000000000000000028000000000000000000000000000000000 (j*9) % 512))) else (if g < 19 then (if g < 18 then (Nat.shiftRight 0xc700290bc000024094001380000000021880000e8000000070000000000000000 (j*9) % 512) else (Nat.shiftRight 0xca0029cc2000024c9a00150000000002248600100000000088000000000000000 (j*9) % 512)) else (if g < 20 then (Nat.shiftRight 0xe90000000da002dce2000000000d0002b4ce0000264a600180000000 (j*9) % 512) else (Nat.shiftRight 0xcc002a4c600002549e001600000000022c8a00110000000098000000000000000 (j*9) % 512)))) else (if g < 24 then (if g < 22 then (Nat.shiftRight 0xeb0000000dc002e4e6000000000d2002bcd2000026caa00190000000 (j*9) % 512) else (if g < 23 then (Nat.shiftRight 0xee0000000df002f0ec000000000d5002c8d80000278b0001a8000000 (j*9) % 512) else (Nat.shiftRight 0xf70000000000000000f20000000e300300f400 (j*9) % 512))) else (if g < 26 then (if g < 25 then (Nat.shiftRight 0xcd002a8c80000258a000168000000002308c001180000000a0000000000000000 (j*9) % 512) else (Nat.shiftRight 0xec0000000dd002e8e8000000000d3002c0d40000270ac00198000000 (j*9) % 512)) else (if g < 27 then (Nat.shiftRight 0xef0000000e0002f4ee000000000d6002ccda000027cb2001b0000000 (j*9) % 512) else (Nat.shiftRight 0xf80000000000000000f30000000e400304f600 (j*9) % 512)))))) else (if g < 42 then (if g < 35 then (if g < 31 then (if g < 29 then (Nat.shiftRight 0xf00000000e1002f8f0000000000d7002d0dc0000280b4001b8000000 (j*9) % 512) else (if g < 30 then (Nat.shiftRight 0xf90000000000000000f40000000e500308f800 (j*9) % 512) else (Nat.shiftRight 0xfa0000000000000000f50000000e60030cfa00 (j*9) % 512))) else (if g < 33 then (if g < 32 then (Nat.shiftRight 0xfb (j*9) % 512) else (Nat.shiftRight 0x7e0000000000000000000000000000000000000000000000000000000000000000000000 (j*9) % 512)) else 0)) else 0) else 0)) else (if g < 84 then (if g < 70 then (if g < 63 then 0 else (if g < 66 then (if g < 64 then 0 else (if g < 65 then 0 else (Nat.shiftRight 0x5ea68008880000008100000000000000007e8000000000000000000000000000000000 (j*9) % 512))) else (if g < 68 then (if g < 67 then (Nat.shiftRight 0x5ee6a008900000008180000000000000007f0000000000000000000000000000000000 (j*9) % 512) else 0) else (if g < 69 then (Nat.shiftRight 0x5f26c008980000008200000000000000007f8000000000000000000000000000000000 (j*9) % 512) else 0)))) else (if g < 77 then (if g < 73 then (if g < 71 then 0 else (if g < 72 then 0 else (Nat.shiftRight 0x5f66e008a0000000828000000000000000800000000000000000000000000000000000 (j*9) % 512))) else 0) else (if g < 80 then 0 else (if g < 82 then (if g < 81 then (Nat.shiftRight 0x5fa70008a8000000830000000000000000808000000000000000000000000000000000 (j*9) % 512) else 0) else 0)))) else (if g < 98 then 0 else (if g < 105 then (if g < 101 then (if g < 99 then 0 else (if g < 100 then (Nat.shiftRight 0x1c000676ae00006268600900000000005fe72008b0000000838000000000000000 (j*9) % 512) else 0)) else (if g < 103 then (if g < 102 then (Nat.shiftRight 0x1c10067ab0000062a88009080000000060274008b8000000840000000000000000 (j*9) % 512) else (Nat.shiftRight 0x1c400686b600006368e009200000000060e7a008d0000000858000000000000000 (j*9) % 512)) else 0)) else (if g < 108 then (if g < 106 then (Nat.shiftRight 0x1c20067eb2000062e8a009100000000060676008c0000000848000000000000000 (j*9) % 512) else (if g < 107 then (Nat.shiftRight 0x1c50068ab8000063a9000928000000006127c008d8000000860000000000000000 (j*9) % 512) else 0)) else (if g < 110 then (if g < 109 then (Nat.shiftRight 0x1c700692bc000064294009380000000061a80008e8000000870000000000000000 (j*9) % 512) else 0) else 0)))))) else (if g < 168 then (if g < 140 then (if g < 126 then (if g < 119 then (if g < 115 then (if g < 113 then 0 else (if g < 114 then (Nat.shiftRight 0x1c300682b400006328c009180000000060a78008c8000000850000000000000000 (j*9) % 512) else (Nat.shiftRight 0x1c60068eba000063e9200930000000006167e008e0000000868000000000000000 (j*9) % 512))) else (if g < 117 then (if g < 116 then 0 else (Nat.shiftRight 0x1c800696be000064696009400000000061e82008f0000000878000000000000000 (j*9) % 512)) else 0)) else (if g < 122 then (if g < 120 then 0 else (if g < 121 then (Nat.shiftRight 0x1c90069ac0000064a98009480000000062284008f8000000880000000000000000 (j*9) % 512) else 0)) else 0)) else (if g < 133 then 0 else (if g < 136 then (if g < 134 then 0 else (if g < 135 then 0 else (Nat.shiftRight 0x1e30000001d4006c6d6000000001ca0069ec2000064e9a00950000000 (j*9) % 512))) else (if g < 138 then 0 else (if g < 139 then 0 else (Nat.shiftRight 0x1e40000001d5006cad8000000001cb006a2c400006529c00958000000 (j*9) % 512)))))) else (if g < 154 then (if g < 147 then (if g < 143 then (if g < 141 then 0 else (if g < 142 then (Nat.shiftRight 0x1e60000001d7006d2dc000000001cd006aac8000065aa000968000000 (j*9) % 512) else (Nat.shiftRight 0x1e90000001da006dee2000000001d0006b6ce0000666a600980000000 (j*9) % 512))) else 0) else (if g < 150 then (if g < 148 then (Nat.shiftRight 0x1e50000001d6006ceda000000001cc006a6c600006569e00960000000 (j*9) % 512) else (if g < 149 then 0 else (Nat.shiftRight 0x1e70000001d8006d6de000000001ce006aeca000065ea200970000000 (j*9) % 512))) else (if g < 152 then (if g < 151 then (Nat.shiftRight 0x1ea0000001db006e2e4000000001d1006bad0000066aa800988000000 (j*9) % 512) else 0) else (if g < 153 then 0 else (Nat.shiftRight 0x1e80000001d9006dae0000000001cf006b2cc0000662a400978000000 (j*9) % 512))))) else (if g < 161 then (if g < 157 then (if g < 155 then (Nat.shiftRight 0x1eb0000001dc006e6e6000000001d2006bed2000066eaa00990000000 (j*9) % 512) else (if g < 156 then 0 else (Nat.shiftRight 0x1ec0000001dd006eae8000000001d3006c2d40000672ac00998000000 (j*9) % 512))) else 0) else 0))) else (if g < 196 then (if g < 182 then (if g < 175 then 0 else (if g < 178 then (if g < 176 then (Nat.shiftRight 0x1f20000000000000001ed0000001de006eeea00 (j*9) % 512) else 0) else 0)) else (if g < 189 then (if g < 185 then (if g < 183 then 0 else (if g < 184 then (Nat.shiftRight 0x1f30000000000000001ee0000001df006f2ec00 (j*9) % 512) else 0)) else (if g < 187 then 0 else (if g < 188 then (Nat.shiftRight 0x1f40000000000000001ef0000001e0006f6ee00 (j*9) % 512) else 0))) else (if g < 192 then (if g < 190 then (Nat.shiftRight 0x1f50000000000000001f00000001e1006faf000 (j*9) % 512) else (if g < 191 then (Nat.shiftRight 0x1f60000000000000001f10000001e2006fef200 (j*9) % 512) else 0)) else 0))) else (if g < 210 then 0 else (if g < 217 then 0 else (if g < 220 then 0 else (if g < 222 then 0 else (if g < 223 then 0 else (Nat.shiftRight 0x1f7 (j*9) % 512)))))))))

private def rules (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (if g < 16 then (if g < 8 then (if g < 4 then (if g < 2 then (if g < 1 then (field 0x381035c0337031302ef02cb02a70295028402740250022c020801e401d201c001af019e018d017d01580133010e00e900c400a20081006100420031002000100000 0x122719c3788938ce1bc713a4e17c6938ce17c69386e17c65386e17c4c4ef0377c2f7a2b4ac2f892b2ac2f892b0ec2f88ab0ec2f898ade12b7e55be1ade076f05ef22e4b83e891715c1f444b8ae0fa245c3707d10ae1b83e88b83e0be25c1f05f15c1f05f1b83e0be207cf01f7c1f781f7 j) else (field 0x391036d03490325030102dd02b902950271025f024d023c022c021c01f801d401b0018c016801460126010700f700e600d500c400b300a20091006d004900250000 0x1aa6698b714a6a98af14a6698af12a6698af1c66998771c663987712661d86f11661d86f1319bc266fcb37c3b78377e364d83e8e362d83e8d362d83e8e361d83e8cb61d83e88d83e0de2d83e0de3b07c1bc61f3d89dea4ef1177a95bd29de956fc8ea389f1a8e6389f12966589f122729c378 j)) else (if g < 3 then (field 0x34a0326030202f102e102bc02970272024e022a020601e201be019c017b015b0139011800f800e600d400c300b200a2009700860076006500550045003400240000 0x238c6b19e21cc6b19e39c6f0cef2665987689331cc3b44598e61da3999661ba3998e61ba3598e61ba3998761ba3598761ba2661d8678b30ec33c730ec33c4cc370cf1661b8678e61b86789999e1667e733c1d9f1b9f3bd8cdf86dea66fa36f22ef4b37c9b7e5354c5b8 j) else (field 0x3b70393036f034b0327030302df02bb02a902980287027702530231021101f001de01cc01bb01aa019a018e01690144012000fc00d800b40090006c004800240000 0x5519c653c4d19c653c55196653c4d196653c55195653c4d195653c47195653c4346f8e37859bc53be7316c57454c7314f1cc5b14f1a62b8a789a99e1a67c733c2d9f2b9e9de4c6b18e7126338c738e6358c6b8d6338c6b8e631cc6b8ce31cc6b8a6358c678a6338c678a631cc6788e31cc678a631ac678 j))) else (if g < 6 then (if g < 5 then (field 0x3ba03aa039c03770352032d030902e502c1029d027902550231020d01e901c501b301a2017e015c013b01290118010700f600e600d900b40090006c004800240000 0x38b9e277d91b46b1c4c8d634ce2346b1a671e46d1a571e46b1a571b4699a571646b1a4f1346b1a4f164699a4f134699a4f12c699a4f164695a4f134695a4f1391bf68df599364ba3264d9278b326c93c4e4cfda67cb33c4d9f4b9e4ef1a338cb38da338cab8ea32ccab8da32ccab8ce32ccab8aa368ca78 j) else (field 0x38703760366035b0337031302ef02cb02a90288026802490239021501f101cd01a901850161013d011900f500d100ad009b008a0079006900450033002200110000 0x41e9e1b9f5bd1d2741f451d0f41f449d0f41f445d0f41f44741f07713a0f83b8ba0f83b8f41f077107cfe4751c571e4731c571d4731c571e4719c571d4719c57154731c4f164719c4f154719c4f14c719c4f154715c4f14c715c4f1191bfa8df4c6fc56fccd1b45d11933fa99f4ccf2367 j)) else (if g < 7 then (field 0x340031f02fe02ec02db02ca02b902a9029c027b02690257024602350225021901f401cf01aa01860162013e011c00fb00d900b80098007600550035002300110000 0xd52d495c4e92e4ae272a7ed53e5a9e274f25cf2b7d517455c4d54f0d53e3a9e174f15cf56fe6a5a8ea89352d43d449a8ea1ea29a96a1ba29a8ea1ba25a8ea1ba26a3a86b8b51d435c4d43d0d716a1e86b8ea1e86b89a86e1ae2d4370d71d4370d713353c2d4fcea7 j) else (field 0x373034f032b030702e302c202a0027f025f023d021c01fc01dd01cb01b901a801980188017d01590137011500f300d100bf00ae009d008c007c006e004900240000 0x5392e43b45391e43b44b91e43b44b90f43b45c8f21ce2721e8738b90f439c790f439c4e43b0e71721d8738f21d8738f43b0e713393c2e4fcf27c7a78767e6f6553545d19555515c655354571554d515c4751745711953faa9f4d4f23a7a2e78ade654b527511aa5a93a896a4e92e8 j)))) else (if g < 12 then (if g < 10 then (if g < 9 then (field 0x313030102f002df02cf02bf02b1028c026802440222020001df01bd019c018a0179016801580148013b011600f200e000ce00bd00ad009d0091006c004800240000 0x4664feb27d393f1d3d1b3c66fb326c9728db25c93a89724e9368cc9b24ce3325c9338d92e499c6649d2671724e93389cc9fb64f9727d3a7936799beac9b23ca23c8ba2da26b2786c9f1e4f974f16cf66fe725c8f28e725c87a8e723c87a8d723c87a8 j) else (field 0x354034303320322031402f002cc02a80283025f023b021701f301d101b0019e018d017c016c015c0138011300ef00cb00b900a7009600860076006a004600220000 0xf713c9c9e999e6379e15c56589e15a56589715a56589b13c4b947b13c4b545b13c4b344f12e4b344f12d4b346c4b52c71e25a96389d89fbc4f1727d6a796678f13a4e589713c47947713c47545713c47344dc4f0f13c3c9f3a9e399f8dfaca728ea2aca728da3329ca338 j)) else (if g < 11 then (field 0x41f03fd03db03ca03a50381035d0339031502f102cf02ad028b026902570234021101ec01c801a40180015c0138011600f400d200c0009c00780056003400120000 0x745b16471d164d91c7e89e745715651f45715551f455955517457154d17455954d17455554d1d15c551c745595471d155551c7455354711d13de16c5a38bc2d2b4713a2789b28fa2789aa8fa26c9aa8ba2789a68ba26c9a68ba26a9a68e89e268e3a26c9a38e89a668e27a27f629ca6a8b629aa668d8a7298e3629aa638d8a6698e23627 j) else (field 0x2d202d102d102ae028b026902470225020301f201e001ce01bd01ad019c018d017b0169015a014b013a01290117010600f700e800d900b40090006c004800240000 0x3f83b0e8a3f0749d147c1b86c31f06d1b0c7c1b26c31f06c5b0c7f81e3e079f81f6e0f368fdf07ae4f3783c3e0f5a9e753ed91e368f3b23f791eb33ce67a6cf3a2d8b328fa2d8b2a8fa2ccb2a8ba2d8b268ba2ccb268ba2cab268 j))) else (if g < 14 then (if g < 13 then (field 0x3cf03ae038e036f034d032b030a02e902c902a90287026602460227020501e401c401a50187016501440124010600e400c300a30085006300420022000400020000 0x49c3700669c370067386e00cc5707803313c1e00ccad0f00664e878033564780334e4780331585e00ccac2f0066ac2f0067585e00cc4e178033270bc019a70bc019ce178033f03e004c360f80131b07c0099b07c009ec1f00261707c0098b83e004cb83e004ee0f80130783e004c3c1f00263c1f0026f07c009e j) else (field 0x424040203e103bf039e037e035c033b031b02f902d802b80296027502550233021101ef01cd01ab018a016901470126010500e400c400a400820061004100220000 0xc8d2700a7469380535314e014e98a700a798a700a6a329c029d194e014f194e014ccc3380536619c029e619c02998c6700a6c6338053c633805319c2e00ce0f0b803343c2e00cc4f0b803389a2e00ce4d170066668b803383a2e00ce1d1700664e8b80339325c019b325c019a725c0198cc370066661b8033661b8033cc370066270dc019 j)) else (if g < 15 then (field 0x42a040803e603c403a20380035f033e031d02fb02da02ba029a027802570237021801f601d501b50196017401520130010f00ed00cb00a900870065004300210000 0x31386c019a4e1b00663386c019c2e1b00671346c019c9a3600cccd1b0066568d80334993600ce4c9b0066cc9b0066ac9b0066330ec0199987600cd987600cf30ec0198ac3b0066561d8033561d8033ac3b006726c1c029c8f0700a6a3a1c029d330e014e4d1380535344e014ccd13805391c4e014d4713805331c4e014e4c938053a649c029 j) else (field 0x427040603e603c403a3038303610340032002fe02dc02ba0298027602540232021101f001ce01ad018c016a01490129010700e600c600a400830063004100200000 0x68cb300a78cb300a6721cc029b90e6014f90e6014cc6398053631cc029e31cc029cab0b00a72a8ac029aaa2b00a7238ac029a8e2b00a6638ac029ca92b00a7549580536a4ac029c8d2b00a746958053634ac029aa8ab00a754558053d455805351956014e8cab00a78cab00a66a1ac029b50d6014f50d6014cc6358053631ac029e31ac029 j))))) else (if g < 24 then (if g < 20 then (if g < 18 then (if g < 17 then (field 0x431041103f203d003ae038c036a03480326030502e302c202a0027e025c023a021901f801d601b401920170014e012c010a00e900c800a600850063004200220000 0x15c1f0033b83e0067a2c8c039e8aa300e7a268c039d8a6300e6e298c039d896300e7c4b18073711c601cf88e300e732c4c029c8f1300a6b2a4c029a8e9300a764c98053a364c029cca3300a6b28cc0299ca3300a7238cc029a8e3300a6638cc029cc93300a764998053724cc029c8d3300a74699805359166014ec8b300a7c8b300a6a32cc029 j) else (field 0x42103ff03dd03bb039a037903570336031502f302d202b20290026f024f022e020c01eb01cb01a90188016801470125010400e400c500a300820062004300210000 0x15345c014ccd1700539525c014ea92e00a6d49700539325c014e992e00a6cc9700535515c014ea8ae00a7a8ae00a6a62b8029d315c014f315c014db06e00a66a1b8029b50dc014f50dc014ccc370053661b8029e61b80299e07c00cc741f00333a0f8019ba0f8019f41f00331b07c00ccd83e0066d83e0067b07c00cc5c1f00332e0f8019 j)) else (if g < 19 then (field 0x42b040903e703c503a30381035f033d031c02fa02d902b80296027502540234021201f101d101af018e016e014e012c010b00eb00c900a800880066004400220000 0x6651b00535946c014ce51b00539346c014d4d1b00533346c014e689b0053744d8029cc93600a7649b0053724d8029c993600a74c9b0053664d8029f42d8029ac8b600a7645b0053e45b00535316c014e98b600a798b600a7d07600a6721d8029b90ec014f90ec014ccc3b0053661d8029e61d8029caa2e00a6aa8b80299aa2e00a7268b8029 j) else (field 0x428040703e503c403a3038303610340032002fe02dd02bd029c027c025a0239021901f701d601b6019401720150012e010c00ea00c900a700860064004300210000 0xb9274014e549d0053aa4e8029b5274014fc174014d645d0053b22e8029f22e8029aa8ba00a7545d0053d45d0053781e8029f81e80299c87a00a6e43d0053e43d0053350f4014da87a00a7a87a00a7a2c98039e8aa600e7a2698039d8a6600e6e2998039d916600e7c8b30073b12cc01cf896600e6e4398039f21cc01cdc4730073e2398039 j))) else (if g < 22 then (if g < 21 then (field 0x436041403f203d003af038d036c034a0329030702e602c402a20280025e023c021a01f901d701b60194017301510130010e00ec00ca00a800860064004300210000 0x3629c8039b8a7200e7705c8039f82e401cec4b90073e25c8039bc0f200e7e0790073711e401cf88f200e7a2ca8039e8aaa00e7a26a8039d8a6a00e6e29a8039da16a00e7d0b50073b12d401cf896a00e6e83a8039f41d401cdc4750073e23a8039cca3a00a6b28e80299ca3a00a72a8e8029aaa3a00a66a8e8029bc274014e649d0053b24e8029 j) else (field 0x438041603f403d203b0038e036d034b0329030802e602c402a20280025e023c021b01f901d801b60195017301520131011000ee00cc00aa00880066004400220000 0xf81f00127e0da0049f82e80127e07a0049dc17800e7e0bc0073b42f001cde07c0073f03e0039f83640127e0b90049f81e4012770cd0039d933400e7705d0039f82e801cec8ba0073e45d0039bc0f400e7e07a0073b22d801cf916c00e6f09e00536c4f0029f83a20127e0d88049f82e20127e0788049e8b3200e7a2ac8039e89b200e6f09c8039 j)) else (if g < 23 then (field 0x40703e703c603a40382036403440324030302e102c0029e027e025d023b021a01f801d601b50198017b015e013d011d010000df00bf00a200850064004400220000 0x55e0811d4ae8408ea3361023a8ad8408ebb61023ae385023ae345023ab192811d4564a0475a383023a98d0c08eacd0c08eac64604755189811d68c4c08eb2307023aa8c1c08eb460e0475fc8013afd4009d7da004ea6626027566260275f6800ba958a805d558a805d7ea001ebed000f52716007aa716007af83700127e0bc0049 j) else (field 0x3fe03e003c203a0037e035d033b031b02fa02d902b8029602760258023a021c01fe01de01c0019f017e0160013e0120010000e200c400a600840063004200200000 0x3e50426af8c109ab2606426aa981909ab4c0c84d5330321357303213549cd0486bc3092435e181921a83cb080ea5e2820eb7d0023abec008eb770023abdc008eaaf1008eafc4023a95d2011d49e9008eafa4023a8ad9008eaf64023ab3c2023adf0808eb7a2023add8808eaa346023ab193011d68c5808ea2716023ab3c1023a j)))) else (if g < 28 then (if g < 26 then (if g < 25 then (field 0x3f803da03bc039e038003620340031e02fd02db02ba029a027c025e02400222020401e601c801aa018a016901470125010300e200c300a1007f005e003c001e0000 0xfb010aabea042aaf9810aabe9042aaf9410aab2a0542aaaa8150aab540a85553502a1555a8150aaba8150aab7e0026abf8009abed0026afac009ab7b0026af9c009ab770026abdc009ab9a1809aa4f0c04d53323013564c4c04d5331301355989809ab393013564c2c04d5530b01356985809aa2716026afb0109abe90426a j) else (field 0x40403e303c103a20380035e033d031f030102e302c502a302810260023e021e020001e201c401a60188016a014c012b010b00e900c700a500840065004300210000 0xb9118195466460655cc8c0cab3213032aac84c0cab64260655f6021957d408655f4821957ca086559901a195564068655b203432a9c80d0cabc80d0cabee002aabf800aabed002aafac00aaafb002aaf9c00aaaf7002aab5428155754281554d48a0555951281554d44a05556a2502aad64a0555950a81555542a0555aa1502aa j)) else (if g < 27 then (field 0x40b03e903c703a60384036503460325030602e702c802a90287026502440222020101e001be019c017b015d013f0121010300e500c700a600850065004400220000 0x6c4460c55710383157881c18aa6307062aed808c55bb0118aacd408c55ba8118abd3023157660462adcc08c55b10323155c40c8c55e206462a9981918abc5028c55e205462a9a81518ab6203462af101a3157dc00655f68019577a00655f5801957ce00655bb801956ca0c0caae5060655e50606553383032a9c90c0cab3223032a j) else (field 0x41503f303d203b0038f036d034e032f031002f102cf02b00291026f024d022e020c01ed01cd01ab018b016a01490128010600e400c300a200810061004200200000 0x17102a5157881528aba2034a2af101a515564069455bb1018ab3e203156ea4062adcc80c5531b2031567c2062acf440c55393103154ccc40c55d98818aa6362062ae6c40c55cd0c0c5533230315732303155aa8418abc50a0c556a85062a9a91418ab6225062ab512831578a0c18aae5060c55e5060c55ce0c18aa7243062af243062a j))) else (if g < 30 then (if g < 29 then (field 0x41503f303d203b20392037203520332031202f202d202b20292027202520230020f01ef01cd01ab018a016801470127010700e700c700a700870065004300220000 0x1b101a9157880d48aaeb4028aadb4028aabb4028aacf4028aaaf4028aa9f4028ab9b1028aabb1028ab9b0828aadb0828ab8f0828aa9f0828aba2160a2ad18b05155d6085157442a1455d109851568c4c28aae2070a2af103851571838515796025155d602515736025155b602515576025157440c9455710325157881928aba2054a2a j) else (field 0x42a040903e803c703a60385036403430322030102df02bd029c027a02580237021501f401d301b201910170014f012e010c00ea00c900a800860064004300220000 0x25760245527b0122ab55209154ba9048aa4f48245572a2122a9b5109154ce8848aa4f442455d10b09156462c24556aa1122ae885448aba213122a998989157440e2455e207122ab18389155ca8148aa7540a45566a0522a9b5029154ba8148aba206522ad881948abc40ca4556606522ae881548ab6205522af102a9155a81548aba203522a j)) else (if g < 31 then (field 0x43d041b03f903d703b503930371034f032d030b02e902c702a502830261023f021d01fb01d901b7019501730151012f010d00eb00c900a700850063004200210000 0x11b38111545ce0445515b8111545cc844553331111546cc4445519b111157442c44551d3091157442a4455d1099115466264455d10391156c40e4455710391154c60e4455393031154d4c0c4551d3031154ccc0c4551b30311545cc0c455d10a31155c40cc455530331157440ac4557102b1155c406c4555901b1154eac048aa6d6024552eb0122a j) else (field 0x3840381037e03600342032002fe02e002be029c027b025a0239021701f501d301b1018f016e014d012c010a00ea00ca00a900870066004400220000 0xb3ef0022abfc008aba217022aa8c5c08abee0422ae881d08ab6207422ad1838d0559a90582ad5422c15f0034b056c20d2c15f002cb057c0072c15b081cb055ca81582ad540ac1566a0560af800e382bab01382b9b01382a67242615b800e98549e48492b6404d24ab910a192a3a70222a j))))))

private def steps (i : Nat) : Nat :=
  let g := i / 16
  let j := i % 16
  (if g < 26 then (if g < 13 then (if g < 6 then (if g < 3 then (if g < 1 then (field 0x2a20266022a01ee01c801a2017c01560130010a00e400be00980072004c00260000 0x2a6fc0c0bee5fc0ea5fc0c0bee5fc0ea4fc0c0bee5fc0f1cfc98002c6bf26000b18fc98002c5bf26000b14fc98002c4bf26000b10fc98002c3bf26000b0cfc98002c2bf26000b08fc98002c1bf26000b04fc98002 j) else (if g < 2 then (field 0x342031b02f402cd02a6027f0258021c01e001a40168012c00f000b40078003c0000 0x2c7004bf0158c0097e02b14012fc05620025f80ac3004bf015840097e02b07f0302fb97f03b03f0302fb97f03afff0302fb97f03afbf0302fb97f03af7f0302fb97f03af3f0302fb97f03adbf0302fb97f03ad7f0302fb97f03ad3f0302fb97f03a9ff0302fb97f03 j) else (field 0x2700249022201fb01d401ad0186015f0138011100ea00c3009c0075004e00270000 0xfc5f72fe05f83ee5fc0bee7dcbf817dafb97f02fadf72fe05f53ee5fc0be97dcbf817d0fb97f02f9df72fe05f33ee5fc0acd004bf015980097e02b2c012fc05650025f80ac9004bf015900097e02 j))) else (if g < 4 then (field 0x3950359031d02e102a50269022d01f101b50179013d010100c5008a004f00270000 0x151efd035857f807516fd035857f80750efd035857f8074aefd035857f8074a6fd035857f80749efd035857f807366fd035857f80735efd035857f807356fd035857f8070eefd035857f8070e6fd035857f8070defd035857f8077d7dcbfb0aff00ef8fb97f615fe01c093f5fd817e4fb97f02 j) else (if g < 5 then (field 0x132512aa123010a60f590df90c970ae50a7f0971087a074405cd04d5036401890000 0x1d728e3651f10e9b14c578a730aff01b200c86d7edfea3b118030067ebfb06d75746e86e035451681e1960e8ca858c69fb7fb191f18d0fb2188830447aa4228d013f2948a74250a7ebfbbd6176b50e44f180ac5a00600d48450a32274290fe809f73e4ed81236574a30c8fd94a79a7ebfbbd6176ad0dd857f8215a0e89f13c8f2948a52244ba1287c692f2e6549604849c23f199e560a886f585db643b615fe6b10e33086a2313a8a34b3e4f41c37b5ce208321b16046eaf2364e11a26c8cf0143f7ac2edb21deb10e35686f98435cba1a08ee1640503a00898ce04e5dd121d3818d209e2a0662aab9c43582228786581e324fdbfd00c01c2c712343e92420b3f5fdb0aff2608662b14e84a11491cfac438bd61702cacb8946c5d122bc8f1364728fc42191d4e068836a874c2bfcbd6176ad0df2e8681b100e1914d929bf6ff7174480180347e204286ff2e8697ac2e3f5fdcc10cc3365484501d092d014003621d7128caf23c4d91c8c8ea7034417ac2edaa1d30aff35686f974340f9e73d44eb8946514690c8200380f632952064362bc8d9384689b233c050fed50eaf585cc2bfcd5a1be610d72e8682590064384246f53787e9b08a070c8bf6ff4030070a1bfcc21a9fafee6086619a162d00e0ca01a0aa303d0910a0194a903c64a163881d1958c8f7078659fb7fb1a1f43f5fdcbd0c9857f93043312e83a28c1b116018034e126a6c9310a6138aa234741501d0f52244a9022443910a188831a4b98c254c19206088e8fd7f798435cba1a5eb0bb3286c2fc535116848030640c03c6801c33e022fd81600c287061638e86220c111d21c8870648090224c612a1fafeef585d9943613 j) else (field 0x151e13a7121e10410e640d6c0bf80a810a1d092606a60599040d02e9026e00e20000 0x2f90341500600d1e4468521fc5925e048c90c4418223a43910e0c901204498c25448912e34970fd7f77ac2ecca1b09744741521200d2f0900701e0100e02f0f81b11686220c111d21c8870648090224c612a2448971a4b87ebfbbd6176650d84ef8ba49c170941a8bf569372b09b5086bb9da2650c778951656e490b62474c922a609131344594260ca9326a0a275251bb2296d994d5eb0bb788142f9c5f2601a8be17493ab48bd5845d7fa1e41c25030d3d441e9a8289d4946a60913284c099245ca9322d891f6452cb7248c4d116cca6af585dbc40a1787a908a12044827336d013fe309557229fb329abd6171fafef78814c2bfc0cc22e92705c24a648b1304577fa1e41c5fab49b9584da1b352ced132d83e3284c195264d4144ea4a36f585dbc40a12cf5451688e82a0b20281d006243a1031a14811263095d2244b8d25f52114680a054a453a12883f5fddeb0bb6e87825e0b72715b13867689af585c0bb6a422843110074c6f404f98223b578a76a4a36f585c7ebfbde20530aff033011fea191310a43efe18f0e84c83825f02465081b505c258be4c12f8a0ad0c1562292bc53b284c1a8289d4946c647b90e890b7451919028ce57766535b22965c8a79fafeef585cc2bfcde2054c10cc7f2afdbfd0e46d80600d48450862204290fe809f30447781235564601fafeef585c1ba12922d1210541640503a00c4874a063462690f51913a3c88d4845090224cf93c62c93b404ff8c2555ac791fafeef585c2713d0a89c8644c848dc0742641c12e2e92717c982d83c5362988744819caeab4305857f81d11e2c9351d88c9bc4bcc21adeb0b81a7acf513ae6549451a43307f0e03c8321b11e89ab02374e11a60287d36298af14e17493ed90eef585cc2bfcd621c6610d44e044b20a1b8d25d12828ce2715446af14e5c8a7ed90eef585cc2bfc0b j)))) else (if g < 9 then (if g < 7 then (field 0x1576149712e411c30fd00d0b0bab0ade0a7709a90651058403fa0355023201cb0000 0x2c018030e46d8763994845086220589976809f3044767ebfbbd61705e205c2489315532458a1c5fbfd0f20f1aa48413211fa8d0f945c78a16385081b41849fec8a5d3025395264d994d5eb0bb78815bd40b15bf0d8332b49b8498ab9da2650e34ec8a5d58255a928dd994d0c24fef585dbc40adea058774a1a00d491681d80f521142188802c80a023fd0e98de809f304477121cc7f0c9ab22f4358d0ac12ad4946870e650a736a339d3f5fddeb0b9857f9bc40a189519cae83621c4d21cbb2815b93fa40ebf3f450a38d90ea33a648e30344085c6343a332c51855a1829c159580adae857158254af14e5c8a7ecca694673a3093f4ea2ee54993284c29b14c615fe6dd0f2f585dbd40bde205114c8ce5745f260bb2575b92ae2e8911f10e0e39e4d8a66cca693247181a20ca93230aff36e8797ac2ede20508d589e4701d13ebb288489e86828a5498caa4464dba1e5eb0b82a02c4873c2b1681d8e43f5fd82d7468164bb2810ec7267e8a14a178c2bfcdba1e5eb0b8fd7f615108f90e5d940adc9fc1c5aa273a6cfd14072035471681646252872a641301e3241e196060c7bf6ff40300633156580ada604a57229fb329a069cc070e644c7348539b519cea751772a4c9942614d8a62c51855a182ac12a578a76dd0f2f585c7ebfb615fe6f502f78814532a338a61341a03605c4a3a0281d3039fac47014fd7f6c2bfc0ab45199305901509007121ce01225072376323e286220c111ea1c88706486a4228d013f2948a74250a7ebfbbd6176b50e44f235145a21200c2c80a023fd890e63f864cfd7f611a606a2f817092ad22f561172648b1304577fa1eca13065499350513a928dbd6176f10283a2b8931576452db329ade20502e0c8e82a4240181d004047fb0319d7f0c782e131308b9081b64c62da188830447487221c1920240893184a891225c692e1fafeef585d9943616 j) else (if g < 8 then (field 0x182916de14eb141e12aa11480f290e5b0d2509f609a50859081d0600036802b00000 0x13e868e50796d078f216250aae28313c8e6828a5382b2b015b5d0ae6a8a475a8737ac2edea05b0aff042106328c1b8d2174942bc8d95846b80a1f42436834dfc4b20aa34795c927ad893b154469c159580adae857350515b2297615fe6ad0def585db543adea058c5fab89bd584da1b3531247867689b50515aa291bd6176f502c2bc8ba4a0371a60c86d5793b2b09d50a7179ea274e0acac056f50514b624ec5511ec8a5f5686f7ac2edea05b0aff04a23c5927a3a0a971222074011399cc0c6904f23ea522948912e84a231a4bf2420ebd6176d50e8fd7f7b743c11cc42b1680682a51913a3c88f3e4f18b24e5ac798951597523a2847652914a888992244ba1286cf13963497648419211fd5d0ae6c8a5f6853c7ebfbbd6176f502d857f8350a5145a23a0a96b1e61640503a00894cde243a7031a43f5fd854d0ce574391b4319465d940ae4a01624fcaf27dcfd1430aff36e879b543ad6a1cead0def585c1f125b47989a0cd47168251a1140d2058cca058020682a482398391c90c8e09d45d4222fa948a54444c91225d09436789cb1a4bb2420c908feadf1ad348deae46d519cea3ce704c735952644d8a62d84ad3025394261da14f1fafeef585cc2bfcde2056f502c9e524c44462e892f585c090d5d92badc9544e744a4341c5d1223e219328e29b14c5c8a7ecca6b6e8787ebfbbd6176f1029857f8217f82e130fd7f607262690e17c9803621d76502b727f481a0e7e8a1471b21d4675691da648e16247b81a204d8a62bc5397229f95264d4946ecca6b6e8787ebfbbd6176b50e778814c2bfc1af02e1340d0540d8874c91c2748e92061581a2042c018091b92244a872214210f63496b0647d8022d858e2c206dd382b3962684c094a6c5332a4c80d398429cda3ce70fd7f799436bd61730aff378815bd40b208d4e45083605d1f0540f192060c781cbe9fb7fa7ebfb09de51c5a21600c3901e16405011fe878c7224398fe1930d4612b51b14a452a222643910a1087b425079e26fc1920e008c22e3cab015bd5148ab04a95e29da928d0e1cca14e6d4673a7ebfbbd61730aff378815bd40b21 j) else (field 0x19ea15e8141e12a710f110760ec00d8b0ac60990082e06fa059a0410023001610000 0x36d50c5a26627c2c80a0f2df890e686e355604849c23f52994e0a8850d0068421ec0245ab0cac047faac8dc7f0c88742481b110993b34881926c94d0c915181ea4290fe048d94644f9f276521146809f61437e3395d589dca74951764af8ba24610bc1fafef5887198435bd61730aff260866fb97fdba1e6650db5686f97434319c9c25c4cd2dc529696d12c3408c7ac55dcc2aa714babc8a3f5145ee51797a0bd3e45ecf4850f729cd952aba4fbfbe81cfb97ff7208fcd0505ba919cae8c65196247aaf23cc0d1026c94d3a4a8b92565d92bb0aff35a873ab437bd6176dd0f36a87599436cba1a09770b095d574a30d0270641362f92d4c444038e904d21aa44754d929a74951724acbb257c5d1230aff36e8797ac2edaa1d6650db2e8682b29a6a223174488fc87bd61765d0d01a23c5925a3a0a92f09a074010618040c6801d1429122543910e3496b0647d0b1c54ce43270567284c396268bd6171fafef7a816c2bfc15dc8f2234290f834bfb164978123205c25a5f215382b3942614d8455eb0b8fd7f7bd40b615fe07c106e34c4b20c3194642805ae49e55e4ecac2754345067a89c1e78aa2c8313c8da95211448f4b648248640a3d1ec180909c159580adea0a29768f0b84775223aa6c229808e8ba15c615fe1fafef6a875ab437bd6176f502c8aa46127e0e8a00ec72ac4a155c506873d1d0514a70565602b7aa291d6a1cdeb0bb7a816c2bfc0f90d612bb82a211a105a1a282473a60f3c588e0289e46c2b1689c1595d0ae6b50e5857f97ac2e982199fafec47a1247889e46c2b168a322751113294d0f3e4f19e2705d0ae6c8a5cfd7f77ac2edea05b0aff03fc54444c251a1cf1384847ed6b90102c01034156c8a5d768f0b84775d0ae23d1eef585c7ebfb615fe6f502c46144b20c31946174942e49e55e4ecac275cf513a8b1fc4a1dca247a5d0ae6a0a291e8f6c2bfcdaa1d6ad0def585dbd40b13f203b1cab12855714189e4710e651a0a295245a0591f90a43f812358b8f1aae4a05e8fab015b5d0ae6a0a2b54523ad4393f5fddeb0bb7a816c2bfc1790705442ad8c04340186c730047eb11c05bd6171fafed857f815c2854d00c21741d0301b1cc011fac470142b168a547c068cf45c782123712b216816009fafed857f9bd40b11 j))) else (if g < 11 then (if g < 10 then (field 0x2de529e325ba22361de01c161aa0184315fa14d612f510d60f0b0aa0060b018b0000 0x17489641803006ba27a5b1c8214c933d44eab8c15145a06d1814444c8421ecf1376008be2e3c88f0300b202c4874a464082690d5c92b2912595c65cacc895b9d9a622201c9369b2536024aa1c88706486a5229d0942ac2574687549d2545d92be2e8918492e7ebfbdb21ddeb0bb5a873b743ccca1b30aff32e869b543a9721898ec0696da60e302b1689c23455c60a8cc930143e1b46042401a888990843d9e26ec0117c5c79352934ae32e011feab2375fc3221d091850df0c65194a45287221579dd684a1706486b095d1a24cada4344e7488f0304d929a74951724acbb257c5d123012554892cc24973f5fde610d6f585d2e431615fe6b50e76e879b543acca1b65d0d0cff3754b9b465adb72ccc722ae195433e5a8a6276551503997c1c25c4f32eade2596d12c128f89c6859da2b2eb157f30aadc92eef429079147a6c94d724ac7c4936024aa64231ee538f929dd952ae2e891d2856fa43073217deb0b9f72ffe1410f8209fb9047ea82df3414daa1d65d0d0afe367cb534e5b0a6276572f6384b89e65d5bc4b2da25871a16768acbac55ee49777a1483c8a3f51930e942b011feab24bd5d28cfe1911804b8c8eb61437e9b2534e92a1f124d8092ac24974c8463dca71f253bb2a555b48689ce91724aca44965d92be2e891cc85efb97ff0a087c104fdc822c2bfc98219fd505af585db743cdaa1d7cd0533286d9743435e6c47014371aa158b458121294ca705442868035111321087b3c4dd8022f8c0f52b0cad0a43f8123651913e7c9d8fd7f7ac438bd6176ad0dc5a1a273a35b92a8371cf66537952654d929a74951724acbb257c5d1229125b7c819b743cbd6176d50eb3286d9743412988c02595a4f80dc734c9296a4a3b2a4cac195d1a1d50c6519624fcaf27d5b88be7e8a1364a69d2545c92b2ec95f17448c0495df20630aff35a873ab437bd6176dd0f36a87599436cba1a0ecfd9fa28584aea8e4346812e273a206e39a192505f260b72554c9292b524584783b329aca93226c94d3a4a8b92565d92be2e8935a8737ac2e615fe6f102b6e879b543acca1b65d0d072338723656247aa43afc0d1027495317448af14e611e0ab52475a8737ac2e615fe6650d83a338723656247aa43afc0d102162201c924ad4914c9296549915e29cbfc90610bc26c94d3a4a98ba24d6a1cdeb0bb78814c2bfc7dcbfe650db2e8682f3f67e8a1612baa390d1a04b89ce893a4a8b92565d92b8be4c15a922b7255d994d26494b2a4c8bfc90c5d123085e35a8737ac2e615fe3ee5ff78815b743cdaa1d6650d86ba2134868371cd4845086220d013e6088ed364a69d2545c92b2ec95f2a4c9a928d5b92aecca6b174497ac2ede2056dd0f36a87599436cba1a0b6d8a18b44bc360590141a5b9121cf0ec742c08dd38468a3324c050fa1200d0843d8048b571972b2374047fa1d0917f0c883622132766b6c8f52914a908a10e443a1285d013f60c90e343ecb095d1a1d54286f86328caf48e4324523c0c1364a69d2545c92b2ec95f17448c21783f5fdeb10e33086b7ac2e615fe6b50e65c862fb97fdba1e6d50eb3286d9743436d8107006b5906011fe898ba9fc32c1d8e85d13d2c09dd0a6499ea275145a28889b3c91ae32660b202e531cd31111121d2071d0ab8cb84d21aacc894781821922a464091a1f643910e0c90d48451a027e52914e84a15612ba343aa18ca32bd239364a6b92564e92a2ec95f17448c21783f5fded90ef588717ac2eefa076b50e5f72ffb743ccca1b30aff36a87597434972189c6c2838035bc8e008ff4505defe1940dc6aae8a1d6050887329d0514a922d14444d9e48d71933059017298e698888890e9038e85586562690d56644add2324640a3395d5211428c89d0a43eb13b9d013ee7c9db0246d181ea4881926c94d3a4a8b92565d92ba19229842f18ba243f5fded90ef588717ac2eefa074c10cd857f9ab4377dcbfedd0f36a87599436cba1a1bce4cd2dc70972294b43a49d1b44b1e52baeb1583da5d5e451fa8a6e728bcbd05e9f22f67a427681f67cd051f72ffee41113 j) else (field 0x2ce728a824bd228a1ef21b9c1ace170c13b6121611490fbd0dde0bc1089704800000 0x5a288db42c80a998a0890e883cb804b210ba25e4e12da94d131944a9082a5b1a381d0056d25d0319f1804bc286fc672baa322747911aeceef3e4f38b24f911012e251864956c228e06c43a9038351476993b25665521c031364729d23a5791e2c48f7034407ebfbdb21de610d6f585c904a098219b0aff36a875be40cd6a1cead0df3286d9743434b4511b60590152f0db121d30696e89e47d744a09c24d5199fe2a88d1d054a522948912ae0d2b425118d25f9210701d0056d25cba95d818cf8c0258687530a1be428052c48f5481c00d8874c9d926c8e53a474c228ed451dab32ab034407ebfbdb21de610d6f585c904a0dba1e30aff25c863be40ccca1b65d0d35a872610e5c9402dc9ff3f450a38d90e9cf83621d32471b329bca932aec59583952274a44d91ca748e95e478b123dc0d102412836a8757ac2edf20630aff35a873ab437cca1b65d0d06f4502c0112c8401a0a97450e91345d0514a922d144950194070b202ad8d1e2a3b1121ce95109c9082e323dcb69100e46c8ce57548450a322747911aecef3405019f279c5927c888097194c9d23a5791e2c48f703440274a43f5fda412836c8777ac2e98219b0aff36a875ad439d5a1be650d8b3f14c218a21085c35a2c1ac82e018260041083c168000d20402d0105a843161dd838d889e0d43080c0940203a00c507560a34d031a212c842e929c4a1f2b81025285dc8880a504208f223c5927a8c89f3e4f2b63475b4882908a3405000097e3f5fda41282f585db543a29d240b0044f23c0682a48912e34978fd7f6904a0bd6176d90ec2a12261a25b08040b005431680682a51913a3c88f3e4f58b2505ce5286501c2c80b151d8890e72da444391b2a52295211424489742511a0281c692faea574687532820f910ffc647b46328c9b2394e91d2bc8f16247b81a2013a521fafed209417ac2edb21dedd0f1857f92e431d6a1cead0df3286d974342efc5308628842170d68b06b20b806098010420f05a0003080c0940216a10c507560a34c259055b0802862d14667e8e82a03a0086902016809031a48b0eec1c6c44f23f2420e9510a2448971a4bea5229d09442e0d296d222a4228d01408025f8fd7f6904a0bd6176dd0f0a626a38d95d4ae87426068752319465ca51a63289849429b2394e91d2bc8f16247b81a20615fe6b50e6f585dab437cca1b65d0d052705f25a3395d5b88a2ec4593a474b123d615fe6b50e73286c15de2e2519752ba320941a22203621d364729d23a5791e2c48f703440c24a1615fe2412835a8737ac2ed5a1be650db2e86827185b498ae2519471b2300931904a074e7c1b10e99238ca932a6c8e53a474af23c5891ee06881857f8904a0df2066b50e6f585dab437cca1b65d0d05e6c4d21a2f9315b92aab48ec6328db329bd49472bc8f1839149908e521d86068810b93ec04955d92bae4959364a78ba24615fe6f90335686f7ac2edba1e6d50eb2e86835a1e1960e0ca06c64dfb7fa01c988b8f26a52782c80b121d291902c687d0672ba1d0df589dcc607a95d28c3249d5664489a4356e766988880724db0925d4892c9b2534e92a2e4959764af8ba246024acc10cd857f9ab437dba1e5eb0bb6a87599436cba1a13fcae896e764ba19c4e8ea5ee529683ccbab78965b44b0f742ded159f58ac5f12eef4290791479f124dc64cce5267ca63989a4354892cd042956644adcecd311100e49b19caeac4ee55d28c3249d4d929ae49598092a9d2545d92be2e8918492efa4307dcbffd505be0827ee411dba1e5eb0bb3286cc2bfcdaa1d65d0d3c2821df40e32fcdd52e6d196b6dcb331c8ab86552e896e3389d1cc544aa2a0529683ccbab78965b44b04a3e47ba16f94aefb4567d62b17c4bbbd0a41e451fa8c9c3e249b8c999ca4cf94c7313486ae49594892cbb25768214ab32256e766c24976024aa622201c9369b2534e92a62e891f4860e642fbd6173ee5ffea82df0413f7208e650db2e868c2bfcdba1e6d50ebc2821df40e37 j)) else (if g < 12 then (field 0x199d173f15dd1246113d0f380efb0e6c0b9709ba091506f9059a0390030102710000 0x1bf0321b44b20ab624e4c125ae89414696885307c5511a3a0a922976864ad4d8a62e453f284c1b22964210f6008b32a4c807401818cfc286ff6c8767ebfbbd61724128260867bc40a615fe0ec6f80a1f57ca921200d744bc333cb43985e32894047fafe191850dfeb10e2f585cc2bfc3f5fded90ee6086623489082a4340181d004047fa9984b818cf3f8640185fc0c86e4e25ca108790a43e8f223c0115e048cb16497091bb4bc93ab09b56c4e02f357ced132872d54a971081b317c98038219362992c217ca1306a0a276452cc14b70e86c2912b90c95aaf14e19cae9fafed209417ac2e615fe6f1028b3e0682a05c2583a2892244a872214d188e3496f0647e7ebfb482505eb0bb3086a1b8068cf0306741e340022fc8160081a0a92244b8d25b848dea6e5491e96cba287581420ccf37414530b1c43f5fda41282f585d98435615fe6d90ef5887130433198e92d219dea0581d493849ac139cc5511b0aff33086b7ac2e07a8486d00c0707873c363980d37e0e171c470144b20a158b451a5a2d893930496ba2504e126e2a88d1d966074b24d8a66509836452c2710c5c8a7c687d22e3c3211f99610b9fafef6c87798435bd6176f102a60866904a0615fe11f91749386e34c190daac2755813ba14e2b3d44e9b14c578a76a0a25827389c24d4c125e509816c49d8aa23d914b6b10e2f585dbc40acc21ab0aff05e5ec6512ae72c121055b643bbd6171fafed2094011d8664002f1fe0696c48668838702258335145a0592c41833a281a4128d08c4bce05802321499590ac9082e10367171e1908fccb085e5e8647ebfbde2054c10cd857f835ec651500c8180dc0707873c36398023f588e02c687d0503492420b078d040b006163887ebfb615fe4c10cc460190ce8ad63cc4b068b791b128e80a074e2380a158b451a57a7096c667978ca25484156c8a584e218b914f921059fafef3086ac2bfcbd61724128260867bc40a19a92c09dd8273b9ea27615fe6b10e2f585c0fd309a438391b4af14e5c8a7a41281857f80f2e3395d17c982eca056e4ff9fa2851c6c87519c1b10ead23b4c91c308f0366535a928dca9322ff2b16247aaf23c4e91d26c8e703440c2bfcdba1e5eb0b920941bc40ad6a1cead0df3286d974341e j) else (field 0x1908188d171815b7151313dc126510c40eb90d700c620b2a07fb0644043a01dc0000 0x8a54994fa128792106deb0bb6c8760dd4af8d40ec06ab63014644e1c1940d8c9e7c9d42c62b181e98b8f1abc53b50512fdbfdbd6171fafef78814c2bfc12ca06e34e303d0b027719657e7a89d45992af14e071df290f09827f4fdbfd97a196b10e2f585c7ebfb615fe08e50371ad181eb57ca90cd321fb7fbac438615fe0447149168281a40b1fa40b0040d02e910a0078c949082a163869d1627edfe9fafee5e864c2bfc0f89f3e4f0a28d25ae27070df15846ab02370643660287d36298af14ed4144ec8a591e98d7ac2ed621c6f1029857f8251aaaf13b0143e8486d069bf0964156c49cba2504e126a8d2d3154469b14c5c8a7ea0a276452d7ac2edb21de610d778814c2bfc1496c8e82a5d0ac2c055c662a6074014dc50c0c6741e6000b84d4c26221c8852244b081b7c191f6349693a2c5962694c89b211308fd7f6904a0615fe5eb0bb7c81833001a0a8190dc0e8a14290fa3c88d3862381232c5925a6c533284c07ebfb482505eb0bb78814c2bfc10d44498aa99c5e0d45fae09c95c4deac26dced136a0a276452db329abd6176f102836725be2f676899438beae2304d116dfe87b2c4d3aa292da14fb04feaf585c7ebfb615fe6f90303e4eb6278179aae7a89c5f260a28b44c115ab08b932458a2322bfd0f20e00d0a98016405011fec48739fc32a1c8dd52914a908a10e443a1285d013f60c90e323e2b0cbd4ea5fb052dd0c95aaf14eca13065499350513b2296bd6171fafef5a873bc40a615fe13c551287c2e04056b89ca18b44c1192b08d54664d80a1fca1306a0a276452db329a521146809f94a453a12853f5fddeb0bb5a873bc40a15c211d054848030380f0080701b1160b84d4c989261171338ba844be48912a1c8871a4b98324043256a6c533284c1952643f5fda41282f585d99436de20530aff066234741562c9380e802b5927818cf8bcd541b1162f9304c115ab08b9324597fa1e43256a6c533284c195264d4144ec8a598296f0a1c148912e34972f585c7ebfb482506650db78814c2bfc1da92244a8f4b6c692dae8561602ae331534de5e01d0060633e0d8894c65d4286fc672ba864ad4d8a63052dcfd7f6904a0bd6176610d5857f93043317 j))))) else (if g < 19 then (if g < 16 then (if g < 14 then (field 0x1954164e151b1312128211610e330d7b0c430b0a09bd08d90692051e031400e50000 0x8a74250aa48b458629a8c89d3a8bb9f2754d1b90c4dc04a6deae0d00d864aaf3690c95b2b215ca1306549935051299134511136789b948451a027c5d26627136d1e98cc14b76109ba1087b0045fa928d4d8a65eb0bb5a8727ebfb615fe6f10289740682a00c018321c12244a872214290fe3496f0647f81234432569fafed209417ac2ecc21a87e55fb7fa1c8db00c01ac4a150e653a0a295245a28d3610a98eaf14e8c8f7a1087b0045ea2226cf1372908a3404f9a928d47a631fafef5a8737ac2ede20530aff067cb19caea749731944ac2bfccca1b5eb0b81e0c4b20c1b8d35b13c2c09dc6595f9ea27578a72e453f6452dac438bd6176f1029857f81d06259060dc69ad89e1604ee32cafcf513a8a2d02c9ac854c74e12de32895219aaa54d45d2692b0dcd0c95aaf14e5c8a7ec8a5a2e3c9191ef4210f6008bd4444d9e26e521146809f35251a8f4c660a5bb084dd599a3ac438bd6171fafef3086bbc40a615fe13f6ac236d5b182868030e8e706c7300462d11c053f5fd84e6415cd3034152e934948451a027c511136789bb5251aa54d4566689fafed209417ac2ede20507c540d460ac4a155c7b1a0a294210f6008bd4444d9e26ed4946ab0dcf5a872c2bfcbd6176f10283e785ac79e7a89c4a66ea28b413c8eec8a594444d9e26e521146809f1599a3a928dbd6171fafef7881421990562d00d054a3227528912444873e4f47ebfb482505eb0bb6c87617e6b6348128d0ae64760580228476034152948a52244b211fdd094363497648418b7ccf47a6326134144986844c2609fd290f0b6853faa29260e60ef9031857f97ac2e482501fafec7372712e41a5fc8521f4791182e12f024658b24b4d8a66509813a2c49913642261269314fd7f77ac2e615fe6f10284bd25247224227c3c1620f0ae184a00ca5495c482b02424e11fe0a8850d99cba4cc47a63274589622c9aa292609fd269315857f9ac438cc21adeb0b8fd7f7be40c19d01a0a8190e00180348912a1487f1a4b7812344de66a192b536298a24c3da14fea8a48180909a4c5422612644d9749988f4c6609fd1fafed209417ac2ecc21ab0aff37c81837329589960d06b00c01a1531d362981d3bf47a63304fe8fd7f6c2bfc0b j) else (if g < 15 then (field 0x17e116021573150d13bf132e12c8126211bd0f350d420b680a45079504e4025e0000 0x1105211409c68f40501232075c48489868a05802b6348034152df3314644e9122547911e7c9eb1a4bd8b25091101a41282f585db543a3f5fded90ec5fd5179cd57468c470154616dab4373f5fd83c52a48e8d0942deb0bb5a8720b0162439e158b40ee22a9038562660ae8d60e2742948a54644fa1284cf93bc687d4fd7f77ac2ed621c084050ac084487343c63d181eb3f5fdeb10e01e27cf93b28a3575686f7ac2e05c041d1460d88b3f5fda4128017485be662d6491732a42f084199c31fafed857f811476a3261481c2c195d574a30d0f286470c3295258921ac09093a48182a214340180938d824c393a4b5d1282e493f154468ece043256ef9031857f9ad439d621c6650daf585c7ebfbdea05ed90ef6a8743faaa322756195e7c9d95d28c1c194191c34607a0652a4b04e27edfeae493d744a0c1261c9d25e2a88ef585c7ebfbd5a1bb0aff25e865bd40bdb21ded50e86343a32a1b0c98c8f6aae3586328ca32270f0cb0706515e7299f2778d0fac607ad7249f8aa237edfe858c5a5c862c2bfcbd6176b10e0fd7f7b543a17e515f2a4ae946198dd0c86e57249eba250c5511b0aff25e8652e431db21ddeb0bb6a8741da0adc4555c6b28c89c3c32c1c194589ed2bce573e4ef1a1f58c0f5abe549744bcc1261c6512e4e6ec663749082a844c801cbe5fb7fa0180343a6f8321b90c95b7ac2e615fe6b10e36c877bd40b97a191fafed20940430951913898b5d6c690b7ca75c9cbe7c9ea4841a1d8e45cca92b8f55826d6331ba4cc4fc226781e04102c01034152c490d604849d24048986294ca7054437ac2e3f5fdb0aff36c8772f432482506b50e7588719943621a44841521a00c0e802023fd4cc25c0c679fc3200c2fe064372712e50a43e8f223c091927517316497091bb4be6ea1087b0045e9913456668ea4a37284c09b14c432569fafed209417ac2ede20530aff07e43c1510ac236d0d0061d1ce0118b4470142b9b8854c74e26dae135d1e98c864ad4d8a62bc53a323dec14b76109ba1087b0045ea4228d013e2b33475251bad439bd6171fafef78814c2bfc1d j) else (field 0x20651ce01bbe1a5c1829168a148112650f740c5b0a900872049a026801c200cb0000 0x11155c19c1e19655c6b4687d55f2a4c1261c9d25a5e1b4383280d190199c2c6079e123728500543803bf6ff5622c69b24c4e126a862d02c9f4ba2505c927e2a88d4a453a1288519a023b3e548451a028157a7deb10e1857f9bd40b97218deb0bb6e8787ebfbdaa1d6d90ef3086b974342bca872372323e0860067edfeac458d48451a028156a79ead0def585db743c615fe1fafec3b495b488ade47c4e3a4281d388e02c8c8224841c91225c692fa908a340502a5229d0944241282f585db743c11e8c8880c4b068b991f1287b2e03fd6d222b94f846c1509c748503a60733588e028573de464112420e48912e3497d48451a028152914e84a236c876904a03f5fddeb0bb6e87837ee248345bc8f898745746972220248912e3497d4a453a12880399a8a074e4841c271d288e02c8c820fd7f7b543adba1e5eb0b85210b6101130d12de47d7469722202140d22e33c2058020682a4719e2862d1469ed2420e48912e3497d48451a028152914e84a20fd7f7b543a482505eb0bb6e8783365311149786f070c88346413871f0a1c0848de26b3d51b054074f05c93ce7a89d0a00a860067edfea745852244b8d25f4825030aff32e8687ebfbdaa1d5eb0bb6e87835698321c05f2601b8d34de6c2dc9213248a9824456265ecca6b2a4c9942605fe7a2100110a00ac21655105cac09dd744f41d0d85793b67a89d622c6a4228d0140a180195a9e789a22de2055eb0b8fd7f7b743c615fe6ad0df6c877ac43824a2078c926816a1638c979254dca90bc2158251425906d3d3aad8e41571a61c194199c3c6079c6328c8500543803bf6ff53a2c291225c692fabc9d9604eeb92795d13d67a89f3086ac2bfcdea05cb90c76c8777ac2edaa1d6b10e35686fb743c3f5fd9344ea28b4cf93ba88cf15f9e28d82a47a7901d3c17277a1631648912e3497d48451a028152914e84a22f585c7ebfbd621c241281857f9b743c16c8425384190dac147b4c271b00a37514dd9da2650c5a27093536498a3340c5511a14015fb7faa4228d0140a948a74251016316de2055eb0b8fd7f798435cba1a6dd0f06b0d4bc37a622281a3200e2d44e1c7c246f04b20c9a9465b1c8b00a35571a7a89ef190f68700563132a1c8db5d13d2bc9db3d44ea28b45119e2360a90a00a860067edfea74585622c691225c692fa908a340502a5229d094401d3c17277a163164825030aff32e869bc40a97218ed90ef5686f7ac2e3f5fdedd0f0bfec49066b59095191389868b3e4f5222035cc8fae0d296d222281a4138d1c0b0051e05923208921072448971a4bea4228d0140a948a7425117ac2edb21d9fafed20941b743c1b9d41e196571974687d90e00efdbfd3f5fdeb50e422746328c3395d5c9402bc385621c59fa28600993084cd857f9b543abd6170654912254791181cbf31a4b78b24d3f5fda41282f585d984350a j))) else (if g < 17 then (field 0x1bb219d118841553148412ce10ef0e7d0d710c630a5806ac05f2043b018a014d0000 0x2848bc1a4600d4248ef5111367942d84282b836a4cc252d891d3248ab7248c4d1123742818a1084004ca9326c8a5b66534c1507bd6176f1028fd7f62fab0ba49c5f260ac26d569376a0a275251ab7248d994d2649172a4c8b6247c4d116c8a5b788157ac2e1095ea2904198570960d81d02e1640503a00c4874a06346283c90723927516c4d21eba4d25bc792681354444ca42285b1bb2644d44a8b19e271919036809fc1a0d6b6cde4e276a100110a00a860065da7eecca691e4478b506615fe241282f585dbc40a3f5fd93ee2ab927564982d891d6e49189a22d914b6cca6af585dbc40a0adc159260ab9275b87fad83f96f2788d8486110d2646da593683006483cc78bc18d346a0840047edfee5499182a0fbe40cde2051fafec57690798f1849f82e1293448c992455c124e268891b96ec23f957236a604a76853d962689690ca10011fb7fb95264bd61730aff37a817bc40a3f5fd8bed20f31e3093f05c252689193248ab8249c4d112372dd847f2ae46dda14f6589a25a432c0d0506835a3d3f9304969c24d42002214015fb7fb94260ca9325eb0b9857f9bd40bcc21aef1028fd7f63d68a522952114058c6b4250ba027e58681a893fd46a08850053f5fddeb0bb5a8721b3aaaf3633d44fa82894e126ae89411e9fc9824bca1305eb0bb78815b643bcc21a86c450f0cb2b8cb2343eaaf8d40e0ca4607a557a042610442802a1c01dfb7faaf14ed4144ae89416c49db229647a7f26092f284c1ac438de2056d90ed857f87ebfb199717c2e8ce29c1b02e251d0140e981cb3e2380a158b452280a943955a182ae5000f0cb03c648625e52420a8d0f9c2c70c650eeb00d60e0ca06c64c1831f211f88c0f345c782103642e927420022140150e00efdbfd190a4abc53a5642a9824bca1302d893b6452ca24ff3f5fdcbd0cb78814c2bfc2d9fd6d95d9fa28430032ed3f7665357ac2ede2051fafec266d058c5d591848400443003270935744a0a24ff0d8c9c5c7805d24eb624ed914b26092f284c12b2157edfe9fafef78815b643bcc21a8ad09832603085d56c5fa64914363260c18f1287a62688a2e3c1081b2181ab2373785d24eb727156136ab49bb3b44c840047edfeaed3f65642b95264d4144ea4a37665349824bca1302d893b6452d7ac2ede2051fafec8663304e71857f80725a5f31982739942605fca30c93f15e9f6b924f4d92662a88d1d9f37ac2ecba1a6d50eb78814c2bfc10 j) else (if g < 18 then (field 0x1ca01aea1a5b18e5164a12720fae0da50c7009bd089c084b06d304c9028400900000 0x995832bb94a45589dba622195d28c9d1c11a0df8c86fa13322860067edfeaed3f580a2bbe40c615fe2412833286d30433972189fafec57200c870848dea14015fb7fb984353f5fd83f06133229c8a206c0b83c6481a0e70b1c64de8c830145340b49102f46e8c01cbe50e00efdbfdcca1b6610d4fd7f62568a52295119de84a1d732a4a422851913858c616072ba027dcf93b2ba51866374321b9844c80321b90a00afdbfd6028aa3c0b9824c393a44c4d11237460fd7f77ac2edb21db0aff35686f2f43297218ef502c827ecfd142c311547168ae0ca510632ae3583501aa5229519138786582c633a1284cf93bc687d55f2a41d1950e0ca0cce16323db181e718ca32bd45d824c393a4b5d1282d8e381a0e58aa234768b2b5391389da8400442802a1c01dfb7fabb4fd6028a81cbe75a8737ac2e3f5fdeb10e1857f92e431dea05ed90ecbef06a0341702e248350f0cb03c6484e7700e3b714175c687ce16386259055846e0ca54948450a32270e8ca8706502c630b0394d013ee7c9da323e1181ea430033f6ff5744a18aa23615fe4bd0caf585c7ebfbd5a1bed90ec8aa4b039560930aba51b27376331ba190dcae897a113218ca25064372420a90a00afdbfd6028a81cbe5389dac2bfcdea05cbd0ca5c863b643bbd6171fafed2094033b9389da0d190471114246ef1448897d1447911e2d41b284c0850057edfedeb0bb788147ebfb0f9961d19555c93c647b05e6ac2f93056a89b08511330940c34e12477a8889b3ca24b85115b123a649156e49189a2246e882b743d08008850057edfecb085f2a4c9b2296d994d23c88f16a0cc1507bd6176f1028fd7f643b6a42280e8caac4cbb404f9191ef430033f6ff55e29da928dbd6171fafef78814c2bfc0ea4983a17a9a6fdf20602509180d98bc6ca0f31e0b84a4d1b530851508008fdbfd9590acb085d82a0e99245c4d11654993788157ac2e3f5fd894eaabcd8cf513a8a2d1749a4a53d85be28a888994845025458cf138c8c81b404feb6cde4e276a14015769fba8289d914b6cca682c62f7ac2e3f5fdb0aff378814335244f580e8029993e818d1adf1444d21ea2226521140951633c4e323206d013fb084e16d9bc8e50e18a862ed3f76452db329a47911e2d41982a0e7ebfb4825030aff2f585dbc40a1cc9c5c78c350b8ab927180d98bc6c84a69f0798f05c252694356c48e99245c4d11210011fb7fb2b2159610be5499350513b229660a83deb0bb788147ebfb189a58327b95a465c1b562688b7c8197ac2e07 j) else (field 0x1e381da91acd1a7b16b7140712ab10240df20b5609fa0898055904ca036802da0000 0xa32bc9d86470f9ea27615fe6ad0def585c0f47306577514f89d2fd5646d01a05c3a32a0e1918c8f6c286f86328caf27dcfd1428e2d018a4ebb4fd068c84246e81e3250b1c30f0cb4687cdfb7fa34449420022180190e00ec0515df20630aff0fd7f72e431d5a1bdeb0ba5e86447491822ac32d29615fe025275111328c89d4a7c01e3ddcf136e7c9d42c62ac193f55c942e09256c48e311b4178d96d0a7b6452fa828a9690ccac859812a4ba528572933014560f31efdbfd4d029a7422d320a40b81707a8e81c0ac1a0d69c51b42802a3c0b930a34860060728e62688960a4ab1521bd61730aff0fd7f7bd40b48250177f2d64256f23c261d1140e9c470142ba4e1e0e352914a8c89d44677a1287cf93d49083644406870075da7ea440bc1702e0f51d0728e6268880e0560d06b4e28da140151e05c9851a58292ac5486f585c7ebfbdb21d90e874654383281b2d18c8f6c6079c6328caf27dcfd1428e2d1fb7fac051597218b0aff35686f7ac2e3f5fd88d75846ea341f45646d2bc9f63332c1d016cfd1407639947168a522951913a88cef4250f9f27a5cca93054802c62e8600643803aed3f7134450798f7edfeac1495857f930433d5a1bdeb0b8fd7f7b643b1fcf50c5a2b2371484501d195d013ec647c15d1acac32c56e22a948a54644e1e1960e0ca058c67425099f2778d0fac607ad0a00a8600643803bf6ff4fd7f77ac2ed5a1beb10e06e80b8249188da6d0a7e5a434c195d1a291ab9488365a4bb4fd83cc7bf6ff5340a69d08b4c82902e05c1ea3a0702b06835a7146d0a00a8f02e4c28d2180181ca3989a2258a90ef9031857f97ac2e3f5fda412808342c16a1d19550e24c647b9080088600643803b0145438329181e80f0cb4687cdfb7fa7ebfb98219cbd0c84692d4d41b0657741452343ce5247321c01d769fab01540f0cb4687cdfb7fbbe40c615fe5eb0ba5e8647ebfb11d0d969070650652a5181ea60a902ba3755b9d4ad4ef5828fae94794a452a42280f0cb0746542c635a1285d013f4687da323e28600643803b014560f31e0b81707a8e839473134440702b06835a7146d0a00a8f02e4c28d3f6ff5857f9ab437bd6171fafef5a87251285b1238bc6c9586e9b22979590b6f502c1ed10d4068c651838328af3308c0f5b014542c6341d1958c8f887865a343ecfdbfd615fe1fafef58871ad43911b451913a88cef3e4f47ebfbbd6176d90ec1ed14644ea233bcf93d2e65494a452a4228581ed858c6b4250ba027e584aeb089a5824d195a464cc4f27471c68388331c3854c921c01dfb7fabb4fd48817e26888fd7f77ac2edb21db0aff35a873be40cdea05e650da608672f43223 j)))) else (if g < 22 then (if g < 20 then (field 0x21501f201cf01ac017401530132011100f000d000b0009000700051003200140000 0x169fafec0ac3f5fd81567ebfb02a9209407ebfb03c3f5fd8151fafec0a4fd7f60507ebfb02e7ebfb02c7ebfb02a7ebfb0287ebfb02cfd7f6050025f80a0097e0297e02 j) else (if g < 21 then (field 0x24c0226020001db01b60191016c0147012200fd00d800b3008e0069004600230000 0x872412800a18904a002ba3f5fd815c9fafec0ae0fd7f6056e7ebfb02b63f5fd815a1fafec0a2d209400514904a00289482500143a412800a19209400589fafec0af3f5fd815c7ebfb02 j) else (field 0x260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0xaab0aff00aa8c2bfc02a9b0aff00aa4c2bfc02a7b0aff00a9cc2bfc02a6b0aff00a98c2bfc02a5b0aff00a94c2bfc02a430aff00a8ec2bfc02a330aff00a22904a002882412800a1e904a002 j))) else (if g < 24 then (if g < 23 then (field 0x260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0xbabee5fc0acac2bfc02b230aff00ac6c2bfc02b130aff00ac2c2bfc02b030aff00abec2bfc02af30aff00abac2bfc02ae30aff00ab6c2bfc02ad30aff00ab2c2bfc02ac30aff00aacc2bfc02 j) else (field 0x260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0xe4cbd0c80b919743402e3e650d80b8d9843502e24c10cc0b872f43202e0e650d80b819743402dfcc10cc0b7d2e43102dee610d40b799743402dd4bd0c80b732e43102bbbee5fc0aecfb97f02 j)) else (if g < 25 then (field 0x260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0xffcb90c40befad43902fb6b50e40bebac43802fa4c10cc0be72f43202f8eb50e40be1ab43702f74c10cc0bdb2e43102f5eb10e00bd5ab43702f44bd0c80bcf2e43102e5e650d80b953043302 j) else (field 0x2700249022201fb01d401ad0186015f0138011100ea00c3009c0075004e00270000 0x85b7a8160509cc10cc0a12db21d814232f432028436a8740507cb90c40a0ddb21d81417304330282a5e86405046dd0f00a07daa1d0140b30433028125c8620501ed90ec0a02daa1d014012f43202 j)))))) else (if g < 39 then (if g < 32 then (if g < 29 then (if g < 27 then (field 0x2700249022201fb01d401ad0186015f0138011100ea00c3009c0075004e00270000 0x8d33086a0519e5d0d00a29bd617014517ac2e0289ef585c05135eb0b80a25bd617014477ac2e0288af585c0510deb0b80a20bd6170143f7ac2e0287af585c050d6f90300a19dea0581431be40c02 j) else (if g < 28 then (field 0x2700249022201fb01d401ad0186015f0138011100ea00c3009c0075004e00270000 0x9733286c052de610d40a50db21d8149fb543a029373086a052665d0d00a43d6a1c81485ac438029033286c051fe610d40a3dd6a1c81479ab437028eb3286c051ce5d0d00a37d621c0146dab43702 j) else (field 0x2700249022201fb01d401ad0186015f0138011100ea00c3009c0075004e00270000 0x9eb6c876053ced50e80a77d621c014edab437029a77c81805346f502c0a67f0a08014cddf40e029977c81805326f10280a63f0207814c5df40e029877a81605306f10280a5fdba1e014bdb643b02 j))) else (if g < 30 then (field 0x2700249022201fb01d401ad0186015f0138011100ea00c3009c0075004e00270000 0xa4b7c8180548ef502c0a8edf2060151bbc40a02a33de8240545fb90440a8adea0581513bc40a02a236e8780543ed90ec0a85d6a1c81509ac43802a076e87805406d50e80a7ed6a1c814fbab43702 j) else (if g < 31 then (field 0x2700249022201fb01d401ad0186015f0138011100ea00c3009c0075004e00270000 0xae7e0826055c7d10540ab7f9a0a0155bf441502ab3e682805507d10540a9fdf2060153dbd40b02a77ea82c054e7cd0500a9bdf20601535bc40a02a67e882a054c7cd0500a97dea058152dbc40a02 j) else (field 0x2700249022201fb01d401ad0186015f0138011100ea00c3009c0075004e00270000 0xc74fd7f6058d1fafec0b193f5fd8162c7ebfb02c48fd7f605889fafec0b0f3f5fd816127ebfb02c20fd7f605829fafec0b043f5fd816067ebfb02c08fd7f6057e9fafec0afb3f5fd815f47ebfb02 j)))) else (if g < 35 then (if g < 33 then (field 0x2700249022201fb01d401ad0186015f0138011100ea00c3009c0075004e00270000 0xcd4fd7f6059a1fafec0b333f5fd816647ebfb02cc4fd7f605981fafec0b2e3f5fd8165a7ebfb02c9cfd7f605931fafec0b253f5fd816447ebfb02c84fd7f605901fafec0b1f3f5fd8163c7ebfb02 j) else (if g < 34 then (field 0x2700249022201fb01d401ad0186015f0138011100ea00c3009c0075004e00270000 0xe15857f805c230aff00b83615fe01700c2bfc02df5857f805a59fafec0b4a3f5fd816907ebfb02d1cfd7f605a29fafec0b3e3f5fd816787ebfb02cecfd7f6059d1fafec0b383f5fd8166c7ebfb02 j) else (field 0x2700249022201fb01d401ad0186015f0138011100ea00c3009c0075004e00270000 0xeb1857f805d5b0aff00ba9615fe01750c2bfc02e81857f805cdb0aff00b96615fe0172ac2bfc02e51857f805c9b0aff00b92615fe0171ec2bfc02e39857f805c6b0aff00b88615fe0170ec2bfc02 j))) else (if g < 37 then (if g < 36 then (field 0x2700249022201fb01d401ad0186015f0138011100ea00c3009c0075004e00270000 0xf4d857f805e7b0aff00bce615fe0179ac2bfc02f31857f805e530aff00bc9615fe0178cc2bfc02f09857f805e030aff00bbc615fe01774c2bfc02edd857f805db30aff00bb4615fe0175ac2bfc02 j) else (field 0x3ae028a0262023a01fe01c2019b015f0138011100ea00c3009c0075004e00270000 0x29ca453640ebdec25dc4e6916a6a0d5b1cba0daa43a9a2ed3f560ab61e1968d2c3bf6ff43a3c2412800a3b2412800bfa3f5fdb0aff00ff8615fe1fafec0ff73f5fd817ec7ebfb615fe01fc0c2bfc02f7d857f805ef30aff00bdc615fe017b4c2bfc02f65857f805ebb0aff00bd6615fe017aac2bfc02 j)) else (if g < 38 then (field 0x18a017541606129611880eea0d9f0d230bd50a79096d077a04c901ae014900670000 0xf0c5a64c5f2621a8bf5b938ab89bf66bc5aa5dc962ceb0758d32a848453143299bf6ff5769fb9dda7109112d59e606acae93b132c563009d5bb16b095953aac88453143299aed3f5389da0e191852b9bf6ff442444b567932c56c25654eade3035646711f8cda65d2760c0bc121a72b754d1743c09c7484c3a21c0130e80a2b57e62380aa4547039672114c50ca66bb4fd19b292c149644b1923590070c8c295cd1e0da0d19084ab78c75415ecb2b16556028abf6ff5389da8e52a42a99261468ab2a5646e2af39d48b521d1950e0ca68173632b0b1858142a992194cdfb7fab05250da72915a603af7e356f139ac6c25dad453e2b236868c599fda951ea2a9595d46cac8f06d0e8ca8706501a321195838c2bfc255bc63aa08553243299bf6ff5769fac05154c28d2713b51ca543365258292ac59548294623e434588141e44666581e5ac1d8e557141ea976e5ab3cc0d595d2e9e836a90ea68fdbfd58292885d6606ace9e9d574b98ab8d3cf6d4034ef5646eac17295eb939eda8516a2a899514ab54a45a90e8ca8597ef42ba5a05ce8cac32194cdfb7fa21a1c1940d863c615fd591ba31d5057b29a194cd80a2a165fb0e8cac656183c32d1a58a7edfea916a740b9c23901a80d56e750706516065f1858143a9a0597ec3a32b195860f0cb469629fb7fa1b8cabce750ea286a0355d1baa55aa522d48746555a9de165fbd0ae968173a32b0cb0e5151a96078658383291a5878c2c02c156d0aa64865337edfeb014546286b791b18453a434e4503a6072cf88e02b0758c2ba5634449513282759354ac988453143299a1d4d1769faba55c922ca03c64a16aee1e1968d2c3a3c1b41a321095707edfea713b51ca54855324c28d28d4b180a2a43aa0923c03517eb661e5606a0c75415ec9eb82725b938ab49bb68bcdb35e2d4aed30758c68c9d9dda7522a52114c5769fa1c1948c2c028d4b180a2aae0e652b2607865a34b0e87534582ada759351e0da0d19084ab83f6ff5389da855324c28d2394a89b2a1c8dc8cac2a194cdfb7fa0bb8ad0c7576a807465435a46326468cac22194cdfb7fac0515522a505d3948a6c81d7bd84ad0bb4fd05 j) else (field 0x187d1798167414bd136f10a80f1b0d910bc70a3c096c086307000562041602b30000 0x190561a4a90d3903a00c0d9a574cd68f5a5c5adcae397536cc08e6670b9a4a21025be53adb3b248b2cbb4fd47ad2e2d6e548b53a05cf5c72ea6d9811cccea56680ec6a0e8a013c8da68969704bb8cda64869c81d00606cd3b45e5cb2e3b035650ea68bb4fd47ad2e2d6e571cba9b6604e276a3999d4acd02b8516b210b6d4e130d109c68d769fb2258e91ac923d69716b72a35a8cfae5a916a740b9eb8e5d4db30085e62f8900e9738c24fc3b1ca33d635c1432b8a0c4e346c2645da2f2ea976c1c0369d5ef4d2f6c0b00581ab23364c0369cae974d62ba4b05d148b09e836a90ea68bb4fd192a948d6491eb4b8b5b95c72ea6d981389da8e66722a809905906f3125f46d37cc833666526a28599953acc2a260f43299a3d69716b72a35a8cfae5a916a740b9eb8e5d4db3009f28786595ca451a58743a9a3f6ff53acc2b066358ae96836a949a8a1666551307a916a740b9ea35a8cfae5ae397536cc027d3922cb09e0d173210250f65b30a2db5384e3a4261d188e02aed3f644b1d2359247ad2e2d6e546b519f5cb522d4e8173d71cba9b66003a9d0b65a34b101d8e519eb1ab8a0d84c8baa5db606acae974d62ba5a0daa43a9a3f6ff5769fa9d66158331a8983d71cba9b66013a8aa55aa0b2fd68574546b519f5cb522d4e8173d71cba9b6600ab8301441e3240d1904be8dc2d5e612ae4fdbfd47ad2e2d6e571cba9b66003a9d06d1b4dc51a60165340b698d44078c903864616af50a57643299a1d4d1fb7fa8f5a5c5adcae397536cc09153e11b4998a34bc3783c649386270b57a4e6a1a6597d22a7c8de5e47ad28386441a3218b5b7852bac255c50aa648653343a9a3f6ff453250b5790740ba6e1bc180a49830d42a9901d7b81a32109571070c8c295d5fb7fa8f5a5c5adba3797842a1a756f132bed8cda64bc37a434e5389da855324329981d7b81a32109571070c8c295d5fb7fa8f5a5c5adb88d3948ad301d7bf1ab789ce5c1a32dab436d581a8a454a51b2b2879603a32a1c1940b32d23c1b41c3220d1908cac1c615fe14ae70956f18ea82bd96560a4ab165519b292713b51ca549851a6028aa154c90ca66fdbfd21 j))))) else (if g < 46 then (if g < 42 then (if g < 40 then (field 0x20631ed71e311d781ce91bf21a68194516fb159813a30f120ce009f0076c02860000 0x45d7fda055c5f20f4c0360cc854c712477a609116c48f89da45689ba3737b64bbba85d5ca2dfaff9ed38ab4c155d0133689d5057ad6a6d6ac64c3780da1426982119e404cda11d288e0289b5382ba8aa45a951ad468173f3eb97235920998a648b15a45e3035abfed065571352bb40f5c309400744fab89053447daa5dccb2e430758c68c6f82da34e2ad30557432bc3b1c82791b57120a958f305b46868a007b3b2e0975344b5b45e6d52ee659721839b2b16755dadf63369938ab4b055b13a0f41b54ad9405248d8c42b850c6ac155d5dadf6a9771344b5965c85c12eed179b19b4c1d11d09a609836e5606721180543ce8c04de5bb38ab64f86215c0e8a04d31f2de46c50ce0a55aa43ad1e8574b06b6cc256a4e2ad2c156d82aba8f53f5dadf6336990c95a8e53e013368e5450b17228d6a0391ba26d4ecfae5abd55971ce6bb5bec66d32192b51ca7ca45a9d02e72956ab42ba4ad60611b84490681a80e130e88707343a39d11c050aea2a8d9c84ea9718580912c681d4f232b0ca45a9d02e72956ab42ba41e0aa6026f2ed6fb19b4c8e53e013368c4c20021120ee07a0922b810232f40ce968234b8148061741b0420c4186a005a5e0dd430c203010ff932bec2241d8a0ea4006612f0de19407029ff86e34c1a5bd151d8808cd2b0330391bb0a57541e982bd72535a58856030b2a367b6a138ab4b055b8c2c001d4f11ea7e864ad4729f46561a40b16875a3c1adb2916a740b9c0b404838d7019002043370b57756b030099b4e34c38c34ac0cc12c8320f4c172b9685603cf6d428b5142c80b121ce0e46ead840d44204af63147a9fa192b51ca7d1958643ad1e0d6d948b53a05ce52ad56857495ac0c0266d1b842d840171aa0a1d454dad5b0130064c36a3603c06d0898bb509a601c8dd421b22bd8c56dcdead60656e75059015331401e0af890e983d8d538ab4b055b60aaec916511ea7e864ad4729f21d68f06b6ca45a9d02e72956ab42ba40266d24dc4c5da2536213aa587237507a60b95cb57ae4a1580f3db50a2d455133701d4f176b7d8cda643256a394f948b53a05ce52ad56857482c80b121d3922ca2b58195b9d41e0af582ada1d68f06b6c0266d1f8a2a040160d38aa11e098042d2f5046970174bc1083e0341c0b69682900c3280e053ff172114186ac3080c043fe8a8ec4046684da9d2859891ac9450752003301c8dd5c6a806e3495eb5a9b5ab1930de0368509a60ac0ce42300a8d52630b000753c43256c6561948b53a05ce0b202c4874c16809071b10d20445877648b28ad60656e750782bd60ab6875a3c1adb30137976b7d8cda64729f0099b4f3743a32aad4ef8cac32c336584b9195a5a4cc5003c64a16aee32e6a4eade63369960cd890d3903a00c0d9a574cd69c4ed47333a916a51eb4ba05cfc5adcabd55971cba9b6605da7ebf6ff50ea68865331f j) else (if g < 41 then (field 0xfb70f7a0f130eac0e300ca70b1c0a8b0a24078a06510581037b02c2019e00b90000 0x55057ad8a6d6bc0f4521191d808b48de8860aae82d5057ad8a6d6bf03b4485e8905b5780da14d6a82134c15ed0a0266d069c9786f05c0c03867c1a33d02c010369ca0f4c11eb4a855a1c5adbe056ad35aa0af6856026f2192b538ab5095700133689e8a05802259080369ca3d69716b72b8e8657b42b011790c95ab61004707e29152946a92a1e8460aaec8963646b223264613a728f5a503a00e2d6de063469ad50136a683d3042ad0a117ff02b5a0266d05de0d19e4c18740b0053125e06d391804ca397c4391b483d3047ad2a196890ab438b5b7c12d7e056ad35aa0c05e1d953fabd7355a76b9fda951f41ae5a0938ab509570912c6b09a0646b22a5639193230099b482982196890ab42845f1c12d7e056ad35a58a2d456022d0590151bd01121d2136a6b0557404cda1f016243a215d4512c8428d6a11eb4aa41185b30a67d72f16b7215c0575140da722590851ad423d6956cc299f5cbc5adcae35344ed008e5a4512d3a916a64640d8a248cf138e809fd6dcfea50e50f0588c250366bc4b055b60aae8cc2945a8a8ed395ac790590140e8022560d890e940c68c2663a134c1304888435cc4ed223737b28b7ebfe7b50f3e2e59f90ccfa9c55a60aae8099b43a00c0c68c0da7226d4e47307a916a51eb4aa1e7ad02e7e2d6e646b241731181adab48ed32470c063346e56e0768b2ab89a95da09 j) else (field 0x1a1019801540112a10ae0f4d0dac0d5b0c760a2c07b8067f051c03ce01c600a60000 0xf513313ead8e44e2ad2c156c3c15e0f0ac07961965b4df2de519677413db6492bc8bd5d55e87b6b61e908cf5adae45c271ae0bcd761e4baf93a4467a12e9e9d52f0deab8d30683e87186b3db50f85e712c1b28b51767492b60fe1287ba8984713b488dd3947ad2a156840e9e026d4fc5adbe056ad80aaab955457aa9a6ba6850240b76164e2ad2c156d82abaa45a9d02e82956ab42ba81669934961965b4df2de5196774139b64947c8bd5d55e87b6b61e908cf5adaf35d8792ebb91709c6b83a7a6d67a12e4e92d579ce9786d0e04183586715b4af85e712c1b23b4e7674e4b61011287d2398473bb4ea1d4542ad0a8d4b00e9e026d4fc0ad6b0155d72aacaee984e2ad2c156d82abaa45a9d02e82956ab42ba8166995bb0b0a0480cad2a3b4e716b728e4f85c67d01d8301b4502c0112c8401b4e56c2028e61150ea2a8d6a11eb4b9f5cbc5adcae3a5e44b1aa45a9d02e82956ab42ba8233aaaf3633db50854c7516a2a6091144c2389da446e9ca3da5b50bab945bf5ff4a81d3c138ab4c155d522d4e817414ab55a15d41492d2f98d8ada5ca2df8261146e9ca875151ec38a352c18ea82916a740ba0a55aad0aea01d3c02ea82bd73580c699fda951ea2ae56e536b6ea36121930e62b6951da72074010b202c0c692243a62791d472d228969d4ab558a249cf139684a1b68bccc1d631a31dadfa4e48b28916771cc501c8d906ea0ab48ed32470af5b14dad7a9181303b4485d3042b490590162439e1d8e6422d02956ab00461a1283d52ee6a576b2ab88c1d631a31d2b7a4134d2287678582adc6961d22cee0266d1eaa0b95cf6031a67f6a547a8aaf5ad4dad5a8d80864c3780da152ad5684a0d44b4f9e26fd52ee07df44269823b4e50c95a8e5a4422d062891b0045b965c803a00b0758e063403463807450a7156a16aee0266d118b48dcde5ff47a89a2d72cfcb7687193232958e614ae833d636134083c27938ab4c155d43b3c2459dc4325579ce1a80e5646e0707343a39d11c050aea2a916a740b9aaed5051a9626da390aa6a83e8d432d1609a3160ab718580852ba4656114ac72326460f0598099b466725e1bc170300e19f068cf40b0040da728f5a5472f8e2d6dd38ab50957042a9a8099b43ad5e036853589284d30432d1609a3064c8c0266d08 j))) else (if g < 44 then (if g < 43 then (field 0x19f8199416b7159612a512400fb70d040aa50a4507fe056004510285018b00bb0000 0xdc56865874739579cf1958505c94a45a95b881a89a1740b9ab5905576a82e56e44c5d8a36121930e62b695809fc0dd444769ca6015d32bf0074014cc9f40c69062c6c2791d60aaec9165136d42875a3c1ada21968b04b60914d9612b42ed59d62acc8e5f34e75511d789e4743b1d0b7ea657352a15aa54ab54875a3d0ae960d6d976ad2b0ea048b3bac156c3a324be63e516fd7fd14b96a81304186e04436190a1d450b202c48738391baad60656e75079a9d5eb5a3261b51b01a114d701b429c55a582adb0557522ceebb5698cac321968b04b64875a3c1adb2916a740b9ca55aad0ae92c3a8004cda49085b08023d6956dcfd8b5b905a728f5a547307e2d6e571aa0072e6602ec86e04b514dc1b0c7ceed3a875142c80aac8dd890e78757fa34b0ea45a9d02e72956ab42ba49b6a143ad1e0d6d90cb45825b251b018c986d5eb5b80da1013368fc5f4722d2ff54172b96af5c91930ee7b6a145a8a16405890e78763a15cd4a9a0a107b5128980507a609c55a582adb0557634b0ec256a522d4e817394ab55a15d24db50a1d68f06b6c865a2c12d92c3a8122cee0266d21aa0b95cb57ae4b0136064c3b9eda8516a2859a903618aac0cc0f075a7156960ab719586522d4e817394ab55a15d251300a0f4c11ed469b6a143ad1e0d6d90cb45825b248b3bac3a8004cda3bc1d1ce0e275c4701404cda0b98abce756e750707343c39f11c050aea2a8d4b15daa0b95b96034b0c987315b4ab055b60aaec6160234b0ea45a9d02e72956ab42ba4a260141e9821968b04b64875a3c1adb0099b4730c8320644b20aa352c4769c83950172cfc07401060282641616e6c8b6363601b2ab73a91cbe1031a04cc4f0782a938ab4b055b85abbaed5a54ab55a15d24db50a1d68f06b6c865a2c12d92c3a8122cee0266d2080206d39818d02397c41dd1c83d3047ad2a1568716b6f815ab852bac2d5dc04cda1b4c10ab428468ec0ad5c295d535d3e8669d4d050ab83990ed380f0ac0f05789e47d70d361669952ad568575175d289c55a582ada459dc04cda2d51546a58a2685602ababba5d48b53a05d052ad568575172d3cb869b0b34c8660f50ea2a3792d46b50b7119cfae5a916a740ba0a55aad0aea056956022d2bd6c536b5eb963246e56e0768982abac256b09 j) else (field 0x23c7227b20871e691b6315a9130d0dfe0d6d0d1c084c07bb04e00410019c01200000 0x6884b0eb2258e178dc2e354180c4f2b59c192b7b035661133c1c618582d72bd6b4190d980da119b5b084a16cc28b6e7e5611a8bc6e171aa0a564560313ea175a56b383256f606acc2267960b5caf5ad0643660368509a60846ba5dab58cdada0580206d39013368c6c85d0b92b59c128d0b02502423f8b83795b4988c46d0603670799d0d9a682e1255c460ad22f4d116a648b1809857fda0962cecb567f2ab89965c8d4aed6a977366bc4353fadb53366bc4bb5d0139d3b071d73fb521c81251ea28590162439e1dc450d861ab83315a196ab8d6513000701e8190da83d3018ea82956a946b50855a157b126857473eb95815ae8d2c4abf565828f6b95b96027f62b69466d6c9d6b80133692dc4e2276e9282294b47957b1a07c2f3d6e71eb6be5790f68487c4266d2156ca9fcf3ad8b6d4c72ae338d7144e74b9fda9ca51607204947a8a98d440b202838b722439ef35d8792eb8771174f45c1b0c3570663e1781eebbeab926d8d270701e85e0fcb590518ea82956a946b50af624513006857473eb951a58957eacdff6804cc32c147b41e982e56e4190dac04fe42afae2b6951da728e6b703a00c0dac122b4c865a2c6ade6096c216af4c25685dab38cdad804cda8d3f189acab98085d250a28d24c6732e09256c48eac2354d12330189f68bcbb25ded42eb65971d81ab21c618582d72bd6b4190d980da1426982117cf13b488f53d19b5b3095a10cb45825b048ad36356f004cda41e8a21045508e2c1d6168ebc4f0182fa5a1741f03e97069020168081940705201c587760e363151d9830d58b90882ca902791c136a72939f9701fcb70fd04a012d64960a34a2607d1783f8321b15788e986b5522d4e8173e50b31235925c6a8301ad11ba72af5ad47afa8c986f01b4284eb303a00c0dac136d42875a3432d124536706b69825b0612b42ed59d62acc9ceaa94accc9165216aef0957060aaea71568fa73268169320b2865a2c12d821d68f06b680f1925f31f28b7f80da10488210500f8250a8d80506be0d8080ad2e0420b80b4bc12804043fe05201814ffe0a34b0019709a0cc186a2023320c86d06ea226015d32bf0998a30320003c2aa043381d8e557359293ac55daa0b95b96034b0c987315b4a8ed39472f9a0f4c160ab6c155d84ab84415f234b0f0a57688abf01d00606d609b6a143ad1e0d6d10cb45825b048a6cb095a176aceb15664e75542d5dd38ab40266d3bbf81bce70e46e2b03315a19aa45a9d02e683f3e2380a1d8e60aea2ab7abd60ab71a58751a96289a1548b53a05cd576a82e56e715b4a3261c6034b23b4e40e803036b085abba715691cbe683d3060aaea6da850eb47835b4432d16096c1229b2c25685dab3ac559939d540266d23bf098d444cc5183867c1e3410a576432d16096c10eb47835b40ad04b6e7a5c7570c9ab5581a8af6ac0e0e6c470142ba8b18580912c68d159214aec9b6a1472f987838d60ab62811a5c355a0f4c10cb45825b043ad1e0d6d1229b2c256858ab32ed59d39d540266d1ed0026d4d919032db37b66bc2bfd5006c00b8181845383867c1e34102c010369c86ba901a1008f61c8cac1ac156e16aee0266d0e j)) else (if g < 45 then (field 0x193417fb15f4140210e60fed0ea10c8109e4080506ba05ae04f303e4037d01230000 0xb4a8ed39c5adb81d00535d8b036ba48b222c55a938abeba5624c115dff68328b808e6cb6036507e51247786a2f96e490ad22fd9af16a57698327e31358174942e09256c48ea235ec4ed26c977b68bca9822bca2e02b08bb50bac9a22dcb2e3ab88c2ffb41aa5db19d01a8be1849f8be4c15a45eb82495b9245ff681340aa99054511aee2769107a608dc7461324ab91b55825485627da2f2cb567981d93b35e1d4aec8099b4631a28f4798326016405181aac487445d24e259095b123adc92313b488dd3903b642b48bd5845c9922c4c115a956a946b50915a6bfed068574f3eb998d5bd912c7a0f4c173d8c856b44e363a3da5972ab1945bfcaae1ea175752bb3b25ddd9af08099b49b775b66f2d6425769e0261a20b305c0b0051ca74b9558912c7a8d6a33eb98199e816008321c00da729822b472f95ff68107a60915a642ad0e356ef02b59095724daaae516fc04cda212b96e4febb5d058ae767f6a547a8a16405890e686e3595a45eac22e52ad55ff68144c01a15d18c2c120f4c15fab2a34af42b5a2bd55f50baba95d9d9af08cdad804cda353fadb2bb3fb52bb4f051ea28590154ab55121cd5130068574630b041b8d657eacab48bd5845cc14b751a57ecd78752bb3a85d55caac2bd55d7fd897fda041e98215af184d7702c010369c8cdad91ed720266d20d109642244b1cb8ec257b61ad84985ed82ac6c051ad42898033eb94afd5960b5f0cdad93ad70c26bb41e980341ad0ad7902c010369ca3dae404cda2f9aac8dc56e228747383c39f11c050aea2a916a740b9b195858d2c4a8980146b519f5ca52ad56857444314350201640556e22874b962439a1e5fd18ea806e35a30b04a35a8cfae50099b4375f8982056b2461b8d657b11a8d6a33eb94a55aad0ae884c05890e78575143b88aa4475570662b432e34b12a260051ad467d7294ab55a15d10db53a05cf51ea2ae241c2cc100b989cb64503480d8180b304c908304a3420c19d130d12de4fe423f1081b2910ff0c4d605d250b66bd0784f2b88c15845c9a22dda2f2ea976f50bad965c795ace40b0040da737fda0013368ee8cb68f15c483a8969c4a342a35a8130d16789c2423f79f27891100ae0de205803b25de0e j) else (field 0x14e1131711b610bc0f590e610dfc0d560b600aa5062905af055d03400120003d0000 0x1d388e0289e4782ba8ab80ff522d4adb9fb40b9eb89091336daedb69320a89b5f1513242757ce48b2c915a6c6adea8d6a33eb98a55aad0ae98b4b8609dcacc75612f328f47b67492b70ff0b202ade47a243a22860e912c7a4569b1ab7aa55aad0ae9e276904602c487442ba8a25909522d4ae585f40ba12258f51ad467d7314ab55a15d30cda5235935d76c309b5d6e1fa9a0554c82a26d7c544c909d5f346f6b2e185572216a35a8cfae62956ab42ba6232e182772b31d547a3c16405890e989e47a48b2c915a6c6adea956ab42ba61940571180c59e754bb97fda0059e01660b5d66601b4e522b4d8d5bd5c885ae185422782eb3940da728e6d40b202ad64922439a2f0840dc692b187d2fda71857f18ea828d6a122b4cb9626cfae66356f573da2b05ae57ad6a716b136b5780da1188eaa3d1e569b3308d9d3ad6a915a6c6adea956ab42ba613e0a6114510822d1d7160eb44f0182fa5a1741f03e9706501c14807151d9830d58b90884d06e1a40805a020590162c3bb071b1890e989e47976da4250f55b87ea898411ba72b861504a0101d0056b24b051a51303e0bc1fa0633cabc47064362716b248b2d2959a48ad36356f546b519f5cc52ad568574e12adf23590942cb8c754172c4cb9ed157ad6a6d6af01b426fd288e0289b53c2ba8aa45a9d02e80355919b5b2716b160b5c090a2e92818ea80964196c4f0b95cbcf6d428a34838c300c86c47a3da608c95846aaf5ad4dad5e0368509a60846cfd92ef6a175b28b80ba562582b0a7157d80d940266d1aaccb0ec54e75f26c1bc1a33d091b8174942d9af60580206d3948b6723db3584d988e6cb4d116ab08b9304577fda042a9ab01b2938abeba56295ace6517032cb8fa85d61a8d8a18d54a9080e8a05c12eaed6f93ab798cda64e2afae958b68bca176dd358f78ada503 j)))) else (if g < 49 then (if g < 47 then (field 0x1a5415c313b8128410b80f960db50c520acb09d1084606930534047d020901cc0000 0x8c2305210827098d48546aa0b80609d2e0420b80b4bc168080640004a01010ffa0e35d0219b0a20d4146960032e0e8a006437a6816130bec053ff4c6a1c046681c1251958488abec2d5e21eaf70957119eb1a6b1d4391b4c25e256b17eca9fd6ddbf9fda951f75abdb0d62c82afd594eade2716ec0ea798cda6487752e5b7866d6cba6dd41e98215b5582da0c06ca013369c563611bd0d16456f237229d25b6a58a00ee2380a26ee70aea2a8dba172dbc9d5bc58b20abf56538b778cda619b5b2e9b7507a60856d560b68301b2921dd40266d19e44ddce15d45522d4e817355ddd206d3951b742e5b7974dba83d3042b6ab05b4180d940266d0fbc4c1d63d953fac573868c58b6d4ccfed4a8fb9c4e3472359018f71a75b8546dd0b96de5d36ea0f4c10adaac16d06036540b0040da720266d16d140b00644b1806d3918ea824569936c438d5bb4deacac17295eb9225906cf6d40cdad83b02aae3595b88aaf6c30f0e787073562c831a5898c2c12bf56538b778cda6487734470142ba8a2610419b5b2e9b7507a60856d560b68301b2804cda2f56538ae4b0622844cf033b955ddc6326e28160081b4e466d6cba6dd41e98215b5582da0c06ca88e028099b44700e630078d02c3ab216af2b06250602726e1b92fdc883d3042b6ab05b4180d9502c010369ca6d54c3839b185810133689e0758762abf565380e0336b65d36ea0f4c10adaac16d06036526d54c04cda19a085abc83a061370de0c04f4c18726350c1c33e0d19e852bac255c535aa09d6e141e98215b5582da0c06ca816008099b44ef86a038170301e1cf078d046962216af03388f181788ba1e03a39c1c1cd070cf83467a32b071857f852b9c255be2380b02c01013368af0068cf26015a12ade98d444df580c754136dc00e19f85abd4295d907a60856d560b68301b2a058020266d11ae9786f4cc518346793862909571078d042d5ea05802138b939ac69ad501a2c88c96424534702c010369ca4569b1ab769bd5958274b09769581961b0c457066ea29f1591b41d62958ae72bd7344da999fda919b5b2e9b7507a60856d560b68301b2804cda3d9e96ed052258e03a8aa21025be53a916a56dcfcbb617d02e7ae24244c3441660b8160081b4e51cdb8b66d952ad528d6a122b4da15d3cfae66356f648b2d2258f16 j) else (if g < 48 then (field 0x15a1120c111310580e4d0de60c590b5f09fc085e06ab05b104390411025a01b70000 0x1f0aa1185308a2d1de170efc5702033a5a1741e03e9706501c14807151d9830d58b10804d06a094020c2030943de0a34d141d546e9c89642416808074015b30ac1c6ba06340280ad5be244a966e46b230b57819eb1b0977353482ad8e40f1e183a27d38abcb0560912c7ca56693ab6982da32cf103b1c80e89f57120a688f93ab6982da3437686a976f2cb8eb05614e2af86559582daa716cf05b4686d3042ad0e05b4466d6c0266d09cf2309405c124adc9215c461b45e6d9af16a977183ac63462c18ea826815536be389da446e9c81dbdd3adeac16d0603655ff6810ea6caf5cd58ae72ed7433fb52335142cd32a45a95d76f68173c16a2a916a42cc15a05cf5c77b28980146b519f5ca52ad56857455fab2336b65d36ea0f4c10adaac06ca60b68271bd004cda273c02cd32baeef18f71ae9b7507a60856d560b68301b293adea8e53a01336866e10369cae5b791cbe6bb567513002956ab42ba2afd5919b5b2e9b7507a60856d560365305b4138de80266d11ac98d444bc3803867d36dc10a5764e77983467a0580206d39472f920f4c122b4c8f5a542ad0e356ef16b71815ac84ab90099b453826d55130620b8ee34cc510c9bb81a33d09572078d040b0040da728e5f241e9821568702b58915a6c6adda3d69716b710b579013368ad39472f901dbc537ab2b06f019b5b2e9b7507a60856d560b68301b2804cda197dd3314497ee4078d003467a058028e53a84ab942d5e537ab2b06f019b5b2e9b7507a60856d560b68301b2804cda25b0d62c0e05bb16c20ea55aa51ad46857473eb94afd594e37709868a44b1902c0119b5b2e9b7507a60856d560b68301b2944dda06d39432568099b4568934bee0f1a04bc3842d5e536aa20d19e84ab7845f74cc5125e1c01e3400d19e4daa8c2d5e612ae431ee34eb70a6f5655ed0ab0600816008cdad974dba83d3042b6ab05b4180d940266d15 j) else (field 0x1853173115ce142c11e510080ecf0c9d0997078d06bd051e043b036b030402340000 0x4096f94eb6cec47308287c2d4ab548f5a55db2168574f16b75245965cf7d2114d90de121d73f3fb52b8efe51ea2a3d69716b74915a6c6adea8d6a33eb98a55aad0ae9859c2976c84b9efa4229b21bc2446a5ae59f84d068b70ff1287bade4791ba72281d3130e881d82e2380aa4547912c7c916591eb4b8b5ba48ad36356f54ab55a15d314cc56e22aae3583c39e1c1cd88e0285751548e10a55aa58b20abdbc342ba31a5898c2c12bf56538b778cda648783a8d6a33edfe336b65d36ea0f4c144e00856d547b82b01b2804cda396131a860e0924cc5026b1d467ac60f635612f109e46c391b5b2a7f5c081ab58bd6ddbf9fda9603652716ed3ab78b96de5af762ed6fb19b4c8e53e17de49d63f5777a26f56560ba3a0daa527822c5c1866d6cba6dd41e98215b551ee0ac06ca0133687e5ab2375571ac1d1ce0e0e6c6160a2380aafd590aea2a71bd14ab54a45a957b7968574b40b9d195864eab3289c0066d6ca35a8cfb7fae9b7507a60856d547b82b01b2804cda377106a03849068271d20e8e70707344c3a311c050aea2a916a450c801e0ecd02e748d64244b1919583587820c75414ab54a260057b1268574630b04a35a857eace7dbfd07df4336b65d2dd2e56e538b709b5b703a9de2b69522a7ec06ca0133692ebec1ec055c920bc21463aa0af62412c82a7539946b50afd595b310264159340af9f6ff41f7d0cdad92fd8aba5ba5cadca716e136b6e8e53dc56d2a3bc0d80d9433be171e04a270051ad467dbfd74dba83d3042b6ab01b2804cda1598adc4555c6b07873c3839aaf6c38d2c4c616095fe0311c050af7f291be546b519f6ff5d36ea0f4c10adaac06ca513800099b4539a1beac8c2c0abbbd137ab2336b65d36ea0f4c10adaac06ca0133685ef44deacabda1560c00336b65d36ea0f4c10adaac06ca01336855594e37a2c17295eb92336b605daa84d306036521dbf582df6846f958ae767f6a547a8a0266d0ada51ba72ac8da03a00874ba206344259095b30aade4f4628c833d63612e40763932b47cae63d4cf7e2756d305b46af5cd5dae82c158244b1eb9efa60b7dac573b3fb52846f91b j))) else (if g < 51 then (if g < 50 then (field 0x79f067e050904e104b9049104690441041903f103c903a1037903510329018a0000 0x4b8be4c01ba82b72485691da6491766bc3a95d9caae1a6dc4d3ae2885f0ec4f8ce07c403ac03b1ca2791c19eb1ab8a0d76ba8c2645d06d52c158574ac5aa5db5c124ed17950ee1eb171648b8c275c5313e32254e91be24056911be24054f91be24054f51be24056cb03e20056c703e20056c303e20056bf03e20052b50be1c054dd0be1c056890be1c054e10be1c055a2791c19eb183a27d7050cbb5d448b1e6836a949e1a9a23e58adb2756d184c8782da3437686d17972cb8eba5624e2afb03c3052c04f23633d635c12eaed6fb19b4c1d8e44877dac158574ac5b45e561321a756d162b6cae241c16d1a1bb4354bb6c0f0c13 j) else (field 0xca10c790c3c0c140bec0bc40b9c0b740b4c0a40091e04b402aa028201f100670000 0x16a33ee520583d1be24b8f2503b9eb8f2502b96b8f2502b30b8f2502b1cb8f2502ab0b8f2502e3ebb72402d90ea33ab48ef52bb2bff23522d4e8174184ad685f0e57b8aac5c593ae2981f100d97264ec5599483009b136a7addc8863aa0c256b5cb192916a740ba085f0e4db89abdc543a586596d37cb814659dd04f6d924af22f5f557a5efada7b4233ceb6391709c6b82f35d8792ebe4e9119e84ba7a754bc382ae34d37cacb05ca0683e07186b3db5025837516a289e47c2cd32336b67baf1ae9b6b65490b60fd1287b09c455701fea2611522d4e817414ab55a15d418ea82e58cb13e32c17214db89a3dc5d0ae22af71503b8d245c611be2485f0e36e084b20c1be56516a2a916a572d3ca26110b34ce8174175e40a571b5c124ad891f68bcbb25de5d2b12c158538abe3355d47b8babdc550ae228df1248b8c627c64678fae5c740ab18d1c7184c66bff1e42f87275c5162e2c0f2c2f93106ea0adc9215a47699245d9af16a576b2ab88c1d631a3150c754136e269d71442f87627c6703e20b171657b8a89ede51307ae95894ae368df1205 j)) else (if g < 52 then (field 0x78a074d0725067f0392036a0342031a02b3028b024f021501db0174012200280000 0x31c8cfcd549e74076a949e7405c282ba8ab9ede5db92291cb546e58a272b5c792847829844144210b876c583b514c070c69685d0780fa5c1a40805a020250083080d161dd838d88b50860a34d141d513c8e09642174ba616548d06d509dcbe54e712872803b8d491cde44e4e917185c398aedc9171e4a8f71751b962d9cc892cd8cfcd40aca8cfcd40aba0cfcd40ab1aedc913ae28b17166139a02de2d97998149189f195b79801fea37c496de6007fe8df125b79801d4e5db92291cb571e4a2772f05e5cacca442f87301c9812b18d025584bb40dd41d451da64ec703e2085f0e4db89aedc913ae28b17160cb53a072a02 j) else (field 0x35302ed0286020d01d20181010700df0078005000280000 0x6d0b6f3046f892b7d1531e8c0b5050be1c9d7144db89839d10179562e2ca4f3a43b87ac1cf83ce860da88539b417d040fc713fa1293ce937e80091c5db92293ce970e62917185d39f8340304f9e815595839f305c8574e7e3373c05ba7a0f3b02ba3a0f3b02e72a4f3a02 j)))))))

private def C : Certificate where
  nroot := 1021
  bank i := let d := packedClauses i; clauseFrom 10 (d%256) (d >>> 8)
  fromVar := fromVar
  toVar := toVar
  rule i := unpackRule (rules i)
  hints i := let d := steps i; hintFrom 11 10 (d%256) (d >>> 8)

private theorem check0 : Checked (C.check 5) 0 32 := by_table _ _ _ (by rfl)

private theorem check32 : Checked (C.check 5) 32 64 := by_table _ _ _ (by rfl)

private theorem check64 : Checked (C.check 5) 64 96 := by_table _ _ _ (by rfl)

private theorem check96 : Checked (C.check 5) 96 128 := by_table _ _ _ (by rfl)

private theorem check128 : Checked (C.check 5) 128 160 := by_table _ _ _ (by rfl)

private theorem check160 : Checked (C.check 5) 160 192 := by_table _ _ _ (by rfl)

private theorem check192 : Checked (C.check 5) 192 224 := by_table _ _ _ (by rfl)

private theorem check224 : Checked (C.check 5) 224 256 := by_table _ _ _ (by rfl)

private theorem check256 : Checked (C.check 5) 256 288 := by_table _ _ _ (by rfl)

private theorem check288 : Checked (C.check 5) 288 320 := by_table _ _ _ (by rfl)

private theorem check320 : Checked (C.check 5) 320 352 := by_table _ _ _ (by rfl)

private theorem check352 : Checked (C.check 5) 352 384 := by_table _ _ _ (by rfl)

private theorem check384 : Checked (C.check 5) 384 416 := by_table _ _ _ (by rfl)

private theorem check416 : Checked (C.check 5) 416 448 := by_table _ _ _ (by rfl)

private theorem check448 : Checked (C.check 5) 448 480 := by_table _ _ _ (by rfl)

private theorem check480 : Checked (C.check 5) 480 512 := by_table _ _ _ (by rfl)

private theorem check512 : Checked (C.check 5) 512 544 := by_table _ _ _ (by rfl)

private theorem check544 : Checked (C.check 5) 544 576 := by_table _ _ _ (by rfl)

private theorem check576 : Checked (C.check 5) 576 608 := by_table _ _ _ (by rfl)

private theorem check608 : Checked (C.check 5) 608 640 := by_table _ _ _ (by rfl)

private theorem check640 : Checked (C.check 5) 640 672 := by_table _ _ _ (by rfl)

private theorem check672 : Checked (C.check 5) 672 704 := by_table _ _ _ (by rfl)

private theorem check704 : Checked (C.check 5) 704 736 := by_table _ _ _ (by rfl)

private theorem check736 : Checked (C.check 5) 736 768 := by_table _ _ _ (by rfl)

private theorem check768 : Checked (C.check 5) 768 800 := by_table _ _ _ (by rfl)

private theorem check800 : Checked (C.check 5) 800 832 := by_table _ _ _ (by rfl)

private theorem check832 : Checked (C.check 5) 832 864 := by_table _ _ _ (by rfl)

private theorem check864 : Checked (C.check 5) 864 896 := by_table _ _ _ (by rfl)

private theorem check896 : Checked (C.check 5) 896 928 := by_table _ _ _ (by rfl)

private theorem check928 : Checked (C.check 5) 928 960 := by_table _ _ _ (by rfl)

private theorem check960 : Checked (C.check 5) 960 992 := by_table _ _ _ (by rfl)

private theorem check992 : Checked (C.check 5) 992 1024 := by_table _ _ _ (by rfl)

private theorem check1024 : Checked (C.check 5) 1024 1056 := by_table _ _ _ (by rfl)

private theorem check1056 : Checked (C.check 5) 1056 1088 := by_table _ _ _ (by rfl)

private theorem check1088 : Checked (C.check 5) 1088 1120 := by_table _ _ _ (by rfl)

private theorem check1120 : Checked (C.check 5) 1120 1152 := by_table _ _ _ (by rfl)

private theorem check1152 : Checked (C.check 5) 1152 1184 := by_table _ _ _ (by rfl)

private theorem check1184 : Checked (C.check 5) 1184 1216 := by_table _ _ _ (by rfl)

private theorem check1216 : Checked (C.check 5) 1216 1248 := by_table _ _ _ (by rfl)

private theorem check1248 : Checked (C.check 5) 1248 1280 := by_table _ _ _ (by rfl)

private theorem check1280 : Checked (C.check 5) 1280 1312 := by_table _ _ _ (by rfl)

private theorem check1312 : Checked (C.check 5) 1312 1344 := by_table _ _ _ (by rfl)

private theorem check1344 : Checked (C.check 5) 1344 1376 := by_table _ _ _ (by rfl)

private theorem check1376 : Checked (C.check 5) 1376 1408 := by_table _ _ _ (by rfl)

private theorem check1408 : Checked (C.check 5) 1408 1440 := by_table _ _ _ (by rfl)

private theorem check1440 : Checked (C.check 5) 1440 1472 := by_table _ _ _ (by rfl)

private theorem check1472 : Checked (C.check 5) 1472 1504 := by_table _ _ _ (by rfl)

private theorem check1504 : Checked (C.check 5) 1504 1536 := by_table _ _ _ (by rfl)

private theorem check1536 : Checked (C.check 5) 1536 1568 := by_table _ _ _ (by rfl)

private theorem check1568 : Checked (C.check 5) 1568 1600 := by_table _ _ _ (by rfl)

private theorem check1600 : Checked (C.check 5) 1600 1632 := by_table _ _ _ (by rfl)

private theorem check1632 : Checked (C.check 5) 1632 1664 := by_table _ _ _ (by rfl)

private theorem check1664 : Checked (C.check 5) 1664 1696 := by_table _ _ _ (by rfl)

private theorem check1696 : Checked (C.check 5) 1696 1728 := by_table _ _ _ (by rfl)

private theorem check1728 : Checked (C.check 5) 1728 1760 := by_table _ _ _ (by rfl)

private theorem check1760 : Checked (C.check 5) 1760 1792 := by_table _ _ _ (by rfl)

private theorem check1792 : Checked (C.check 5) 1792 1824 := by_table _ _ _ (by rfl)

private theorem check1824 : Checked (C.check 5) 1824 1856 := by_table _ _ _ (by rfl)

private theorem check1856 : Checked (C.check 5) 1856 1864 := by_table _ _ _ (by rfl)

private theorem bound0x64 : Checked (C.check 5) 0 64 := by_halves check0 check32

private theorem bound64x128 : Checked (C.check 5) 64 128 := by_halves check64 check96

private theorem bound128x192 : Checked (C.check 5) 128 192 := by_halves check128 check160

private theorem bound192x256 : Checked (C.check 5) 192 256 := by_halves check192 check224

private theorem bound256x320 : Checked (C.check 5) 256 320 := by_halves check256 check288

private theorem bound320x384 : Checked (C.check 5) 320 384 := by_halves check320 check352

private theorem bound384x448 : Checked (C.check 5) 384 448 := by_halves check384 check416

private theorem bound448x512 : Checked (C.check 5) 448 512 := by_halves check448 check480

private theorem bound512x576 : Checked (C.check 5) 512 576 := by_halves check512 check544

private theorem bound576x640 : Checked (C.check 5) 576 640 := by_halves check576 check608

private theorem bound640x704 : Checked (C.check 5) 640 704 := by_halves check640 check672

private theorem bound704x768 : Checked (C.check 5) 704 768 := by_halves check704 check736

private theorem bound768x832 : Checked (C.check 5) 768 832 := by_halves check768 check800

private theorem bound832x896 : Checked (C.check 5) 832 896 := by_halves check832 check864

private theorem bound896x960 : Checked (C.check 5) 896 960 := by_halves check896 check928

private theorem bound960x1024 : Checked (C.check 5) 960 1024 := by_halves check960 check992

private theorem bound1024x1088 : Checked (C.check 5) 1024 1088 := by_halves check1024 check1056

private theorem bound1088x1152 : Checked (C.check 5) 1088 1152 := by_halves check1088 check1120

private theorem bound1152x1216 : Checked (C.check 5) 1152 1216 := by_halves check1152 check1184

private theorem bound1216x1280 : Checked (C.check 5) 1216 1280 := by_halves check1216 check1248

private theorem bound1280x1344 : Checked (C.check 5) 1280 1344 := by_halves check1280 check1312

private theorem bound1344x1408 : Checked (C.check 5) 1344 1408 := by_halves check1344 check1376

private theorem bound1408x1472 : Checked (C.check 5) 1408 1472 := by_halves check1408 check1440

private theorem bound1472x1536 : Checked (C.check 5) 1472 1536 := by_halves check1472 check1504

private theorem bound1536x1600 : Checked (C.check 5) 1536 1600 := by_halves check1536 check1568

private theorem bound1600x1664 : Checked (C.check 5) 1600 1664 := by_halves check1600 check1632

private theorem bound1664x1728 : Checked (C.check 5) 1664 1728 := by_halves check1664 check1696

private theorem bound1728x1792 : Checked (C.check 5) 1728 1792 := by_halves check1728 check1760

private theorem bound1792x1856 : Checked (C.check 5) 1792 1856 := by_halves check1792 check1824

private theorem bound0x128 : Checked (C.check 5) 0 128 := by_halves bound0x64 bound64x128

private theorem bound128x256 : Checked (C.check 5) 128 256 := by_halves bound128x192 bound192x256

private theorem bound256x384 : Checked (C.check 5) 256 384 := by_halves bound256x320 bound320x384

private theorem bound384x512 : Checked (C.check 5) 384 512 := by_halves bound384x448 bound448x512

private theorem bound512x640 : Checked (C.check 5) 512 640 := by_halves bound512x576 bound576x640

private theorem bound640x768 : Checked (C.check 5) 640 768 := by_halves bound640x704 bound704x768

private theorem bound768x896 : Checked (C.check 5) 768 896 := by_halves bound768x832 bound832x896

private theorem bound896x1024 : Checked (C.check 5) 896 1024 := by_halves bound896x960 bound960x1024

private theorem bound1024x1152 : Checked (C.check 5) 1024 1152 := by_halves bound1024x1088 bound1088x1152

private theorem bound1152x1280 : Checked (C.check 5) 1152 1280 := by_halves bound1152x1216 bound1216x1280

private theorem bound1280x1408 : Checked (C.check 5) 1280 1408 := by_halves bound1280x1344 bound1344x1408

private theorem bound1408x1536 : Checked (C.check 5) 1408 1536 := by_halves bound1408x1472 bound1472x1536

private theorem bound1536x1664 : Checked (C.check 5) 1536 1664 := by_halves bound1536x1600 bound1600x1664

private theorem bound1664x1792 : Checked (C.check 5) 1664 1792 := by_halves bound1664x1728 bound1728x1792

private theorem bound1792x1864 : Checked (C.check 5) 1792 1864 := by_halves bound1792x1856 check1856

private theorem bound0x256 : Checked (C.check 5) 0 256 := by_halves bound0x128 bound128x256

private theorem bound256x512 : Checked (C.check 5) 256 512 := by_halves bound256x384 bound384x512

private theorem bound512x768 : Checked (C.check 5) 512 768 := by_halves bound512x640 bound640x768

private theorem bound768x1024 : Checked (C.check 5) 768 1024 := by_halves bound768x896 bound896x1024

private theorem bound1024x1280 : Checked (C.check 5) 1024 1280 := by_halves bound1024x1152 bound1152x1280

private theorem bound1280x1536 : Checked (C.check 5) 1280 1536 := by_halves bound1280x1408 bound1408x1536

private theorem bound1536x1792 : Checked (C.check 5) 1536 1792 := by_halves bound1536x1664 bound1664x1792

private theorem bound0x512 : Checked (C.check 5) 0 512 := by_halves bound0x256 bound256x512

private theorem bound512x1024 : Checked (C.check 5) 512 1024 := by_halves bound512x768 bound768x1024

private theorem bound1024x1536 : Checked (C.check 5) 1024 1536 := by_halves bound1024x1280 bound1280x1536

private theorem bound1536x1864 : Checked (C.check 5) 1536 1864 := by_halves bound1536x1792 bound1792x1864

private theorem bound0x1024 : Checked (C.check 5) 0 1024 := by_halves bound0x512 bound512x1024

private theorem bound1024x1864 : Checked (C.check 5) 1024 1864 := by_halves bound1024x1536 bound1536x1864

private theorem bound0x1864 : Checked (C.check 5) 0 1864 := by_halves bound0x1024 bound1024x1864

theorem impossible {F : Family} (B : Bad F cX (cY 5)) (ep4 : 5=4 → cP ∈ F) (ep : 5=5 → cP ∈ F ∧ cQ ∈ F) : False :=
  rule_out 5 C 1863 bound0x1864 (by rfl) B ep4 ep

end KWCase5
open FiveAbstract

theorem solution (F : Finset (Finset (Fin 10)))
    (hcard : ∀ s ∈ F, s.card = 5)
    (hridge : ∀ s ∈ F, ∀ i ∈ s, ∃! t : Finset (Fin 10), t ∈ F ∧ t ≠ s ∧ s.erase i ⊆ t)
    (hlinks : ∀ s ∈ F, ∀ t ∈ F, ∃ (L : ℕ) (w : ℕ → Finset (Fin 10)),
      w 0 = s ∧ w L = t ∧ (∀ k ≤ L, w k ∈ F ∧ s ∩ t ⊆ w k) ∧
      ∀ k < L, (w k \ w (k+1)).card ≤ 1)
    (hx : ({0,1,2,3,4} : Finset (Fin 10)) ∈ F)
    (hy : ({5,6,7,8,9} : Finset (Fin 10)) ∈ F)
    (hp : ({1,2,3,4,5} : Finset (Fin 10)) ∈ F)
    (hq : ({1,5,7,8,9} : Finset (Fin 10)) ∈ F)
    : ∃ w : ℕ → Finset (Fin 10), w 0 = {0,1,2,3,4} ∧ w 5 = {5,6,7,8,9} ∧ (∀ k ≤ 5, w k ∈ F) ∧
      ∀ k < 5, (w k \ w (k+1)).card ≤ 1 := by
  classical
  have ex : cX = ({0,1,2,3,4} : Face) := by decide
  have ey : cY 5 = ({5,6,7,8,9} : Face) := by decide
  have ep : cP = ({1,2,3,4,5} : Face) := by decide
  change Walk F {0,1,2,3,4} 5 {5,6,7,8,9}
  rw [← ex,← ey]
  by_contra hn
  have B : Bad F cX (cY 5) := ⟨⟨hcard,hridge,hlinks⟩,ex ▸ hx,ey ▸ hy,hn⟩
  have eq : cQ = ({1,5,7,8,9} : Face) := by decide
  exact KWCase5.impossible B (by omega) (fun _ => ⟨ep ▸ hp,eq ▸ hq⟩)
