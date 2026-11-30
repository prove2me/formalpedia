-- Prove2me | solution 1 for KleeWalkup67.FiveStep.four_label_exchange
-- status  : ACCEPTED   (prove)
-- author  : @Igor Valuev
-- created : 2026-11-27T11:17:29.337823+00:00
-- url     : https://prove2.me/submissions/fd4bf07d-008a-4037-8af6-4566e2c52778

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
namespace KWCase4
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
  (if g < 15 then (if g < 7 then (if g < 3 then (if g < 1 then (field 0x5cb05a805850544050304c304850461043d041903f503b40393037203510330030f02d002910253021701f501d301930153011700f300cf00ab0088006500410000 0x4f1242b039a24856073c4c128480a80c0696270982405406035627098250900603689c26094240540d22478e2072a3881a07223881a071e3881a07c494248902380c06e8360681f4190340f20b81a07d06c0303c81a0181ec1c060160300206c8380d02c060040da0e0340c02c010360e0340c02c0603761a85607c86a1581ee1d0701a0540103561d0701b068010361d0701b0681503408fe3881c08fa3881c08f63881ff1ec7103fa3d8e207023880607c4801f87c1e80206 j) else (if g < 2 then (field 0x6f606b406730634061105ee05cb058a0549050804c904a50463042103df039d035c031d02fa02d702b40273023201f101af016d012b00e900a80069004600230000 0x24cac2a0a41f81a06fe56150521240d036cac2a0a42487e06c62586e07744b0dc0f18ba0c81e31905c128360601ae8c8310941b0300d2c641885c0d81806c8c8310b82506c0d5648832075654144480f80c0354954511203e0300d4655150480f80c0348954541443e0300df4aa2a0a22401806c95454144480f80d845f1740ee8921a81dd1241703be300b8240680b035d1805e120340581a48c02f0b81a02c0d4e52144470f40b035294c5111c3d02c0d4653148470f40b034794c521443d02c0deca6290a22381606b94c52144470f40d344b1240e789a1581cd12c2b03 j) else (field 0x60f05eb05c7058605630540051d04fa04b90479043a041603f203ce03aa03860362032002de029c027902560233021001ed01ac016b012a00ea00c6008400420000 0x5e8e21581dc8e21581f12f0ba2e0b60a81b389e1d81e71941d03ce3083a07844f0740f28cc3009c1d0380dd8cc320c0270380dd198641804e0e81ab4ab2540eb4ab2040eb4952040e9c952040eac810740e54810740eacac298942001c06952b0aa298800701a04ac2a8a62501c06ce318be078c5f1340f38be1c81e317c3903be1c836078c661784c0e01a06be330c4260700d034d19862178380681b9198621784c0681aa47f06c0eb4a8290921f81a06a92b0a42487e0681a94ac2a0921f81a06 j))) else (if g < 5 then (if g < 4 then (field 0x748070606c40682064005fe05bd059905750551052d04eb04c704a30461041f03dd039b035a031a02f602b40272023001ee01ad016d012b00e900a7006500240000 0xe3380de2d88e1201b84e2378b62384806df388e02d88e1201adce2380de23848068f388e0378b61201a49c4701bc5b11c0daa5e90207a65e902079e5e902079e5e87607026a1a4671781d036a9a26681e899a1c81ea9a0661743f0700da26a1985d0fc1c03669a8681743f0700d766a1a0660fc1c037f350d0330ba0e01b9350d0330ba1f81b44cb0dc0f4cd0328b81f03606d1348ca2e07c0d81b2cd2340b81f03606b9348d03287c0d81be9a4681945c06c0db9a4681945c0f80d9e661945b0f41a036699c6516c3d0680d96671985b0f41a035b99c661943d0680decce330ca2d83406bd2dc7103 j) else (field 0x64105ff05db05b70593056f054b050904e504c1049d04790455041303ef03cb03a70365032302e1029f025d021b01d901b50191016d0149010700c5008300410000 0x1ea7b1c46714c3003799c26681fb9e62f81f99c22f81f999a2f81f994a2f81f99ec70198520bc0dea799be07ea7994607ea798ba07e66f8ba07e6518ba07e67a1bc651442e03749c65e81f197a2781f192a2781f39d0711784a09c0d7a741cc7112827034a9d0731c45e09c0dca741c05d1242603709d072174490980d76741c8701242603499d0721c05d0980dce729be07ca6f89607ca5c89607be5c89607ca731bc5c12025036f9cc72170480940d72731c86f1202503489cc721bc5c0940d2ce6390de2e09006 j)) else (if g < 6 then (field 0x4d704b3048f046b0459044904390438041403f003cc03a80366032402e202be029a02760252022e020a01c801860162013e011a00f600d200ae006c004800240000 0x7e81a8901fe8068001fe8027f01cf603f803e403f93dce903f93dcad03f93dc6703f72b46703f93d8e8350ac1981bdcf83a0d42b06606d53e0f63a0ac1981be4f539c0fe4e71940fd4e71940fe4d31940fe4ab1940fd4ab1940fe4f4398d22a86406f53e0e6348aa1901be4f33940fe4f33440fe4f32a40fe4f318c0fcce518c0fcca918c0fccf8390d02a06206f538ccf03f538ca703f538c6103 j) else (field 0x49b04760451042c040703e203bd03980373034e0329030402df02ba02950270024b0226020101dc01b70192016d0148012300fe00d900b40090006c004800240000 0x49ca38180e4e2fb38072717598039294b0401c94a38100e4a2fb34072517596038a82e9301c4c4f6080e2626afc071312d7a0389892bb01c4c1d4c00e260da58071306528038982e9201c0c375700e060da5c070305d260380876b101c04395780e021bab407010d556038083a9801c041b4b00e020ca50070105d2403ff0ad4603ff0351403ff00d0203fd1c5b203fd0ad4403 j)))) else (if g < 11 then (if g < 9 then (if g < 8 then (field 0x4a0047b04560431040c03e703c2039d03780353032e030902e402bf029a02750250022b020601e101bc01970172014d0128010300de00b90094006f004a00250000 0xac8bacc01d5ccd9100eae65c80075717d9a03ab8bacb01d1c495e00e8a27b0407451357e03a2896bd01d14495d80e8a1dac407450e55e03a286ead01d14355580e6253c18073119da603988cad201cc4616780e5e52c14072f18da203978bece01cb4a98380e5a52c10072d18da003968becd01cac636880e562eb3007292a60e03949470201ca4636800e522eb2c07272960a03 j) else (field 0x4a0047b04560431040c03e703c2039d03780353032e030902e402bf029a02750250022b020601e101bc01970172014d0128010300de00b90094006f004a00250000 0xbf9cb3301dfce19800efe31b40077f17d9a03be8c6d101df45d6600ef672ccc077b37e5c03bd8c6d001dec5d6580ef22fb3807791759803bb9c33001ddcdf9700eee2fb3407771759603b18ced301d8c656900ec630b3c076118da203b08bece01d7cd19280ebe66c88075f18da003af8becd01d74636880eba2eb30075b3464a03ad9972001d6c636800eb62eb2c075917d9c03 j)) else (if g < 10 then (field 0x4a0047b04560431040c03e703c2039d03780353032e030902e402bf029a02750250022b020601e101bc01970172014d0128010300de00b90094006f004a00250000 0xd997b1601eccbb8a00f665cc4807b32de2003d992af801ecc937b00f6648bd007b323de403d9902e801ecc7f7300f663eb9007b31edc403d38c6d101e9c5f6700f4a7cd0007a518da203d28bacc01e8cf39e80f4279cf0079f3de7e03cf8bece01e7c5d6600f3a79cf4079b3ce7803cc9e73d01e5cf39e00f0674cd8078339e6a03c18cad201e0c616780f0231b44078117d9c03 j) else (field 0x4a0047b04560431040c03e703c2039d03780353032e030902e402bf029a02750250022b020601e101bc01970172014d0128010300de00b90094006f004a00250000 0xf2892bc01f94174980fa26aca007d134e4e03e899f2401f44ad8500fa255c2407d129e0c03e69ab2801f34d19280f9a66c8807cd2b61403e69530701f34a58200f9a1cac007cd06d2e03e49a72701f24d19280f9265c8007c92ae1203e49530701f24a38100f921bab807c90652a03e299f2401f14cd9100f8a65c8007c529e0c03e294b0401f14a38100f8a1aab007c505d2603 j))) else (if g < 13 then (if g < 12 then (field 0x4a4047e04580432040c03e703c2039d03780353032e030902e402bf029a02750250022b020601e101bc01970172014d0128010300de00b90094006f004a00250000 0x82cf39e80e093ce780381cf39e80e053ce7803f89d33601fc4e79a80fe271cc807f12b61403f89570901fc4a78300fda74cd807ed3966603f69c33001fb4ad8500fda54c1c07ed2960803f689ac001fb41b4b80fd273cd407e93966603f49bf2e01fa4ab8480fd254c1c07e928e0403f4896be01fa4194a80fca71cc807e53866003f29bf2e01f94a78300fca52c1007e528e0403 j) else (field 0x4c0049a0474044e0428040203dc03b60390036a0344031e02f802d202ac02860260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0x8a4cd9100e2913580038a4395800e2539e6a03894e59980e2537e5c03894d39380e253464a03894cb9000e2512d7c03894375700e2138e6403884e19800e2137e5c03884cd9100e2132e4003884495e00e210d55803854f9a000e153de7e03854a98400e152960a0384cf9a000e133d67c0384ca98400e1328e0603844f39e80e0f3ce7803834f79f80e0d3d67c03834a58280e0d28e0603 j)) else (if g < 14 then (field 0x4c0049a0474044e0428040203dc03b60390036a0344031e02f802d202ac02860260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0x994e19880e6537e5e0398cf39e80e613ce780397cf39e80e5d3ce7803944f9a000e513de7e03944d19300e51336460393cf9a000e4f3d67c0393cd19300e4f32e4203934f39e80e4b3ce7803924f79f80e493d67c03924cd9180e4932e420391cf39e80e453ce780390cf39e80e413ce78038b4e99b00e2d39e6a038b4e39900e2d34e4e038b4cf9200e2939666038a4e19800e293464a03 j) else (field 0x530050304d604a9047c044f042203f503c8039b036e0341031402e702ba028d0260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0xca308ba01826113c490641338ba2589209744b1243b04ba2589201825d0dc3503412f89e1d85609744f0ec2b04ba2687215825d0e41905c12e8560c82e09744f0740d04921c82e0682630ec1d00c12f8760e80609842b0340304a04f39e80e7f3ce7a039f4f39e80e793ce7a039b4f9a000e6d3de7e039b4e59a00e6d38662039acf9a000e6b3d67c039ace59a00e6b37e5e039a4f39e80e673ce7803994f79f80e653d67c03 j))))) else (if g < 23 then (if g < 19 then (if g < 17 then (if g < 16 then (field 0x5bc058e05600532050404d604a8047a044c041e03f003c2039403660338030a02dc02ae02800252022401f601c8019a016c013e011000e200b40087005a002d0000 0xb71ec710dc134c710ec3704d11c4390dc1334710e43504cb1c4370d41334710ac0304cb1c42b00c12b4ab2a47104ad29ca51c412b4a72940d04ab29ca31c412a4a528c7104a9254811c4128c952047104952047106c1254811c41904911f47106c12447d1c41704a923c7b1c412b4710741b04a91c41b06412947106c1704a31c41905c12ac710340304a91c40d00c129c710340304a51c40d00c128c710340304ce328c60682671845f0ac1338c22f8060994611740d04 j) else (field 0x5c0059205640536050804da04ac047e0450042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000 0xe939ce50ac13a4e33840d04e738cdf1c4139ce337c0d04e5384df1c41394bd2547104e12f4951c4137cbd2547104e12e4911c41394b723c7104e71c44f12c1394711344b04e11c44d124137c7112c4904e51c42b0341384710ac0d04df1c42b0341354d33440304d533ccd00c134ccf32c7104d333ccb00c1344cd32c7104cd2f4811c4132cbd2047104bd204710e412f4811c43704bd204710d412ec7f1c43704bb1fc710d41334b91f47104b91f4710d41344b71ec7104 j)) else (if g < 18 then (field 0x5c0059205640536050804da04ac047e0450042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000 0xf93d4f31f413e4f53cc4b04f93d4f306413cce537c7d04f3394df06413ccd32ac7d04d32ac7d18c134cab1f45d04b92447d18c12e4911f45d04f32e46317413cc9118c5d04f31f46317413cc9112c1904f31f43706413dcf53cc8f04f73d4f31ec13dcf53cc3504f338ccf2dc1384cf29c7b04cf29c7b17c13ccb723c7b04b723c7b17c13cce317c5d04f32dc5f17413cca717c5d04f323c5f17413cc7b17c5d04f32dc490d413cc8f1241704f31ec3505c13a4e73947104 j) else (field 0x5c0059205640536050804da04ac047e0450042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000 0xf52f49520413e48119c6504f52f46518413d4811946104f92544f07413dc9513c1d04f92043b07413e4f73ccbb04f93dcf324c13e4f73cc7f04f93dcf313413e4f73cc3904f93dcf306c13cce53847f04f3394e106c13cce9354bb04e9354bb18c13cce92b49304e92b49317c1354ad1fc5f04f32ec931fc12ec931fc5f04f33a46317c13ccbb18c5f04f32b46317c13cc9318c5f04f31fc6317c13ccbb1343904f324c4d06c13cc7f0e41b04f93d4f32e413e4f53cc9104 j))) else (if g < 21 then (if g < 20 then (field 0x4520437041c040b03f003d503ba03a9038e037d0362034a03340320030702ef02d902c502b502a6026e023601fe01c6018e0156011e00e600b8008a005c002e0000 0x34a31816945d02d180e867802cf8be059f1740b3a039b9e00b3203979e00ab5180b51402d0202e2d90156a2016a2405a0005fc03c007e4f73d4f31c417cce5384df20417ccbd254811c416f4952047118c16f4952047117c16f4952047117417cc7118c5f17417cc710ac0d00c17e4f73d48104f93a4e720413d4e738c8104f739cab25413e4bd2548104 j) else (field 0x32e031202f602e402c802b6029a027e02620246022a021801fc01e001c401b2019601840168014c0130011400f800e600ca00ae00920080006400520036001b0000 0x2653840a6537c0a6301986780297c065d9e00a513440a513340a4f3440a4f32c0a4d0192e7802924cd02924cb0291c06459e00a43019067802854a902854a50284ca90284ca302844060f9e00a0d2940a0d28c0a0b01826780281c06059e00b4e318169c5f02 j)) else (if g < 22 then (field 0x32102fd02d902b50291026d02490226020201de01bb01a90197018501730161014f013d012b0119010700f500e300d200c100b0009e00820066004a002e001c0000 0x1c66796e076e478f607c62f8ba076e2f8ba074e2f8ba071e2f8ba07ec5f1740edc490d40e3c4905c0fd86a0b81d02033f80cfa033380cc2032e80c96032280c82030780c12030280e8407360397019e4066d3940a6d3840a6b3940a6b37c0a690199e7802 j) else (field 0x47c04580434041003ec03c803a40380035c0338031402f002cc02a902850261023e021a01f601d201ae018a01660142011e00fa00d600b3008f006c004800240000 0xf93dc4d03f93dc3903f93dc1b03e53847f03e53841b03e9354bb03e92b49303bb24c7f03e918c5f03bb18c5f03ad18c5f039318c5f03fe318be07762687207262683607fc3906c0fe4f52e40fe4f52440fe4f51f40fe4f512c0fe4f50640f94df1f40f94df0640f4cab1f40ee4631740e44631740fe8c62e81c88960c81fd0dc1903f73d48f03f73d47b03f73d43503 j)))) else (if g < 27 then (if g < 25 then (if g < 24 then (field 0x5850543050b04bf0487046304530439041f03fb03af038b03660342031402f002cb02a702830255022701f901a301610150012200f400c60099006c004800240000 0x11f06148510f40b037a952400fc3e02d59523dc184a1003f03d4832400fc3e02e98fa3181e580e699605966601689966601e5806af1985d1701b03e88066501f44d13280f44cd3280f44cd00cca04cd00cd003e899a6801e69966801e69961b81e9996660040996019a06602549464a95409469415454124470fc3d0451832941243f0340db201f93dcf51c41394e137c8104bd254811c41388c62f8ba09c42b0340304f93dcbb03f93dc9303f93dc7f03 j) else (field 0x71f06e606a306600646062205f405d005ac0588055a05360508049e042a03f203ba036c0334031002e202b4027c022601f801ca017e012800e900bb008300550000 0x514811742b128168a408ba278562503514811742b0344a068118c0a04631700fd48118c5c04b92046303bb2046303b72045e03b72045d178138cb72040ef48118cb8048118c5d388de2d894240380d02a0463174e2378b625090120380d02e4c8118ce00e01784e2378b6120162d37c632e0b62509007f52f4813e094058118c5f03b72055817012e4815705c04bd2046317c3405f52f4813d8e8338ac25022dc8117034048118c5f0ac12dc5f380a22385c0581e0437569582f0ba2e03808ca5455150510f80d46408fc3e0252946550fc3d02c88c67a14409845f00d9e0e0360681808 j)) else (if g < 26 then (field 0x6e306c906a506810653062f05ed05bf05870559052a04e8049c046e040403b80380033e02ca02920264022c01fe01c601980160012800fa00d60094007a00380000 0x408bc054a4083607ca408bc07ca409482f02408bc0d01f29be4096c490180df2408bc0d027c9ea408bc0d02c08962f034097b2044b17012044b2e05e0a81a06f92044b2e05e0a81a07811745e06813944b378b82d892240480a80c0a811744b124b62480c07811745e1281a0581134d41985e0681be481398b81985e1304a1202a0682f94de2d84a0a816045d0ac4a0481174372d84a05810345e068137c81034b6248177c81034e404f52040d2d8aa05f539481034b60581064920681244810640e0419248900680c06a92040b94de2e0b61282a0693204a81781a05 j) else (field 0x58f0561052904e704af046d042203ea03b3038f03750365034b0327030302e902c502b5029b02770253022f020b01dd01c301810135010600ba00810049001a0000 0x7c9c0520bc09be259c0480980b4654148480fc0d037c9ee2e9482f02fc9ee2e9543d0bc0d945d00da41985e0e01fdc7b174cc29017e8ba551504802fc9227a01fc99a052603267c01498fe7c01d69267c01c98be05f2498be070203024901479026f01ca9024901ef9024901c09f04901c09f06f124096e4081409f0711bc5b1240d022e9f06f16c490900fe5204f82481394952045d378b62481fca7a9027c1240bc6409bc470900be53948f20412041b02 j))) else (if g < 29 then (if g < 28 then (field 0x649061b05ed05ca05a0056c052e04e60494043503e903c503980361033302f202a60263020d01de01ce01b4019001620134011a00f600dc00b8009e006600380000 0x1a27011c2f02729c04701809fce01780f4e02385e04d3808e1f85e05d380a22387e1781b4e02a0a22387e1781f4e02a0a22387e1784a08f6319c05111c320bc2503013a270144470fc3e0bc0fca069c007ec5d3805e04ca3181a2f0300bca069c06f027d034f82a8a82881aac0d380a22387e1781eba3e9f07a15051035581a70144470fc3e0bc11132aca91f8129406940c02a52880c03a52a0a20301294172a00c04f91780a940d2a00fe4e102f93849503f92440be4e1254de2e017e4e137c9004e73866a2e09005 j) else (field 0x6980689067006560632061805ea05b205760548050f04d7049f0447040f03cd0395033f02fd02b102970242021e01fb01cd01a901850157011f00e800ac00420000 0xbc03781602a21780bd4a21780f84df02de2887a1781378a21f07a178173d0de2a0a21781b840d5e8de04f89c22e8066f02d4944470f83d02fa9bc510f42f02cd5274246f150510f82f0470cd46f1704802f09cc721bc5c1200dc24a9c86f1700bc248cd5091bc541443e047a8fa6f1443d0bc0dea3e9bc511203d0bc0fc02f017d3e0f4378b82a0a224023dc8f1e80fd9c02f01f00f83d0bc0952478fc07c0470bc07c05411c2f0270150470f82f02fb380a22385e05ce02a08e1f05e06f718c032b0a8288902387c0302a8d282a08e1f80c06 j)) else (if g < 30 then (field 0x2ee02c002b202a5029602850276025c0238021f020601d8019601760149012f0116010600ec00db00ca00b900a80097008600750064005300420031002000100000 0x23cde2d84804d406e0374078803e806387a028e1f07a03fa72017d18c0a387c1e81604f900cac2988e0301b4030580f181a0182c09ca47017f2a00a8c068c1702d380e7c06fe037901bb80d8406be035901ab80cbc065a032701e101cd01 j) else (field 0x4000400030002000100000 0xce01a601b7018f01 j))))))

private def fromVar (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (if g < 5 then (if g < 2 then (if g < 1 then (Nat.shiftRight 0xaa835446a13505a81d443a11d04e817407a313149864c4a615306988cc2660b3039886c23609b02d80ec42e11704b815c06e01f (j*13) % 8192) else (Nat.shiftRight 0x9b02d80ec21e08f02780bc03e1c88d445a21d11988ac43622710b883c46322990cc89642b20d911c84e417207918a8a5432a255 (j*13) % 8192)) else (if g < 3 then (Nat.shiftRight 0x6e08f02780bc03e0e486a42d20e90cc85641b213905c81e431a14d06684b415a06d08e82740ba03d0c5852c19612b05581ac236 (j*13) % 8192) else (if g < 4 then (Nat.shiftRight 0x40f907c7a03b01b80bc03e03981ac0b603b033815c06e04f017807c0e506a82d40ea0cd05681b413a05d01e831c14e06704b815c (j*13) % 8192) else (Nat.shiftRight 0x8c9b64dca71536a9c34d9a6e33899b4ce166cb3839b1cd436d1b48db26d136c5b42db0ed076a1768ba45d92e89762ba15d86e837 (j*13) % 8192)))) else (if g < 8 then (if g < 6 then (Nat.shiftRight 0x69cc2e597307963cbc55d2b1956cab9562aad5586ab355c6b13569ac2d596b07563aa875a3a91d64ea2758ba85d61ea0f5e26e93 (j*13) % 8192) else (if g < 7 then (Nat.shiftRight 0x48f327913cc5e42f30f907d3919a8cb46ba31d1998cac6b631b1938d5c62e34f1878bc65d331996ccb9662b2d5986cb365c73139 (j*13) % 8192) else (Nat.shiftRight 0x8cd3669cb515a6ad43699b4e3a89d34ea174cba83d31e9e2ce968cb3659cad1566ab43599ace3689b34da16ccb683b31d943cd1e (j*13) % 8192))) else (if g < 9 then (Nat.shiftRight 0x78e3a72338d9c72e4571ab90dc66e38f2278d3c85e32f20f8c7c9c94d4a5a55d28e94cca5655b28d949caae5172a7943c9e34e9a (j*13) % 8192) else (if g < 10 then (Nat.shiftRight 0xbb85bc33e15f09cc4d625b15d88ec4ce25715b88dc49e2af1178a7c43e272935496a57523a933495a56d2369274aba45d29e90f4 (j*13) % 8192) else (Nat.shiftRight 0x2fa17b0 (j*13) % 8192)))))

private def toVar (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (if g < 104 then (if g < 52 then (if g < 26 then (if g < 13 then (if g < 6 then (if g < 3 then (if g < 1 then 0 else (if g < 2 then (Nat.shiftRight 0xe02a00030000000008000000000000000000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0xe42c00038000000010000000000000000000000000000000000000000000000000000 (j*9) % 512))) else (if g < 4 then (Nat.shiftRight 0x5b0011c4800000f43400058000000000000000000000000000000000000000000 (j*9) % 512) else (if g < 5 then (Nat.shiftRight 0xe82e00040000000018000000000000000000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x5c001204a00000f83600060000000000000000000000000000000000000000000 (j*9) % 512)))) else (if g < 9 then (if g < 7 then (Nat.shiftRight 0x5f0012c5000001043c00078000000000000000000000000000000000000000000 (j*9) % 512) else (if g < 8 then (Nat.shiftRight 0x6f000000065001445c00000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0xec3000048000000020000000000000000000000000000000000000000000000000000 (j*9) % 512))) else (if g < 11 then (if g < 10 then (Nat.shiftRight 0x5d001244c00000fc3800068000000000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x60001305200001083e00080000000000000000000000000000000000000000000 (j*9) % 512)) else (if g < 12 then (Nat.shiftRight 0x70000000066001485e00000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x62001385600001104200090000000000000000000000000000000000000000000 (j*9) % 512))))) else (if g < 19 then (if g < 16 then (if g < 14 then (Nat.shiftRight 0x72000000068001506200000000000000000000000000000000000000 (j*9) % 512) else (if g < 15 then (Nat.shiftRight 0x7500000006b0015c6800000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x79000000000000000000000000000000000000 (j*9) % 512))) else (if g < 17 then (Nat.shiftRight 0xf03200050000000028000000000000000000000000000000000000000000000000000 (j*9) % 512) else (if g < 18 then (Nat.shiftRight 0x5e001284e00001003a00070000000000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x610013454000010c4000088000000000000000000000000000000000000000000 (j*9) % 512)))) else (if g < 22 then (if g < 20 then (Nat.shiftRight 0x710000000670014c6000000000000000000000000000000000000000 (j*9) % 512) else (if g < 21 then (Nat.shiftRight 0x630013c5800001144400098000000000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x73000000069001546400000000000000000000000000000000000000 (j*9) % 512))) else (if g < 24 then (if g < 23 then (Nat.shiftRight 0x7600000006c001606a00000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x7a000000000000000000000000000000000000 (j*9) % 512)) else (if g < 25 then (Nat.shiftRight 0x64001405a000011846000a0000000000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x7400000006a001586600000000000000000000000000000000000000 (j*9) % 512)))))) else (if g < 39 then (if g < 32 then (if g < 29 then (if g < 27 then (Nat.shiftRight 0x7700000006d001646c00000000000000000000000000000000000000 (j*9) % 512) else (if g < 28 then (Nat.shiftRight 0x7b000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x7800000006e001686e00000000000000000000000000000000000000 (j*9) % 512))) else (if g < 30 then (Nat.shiftRight 0x7c000000000000000000000000000000000000 (j*9) % 512) else (if g < 31 then (Nat.shiftRight 0x7d000000000000000000000000000000000000 (j*9) % 512) else 0))) else (if g < 35 then (if g < 33 then (Nat.shiftRight 0x3f0000000000000000000000000000000000000000000000000000000000000000000000 (j*9) % 512) else 0) else 0)) else 0)) else (if g < 78 then (if g < 65 then (if g < 58 then 0 else (if g < 61 then 0 else (if g < 63 then 0 else (if g < 64 then 0 else (Nat.shiftRight 0x3f8000000000000000000000000000000000000000000000000000000000000000000000 (j*9) % 512))))) else (if g < 71 then (if g < 68 then (if g < 66 then (Nat.shiftRight 0x3654400448000000400000000000000000000000000000000000000000000000000000 (j*9) % 512) else (if g < 67 then (Nat.shiftRight 0x36d4800458000000410000000000000000000000000000000000000000000000000000 (j*9) % 512) else 0)) else (if g < 69 then (Nat.shiftRight 0x3754c00468000000420000000000000000000000000000000000000000000000000000 (j*9) % 512) else 0)) else (if g < 74 then (if g < 72 then 0 else (if g < 73 then (Nat.shiftRight 0x37d5000478000000430000000000000000000000000000000000000000000000000000 (j*9) % 512) else 0)) else 0))) else (if g < 91 then (if g < 84 then (if g < 81 then (if g < 79 then 0 else (if g < 80 then 0 else (Nat.shiftRight 0x3855400488000000440000000000000000000000000000000000000000000000000000 (j*9) % 512))) else 0) else 0) else (if g < 97 then 0 else (if g < 100 then (if g < 98 then (Nat.shiftRight 0x3694600450000000408000000000000000000000000000000000000000000000000000 (j*9) % 512) else (if g < 99 then (Nat.shiftRight 0x3714a00460000000418000000000000000000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x110003c97600003895600490000000000000000000000000000000000000000000 (j*9) % 512))) else (if g < 102 then (if g < 101 then (Nat.shiftRight 0x3794e00470000000428000000000000000000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x112003d17a00003915a004a0000000000000000000000000000000000000000000 (j*9) % 512)) else (if g < 103 then (Nat.shiftRight 0x117003e58400003a564004c8000000000000000000000000000000000000000000 (j*9) % 512) else 0))))))) else (if g < 156 then (if g < 130 then (if g < 117 then (if g < 110 then (if g < 107 then (if g < 105 then (Nat.shiftRight 0x3815200480000000438000000000000000000000000000000000000000000000000000 (j*9) % 512) else (if g < 106 then (Nat.shiftRight 0x114003d97e00003995e004b0000000000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x119003ed8800003ad68004d8000000000000000000000000000000000000000000 (j*9) % 512))) else (if g < 108 then 0 else (if g < 109 then (Nat.shiftRight 0x11c003f98e00003b96e004f0000000000000000000000000000000000000000000 (j*9) % 512) else 0))) else (if g < 113 then 0 else (if g < 115 then (if g < 114 then (Nat.shiftRight 0x116003e18200003a162004c0000000000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x11b003f58c00003b56c004e8000000000000000000000000000000000000000000 (j*9) % 512)) else (if g < 116 then 0 else (Nat.shiftRight 0x11e004019200003c17200500000000000000000000000000000000000000000000 (j*9) % 512))))) else (if g < 123 then (if g < 120 then 0 else (if g < 121 then (Nat.shiftRight 0x11f004059400003c57400508000000000000000000000000000000000000000000 (j*9) % 512) else 0)) else 0)) else (if g < 143 then (if g < 136 then (if g < 133 then (if g < 131 then 0 else (if g < 132 then (Nat.shiftRight 0x111003cd78000038d5800498000000000000000000000000000000000000000000 (j*9) % 512) else 0)) else (if g < 134 then (Nat.shiftRight 0x113003d57c00003955c004a8000000000000000000000000000000000000000000 (j*9) % 512) else (if g < 135 then (Nat.shiftRight 0x118003e98600003a966004d0000000000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x12e000000120004099600000000000000000000000000000000000000 (j*9) % 512)))) else (if g < 139 then (if g < 137 then 0 else (if g < 138 then (Nat.shiftRight 0x115003dd80000039d60004b8000000000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x11a003f18a00003b16a004e0000000000000000000000000000000000000000000 (j*9) % 512))) else (if g < 141 then (if g < 140 then (Nat.shiftRight 0x130000000122004119a00000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x11d003fd9000003bd70004f8000000000000000000000000000000000000000000 (j*9) % 512)) else (if g < 142 then (Nat.shiftRight 0x1330000001250041da000000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x1370000001290042da800000000000000000000000000000000000000 (j*9) % 512))))) else (if g < 149 then (if g < 146 then 0 else (if g < 147 then 0 else (if g < 148 then (Nat.shiftRight 0x132000000124004199e00000000000000000000000000000000000000 (j*9) % 512) else 0))) else (if g < 152 then (if g < 150 then (Nat.shiftRight 0x13500000012700425a400000000000000000000000000000000000000 (j*9) % 512) else (if g < 151 then (Nat.shiftRight 0x13900000012b00435ac00000000000000000000000000000000000000 (j*9) % 512) else 0)) else (if g < 154 then (if g < 153 then 0 else (Nat.shiftRight 0x13600000012800429a600000000000000000000000000000000000000 (j*9) % 512)) else (if g < 155 then (Nat.shiftRight 0x13a00000012c00439ae00000000000000000000000000000000000000 (j*9) % 512) else 0)))))) else (if g < 182 then (if g < 169 then (if g < 162 then (if g < 159 then (if g < 157 then (Nat.shiftRight 0x13b00000012d0043db000000000000000000000000000000000000000 (j*9) % 512) else 0) else 0) else (if g < 165 then 0 else (if g < 167 then 0 else (if g < 168 then (Nat.shiftRight 0x12f0000001210040d9800000000000000000000000000000000000000 (j*9) % 512) else 0)))) else (if g < 175 then (if g < 172 then (if g < 170 then 0 else (if g < 171 then 0 else (Nat.shiftRight 0x131000000123004159c00000000000000000000000000000000000000 (j*9) % 512))) else (if g < 173 then 0 else (if g < 174 then (Nat.shiftRight 0x13400000012600421a200000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x13800000012a00431aa00000000000000000000000000000000000000 (j*9) % 512)))) else (if g < 178 then (if g < 176 then (Nat.shiftRight 0x13c000000000000000000000000000000000000 (j*9) % 512) else 0) else 0))) else (if g < 195 then (if g < 188 then (if g < 185 then (if g < 183 then 0 else (if g < 184 then (Nat.shiftRight 0x13e000000000000000000000000000000000000 (j*9) % 512) else 0)) else (if g < 186 then 0 else (if g < 187 then 0 else (Nat.shiftRight 0x13f000000000000000000000000000000000000 (j*9) % 512)))) else (if g < 191 then (if g < 189 then 0 else (if g < 190 then (Nat.shiftRight 0x140000000000000000000000000000000000000 (j*9) % 512) else (Nat.shiftRight 0x141000000000000000000000000000000000000 (j*9) % 512))) else 0)) else (if g < 201 then 0 else (if g < 204 then 0 else (if g < 206 then 0 else (if g < 207 then 0 else (Nat.shiftRight 0x13d000000000000000000000000000000000000 (j*9) % 512)))))))))

private def rules (i : Nat) : Nat :=
  let g := i / 32
  let j := i % 32
  (if g < 10 then (if g < 5 then (if g < 2 then (if g < 1 then (field 0x3740350032c031a030902f902ea02c602a40284026502550231020d01e901c501a1018f017e016e015e013a0116010500f500e600c2009e007a0056003200100000 0xa391e43d89391e43d898e5f972f07af0ede2e87a0fa23a0f83b8ba0f83b8f41f077107cfc66998771c665987719663987714669986f11661d86f1099bf2cdf0ede0ddf8d4750f634d4750f6396af87af0ddf8d9360fa38d8b60fa38d8760fa34d8760fa32d8760fa2360f8378c3e7 j) else (field 0x2c902b902a9029c027802540231021f020e01fe01ef01cd01bb01a9019801880178016c01470123010000ee00dd00cd00bb00a9009800880078006d004800240000 0x1a74f26cf3379b12e4b588f12e4b58b627896710d8be3c5f2e5e59bd645d16713593c364f8f27cba78b67b37f38ae278c4788f23ac4f11e473885c5f9e2f8f2f3393c2e4fcf27c7a78767e6f9392e4798a394e43d89392e43d8 j)) else (if g < 3 then (field 0x35e033c031c030d02e902c602a30280026f025f0250022c020801e401c0019e017c016b015b014b0126010200de00ba009700860075006500550034002200110000 0x23c0f83d8bc0f83d887cf6631cc6b1cc6b18ce398ce319c6718e6338f58bd1abe337f32aca3a8b32aca368b328ea368a728ea368aca368ce23a8da338f593f1d3d1b3ecc5b15c636c5714e62cc5714d626c5714d62b8a6a99c76c5f2e2fa72f26afb24d93389cc9fb64f9727 j) else (if g < 4 then (field 0x297028502730262025202430238021501f201cf01ad019e017901580146013501240114010500f800d700c500b300a2009200830077006500530042003200230000 0x4cf0f0bc3f3e1e1f1e3d3f97e691e46d1ad23c8da33a4791b44e91e46b18d9f668da2e91b45d13589cd1fb68f9747d3c7a6cf357da1e85ac4d68f0da3e3d1f2f1e5b3dabcce8f0ba3f3d1f1f1e3b3e3c1f03e8 j) else (field 0x3360325030102df02be029d027c026b02470224020201e101c001ae018a01680146013501250116010500f400e400d500b0008f006e004e003c002b001b000c0000 0x3de0f3e0bc2e91b83e0b8c7c1785c63e0ba2e31f05c9718ef83f783e07c46f07c0f28bc1f03c63e07c1e31f03c8f1887c1ece2788f22788f23989e23a8e63d70f478f8e9fb70f978793c7a74fab86e0f88dc1f05cc6e0bc2e63e0bc2e621b87c7c3c5e3cba7b97 j)))) else (if g < 7 then (if g < 6 then (field 0x3550337031902fc02fa02f802f702f702d302b0028e026c025b024a023a021601f401d201b0018e016c015a01490125010100de00bc009b007a0069004500220000 0x1d83e004ee0f8013f07c009efd86e19c47b0dc3328ec370cc6370ccb318fd83edc1ecd1fec2f0ae23b0ae2b18bc2b8ac63b0ad2b18ec2b2ac62f0acab188ec1f5e0ff60f83711760f83691ec1f06ca3b07c1b18f8370d8c7c1b26c633e0f5e13c4e91bc2789ca2f09e2718 j) else (field 0x40003e003bf039f037e035e033d031d02fe02dc02bb029b027c025a0239021901fa01da01b9019a017801570137011800f600d500b500960078005a003c001e0000 0xf21cc039b88e601cf88e601cdc87300a7c87300a6e2398053e2398053cc3b00a6390ec0199c87600cdc87600cf90ec0198cc3b0066661d8033661d8033cc3b0066d43700a6661b8053cc3700a6350dc0199a86e00cda86e00cf50dc0198cc370066661b8033661b8033cc370067d07c019ec1f0067707c019f81f0027d07c009 j)) else (if g < 8 then (field 0x41803f803d703b70396037603570335031402f402d502b30292027202530231020f01ed01cb01aa0189016801470126010500e400c300a300820062004100210000 0xf11d4039ba0ea014fa0ea014dc47500a7c47500a7c87a014c721e8033390f4019b90f4019f21e80331a87a00ccd43d0066d43d0067a87a00cce519805398c66014d6319805338c66014dc93300e762998073714cc039d9266014dc93300a762998053714cc029d896601cf896601cec8b300a7c8b300a762598053e2598053721cc039 j) else (if g < 9 then (field 0x41a03f903d803b70396037503550334031402f302d302b20292027102510230021001ee01cc01aa0189016801470126010500e400c300a300820062004100210000 0x3709c8053784e4029d8a72014dc53900a7625c8073e25c8073b82e4029f82e4029d8972014f8972014dc47900e7c47900e6f03c8053f03c8053711e4029f11e4029cc63500a6b18d40299c63500a7629a8073714d4039da26a014dd13500a7629a8053714d4029d896a01cf896a01ced0b500a7d0b500a7625a8053e25a8053711d4039 j) else (field 0x41e03fc03db03bb039c037a03590339031a02f802d702b70298027702560234021301f301d201b1018f016e014e012d010c00eb00ca00a800860064004200210000 0x23c0f80199e07c00cde07c00cfc0f80198e83e0066741f0033741f0033e83e0066360f80199b07c00cdb07c00cf60f8019d8e6201cdc73100e7b0ac4039d8d6201cf8d6201cfc1b10127e0d88073b84e201cdc67100e7c67100e7e0b88093f05c4039f81e2024fc0f100e7388e4029ae23900a6b18e40299c63900a7629c8073714e4039 j))))) else (if g < 15 then (if g < 12 then (if g < 11 then (field 0x41e03ff03e003be039c037a03580336031402f202d102b0028e026d024c022b020a01e801c701a70185016401440124010400e200c100a1007f005e003e001f0000 0x3c8f4014f31e8029cd23600a6b48d80299d23600a7328d8029aca3600a6728d8029cd13600a7689b0053744d8029cc93600a7649b0053724d80299aa6c014ccd3600a6b42d8029da16c014fa16c014d645b0053b22d8029f22d8029b52d8029b32d80299d07600a6e83b0053e83b0053390ec014dc87600a7c87600a7a8ec014f31d8029 j) else (field 0x426040503e403c303a20380035e033c031a02f802d602b4029302720250022f020e01ed01cc01aa0189016901470126010600e600c600a400830063004100200000 0x3e0b90093f05c8039f81e4024fc0f200e7388e8029ae23a00a6788e8029cca3a00a6b28e80299ca3a00a7384e8029dc274014de13a00a7324e8029d9274014dc93a00a6729d0053334e8029ae0ba00a7705d0053f05d005359174014ec8ba00a7c8ba00a6e4ba00a6ccba00a6781e8029bc0f4014fc0f4014ce43d0053721e8029f21e8029 j)) else (if g < 13 then (field 0x41d03fc03db03ba0398037703570335031402f402d402b40292027102510230021001f101d201b0018e016d014c012a010800e700c700a600850063004100200000 0x1744f00299ca78014cd53c00a6b82f0029dc178014fc178014d685e0053b42f0029f42f0029b92f0029b52f00299e07c00a6f03e0053f03e0053741f0029f41f0029f23e0053d47c00a7b0cc8039dc33200e76599007372cc8039ec2b200e6f0ac8039d956401cf956401cfc1b20127e0d90073b84e401cde1390073729c8039f29c8039 j) else (if g < 14 then (field 0x428040703e703c603a5038403630341031f02fe02dd02bb0299027802580237021601f401d201b101910170014f012e010d00eb00c900a700850063004200210000 0xbc4f001cfc4f001cfc1780127e0bc0073f03e0049f81f001cf619a0073b866801ced33400e6e99a0073d856801cde15a0073b4ad0039f4ad0039f8368024fc1b400e7709d0039bc27400e6e93a0073e93a0073f05d0049f82e801cfc0f40127e07a00739c478014d711e00533c478014d691e00533a478014ee13c00a6f09e0053b44f0029 j) else (field 0x41803fa03da03b803960378035a0339031902f902d802ba029a027902580237021501f401d301b20191016f014d012c010b00e900c700a600860065004400220000 0xdec00c6ace480c6b3132031a8d4c80c6b732031aecc40c6ae3060635e3060635e28606353530831af4c20c6bc60a0c6a6a250635b181831ab8c0c18d4e2070635f0ec0049f86e0024fc2f00127e0f80093d867001cee19c0073b8ce0039bc67001cf615c00737857001cee2b800e7e2b800e7e0dc0093f06e0039dc27800e6f09e0039 j)))) else (if g < 17 then (if g < 16 then (field 0x3e803c803aa038c036e0350032f030f02f102d302b50297027902580238021701f701d601b701960178015a013c011e00fc00db00b900980078005a003c001e0000 0xb512834afa810d2be60434af9410d2be30434aba0161a57a0161a57dc00655f68019577a00655f5801957ce00655b283032af283032a99c1819559c181954cc8c0cab99181956c84c0cabec0432af9810cabe50432af8c10caab203432ad901a1954e40686557203432af203432aef800c6bdd0031adf400c6bbb0031a j) else (field 0x3eb03cd03af0391037303550334031302f302d202b10293027502570239021801f701d701b9019b017d015f01410120010000df00bf00a000800061004000210000 0x7bc00715de801c57d600715dd801c57ce00715b881838abc40c1c57c40c1c55e0860e2b70230715f5021c57cc08715f2821c57c608715b801c38abc00e1c57c00e1c56fc00695be801a57d600695bd801a57ce006957482834af482834a9ac141a55ac141a57582834ab542834aea8506957422834aea450695b412834a j)) else (if g < 18 then (field 0x40903e903c903a90389036903480327030702e602c602a60286026602450224020501e601c701a60185016401430122010000e100bf00a000810060003f001e0000 0x16da0161573a0161567a016156ca4161566a41615f0818b0ad8c0c58578c0c5856c40e2c2bc40e2c2af1412c2ae9412c2ad9412c2be0059615f001cb0af5c00e15db801c2baf003857c20c1c2af1030e157181870af801c3855c40e1c2a7860470af8c08e15393023857a60470aecc08e15f003470af80163857c0071c2bee0038a j) else (if g < 19 then (field 0x427040503e303c1039f037d035b0339031802f702d602b50294027302520231021001ef01ce01ad018c016b014a0128010700e500c400a300820061004000200000 0x5e00746151b30318547860c6151b18318576005c615b801718576003c6153cb0130a9d5809854dac04c2a7360261535b0130a99d809854d8c84c2a66642615f083130ad8c189857c20a4c2ae30526157181930af801c9855c40e4c2b3830530a9e18298566460a6153a30530a9b1829857c00d4c2be005a615f001d30abcd00b0abad00b0a j) else (field 0x1af01ac018e016c014b012a010900e900cb00aa00880066004400220000 0x6fbc00c2a3672030af841c1856c60e0c2ae3070615e3070615f3821857c00f0c2a3670230a8d9888c2a3632230adc08a8c2bb003a30a j))))))

private def steps (i : Nat) : Nat :=
  let g := i / 16
  let j := i % 16
  (if g < 11 then (if g < 5 then (if g < 2 then (if g < 1 then (field 0x298025f023a021501f001b7019201590134011000ec00c800a40080005c00380000 0x974f85e1e65d01cb4f32e80a56cf4f2052a66a770294cf85e1e65d01ca0f32e80a4f3e1787997407263ccba02c43fe6e02c33fe6e02c23fe6e02c13f4bb02c03f4bb02bf3f4bb02be3f4bb02bd004b93f4bb03 j) else (field 0x28c02670242021d01f801bf019a01750150011700f200b90094006f004a00250000 0xc5c25448162a0ca140b0f0951205868228302c2cf85e1e65d01e10f32e80b030650a05808228302bfcf85e1e65d01df8f32e80afb3e17879974077c3ccba0299b493e814c99e9e40a60d24fa052f66a7702 j)) else (if g < 3 then (field 0x2b4027b0256021d01f801d301ae01890164012b010600e100bc0083005e00250000 0xdecf85e1e65d01ef0f32e80b773e1787997407ba3ccba02dbc9d4a816da48a440b672752a05b29128f02d8cf85e1e65d01ec0f32e80b5b2452205ac9128f02d5cf85e1e65d01ea8f32e80b533e1787997407a83ccba02 j) else (if g < 4 then (field 0x27f02590233020d01e701c1019b0175013c011700f200cd00a8006f004a00250000 0x51d3d54c05444f553015093d54c05414f553014f93d54c053c4f553014ed3d54c05cc9f0bc3ccba03e4cd5508172264a740b8b3554205c49829b02e1cf85e1e65d01f08f32e80b7f3253a05be9829b02 j) else (field 0x2990273024d0227020101db01b5018f0169013000f700be00980072004c00260000 0x1141e65d0144e7997405131e65d0144a7997405121e65d014467997405111e65d014427997405cf9f0bc3ccba03e74f85e1e65d01f367c2f0f32e80ea09eaa602a727aa980a9a9eaa602a527aa980a909eaa602 j)))) else (if g < 8 then (if g < 6 then (field 0x260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0x8fcf32e80a3e3ccba028f4f32e80a3c3ccba028ecf32e80a3a3ccba028d4f32e80a343ccba028ccf32e80a323ccba028c4f32e80a303ccba028bcf32e80a2e3ccba028b4f32e80a2a3ccba02 j) else (if g < 7 then (field 0x260023a021401ee01c801a2017c01560130010a00e400be00980072004c00260000 0x94cf32e80a523ccba02944f32e80a503ccba02938f32e80a4b3ccba02924f32e80a483ccba0291cf32e80a463ccba02914f32e80a443ccba0290cf32e80a423ccba02904f32e80a403ccba02 j) else (field 0x95c0781061b0456032d01a2017c01560130010a00e400be00980072004c00260000 0xba164e25e406a31e43f8001a8c65f27e4126e6841917348e92b8ac1fb2852c3e268e328a3f26ae529a5c279113205d27b1332e38cdad9dd12155a310599e319a63486c648706520337ab07eab8818f89a38ca28fc9ab94a69709e444c81749ec4ccbb67744855689441d1381b10403000a85d8ae5e0827c9f14ee16a347e4d5ca52c804d9ce54c944e9ee5c60ea18a67d07c4d1c6508719b5b3ba206aaa10ab05fe04a82a40800074e0024de8a1a28118c0c864492723f26af52d0e529438cdad9dd1035541f4095054810001d0380e9c0049bc187a514345023187c4d1c65087e4d5ca528904e1e6580924e5ea5a0719b5b3ba206aa852721c66d029b0f32e80a6b3ccba029a8f32e80a663ccba02994f32e80a583ccba0295cf32e80a563ccba02954f32e80a543ccba02 j))) else (if g < 9 then (field 0x189c174f158613e513bf138511570f070dcc0c520ad9089d06d6055c03e301de0000 0xa03a278362081a0a950a214ca1920f6b8a9a1249cbd4b49289d3dcb895cfc0e336c1555b67744215608de1f14ecad10495054a650c907b5c54d07b0000e9c0049bc1c7ad14345023192a39216a34924e5ea5a4944e9ee5c5b3ba0719b60aaae10ab05ed66f926f4a727b3684886127a9e5647252294552962f58a0d290961cce4a6b2f56079974665f4d9dd13f566d24fb08559035542b7c99b7c015de6941438cda07021762e8fe0017c9f9049bc5cd1ba4ad99e318593886cfda8c7986e349a976809761a57bab881c95490f89a38ca28fc9ab94a69709e444c81749ec4ccb8e336b6774485568e506a31872388562e9a0ad9acae97d043a29b902000097b1789f1009b070364a54cc54d039cab2c085495490f89a38ca28fc9ab94a69709e444c81749ec4ccb8e336b677449957c85568f760ec0733c632f45d0d8c90e8cb0b1f94066f560fd1f134719452e13c889901c66d6cee890aad10838d31a8d51c4383283a32d019bd5c411604287e4d5ca538804d9ce558ba4f626660bc4fa2a680cebcdb3ba24cabc4ffa1c8e21b8d46b2ba6a2b92852f295323f26ae529c4026ce72ac5d27b133305e27d15340675e638cdad9dd12655e2761d8ea1a8c8158ba6a2b8682b65f412e8a6e40800025e45c2783e2692552711322e328c6b0e92852e3f26ae529c4026ce72ac5d27b133305e27d1534038cdad9dd12355d2655e3bd83b01ccf190bd17438328363242c7e9019bd5c410ba4f626660bc4fa2a6803a1cd583f87c4d1c6518b84f222644719b5b3ba246aba4cabc5e0d3547033c640e8cb0d8c94066f560fe581091f1347194620136739552e13c889912f13e8a99f332ef6cee891aae13fe0723806a321acae9a0adc9549ca54c0f89a38ca31009b39caa9709e444c89789f454cf999778e336b677448d5709fe42b17403000be4fc824de2e691d2570d31a438bb8ba4f47e4d650a5a2665dca5347c4d1c6518804d9ce554b84f222644bc4fa2a67c719b5b3ba242ab646ab86a062f45d204000b2710126f518f3408ca1f1347194620136739552e13c889912f13e8a99f571031f9357294d2e93d899971c66d6cee890aad91aae18 j) else (if g < 10 then (field 0x142d132b12de11790ec10d860c0d09800858072f06e204f10417037b027a022d0000 0x18506d0297a2e9718617585859838bd721796b2b4802bc830e336b3d3cb493e86e3835c22214f1b3ba0133328368698d07a9261c32a7033512a7a526064000c3f00a695e8e8a6f3f566665f4799752f560d9dd038cda25a889ce0248fa0682a7234a482713353cf32c66f926496027b6124b4d116a7e526064000c3f00a711387c13abc2224a5a8575aa755ae680ca5c6102f5c8675e0695e8e8a6e3e00838cdad9dd12f56079974665f4ce55047644f2386127c1d134e8698e4694ac564a85626c71a66702146220e609d14de2d4fe7eacdb3ba0435c7a92724ab670324678c510a783e008526064000c3f00a675e0695e8e8a6f3f56679974665f52f560d9dd038cda27306439074570341b1990e1890d141d958cf50ec08128f60d8f2130f70e305516712f85f2e85e01001571025f11769a7f560fc569005e1116827b0e8491384b1a04c2f2d617ae41c66d672a867a7968aa921a01842b38c7c3d4931298f0d98e381928853c569005e9153ccba332fa97ab06cee867a790fc74429e06a0496e2e85938a8c79878ff1a633008008fc029a57a3a29bb67740e3369997d07ce5ea598910bdb3ba01274f72e24982a54864074e00d3d28a1a00b84c53604562b2542b049272482704b3e50a5150750cf52d0f32c0931b6e8a6e3e008d9dd10855838cdb0355433751289d154fa3dcb8254719209c3ccb0367740e336c1555c0d5505c99c0b58bd633d29c9e65d1997d4bd5836774047402b01c0d0303c3301e32164435323b8183152636836325583f1019bd9caa036c45384af2a70d9dd00961795382944123c15070c7039e74066f00c001f2fd2593b7c9772b9f82ac3306afc2513a249397b9717a9694b8ea29097839828518882aab6cee81c66d842ac9fab33ccba1c j) else (field 0x1d881b8518e11679135c130e116c0f670d3b0b7308a9076c05cd041903b802030000 0x901c8100d81a2f8541e1ea0f1a6313c0b221c991de328700c1a00d1a289ce00200232638931b2951c2d34fc1c1e6ae2021b1e4ac1f6251ecbc220cc54e38cda35a089ce00b854068363121a283b0b19ea1d810251ec1b1e4d04f4bc220ac1f6931b22ee36271f0261ee1d1e81c1e6a2ce2158ba5f6285d6325e6305c62e3061ac023abe22eb0210ae20402002cc54e38cdad155245f2c224827836251ec739060741f36544bc2246f926496027b634526064000c3f00a7314a261eebe22e271f0a2ce2158ba5f6285d6325e6305c62e3061ac023a38cdb2f56079974665f4d15523f0e58cf5194390ec7506b043415b2b159929ae85188293032a8a44b0e669a7f130f75f1173506b0e0f3571021f805358720e8f4516710ac5d2fb142eb192e3171830d58108200062f31833af034af4745379fab3332fa6cee81c66d68aa96927d3ccba28c2c5eb1d5e419a49f4124f3a48a3546f253111399e0e99d389a18a53e2000633af034af474537398a55890c6092198ab16cee86927d3ccba332fa1c66d159c3ccb091e3e14a4c8955c1f16006b841ea498bd8b1c98a9c4c99c0c94429e14981900030fc0299d781a57a3a29bb6774415559e65d1997d4c558cbd580e3368d4c94cb09f0d7bca9c492ad91e3e19e31094c786cc72f48a2b47f8f80219d781a57a3a29b9c0c91c4c9c429e1c98a9e65d41555d015a367741997d3353bcc558cbd580e3368e7f8ba49ab2c71ece006a314caca1a15f8f80214981900030fc0299d781a57a3a29b9c0c94429e3353b9e65d1997d4fd59cbd58367740e3368bd80b84e248fe542b0482710750ef32c2529327c3827153f32b4a71e262e9267061e496027b61c5c0c04b4d21d40e1b40b16a7e3e008526064000c3f00a675e0695e8e8a6e7d14c3061ad9dd1055567997540568665f438cda49737b53a3847a24c152413803a707995f450d4127125e1105e91498ab16cee81c66d66a77662a710b43388e0e81a30854271ac0c1a00e1a489ce00682a4a622480f67162002002971d0c023a3061a931b20d07438cdacc54ed15522b6a7b9323388e5687e532e0272de0e2dcf6a744000c675e0695e8e8a6e55148981d8c12423061a7997505556d9dd0d24fa665f438cda2d387996423c7e98ab16cee8059d3dcb99260a9c23e81d38095092286a896419d0d31c8d29209c4d9514cd4f3ccb19cc52af88bb67744c5588e336cbd58345549e65d0b5b19cb30744d3a9a72b95a9b9ca8598c3dc9f18a5d194aa3a1a6391a52b1592a1589b1c6999c08518883982745373407735078358798b53fa02b49fab36cee81a j))))) else (if g < 16 then (if g < 13 then (if g < 12 then (field 0x1a1c19bb199517b815131373116f0f060e070c030a3908490644055703cb01c60000 0x9e97390c4ccdb67744d15902e3ea2ce205b593d5c3e4a334c6639b210b2712e93d518f3899951f80534af4745371931c2ab22380955710157905a0ab53ccba332fa6cee866a77662a71c66d18ed06e1c06a150cc778c4772626983a068986a8946a0306834d3f3413d2f88b2f08824c6c8ba499c1949ed939581a227381240b8080094981900030fc028c98e1718b835929299015591331539e65d1997d0e336914917a2e9d2461c63e9789f09c6b1c573454d13008f9cb941749e8946a05907c4ccd2f0891200b227380e336b67744d1594bd580ac797c9f8a06b9d5319c90e45cd3308921ce419f2519a57a3a29b8c98e155911240b92c0c4d9510986aaf88c227381749ec4ccd367741e65d4bd580e3369997d0d69ce9c262d4fcbd1d43c9641d134d6574ae568f89926e72e526e616634f928ce6c98d4570d056ca8562506d24a6ba0e608d2bd1d14dc64c70aac8896061b3ba282ad4f32ea7eacc719b4ccbe87ee9789f1749e97d8705908c54d144ccd9f45492c0c0e336b67744d1591e65d06c99c1648bc709ca51a52689f4c49ecc422738426ac81b91956179259214981900030fc029a57a3a29b8c98e155911e65d1997d33153d055acfd59b67740e3368d5967a9267c9462f1ca732d8702d695e08f4a725606a526064000c3f00a695e8e8a6e326385564479974665f4cd4ef345652f560d9dd038cda2fba2e92693abc702c67b3100b81cf2a7109ab20f0a24782a5585ee8a6e02002526064000c3f00a556444b3e0cd4ee79974665f52f5613f566d9dd038cda33387996123c152944103a70071eb450d1064332b95a2b1592513a24939259f385a8d8528b7b9717a9694a8e47453729303200061f8056cee882aab1c66d842ac1a9fc5cd317a2e9ce421789f1249ccd951c54d13d4b6367740e336cd159065b9f2519ee4c95a1f9ccba1c4b994cb83da9d1000319d781a57a3a29b8c98e1e65d4d1594c558c1555b67741997d0e3368a754190e0170a86643862435633d43b020604703a75d7f3e04d06c50c780ec740400464c71a09e9a69f8383cd5c404363c9583ec4a3d9784419caa198a9c719b46aa18107061d657cf4064380e40819923189220f1d860cf9010011931c6827a69a7e0e0f3571010d8f2560fb128f65e110672a8662a71c66d17 j) else (field 0x22c321761ffd1d1c1b2e18c5154613a4123e10740d6d0a4f095006480307022d0000 0x540e9c0904e114349e65852e3a4a5cf0944e8924e5ee5d1ea5b0967c41bcec719b5b3ba20aaae68ac846b50b3185687a7b9324000c675e0695e8e8a6e55644715b60de764a274f72e94056879974d9dd134564665f438cda273b2548f140f97c97a392623aa1f61124516712f85f39c840af2d3d4933833a2e93d249399b2a38999b7a96c394a33eb391333717b3303b2a2532029303200061f80534af4745371931c2ab222e3176cee81c66d3ccba332fa9a2b225844f2344d2302b174e45e4ea5ecbeb95f14ec95054904e0e8220e2b9a66a79e658e6ea94924e5ea5b0ba4f62666cbc4fa2a688719b5b3ba25eac268ac866f4f8a76739064a82a5d27a4827113334f32c66f9267b67049062562b33638f0a31273152e8a6e526064000c3f00a0d64a4a64055644076542f6662666ed9dd038cdb2f56079974665f54156a3f704f234672d03b1d4e45e4ea5ecbeb95f14ec95054904e1e6590e1264d056ce82c4f8992667024a6b8cebc0d2bd00ecaa6e72cd4572506d4d6576526e4920c4ac566146241ac94a4c0c7e014a6100ae56a16635d14dc94c8080018aac88719b5b3ba262ac4f32ea7eace82ad4ccbe8b6cc3d4933e4a338085398862e7350b271518f75f33629303200061f80534af4745371931c2ab2217b333ccba332fa6cee81c66d15b30f928cf524ce6464e0460a4c0c800187e014d2bd1d14dc64c70aac88f32e8ccbea68aca5eac1b3ba0719b44b0e25a5f2f45d3d4932f13e380878a9a2394a33eb3429303200061f80534af4745371931c2ab222e31717b331c66d3ccba332fa6cee89a2b217de5d8ba1d0885f5ca2765e4a82a344bc482703286ef32c61c0cc490626f9266b2ba6a2b8562b27b599293732836b0a312526064000c3f00a675e0695e8e8a6e326385c62e0d64a4a64055644076542f66638cdad9dd12f560665f4799754156a4f69072379762e89a0e17c9f9acae8a10ac5cd34d8e3ca4dc9ce401f2519cd99095989749e9249c85938c4ccb3d4b3a8c7b897982fc8d2f88b1c04a9000319d781a57a3a29b8c98e1718b929901559101d950e336b67745055a9e65d3353bb31539997d147b38b1023c153909125a1a2f45d13c1c2f13e13a148a9a21c66d6cee89a2b20db23e9b93e1b83aada9455d354752ec5d2b8532fa672541524138340651a1dd0f1dc7995f0d82d1f00433af05e9140b271518f75f116249397a9673506b2e93d899965f91a0e03b1f80534af474537a0ab5a02b41c66d6cee8332fa66a77662a727a92d301209c17a2ebccaf97837893970742209d9797434124189acae9d0580d12f1a85715856ca4dc9f2519cd96859960ca1c0719594981900030fc0299d781a57a3a29b8c98e1718b83592929901559101d951c04aaf48a0e336b67741997d5055a9e65d3353b955a45d8da1c88a4000c675e0695e8e8a6e32638d9dd0665f438cda17c1995a53dcb438c8e3a9a725a608b53f2f45d2f06f0e8441401d2000633af034af41931c2e31703b2a9b9cb2b95a8598d3595d949b974537a02b46cee81c66da0ab5332fa1c j)) else (if g < 14 then (field 0x22fb21821e161b201a321779171713e7111e0d650bb3080b07ac05e402db01120000 0x60a0dbfcf524c185785eae9e54e07c010a4c0c800187e014a6269283785fcfe7eaccf32e8ccbe9b3ba19e9e4719b44e7c62788e45e4d056c2b174bab3e667024a6b8bc1bcf52ac3a12866978672d0e85e8ea5eca8148beb95f14eccebc0d2bd0f8274b8d20ae1081cd0080018a62685fcfcaac8a6c71e6e72cac56614624d4572506d4d6576526e4f9d29d14dc719b67eacdb3ba282ad4f32e8ccbe8b25e194ab19cb43a17a3a97b7c53b254152413803b28799633d8983e09d2b8422989a17f3f398a99b1c79b9cb3515c941b53595d949b9248312b159851893e74a7453706b250734029303200061f8052ab226cee81c66d97ab03ccbaa0ab526ce80eca4dfd24e528cd2bd1d14dc64c70aac88b8d20f32e8ccbe9b3ba0327e5e8bb1734a164e333380a31ec7a926248fe2f57a71e8e526064000c3f00a71138bc2222fe7e5c6905d27b133365e27d153447294655644695e8e8a6e3263848270f368ad9dd038cdb3f56679974665f534564ce55047860bd5e2b4800bf9fb3d3c82d51d0bd0cd2e3e29d8c24f92a0a9a8ae1a0ad950ac01d934a0da494d741cc11ea498bda30943d1c44e1f04e8bf9fcd9519581a1249cbd4b61ca519a57a3a29b8c98e03592839a01559114981900030fc029209c3cda2b67740e336cfd599e65d1997d4d15914e84e3584c354507502c845139c01d1340d05496d10a8aed80470ae108a62685fcfd7c464ac0d0924e5ea5b0e528cd2bd1d14dc64c701ac941cd00aac88a4c0c800187e014904e1e6d14719b5b3ba268ac8ccbe8f32e99caa0934271ac261aa283a81642289ce00e89a0682a4b6882e9267b6865c0f8726845405048682252be0c2bc702c63e00871138941bcbd22ac023857084531342fe7ebe2325606849272f52d872946695e8e8a6e326380d64a0e68055644526064000c3f00a38cda79974665f52f560d9dd134564ce550cf4f26100964209a460562e9d0bd1d4bd97d33be29d9c44e0bf9fcd951cdd529249cbd4b61749ec4ccd9789f454d10e336b67744d1591e65d0b551d0bd0cd2e3e29d8c24f92a0a9a8ae1a0ad81d934a0da494d71f04ecd9519581a1249cbd4b603592839a01501414981900030fc028f802030af2506f14c4d1703e1c9a1121a09ca51955911a57a3a29b8c98e094afaf48a9c44e0bf9f9c0b1b67740e336cfd59cbd581e65d33d3c9997d4d15917ff2e3153889c17f3f3ccba05a13d49338c7b29c2517aba2e2161f00429303200061f8052989a3889c381630615e4a0de1295f5e91517f3f3ccba332fa1c66d67a7997ab017af3ca9c02e0791e0a834179249cbd4b61ca519f4c69582a03cf642aad15a1e9289d01d383dcb72286912cf88080094981900030fc029a57a3a29b8c98e1559114c4d2506f25c73a60758bf9fb67740e336cd1591e65d5055ab3d3cb39541997d13ce9ee5cc930f4e1264a6cf8ae568f8b7616634f928ce6cf41bcec80018cebc0d2bd1d14dc64c70aac89b3ba262ac4f32ea82ad4ccbe8719b45e72a15824138061ea83a8779961745371f00429303200061f8056cee81c66d82aab0e j) else (if g < 15 then (field 0x1f5a1dce1c1a191217c5165f15c213e4113f0f110cbc0aa5088c067204a803070000 0x31417099019bca87d403000ab0c8904e07e4d47c4d01aba5e6581ca529c65092a38d2636c719b482d3db3ba094d5606aa85319019bc190d0030007e4d5ca530abd6c7cd652a384a4250aa29e14624ced5880b8092d5cf6b9c719b482d3db3ba198a9cf32ea82ad45b201d031323b80e9c0610a9143544a76c4b0e066d68383283632418315019bc030001ac107ed6064298aa29da64c4682d9a04b01cb743ab7880b8092d5cf6b9ca4251263652c395583ed5c4057c458719b482d3d98a9d9a9dcf32ea80ad282ad49fe278b01580e248541e1980f190313beb221c991de0c18a931b21b192ac1f61c19480cdeae202cc54e235f11e1216e30950a21a0a386ca0830a038a9a41cc1c94d79484a2506eab47f9997d367743353b9e65d5015a09520190c1c94d4a42512c395b3ba19a9dcf32e822362e4811f43113167069665f91a4b0e5174933a16d3816b2b16a291687a5392a8a7398a9851899b1c766a773ccba332fa97ab081aaa6cee8a0ab518b59be49bd29c8bc82922182baa48356186e33958a61a8a7948a51ed66975013929a8fa001009b0f89a00978b9caab8ca3154539a454428c4ca0dacbd581e65d1997d367743353bc0d550e336905a7c8d575055a915a2269120d87e5e27c4026d1533ee72aa66932752ea572e47c5c3373970b31a7cea8306a2732e8712e6552e2532e0f6a74d9dd12355c799754156b3456531563085590555639759b9ca3a4893dc992f13e33af38a9a0344a3190ec13ad14bd6e06c3f203532bb52299702a97138973399747b53a18351a02b43ccba6cee8332fa932af6927d9a2b298ab1842ac82aab1edc1d2a26b2aeb121929370319467b932692ac672aa5e5b0e6a6c532e0552e2712e6732e8f6a74306a2d24fb40568799752655f2355cd9dd134565315630855905556376f609211348918ca32f13e34af38a99f334993e18c3aad985572299702a97138973399747b53a183516927d3ccba6cee8332fa91aaea02b49a2b298ab1842ac82aab1b934e9224ad0fcbc4f8804da2a681ce558d128cfad404e5bc1c5b864b5182481303aca65c0aa5c4e25cce65d1ed4e9b3ba24cabcf32e99e9e668aca62ac610ab20aaac6e4a2ec891fc3f3a9752b9729b9cb8598d299702a97138973399740716e4c0eb1396f609207b53aa0ab56cee867a799a2b298ab1842ac82aab17c69f251c2aad1ccba15a1fbda9d127a7039a014c4d0bf9f955910c98e1a57a100033a29bd055a9e65d4d159367741997d0e3368ad61a0f0198ef0f2594c4d3141d41882e0740d17493060d03db2744e70034152434d25b4c3834b248312b15985189699313e74a06b25745370100129303200061f8052ab22498da6a28017f3f073402e3483ccba332fa1c66da0ab5672a86cee827 j) else (field 0x19ef1954182b16b21511131f115a0f190d3f0b610987096107c405aa045801640000 0x41070d22b9f84b8ea29b6c253551c66d842ac089ab94a58fa00153b3008f281bb59009b0f89a39ca938ca1b6774421560e336905a7c155587cec95055f25dc924e4abc0a14a29ea5a0a3da87c4d1c650c804d9ce548904e1e6585b3ba0719b494d5606aaa0aaac4e76f92ee4a82a558660d5f8492723f26b0a516f52d2e529654ed24026ce72a448270f32c2d9dd038cda4a6aa4169f08559055562b3980600208670fcf79220a8362012c9d95cfbbe4bb14e13831b426076c1d438f89a38ca19009b39ca91209c3ccb08e336905a7929aab677441555c19428cd4964ec927b9f25e07d000ad100049cc1c7a9043352838216a307c4d1c650c804d9ce548904e1e6584719b494d55b3ba082d3e0aaae0ca145fd40b84e0d88052604542ec572f0562eef8a764a82a076cc482704026c3e2690750ef32c2e72a4e328652ebe716ca496c70b31b0a3125514e38cda4a6aad9dd1055574156a799743b3948a5150fb3929a95a200fa000386903068008f2a273824c6e25c748f89a38ca19009b39ca91209c3ccb0c0d5536774129aa8e336905a7c15558c43c7491671e20271ac251a889ce00682a4b6c8706c25e27c5c278482711534311326f32c8c023cbc22673152496c64a6aa38cdad9dd131562799743110938809a45896411c8bc9d0bd1d4bd973b13e29d9cc54cd8e3cdce5ccd4f9709e444c99789f454d09c1b0925b1929aab67744c558d055a9e65d0c6ae7b59c05e127101348b0ac5d391793a97b2fa197c53b398a99b9cb99a9f2e13c889932f13e8a9a1253551c66d6cee898ab1a0ab53ccba15860bd174950542c9c40e9c1463dd143544b20ce8d80ba4f6266697c460e62a66c71c904e1e6590b84f22264cbc4fa2a684719b494d55b3ba25eac262ac682ad4f32e86e10034150ac5d2593b2f93f7c97a8b9a624138799642e13c889932f13e8a9a11c66d253556cee898ab1118f1401f0ac5d2593b1247d2f93f7c97a3921d8b9a639c831335e2e93d2e13c241388999a889927996337c932935d17b5c24b572f2e23dae7202e013adf072dd3a8b83dc992a8a7398a99b1c733b561c66d6cee897ab03ccba332faa0ab5269013c1c2541538c7d0b27103a7012a12518f7450d55f11824138799632e13c889921c66d253556cee897ab012 j)))) else (if g < 19 then (if g < 17 then (field 0x1857162a14501383129911ad0efa0d6c0bde0a3e09a007d706850481028f018d0000 0x688e528e294f8643b0bb1b92f5403ab401b0f8d655cae552526e216630f7264d2558ce554aa54dcd4d8fad9e68ac8f32e9b3ba1a49f494d54a6db280ad24cabe46aba10ab073e070d22b9544b8e88598c18ca33dc9934956339552a953735361ff7b39b7544e703eb672535529b6c68aa9a02b43ccba932af91aae842ac6cee818fc9a8f89a008f2394a538ca1147bd40d5536774105a78e33685e63f26a0d1a2e5296951c854ef2566e04902e89ce0d9dd10855838cda19aa25ef0be22e31946696ec3f6e27d6ce89ce0736ea566e0d15527997419c363243c331583ed6443c5d0e46711c383283a32c2cb8d019bc030007cddd5c40960421a8a0466dcc1a0bc9205c1c3492e3a04e359804746328cd2dd87edc4acdc0e6dd4fad9d139c198a9c719b482d3da2aa4f32e88eb60d46105c24341472a144929af839832e1ff3dc990dc393394617b7471534332fa29b6ca02b41c66d3ccba91aae6cee814ad83518417090d051ca8510b8801c54d24a6be0e60c7b000f726404bd4cebccccbe8a6db0719b5b3ba280ad082d3cf32e8535c4f069844944a350e923178448bc4f84e3584c354dfdc82c8466ea962a6898047d7c465139c094d565eac1b3ba0719b668ac857593dc99339467153429b6c3ccba91aae6cee808e982e068920d0093785938a0465a8c7a072238a06b83c698d0f1b0891a6477ac08434d3f8386925c740986aaf88b89c6b3008ea2738345548bc4074918739085e27c5d27a271ac261ab1534513336c023ebe2324902e89ce038cda4a6aad9dd134564235e3286c739087a9265d27a261aa7059513336be23272946321c4949a21c5866929c0c8602f6b0e4a6a4902e89ce079974665f4d9dd134564d15532655e38cda35628c6518ba499cccd9c0cd44a9e97233870a4abdb79ecc4426a61a4a71a9643929a8fbb7155b69f5b3a27381e65d1997d4d1594bd58367744fd59c99578cd94729466f9263220c2f20a6929ce4a6a79974665f4d24facd4ef2655ed9dd01b83835443dc9929c24339460601271534064341ec0024817011e82ab6d44e70a02b43ccba29b6c91aae6cee81c66d20b4f14 j) else (if g < 18 then (field 0x1c4b18ca1677158c143c12ea10e60f470dd10b0309ea0837061e042f032e02190000 0x778610a4368044f23449c401808cb919ce85e8ea5ece45e4a85d838b0cbe865f14ec190c09505666a7e6ea90904e1e6590b84f22264ce1e305e25a0e60a6c718d2538d453e506d00edc4ac53214620aa52dc94d4fad9c719b4a6db0ccbe9b3ba094d5610ab27eace4cabcf32ea62ac4b7d8955b9c8b282f7fccce041cc11ebc59709e17501444c899a4c9f1c50fbc40f9c4955c39c0b1948b03ca9c1240c91fc3101be9f5b394db64fd59b67740e336c8d571e65d4bd5840d550f670e149352382af5857b6f174933494e72535332fa3ccba932af6cee80cdd49d5e1749305eff3dac28398329160381637953866a773ccba332fa29b6ca02b497ab06cee881aaa11b08f7264f524cce5185edd1c54d0a4580e058de54e08fe18f32e8a6db0ccbea46ab9b3ba25eac206aa84765253145d24c17bfcf6b0a0e60cf7264cebc4d2bd5019bc0300080df4a4580e058de54e08fe1998a9cf32e8ccbe8a6db280ad0719b482d3e5eac1b3ba206aa86a095cfc0386395619a03378357e006000fc9a8f8f6b94a5a5c751240c948b03ca9c14db6129aa8e336905a7b67744215640d550ae6525d6562eef8a764a82a0d5f8492723f26b0a516f52d2e529654f0a076f8406fad9dd038cda4a6aa4169f0855827309ce411561812a0a9ee4c898cb1c0cd1251b99d0144a9e97233834a4070a49a97db929a8fbc2149c02fc8dabc8325873254710c6519f5b3901be9cdbf01dbe1a5bf8e336929aa9e65d14db64bd58367741997d3493eb4554924e087ce0ca4e012a3886328cd2dfce6df8fad9c0edf080df4719b482d3da2aa4f32e83f09709e06d5b444c902e121be499a0a3950a21ed60c94d7c1cc19ee4c99ca30bdba38a9a1997d367744bd5814db61e65d5015a48d570b622135a8ab0c4f5c05e94e491e04ae108f72641c31c1a318cebc5019bd2e3a0a4e012a3886328cd2dfce6df8fad9c0edf080df67eacdb3ba094d54a6db0f32e9a2aa46eb0d0780cc778c477262640a12d078e903a27150bb3e29d9581a12a0ab4d3fb51408346320337a54713409641cc1905a7b67740e336929aad015a345548ccedf25dc95054abba8924e47c4d214a29ea5a1c6509b3ba0719b494d5606aa83684e2a6851eec3d8003f26a025eae529c406fb03554d9dd038cda4169e665f52655e1d3c889922dc5d37c840b27113214518f81348c3a17a3a97b2fa1a7c53b254152f13e2e93d249399baa59b2a38a9a28999b7a96c6011f6cee897ab01c66d253559a2b21b j) else (field 0x192f1751164f1435127f10510e890d0f0b8109f6090907a705f1042902c801ee0000 0x458678c2538481b2820c280ad1fe941ba2e9267b738e2a683df346713c48270f32c85c279113267073670f18665f4536d8cd4ee79974d9dd13156231c99557f4d8e34a0da428c40fc01100018f7cd1c1cd9c3c6105a7cfd598e33686c325e8ba4a82a164e2074e0a31ee8a1aa25906746c05d27a49272734373654513334f52d6be23048270f32c85c279113265e27d1534238cda4a6aad9dd12f5613156237c91749e9249ccd951c4ccdbd4b61ca519a4a7154a58c962b929a8fbcc8ba499edca1f5b39c3c6367744d1591e65d49957c21561997d0b7204a82a5d58e4960231946692ac735b8e6a6c3f800027305572a7d6ce48270f32c80772ebe22c2e9267b72870f1838cda4a6aa799752655ed9dd04169ecc54e665f5315623946732d832602f4a724882a4b276f972c695ea7d6ce48270f32c80772ebe22c2e92670f187997534564d9dd038cda4a6aa665f4cc54f315622f0f1d2459c7881cd968946a09c6b0986a85908227382f089b008f1709e444c99789f454d0929aa8e336b67744c55889e5a72916164e227426263b6a31ec24e20752f6722f2bc2273353f375485c279113265e27d153424a6aa38cdad9dd1315622904ae154950541c31cab0cc0e79d019bc1abf003000924e4804d9ea5a5ce54d2e3a8a6db094d54719b482d3db3ba210ab0526c3fdfce72a654f263f71d3638d283690a310d9dd04169f085593f56619e06e34096410c6519d0ce1a8cc9cccd9a4cc44a9e973c9125c79f5b39c3c61997d1e65d4d15949957b6774094325e8ba4a82a164e2074e0a31ee8a1aa25908be23272f22746c048270f32c85c279113265e27d1534238cda4a6ab34564d9dd1315622d222783471e205e8ba251a8271ac1642089ce00682a4b72026100bc226c023c48270f32c85c279113265e27d1534238cda4a6aad9dd1315622fe1348b127100ac5d3a97b391792fa197c53b99a9f9baa42e13c889932f13e8a9a1253551c66d6cee898ab112b104b204190c4e85b4e65b0ac5a8ba85de94e668ac8719b5b3ba02fc12c8118ca30dc673a16d3996c2ea177a5392478d3514f3494e2a94b725353eb673878c941b49b1c63ccba332fa9a2b21c66d6cee8932af842ac9fab319 j))) else (if g < 20 then (field 0x80f07e907c3078a0751071806df06a6066d063505fd05c5058d0555051d028f0000 0x5002ff3e053d8bfcf814719caa05fe7c0e2acf4f22ff3e0711672a817f9f0385b3d3c8bfcf81c1d9caa05fe7c0e00cf4f22ff3e07f8ce5502ff3e07d6cf4f22ff3e07cece5502ff3e07bccf4f22ff3e0738799742ff3e0736799742ff3e079158bb954a9be29db9a9b12a0a8fe0001d3a00939a2c6c20866834f482fcf1249c8fc9a8f89a429453d4b4394a538ca12506f947ce9209c3ccb21c3c642156367740e336929aa905a7c0d5541141cc55890c306c0d2a4321fc00078d3068d1011e644e70034152593b4c8f12b1f57c97629c2624138799643878c4a8e383a861f134719421f9357294a249397a96828f9d1c66d20b4f253556cee829b6c81aaa98ab121 j) else (if g < 21 then (field 0x15e615ad1573153a13e913af12e910e40ecc0bae09e707cf06410607042a022a0000 0x28094744e2f76075c8bfcf8f7dd01cd1b3ba07bee80f0506dfe7a9260c2bc702c62f574f2a7047f733f566536d85275e79974665f4947452f5602ff3ed9dd023dc0fddb9cdd881ce6018008219a407600bf6a5572a5275e947444169e38cda153d2e4678999a0e2c337c930643017b583514f2b14c3dacd24b63941b5851893e4a3193b63494e2a94b725356cee8332fa97ab03ccba293afa0ab5932af842ac1aac194393d4932ac30131963819a24a378953d2e4670e14906948352fb17ac55f91b579064b0e62a94b3494e725353ccba332fa293af97ab06cee86927d932af842ac1b9d5483e82b01c490ac3c74462c001d030383281a3185eb915c4092a3886328cfaed00eeccae1083a32c1c31c36324d2bd5019bc0300080ec0aae54e6ec4a80a17aea85fe7da0eb0719b5a2aa4f32e894d54a6db160e9d2ee8d58e94ccbe882d3ca4ebca2b0d0780cc778c4770a12da6264078e883a27158bbbe29d92a0a925b1c28c4b4c98a0337b51d6b41d60bfcf905a7b67740e336929aad055a8be7abc8286e038ba15878660c4f0ac8878ce230c9d90946a09c6b05971a27382073986c648386387465a0337b353b8bfcfb51d6af1d4b01d58e336ac1d3a5dd1ab1d28de00308561c1942f5c8ae2041b1920e18e1d19680cde0d020251a889ce02ff3ed075838cdad1552bc752b074e97746ac74a29bf01dba9c5d081e8a294f8e528cbb1b8fa634d693215550ad0f83a5441c540d255864b4dcd4da68ac9b3ba0f32e8cee8282ad45fe7c94d54a6db162ea130e924cabc6341c3481e34c1a34404799139c00d054964ed323c5f25d8a709818eb8924e4904e07c4d20ea19ea5a1e6581c65092a38d2ee8c719b494d55b3ba0a6db206aa86b22b1772a9537c53b73536254151fc0003a7401273458d8410cd069e98528a1f134719421f9357294a2413879960249397a968842ac6cee81c66d2535520b4f4a3a281aaa1c j) else (field 0x3bc035a02e7027501eb012500390000 0x8ac5fe7c7bee8a7f08cff0c1708f7dd19dd01997d06ddf171e083485275e536d80c77a3df74487800d83149d78bfcf9c5d08bdde031de921e003f7e252be702c65c452f2a70bd7552f5603df742ff3ed9dd015447a926678c2718f6717423df74677401b77c5275e2f778665f479974194156ba6717bb03 j))))))

private def C : Certificate where
  nroot := 622
  bank i := let d := packedClauses i; clauseFrom 10 (d%256) (d >>> 8)
  fromVar := fromVar
  toVar := toVar
  rule i := unpackRule (rules i)
  hints i := let d := steps i; hintFrom 10 10 (d%256) (d >>> 8)

private theorem check0 : Checked (C.check 4) 0 32 := by_table _ _ _ (by rfl)

private theorem check32 : Checked (C.check 4) 32 64 := by_table _ _ _ (by rfl)

private theorem check64 : Checked (C.check 4) 64 96 := by_table _ _ _ (by rfl)

private theorem check96 : Checked (C.check 4) 96 128 := by_table _ _ _ (by rfl)

private theorem check128 : Checked (C.check 4) 128 160 := by_table _ _ _ (by rfl)

private theorem check160 : Checked (C.check 4) 160 192 := by_table _ _ _ (by rfl)

private theorem check192 : Checked (C.check 4) 192 224 := by_table _ _ _ (by rfl)

private theorem check224 : Checked (C.check 4) 224 256 := by_table _ _ _ (by rfl)

private theorem check256 : Checked (C.check 4) 256 288 := by_table _ _ _ (by rfl)

private theorem check288 : Checked (C.check 4) 288 320 := by_table _ _ _ (by rfl)

private theorem check320 : Checked (C.check 4) 320 352 := by_table _ _ _ (by rfl)

private theorem check352 : Checked (C.check 4) 352 384 := by_table _ _ _ (by rfl)

private theorem check384 : Checked (C.check 4) 384 416 := by_table _ _ _ (by rfl)

private theorem check416 : Checked (C.check 4) 416 448 := by_table _ _ _ (by rfl)

private theorem check448 : Checked (C.check 4) 448 480 := by_table _ _ _ (by rfl)

private theorem check480 : Checked (C.check 4) 480 512 := by_table _ _ _ (by rfl)

private theorem check512 : Checked (C.check 4) 512 544 := by_table _ _ _ (by rfl)

private theorem check544 : Checked (C.check 4) 544 576 := by_table _ _ _ (by rfl)

private theorem check576 : Checked (C.check 4) 576 608 := by_table _ _ _ (by rfl)

private theorem check608 : Checked (C.check 4) 608 640 := by_table _ _ _ (by rfl)

private theorem check640 : Checked (C.check 4) 640 672 := by_table _ _ _ (by rfl)

private theorem check672 : Checked (C.check 4) 672 704 := by_table _ _ _ (by rfl)

private theorem check704 : Checked (C.check 4) 704 736 := by_table _ _ _ (by rfl)

private theorem check736 : Checked (C.check 4) 736 768 := by_table _ _ _ (by rfl)

private theorem check768 : Checked (C.check 4) 768 800 := by_table _ _ _ (by rfl)

private theorem check800 : Checked (C.check 4) 800 832 := by_table _ _ _ (by rfl)

private theorem check832 : Checked (C.check 4) 832 864 := by_table _ _ _ (by rfl)

private theorem check864 : Checked (C.check 4) 864 896 := by_table _ _ _ (by rfl)

private theorem check896 : Checked (C.check 4) 896 928 := by_table _ _ _ (by rfl)

private theorem check928 : Checked (C.check 4) 928 960 := by_table _ _ _ (by rfl)

private theorem check960 : Checked (C.check 4) 960 965 := by_table _ _ _ (by rfl)

private theorem bound0x64 : Checked (C.check 4) 0 64 := by_halves check0 check32

private theorem bound64x128 : Checked (C.check 4) 64 128 := by_halves check64 check96

private theorem bound128x192 : Checked (C.check 4) 128 192 := by_halves check128 check160

private theorem bound192x256 : Checked (C.check 4) 192 256 := by_halves check192 check224

private theorem bound256x320 : Checked (C.check 4) 256 320 := by_halves check256 check288

private theorem bound320x384 : Checked (C.check 4) 320 384 := by_halves check320 check352

private theorem bound384x448 : Checked (C.check 4) 384 448 := by_halves check384 check416

private theorem bound448x512 : Checked (C.check 4) 448 512 := by_halves check448 check480

private theorem bound512x576 : Checked (C.check 4) 512 576 := by_halves check512 check544

private theorem bound576x640 : Checked (C.check 4) 576 640 := by_halves check576 check608

private theorem bound640x704 : Checked (C.check 4) 640 704 := by_halves check640 check672

private theorem bound704x768 : Checked (C.check 4) 704 768 := by_halves check704 check736

private theorem bound768x832 : Checked (C.check 4) 768 832 := by_halves check768 check800

private theorem bound832x896 : Checked (C.check 4) 832 896 := by_halves check832 check864

private theorem bound896x960 : Checked (C.check 4) 896 960 := by_halves check896 check928

private theorem bound0x128 : Checked (C.check 4) 0 128 := by_halves bound0x64 bound64x128

private theorem bound128x256 : Checked (C.check 4) 128 256 := by_halves bound128x192 bound192x256

private theorem bound256x384 : Checked (C.check 4) 256 384 := by_halves bound256x320 bound320x384

private theorem bound384x512 : Checked (C.check 4) 384 512 := by_halves bound384x448 bound448x512

private theorem bound512x640 : Checked (C.check 4) 512 640 := by_halves bound512x576 bound576x640

private theorem bound640x768 : Checked (C.check 4) 640 768 := by_halves bound640x704 bound704x768

private theorem bound768x896 : Checked (C.check 4) 768 896 := by_halves bound768x832 bound832x896

private theorem bound896x965 : Checked (C.check 4) 896 965 := by_halves bound896x960 check960

private theorem bound0x256 : Checked (C.check 4) 0 256 := by_halves bound0x128 bound128x256

private theorem bound256x512 : Checked (C.check 4) 256 512 := by_halves bound256x384 bound384x512

private theorem bound512x768 : Checked (C.check 4) 512 768 := by_halves bound512x640 bound640x768

private theorem bound768x965 : Checked (C.check 4) 768 965 := by_halves bound768x896 bound896x965

private theorem bound0x512 : Checked (C.check 4) 0 512 := by_halves bound0x256 bound256x512

private theorem bound512x965 : Checked (C.check 4) 512 965 := by_halves bound512x768 bound768x965

private theorem bound0x965 : Checked (C.check 4) 0 965 := by_halves bound0x512 bound512x965

theorem impossible {F : Family} (B : Bad F cX (cY 4)) (ep4 : 4=4 → cP ∈ F) (ep : 4=5 → cP ∈ F ∧ cQ ∈ F) : False :=
  rule_out 4 C 964 bound0x965 (by rfl) B ep4 ep

end KWCase4
open FiveAbstract

theorem solution (F : Finset (Finset (Fin 10)))
    (hcard : ∀ s ∈ F, s.card = 5)
    (hridge : ∀ s ∈ F, ∀ i ∈ s, ∃! t : Finset (Fin 10), t ∈ F ∧ t ≠ s ∧ s.erase i ⊆ t)
    (hlinks : ∀ s ∈ F, ∀ t ∈ F, ∃ (L : ℕ) (w : ℕ → Finset (Fin 10)),
      w 0 = s ∧ w L = t ∧ (∀ k ≤ L, w k ∈ F ∧ s ∩ t ⊆ w k) ∧
      ∀ k < L, (w k \ w (k+1)).card ≤ 1)
    (hx : ({0,1,2,3,4} : Finset (Fin 10)) ∈ F)
    (hy : ({4,5,6,7,8} : Finset (Fin 10)) ∈ F)
    (hp : ({1,2,3,4,5} : Finset (Fin 10)) ∈ F)
    : ∃ w : ℕ → Finset (Fin 10), w 0 = {0,1,2,3,4} ∧ w 5 = {4,5,6,7,8} ∧ (∀ k ≤ 5, w k ∈ F) ∧
      ∀ k < 5, (w k \ w (k+1)).card ≤ 1 := by
  classical
  have ex : cX = ({0,1,2,3,4} : Face) := by decide
  have ey : cY 4 = ({4,5,6,7,8} : Face) := by decide
  have ep : cP = ({1,2,3,4,5} : Face) := by decide
  change Walk F {0,1,2,3,4} 5 {4,5,6,7,8}
  rw [← ex,← ey]
  by_contra hn
  have B : Bad F cX (cY 4) := ⟨⟨hcard,hridge,hlinks⟩,ex ▸ hx,ey ▸ hy,hn⟩
  exact KWCase4.impossible B (fun _ => ep ▸ hp) (by omega)
