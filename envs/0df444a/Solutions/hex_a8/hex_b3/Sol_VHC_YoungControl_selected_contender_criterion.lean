-- Prove2me | solution 1 for VHC.YoungControl.selected_contender_criterion
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T21:26:04.364613+00:00
-- url     : https://prove2.me/submissions/1ec21068-842b-4fbd-b564-83fe9e5b3926

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
import Theorems.hex_0d.hex_a8.Thm_VHC_YoungControl_clone_cross_preference


namespace VHC.YoungControl.Logical

private theorem head_pref {a b : ℕ} (neq : a ≠ b) (x : ℕ) (l : List ℕ) :
    Prefers (x::l) a b ↔ if x = a then b ∈ l else if x = b then False else Prefers l a b := by
  by_cases xa : x = a
  · subst x
    simp [Prefers,List.idxOf_cons,neq,Ne.symm neq]
  · by_cases xb : x = b
    · subst x; simp [Prefers,List.idxOf_cons,xa,Ne.symm xa]
    · simp [Prefers,List.idxOf_cons,xa,Ne.symm xa,xb,Ne.symm xb]

theorem filter_pref (q : ℕ → Bool) {a b : ℕ} (ha : q a = true) (hb : q b = true) (l : List ℕ) :
    Prefers (l.filter q) a b ↔ Prefers l a b := by
  by_cases eq : a = b
  · subst b; simp [Prefers]
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases hx : q x
    · have na : x ≠ a := by rintro rfl; simp_all
      have nb : x ≠ b := by rintro rfl; simp_all
      simpa [hx,head_pref eq,na,nb] using ih
    · simp [hx,head_pref eq,ih,hb]

private def testsBlock (L : List ℕ) := L.map (5+·)

private theorem block_eq (l : List ℕ) : l.map (5+·) = testsBlock l := rfl

private theorem small (l : List ℕ) : (testsBlock l).filter (· < 5) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [testsBlock] using ih

theorem vertex_small (tests : List (List ℕ)) (bad : Bool) (u : ℕ) :
    (vertexBallot tests bad u).filter (· < 5) = (if bad then [2,1,4,0,3] else [2,1,0,4,3]) := by
  cases bad <;> simp [vertexBallot,List.filter_append,block_eq,small]

theorem supporter_small (m : ℕ) (special : Bool) :
    (supportBallot m special).filter (· < 5) = [3,4,0,1,2] := by
  cases special <;> simp [supportBallot,List.filter_append,block_eq,small]

private def retains (i x : ℕ) := decide (x < 2 ∨ x = 5+i)

private theorem single_test (l : List ℕ) (hd : l.Nodup) (i : ℕ) :
    (testsBlock l).filter (retains i) = if i ∈ l then [5+i] else [] := by
  induction l with
  | nil => simp [testsBlock]
  | cons a l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hd
    specialize ih hl
    change ((5+a)::testsBlock l).filter (retains i) = _
    have h : retains i (5+a) = decide (a=i) := by simp [retains,show ¬(5+a < 2) by omega]
    by_cases eq : a=i
    · subst a; simp [h,ih,hn]
    · simp [h,eq,Ne.symm eq,ih]

theorem vertex_test (tests : List (List ℕ)) (bad : Bool) (u i : ℕ) (hi : i < tests.length) :
    (vertexBallot tests bad u).filter (retains i) =
      if (tests.getD i []).contains u then [5+i,1,0] else [1,0,5+i] := by
  let hit := fun j => (tests.getD j []).contains u
  let ids := List.range tests.length
  have l := single_test (ids.filter hit) (List.Nodup.filter _ List.nodup_range) i
  have r := single_test (ids.filter (fun j => !(hit j))) (List.Nodup.filter _ List.nodup_range) i
  have h5 : ∀ j, j ≤ 4 → retains i j = decide (j < 2) := by
    intro j hj; simp [retains,show j ≠ 5+i by omega]
  cases he : (tests.getD i []).contains u <;> cases bad <;>
    simp [ids,hit,hi,he] at l r <;>
    simp [hi] at he <;>
    simp [vertexBallot,List.filter_append,block_eq,l,r,h5,hi,he]

theorem supporter_test (m i : ℕ) (special : Bool) (hi : i < m) :
    (supportBallot m special).filter (retains i) =
      if special then [0,1,5+i] else [5+i,0,1] := by
  have h := single_test (List.range m) List.nodup_range i
  simp [hi] at h
  have h5 : ∀ j, j ≤ 4 → retains i j = decide (j < 2) := by
    intro j hj; simp [retains,show j ≠ 5+i by omega]
  cases special <;> simp [supportBallot,List.filter_append,block_eq,h,h5]

/-- The two orders of comparison with a contender, recorded together. -/
def pairVote (r : List ℕ) (c d : ℕ) (pass : Bool) : Prop :=
  (decide (Prefers r c d) = pass) ∧ (decide (Prefers r d c) = !pass)

private theorem projectPair (r : List ℕ) (q : ℕ → Bool) {c d : ℕ}
    (hc : q c = true) (hd : q d = true) (pass : Bool) :
    pairVote (r.filter q) c d pass ↔ pairVote r c d pass := by
  simp only [pairVote,filter_pref q hc hd,filter_pref q hd hc]

/-- Does a vertex ballot put contender c ahead of d? -/
def vertexPass (tests : List (List ℕ)) (bad : Bool) (u c d : ℕ) : Bool :=
  match d with
  | 0 | 1 => c == 1
  | 2 => false
  | 3 => true
  | 4 => c == 1 || !bad
  | i+5 => !((tests.getD i []).contains u)

/-- Does a supporter put contender c ahead of d? -/
def supporterPass (special : Bool) (c d : ℕ) : Bool :=
  match d with
  | 0 | 1 => c == 0
  | 2 => true
  | 3 | 4 => false
  | _+5 => special

theorem vertex_pair (tests : List (List ℕ)) (bad : Bool) (u c d : ℕ)
    (hc : c < 2) (hd : d < 5+tests.length) (hne : d ≠ c) :
    pairVote (vertexBallot tests bad u) c d (vertexPass tests bad u c d) := by
  by_cases hs : d < 5
  · apply (projectPair _ (· < 5) (by simp <;> omega) (by simpa using hs) _).mp
    rw [vertex_small]
    interval_cases c <;> interval_cases d <;> cases bad <;> first | contradiction | exact ⟨rfl,rfl⟩
  · let i := d-5
    have eq : d = 5+i := by dsimp [i] <;> omega
    have hi : i < tests.length := by dsimp [i] <;> omega
    rw [eq]
    apply (projectPair _ (retains i) (by simp [retains,hc]) (by simp [retains]) _).mp
    rw [vertex_test _ _ _ _ hi, Nat.add_comm 5 i]
    cases hx : (tests.getD i []).contains u <;> interval_cases c <;>
      simp [pairVote,vertexPass,hx,head_pref,show i+5 ≠ 0 by omega,
        show i+5 ≠ 1 by omega,show 0 ≠ i+5 by omega,show 1 ≠ i+5 by omega,Prefers] <;> simpa using hx

theorem supporter_pair (m : ℕ) (special : Bool) (c d : ℕ)
    (hc : c < 2) (hd : d < 5+m) (hne : d ≠ c) :
    pairVote (supportBallot m special) c d (supporterPass special c d) := by
  by_cases hs : d < 5
  · apply (projectPair _ (· < 5) (by simp <;> omega) (by simpa using hs) _).mp
    rw [supporter_small]
    interval_cases c <;> interval_cases d <;> cases special <;> first | contradiction | exact ⟨rfl,rfl⟩
  · let i := d-5
    have eq : d = 5+i := by dsimp [i] <;> omega
    have hi : i < m := by dsimp [i] <;> omega
    rw [eq]
    apply (projectPair _ (retains i) (by simp [retains,hc]) (by simp [retains]) _).mp
    rw [supporter_test _ _ _ hi, Nat.add_comm 5 i]
    cases special <;> interval_cases c <;>
      simp [pairVote,supporterPass,head_pref,show i+5 ≠ 0 by omega,
        show i+5 ≠ 1 by omega,show 0 ≠ i+5 by omega,show 1 ≠ i+5 by omega,Prefers]

def logicalProfile (tests : List (List ℕ)) (bad : ℕ → Bool) (S : List Bool) (A : List ℕ) :=
  S.map (supportBallot tests.length) ++ A.map (fun u => vertexBallot tests (bad u) u)

private theorem map_margin {α : Type} (l : List α) (ballot : α → List ℕ) (pass : α → Bool)
    (a b : ℕ) (h : ∀ x, decide (Prefers (ballot x) a b) = pass x) :
    margin (l.map ballot) a b = (l.filter pass).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold margin at *
    cases hx : pass x <;> simp [h,hx,ih]

private theorem margin_append (l r : List (List ℕ)) (a b : ℕ) :
    margin (l ++ r) a b = margin l a b + margin r a b := by simp [margin]

theorem beats_iff (tests : List (List ℕ)) (bad : ℕ → Bool) (S : List Bool) (A : List ℕ)
    (c d : ℕ) (hc : c < 2) (hd : d < 5+tests.length) (hne : d ≠ c) :
    margin (logicalProfile tests bad S A) d c ≤ margin (logicalProfile tests bad S A) c d ↔
      S.length + A.length ≤ 2 * ((S.filter (fun z => supporterPass z c d)).length +
        (A.filter (fun u => vertexPass tests (bad u) u c d)).length) := by
  let a := fun z => supporterPass z c d
  let b := fun u => vertexPass tests (bad u) u c d
  have sa := List.length_eq_length_filter_add (l := S) a
  have sb := List.length_eq_length_filter_add (l := A) b
  unfold logicalProfile
  rw [margin_append,margin_append,
    map_margin S _ (fun z => !a z) _ _ (fun z => (supporter_pair _ z _ _ hc hd hne).2),
    map_margin A _ (fun u => !b u) _ _ (fun u => (vertex_pair _ _ u _ _ hc hd hne).2),
    map_margin S _ a _ _ (fun z => (supporter_pair _ z _ _ hc hd hne).1),
    map_margin A _ b _ _ (fun u => (vertex_pair _ _ u _ _ hc hd hne).1)]
  change _ ↔ _ ≤ 2*((S.filter a).length + (A.filter b).length)
  omega

/-- The exact constraints imposed on either contender by a selected electorate.
The support list records which selected voters are special. -/
theorem logical_weak_iff (tests : List (List ℕ)) (bad : ℕ → Bool) (S : List Bool)
    (A : List ℕ) {c : ℕ} (hc : c < 2) :
    WeakCondorcet (Finset.range (5+tests.length)) (logicalProfile tests bad S A) c ↔
      S.length = A.length ∧
      (c = 0 → (A.filter bad).length = 0) ∧
      ∀ i < tests.length, (A.filter (fun u => (tests.getD i []).contains u)).length ≤
        (S.filter id).length := by
  have hb := List.length_eq_length_filter_add (l := A) bad
  have ht (i : ℕ) := List.length_eq_length_filter_add (l := A) (fun u => (tests.getD i []).contains u)
  have count (d : ℕ) (hd : d < 5+tests.length) (hne : d ≠ c) :=
    beats_iff tests bad S A c d hc hd hne
  constructor
  · rintro ⟨_,h⟩
    have atD (d : ℕ) (hd : d < 5+tests.length) (hne : d ≠ c) :=
      (count d hd hne).mp (h d (Finset.mem_range.mpr hd) hne)
    have h2 := atD 2 (by omega) (by omega)
    have h3 := atD 3 (by omega) (by omega)
    simp [supporterPass,vertexPass] at h2 h3
    have eq : S.length = A.length := by omega
    refine ⟨eq,?_,?_⟩
    · rintro rfl
      have h4 := atD 4 (by omega) (by omega)
      simp [supporterPass,vertexPass] at h4
      omega
    · intro i hi
      have hi' := atD (i+5) (by omega) (by omega)
      have split := ht i
      change _ ≤ 2*((S.filter id).length +
        (A.filter (fun u => !((tests.getD i []).contains u))).length) at hi'
      omega
  · rintro ⟨eq,good,htest⟩
    refine ⟨Finset.mem_range.mpr (by omega),?_⟩
    intro d hd hne
    replace hd := Finset.mem_range.mp hd
    apply (count d hd hne).mpr
    by_cases small : d < 5
    · interval_cases c <;> interval_cases d <;> first | contradiction |
        (simp [supporterPass,vertexPass] <;> first | omega | have := good rfl <;> omega)
    · let i := d-5
      have di : d = i+5 := by dsimp [i] <;> omega
      have hi : i < tests.length := by dsimp [i] <;> omega
      have split := ht i
      have limit := htest i hi
      rw [di]
      change _ ≤ 2*((S.filter id).length +
        (A.filter (fun u => !((tests.getD i []).contains u))).length)
      omega

end VHC.YoungControl.Logical


namespace VHC.YoungControl

/-- Voters retain their original rotations when a subprofile is chosen. -/
def expandSelected (N : ℕ) (rows : List (List ℕ × ℕ)) : List (List ℕ) :=
  rows.map (fun r => r.1.flatMap (cloneBlock N r.2))

private theorem mem_block_serial (N s t d x : ℕ) :
    x ∈ cloneBlock N s d ↔ x ∈ cloneBlock N t d := by
  by_cases h : d < 2 <;> simp [cloneBlock,h,List.mem_rotate]

private theorem small_block (N s d x : ℕ) (hx : x < 2) (h : x ∈ cloneBlock N s d) : d = x := by
  by_cases hd : d < 2
  · simpa [cloneBlock,hd,eq_comm] using h
  · simp [cloneBlock,hd] at h
    obtain ⟨j,_,h⟩ := h
    omega

private def firstClone (N d : ℕ) := if d < 2 then d else 2+(d-2)*N

private theorem first_mem (N d : ℕ) (hN : 0 < N) : firstClone N d ∈ cloneBlock N 0 d := by
  by_cases hd : d < 2
  · simp [firstClone,cloneBlock,hd]
  · simp only [firstClone,cloneBlock,if_neg hd,List.mem_map]
    exact ⟨0, List.mem_rotate.mpr (List.mem_range.mpr hN),Nat.add_zero _⟩

private theorem selected_margin {N a b x y : ℕ} (hN : 0<N) (hne : a ≠ b)
    (hx : x ∈ cloneBlock N 0 a) (hy : y ∈ cloneBlock N 0 b) (rows : List (List ℕ × ℕ)) :
    margin (expandSelected N rows) x y = margin (rows.map Prod.fst) a b := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    have h := clone_cross_preference hN hne ((mem_block_serial N 0 r.2 a x).mp hx)
      ((mem_block_serial N 0 r.2 b y).mp hy) r.1
    unfold margin expandSelected at *
    by_cases hp : Prefers r.1 a b <;> simp [h,hp,ih]

theorem selected_weak_iff {N c : ℕ} (hN : 0 < N) (hc : c < 2) (C : List ℕ)
    (rows : List (List ℕ × ℕ)) :
    WeakCondorcet (C.flatMap (cloneBlock N 0)).toFinset (expandSelected N rows) c ↔
      WeakCondorcet C.toFinset (rows.map Prod.fst) c := by
  have hself : c ∈ cloneBlock N 0 c := by simp [cloneBlock,hc]
  constructor
  · rintro ⟨hm,hwin⟩
    obtain ⟨d,hd,hc'⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hm)
    have eq := small_block N 0 d c hc hc'
    refine ⟨List.mem_toFinset.mpr (eq ▸ hd),?_⟩
    intro d hd hne
    let x := firstClone N d
    have hx : x ∈ cloneBlock N 0 d := first_mem _ _ hN
    have hxc : x ≠ c := by rintro rfl; exact hne (small_block _ _ _ _ hc hx)
    have h := hwin x (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨d,List.mem_toFinset.mp hd,hx⟩)) hxc
    rwa [selected_margin hN hne hx hself,selected_margin hN (Ne.symm hne) hself hx] at h
  · rintro ⟨hm,hwin⟩
    refine ⟨List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c,List.mem_toFinset.mp hm,hself⟩),?_⟩
    intro x hx hne
    obtain ⟨d,hd,hxd⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    have hdc : d ≠ c := by rintro rfl; simp_all [cloneBlock]
    rw [selected_margin hN hdc hxd hself,selected_margin hN (Ne.symm hdc) hself hxd]
    exact hwin d (List.mem_toFinset.mpr hd) hdc

end VHC.YoungControl


namespace VHC.YoungControl

/-- The graph-ballot criterion after all cyclic cloning and voter selection. -/
theorem selected_contender_criterion (tests : List (List ℕ)) (bad : ℕ → Bool)
    (S : List Bool) (A : List ℕ) (N c : ℕ) (rows : List (List ℕ × ℕ))
    (hN : 0 < N) (hc : c < 2)
    (hrows : rows.map Prod.fst = S.map (supportBallot tests.length) ++
      A.map (fun u => vertexBallot tests (bad u) u)) :
    WeakCondorcet ((List.range (5+tests.length)).flatMap (cloneBlock N 0)).toFinset
      (rows.map (fun r => r.1.flatMap (cloneBlock N r.2))) c ↔
      S.length = A.length ∧ (c = 0 → (A.filter bad).length = 0) ∧
      ∀ i < tests.length, (A.filter (fun u => (tests.getD i []).contains u)).length ≤
        (S.filter id).length := by
  change WeakCondorcet _ (expandSelected N rows) c ↔ _
  have hr : (List.range (5+tests.length)).toFinset = Finset.range (5+tests.length) := by
    ext d; simp
  rw [selected_weak_iff hN hc, hrows, hr]
  exact Logical.logical_weak_iff tests bad S A hc

end VHC.YoungControl

open VHC VHC.YoungControl in
theorem solution (tests : List (List ℕ)) (bad : ℕ → Bool)
    (S : List Bool) (A : List ℕ) (N c : ℕ) (rows : List (List ℕ × ℕ))
    (hN : 0 < N) (hc : c < 2)
    (hrows : rows.map Prod.fst = S.map (supportBallot tests.length) ++
      A.map (fun u => vertexBallot tests (bad u) u)) :
    WeakCondorcet ((List.range (5+tests.length)).flatMap (cloneBlock N 0)).toFinset
      (rows.map (fun r => r.1.flatMap (cloneBlock N r.2))) c ↔
      S.length = A.length ∧ (c = 0 → (A.filter bad).length = 0) ∧
      ∀ i < tests.length, (A.filter (fun u => (tests.getD i []).contains u)).length ≤
        (S.filter id).length := selected_contender_criterion tests bad S A N c rows hN hc hrows
