-- Prove2me | solution 1 for VHC.YoungControl.graph_scores_iff_independent
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T21:27:44.260064+00:00
-- url     : https://prove2.me/submissions/b96bd80d-a501-443e-b735-16bcdca86c52

import Theorems.hex_0d.hex_a8.Thm_VHC_YoungControl_clone_cross_preference
import Definitions.hex_a9.hex_ab.Def_VHC_YoungScoreComparison
import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
import Theorems.hex_c7.hex_40.Thm_VHC_YoungControl_graphElection_complete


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

def Represents (N : ℕ) (profile logical : List (List ℕ)) : Prop :=
  ∃ rows, profile = expandSelected N rows ∧ rows.map Prod.fst = logical

namespace Represents

theorem clones (N offset : ℕ) (B : List (List ℕ)) : Represents N (cloneBallots N offset B) B := by
  let rows := B.zipIdx.map (fun r => (r.1, offset+r.2))
  refine ⟨rows,?_,?_⟩
  · simp [rows,cloneBallots,expandSelected,List.map_map,Function.comp_def]
  · simpa [rows,List.map_map,Function.comp_def] using List.zipIdx_map_fst 0 B

theorem len {N : ℕ} {B L : List (List ℕ)} (h : Represents N B L) : B.length = L.length := by
  obtain ⟨rows,rfl,rfl⟩ := h; simp [expandSelected]

theorem append {N : ℕ} {B D L M : List (List ℕ)} (h : Represents N B L) (g : Represents N D M) :
    Represents N (B++D) (L++M) := by
  obtain ⟨r,rfl,rfl⟩ := h; obtain ⟨s,rfl,rfl⟩ := g
  exact ⟨r++s,by simp [expandSelected],by simp⟩

theorem decode {N : ℕ} {B L W : List (List ℕ)} (h : Represents N B L) (hs : W.Sublist B) :
    ∃ M, M.Sublist L ∧ Represents N W M := by
  obtain ⟨rows,rfl,rfl⟩ := h
  obtain ⟨r,hr,rfl⟩ := List.sublist_map_iff.mp hs
  exact ⟨r.map Prod.fst,hr.map _,r,rfl,rfl⟩

theorem encode {N : ℕ} {B L M : List (List ℕ)} (h : Represents N B L) (hs : M.Sublist L) :
    ∃ W, W.Sublist B ∧ Represents N W M := by
  obtain ⟨rows,rfl,rfl⟩ := h
  obtain ⟨r,hr,rfl⟩ := List.sublist_map_iff.mp hs
  exact ⟨expandSelected N r,hr.map _,r,rfl,rfl⟩

end Represents
end VHC.YoungControl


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


namespace VHC.YoungControl

/-- Lift a pair of logical voter selections back to their original rotations.
This characterizes all attainable scores, including the empty subelectorate. -/
theorem attainable_score_iff (tests : List (List ℕ)) (bad : ℕ → Bool)
    (S : List Bool) (A : List ℕ) (N c s : ℕ) (rows : List (List ℕ × ℕ))
    (hN : 0 < N) (hc : c < 2)
    (hrows : rows.map Prod.fst = Logical.logicalProfile tests bad S A) :
    (∃ W, W.Sublist (expandSelected N rows) ∧ W.length = s ∧
      WeakCondorcet ((List.range (5+tests.length)).flatMap (cloneBlock N 0)).toFinset W c) ↔
      ∃ S' : List Bool, S'.Sublist S ∧ ∃ A' : List ℕ, A'.Sublist A ∧
        s = 2*A'.length ∧ S'.length = A'.length ∧ (c = 0 → (A'.filter bad).length = 0) ∧
        ∀ i < tests.length, (A'.filter (fun u => (tests.getD i []).contains u)).length ≤
          (S'.filter id).length := by
  constructor
  · rintro ⟨W,hW,hlen,hwin⟩
    obtain ⟨R,hR,rfl⟩ := List.sublist_map_iff.mp hW
    have hr := hR.map Prod.fst
    rw [hrows] at hr
    obtain ⟨L,B,hsplit,hL,hB⟩ := List.sublist_append_iff.mp hr
    obtain ⟨S',hS,rfl⟩ := List.sublist_map_iff.mp hL
    obtain ⟨A',hA,rfl⟩ := List.sublist_map_iff.mp hB
    obtain ⟨bal,rest⟩ := (selected_contender_criterion tests bad S' A' N c R hN hc hsplit).mp hwin
    have hlen' := congrArg List.length hsplit
    simp only [List.length_map,List.length_append] at hlen hlen'
    exact ⟨S',hS,A',hA,by omega,bal,rest⟩
  · rintro ⟨S',hS,A',hA,size,bal,rest⟩
    have hs := (hS.map (supportBallot tests.length)).append
      (hA.map (fun u => vertexBallot tests (bad u) u))
    have hsub : (Logical.logicalProfile tests bad S' A').Sublist (rows.map Prod.fst) := by
      rw [hrows]; exact hs
    obtain ⟨R,hR,hsplit⟩ := List.sublist_map_iff.mp hsub
    have hlen := congrArg List.length hsplit
    simp only [Logical.logicalProfile,List.length_map,List.length_append] at hlen
    refine ⟨expandSelected N R,hR.map _,?_,?_⟩
    · simp only [expandSelected,List.length_map] <;> omega
    · exact (selected_contender_criterion tests bad S' A' N c R hN hc hsplit.symm).mpr ⟨bal,rest⟩

end VHC.YoungControl


namespace VHC.YoungControl

private theorem short_iff (l : List ℕ) (hn : l.Nodup) :
    l.length ≤ 1 ↔ ∀ x ∈ l, ∀ y ∈ l, x = y := by
  cases l with
  | nil => simp
  | cons a l =>
    cases l with
    | nil => simp
    | cons b l =>
      have ab : a ≠ b := by
        intro h; subst b; simpa using hn
      constructor
      · simp
      · intro all
        exact False.elim (ab (all a (by simp) b (by simp)))

private theorem index_iff {α : Type} (xs : List α) (defaultVal : α) (P : α → Prop) :
    (∀ i < xs.length, P (xs.getD i defaultVal)) ↔ ∀ x ∈ xs, P x := by
  constructor
  · intro h x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    simpa [hi] using h i hi
  · intro h i hi
    simpa [hi] using h xs[i] (List.getElem_mem hi)

theorem graph_test_one (V : List ℕ) (E : List (ℕ × ℕ)) (A : List ℕ)
    (hE : Loopless E) (hA : A.Nodup) (hv : A.toFinset ⊆ V.toFinset) :
    (∀ i < (graphTests V E).length,
      (A.filter (fun u => ((graphTests V E).getD i []).contains u)).length ≤ 1) ↔
      IsIndependent V.toFinset E A.toFinset := by
  rw [index_iff (graphTests V E) [] (fun t => (A.filter (fun u => t.contains u)).length ≤ 1)]
  constructor
  · intro h
    refine ⟨hv,?_⟩
    intro e he both
    have ht : [e.1,e.2] ∈ graphTests V E := by
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨e,he,rfl⟩
    have bound := (short_iff _ (hA.filter _)).mp (h _ ht)
    exact hE e he (bound e.1 (by simp [List.mem_toFinset.mp both.1])
      e.2 (by simp [List.mem_toFinset.mp both.2]))
  · rintro ⟨_,ind⟩ t ht
    apply (short_iff _ (hA.filter _)).mpr
    intro x hx y hy
    obtain ⟨hxA,hxt⟩ := List.mem_filter.mp hx
    obtain ⟨hyA,hyt⟩ := List.mem_filter.mp hy
    replace hxt := List.contains_iff_mem.mp hxt
    replace hyt := List.contains_iff_mem.mp hyt
    rcases List.mem_append.mp ht with vs | es
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp vs
      simp_all
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp es
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hxt hyt
      rcases hxt with rfl | rfl <;> rcases hyt with rfl | rfl <;> first | rfl |
        exact False.elim (ind e he ⟨by simpa using hxA, by simpa using hyA⟩) |
        exact False.elim (ind e he ⟨by simpa using hyA, by simpa using hxA⟩)

theorem graph_test_zero (V : List ℕ) (E : List (ℕ × ℕ)) (A : List ℕ)
    (hv : A.toFinset ⊆ V.toFinset) :
    (∀ i < (graphTests V E).length,
      (A.filter (fun u => ((graphTests V E).getD i []).contains u)).length ≤ 0) ↔ A = [] := by
  rw [index_iff (graphTests V E) [] (fun t => (A.filter (fun u => t.contains u)).length ≤ 0)]
  constructor
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u hu
    have hV : u ∈ V := by simpa using hv (List.mem_toFinset.mpr hu)
    have ht : [u] ∈ graphTests V E := List.mem_append_left _ (List.mem_map.mpr ⟨u,hV,rfl⟩)
    have hnil : A.filter (fun x => [u].contains x) = [] := by simpa using h _ ht
    have hm : u ∈ A.filter (fun x => [u].contains x) := by simp [hu]
    rw [hnil] at hm
    exact List.not_mem_nil hm
  · rintro rfl; simp

end VHC.YoungControl


namespace VHC.YoungControl

private theorem clear_iff (A : List ℕ) (bad : ℕ → Bool) :
    (A.filter bad).length = 0 ↔ ∀ u ∈ A.toFinset, bad u = false := by
  simp [List.filter_eq_nil_iff]

/-- With the special supporter present and enough ordinary supporters, the
attainable sizes are exactly twice the cardinalities of admissible independent sets. -/
theorem independent_spectrum (V : List ℕ) (E : List (ℕ × ℕ)) (bad : ℕ → Bool)
    (A : List ℕ) (m N c s : ℕ) (rows : List (List ℕ × ℕ))
    (hE : Loopless E) (hn : A.Nodup) (hV : A.toFinset ⊆ V.toFinset)
    (hm : A.length ≤ m) (hN : 0 < N) (hc : c < 2)
    (hr : rows.map Prod.fst = Logical.logicalProfile (graphTests V E) bad
      (true :: List.replicate m false) A) :
    (∃ W, W.Sublist (expandSelected N rows) ∧ W.length = s ∧
      WeakCondorcet ((List.range (5+(graphTests V E).length)).flatMap (cloneBlock N 0)).toFinset W c) ↔
      ∃ I : Finset ℕ, IsIndependent A.toFinset E I ∧
        (c = 0 → ∀ u ∈ I, bad u = false) ∧ s = 2*I.card := by
  rw [attainable_score_iff _ _ _ _ _ _ _ _ hN hc hr]
  constructor
  · rintro ⟨T,hT,B,hB,size,_,good,lim⟩
    have sub : B.toFinset ⊆ A.toFinset := fun _ hu => List.mem_toFinset.mpr (hB.subset (List.mem_toFinset.mp hu))
    have cap := (hT.filter id).length_le
    have cap1 : (T.filter id).length ≤ 1 := by simpa using cap
    have ind := (graph_test_one V E B hE (hn.sublist hB) (sub.trans hV)).mp
      (fun i hi => le_trans (lim i hi) cap1)
    refine ⟨B.toFinset, ⟨sub,ind.2⟩, fun hz => (clear_iff B bad).mp (good hz),?_⟩
    rwa [List.toFinset_card_of_nodup (hn.sublist hB)]
  · rintro ⟨I,hI,good,size⟩
    let B := A.filter (fun u => decide (u ∈ I))
    have hB : B.Sublist A := List.filter_sublist
    have hBI : B.toFinset = I := by
      ext u
      simp only [B,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (hI.1 h),h⟩⟩
    have nB := hn.sublist hB
    have cardB : I.card = B.length := hBI ▸ List.toFinset_card_of_nodup nB
    have safe : c = 0 → (B.filter bad).length = 0 := by
      intro hz; apply (clear_iff B bad).mpr; rw [hBI]; exact good hz
    have hcut : IsIndependent V.toFinset E B.toFinset := by
      rw [hBI]; exact ⟨hI.1.trans hV,hI.2⟩
    have lim := (graph_test_one V E B hE nB hcut.1).mpr hcut
    by_cases empty : B = []
    · refine ⟨[],List.nil_sublist _,B,hB,?_,?_,safe,?_⟩
      · omega
      · simp [empty]
      · simp [empty]
    · let T := true :: List.replicate (B.length-1) false
      have pos : 0 < B.length := List.length_pos_iff.mpr empty
      have ht : T.Sublist (true :: List.replicate m false) :=
        List.Sublist.cons_cons _ ((List.replicate_sublist_replicate _).mpr (by have := hB.length_le <;> omega))
      refine ⟨T,ht,B,hB,by omega,?_,safe,?_⟩
      · simp [T] <;> omega
      · simpa [T] using lim

end VHC.YoungControl


namespace VHC.YoungControl

/-- A maximum independent set whose voters all rank the preferred candidate
above the neighbor-test candidate. -/
def avoidsNeighbors (S : Finset ℕ) (E : List (ℕ × ℕ)) (v : ℕ) : Prop :=
  ∃ I, IsIndependent S E I ∧ I.Nonempty ∧ (∀ u ∈ I, adjacentTo E v u = false) ∧
    ∀ J, IsIndependent S E J → J.card ≤ I.card

theorem avoids_of_inMax {S : Finset ℕ} {E : List (ℕ × ℕ)} {v : ℕ}
    (h : InMaxIndependent S E v) : avoidsNeighbors S E v := by
  obtain ⟨I,hI,hv,hmax⟩ := h
  refine ⟨I,hI,⟨v,hv⟩,?_,hmax⟩
  intro u hu
  have h₁ : (v,u) ∉ E := fun he => hI.2 (v,u) he ⟨hv,hu⟩
  have h₂ : (u,v) ∉ E := fun he => hI.2 (u,v) he ⟨hu,hv⟩
  simp [adjacentTo,h₁,h₂]

/-- A successful voter deletion may remove the distinguished vertex ballot.
Restoring the vertex lifts a maximum neighbor-free set to a maximum set
containing that vertex, and consumes no further deletion budget. -/
theorem restore_vertex {S : Finset ℕ} {E : List (ℕ × ℕ)} {v : ℕ} (hloop : Loopless E)
    (h : avoidsNeighbors S E v) : InMaxIndependent (insert v S) E v := by
  obtain ⟨I,hI,_,hfree,hmax⟩ := h
  by_cases hv : v ∈ I
  · simpa [Finset.insert_eq_of_mem (hI.1 hv)] using
      (show InMaxIndependent S E v from ⟨I,hI,hv,hmax⟩)
  · have hInd : IsIndependent (insert v S) E (insert v I) := by
      refine ⟨Finset.insert_subset_insert _ hI.1,?_⟩
      rintro ⟨a,b⟩ he ⟨ha,hb⟩
      change a ∈ insert v I at ha
      change b ∈ insert v I at hb
      rcases Finset.mem_insert.mp ha with ea | ha
      · subst a
        rcases Finset.mem_insert.mp hb with eb | hb
        · subst b
          exact hloop _ he rfl
        · have hf := hfree b hb
          simp [adjacentTo,he] at hf
      · rcases Finset.mem_insert.mp hb with eb | hb
        · subst b
          have hf := hfree a ha
          simp [adjacentTo,he] at hf
        · exact hI.2 _ he ⟨ha,hb⟩
    refine ⟨insert v I,hInd,Finset.mem_insert_self ..,?_⟩
    intro J hJ
    have herase : IsIndependent S E (J.erase v) := by
      constructor
      · intro u hu
        have ⟨hne,hm⟩ := Finset.mem_erase.mp hu
        exact (Finset.mem_insert.mp (hJ.1 hm)).resolve_left hne
      · intro e he hm
        exact hJ.2 e he ⟨Finset.mem_of_mem_erase hm.1,Finset.mem_of_mem_erase hm.2⟩
    have bound := hmax _ herase
    rw [Finset.card_insert_of_notMem hv]
    by_cases hj : v ∈ J
    · rw [Finset.card_erase_of_mem hj] at bound <;> omega
    · rw [Finset.erase_eq_of_notMem hj] at bound <;> omega

theorem inMax_iff_avoids {S : Finset ℕ} {E : List (ℕ × ℕ)} {v : ℕ}
    (hloop : Loopless E) (hv : v ∈ S) : InMaxIndependent S E v ↔ avoidsNeighbors S E v := by
  refine ⟨avoids_of_inMax,?_⟩
  intro h
  simpa [Finset.insert_eq_of_mem hv] using restore_vertex hloop h

theorem deletion_iff_avoids (V : List ℕ) (E : List (ℕ × ℕ)) (k v : ℕ) :
    ISMemberDelete (V,E,k,v) ↔ Loopless E ∧ v ∈ V ∧
      ∃ D : Finset ℕ, D ⊆ V.toFinset ∧ D.card ≤ k ∧ avoidsNeighbors (V.toFinset \ D) E v := by
  constructor
  · rintro ⟨hl,hv,D,hD,hk,h⟩
    exact ⟨hl,hv,D,hD,hk,avoids_of_inMax h⟩
  · rintro ⟨hl,hv,D,hD,hk,h⟩
    refine ⟨hl,hv,D.erase v,fun u hu => hD (Finset.mem_of_mem_erase hu),?_,?_⟩
    · exact le_trans (Finset.card_le_card (Finset.erase_subset ..)) hk
    · have eq : V.toFinset \ D.erase v = insert v (V.toFinset \ D) := by
        ext u
        by_cases e : u = v <;> simp_all
      rw [eq]
      exact restore_vertex hl h

end VHC.YoungControl


namespace VHC.YoungControl

theorem score_iff_graph (V : List ℕ) (E : List (ℕ × ℕ)) (v : ℕ)
    (A : List ℕ) (m N : ℕ) (rows : List (List ℕ × ℕ))
    (hE : Loopless E) (hn : A.Nodup) (hV : A.toFinset ⊆ V.toFinset)
    (hm : A.length ≤ m) (hN : 0 < N)
    (hr : rows.map Prod.fst = Logical.logicalProfile (graphTests V E) (adjacentTo E v)
      (true :: List.replicate m false) A) :
    scoreTest ((List.range (5+(graphTests V E).length)).flatMap (cloneBlock N 0)).toFinset
      (expandSelected N rows) 0 ↔ avoidsNeighbors A.toFinset E v := by
  have spec (c s : ℕ) (hc : c < 2) :=
    independent_spectrum V E (adjacentTo E v) A m N c s rows hE hn hV hm hN hc hr
  constructor
  · rintro ⟨sp,sq,hp,hq,h2,hqp⟩
    obtain ⟨I,hI,safe,size⟩ := (spec 0 sp (by decide)).mp hp.1
    refine ⟨I,hI,Finset.card_pos.mp (by omega),safe rfl,?_⟩
    intro J hJ
    obtain ⟨W,hW,hlen,hwin⟩ := (spec 1 (2*J.card) (by decide)).mpr
      ⟨J,hJ,by simp,rfl⟩
    have := hq.2 W hW hwin
    omega
  · rintro ⟨I,hI,hpos,safe,bound⟩
    have attain (c : ℕ) (hc : c < 2) :=
      (spec c (2*I.card) hc).mpr ⟨I,hI,fun _ => safe,rfl⟩
    have maximal (c : ℕ) (hc : c < 2) : IsYoungScore ((List.range (5+(graphTests V E).length)).flatMap (cloneBlock N 0)).toFinset (expandSelected N rows) c (2*I.card) := by
      refine ⟨attain c hc,?_⟩
      intro W hW hwin
      obtain ⟨J,hJ,_,eq⟩ := (spec c W.length hc).mp ⟨W,hW,rfl,hwin⟩
      have := bound J hJ
      omega
    have := Finset.card_pos.mpr hpos
    exact ⟨_,_,maximal 0 (by decide),maximal 1 (by decide),by omega,le_rfl⟩

theorem no_special (V : List ℕ) (E : List (ℕ × ℕ)) (v : ℕ)
    (A : List ℕ) (m N : ℕ) (rows : List (List ℕ × ℕ))
    (hV : A.toFinset ⊆ V.toFinset) (hN : 0 < N)
    (hr : rows.map Prod.fst = Logical.logicalProfile (graphTests V E) (adjacentTo E v)
      (List.replicate m false) A) :
    ¬ scoreTest ((List.range (5+(graphTests V E).length)).flatMap (cloneBlock N 0)).toFinset
      (expandSelected N rows) 0 := by
  rintro ⟨sp,_,hp,_,h2,_⟩
  obtain ⟨T,hT,B,hB,size,_,_,lim⟩ :=
    (attainable_score_iff _ _ _ _ N 0 sp rows hN (by decide) hr).mp hp.1
  have hb : B.toFinset ⊆ V.toFinset := fun _ h =>
    hV (List.mem_toFinset.mpr (hB.subset (List.mem_toFinset.mp h)))
  have cap := (hT.filter id).length_le
  have zero : (T.filter id).length ≤ 0 := by simpa using cap
  have eq := (graph_test_zero V E B hb).mp (fun i hi => le_trans (lim i hi) zero)
  simp [eq] at size
  omega

end VHC.YoungControl


namespace VHC.YoungControl.ControlRows

def vball (V U : List ℕ) (E : List (ℕ × ℕ)) (v u : ℕ) :=
  vertexBallot (graphTests (V++U) E) (adjacentTo E v u) u

def ordinary (V U : List ℕ) := 2 * (V.length + U.length + 1)

def base (V U : List ℕ) (E : List (ℕ × ℕ)) (v : ℕ) :=
  let t := (graphTests (V++U) E).length
  (supportBallot t true :: List.replicate (ordinary V U) (supportBallot t false)) ++ V.map (vball V U E v)

def blocks (V U : List ℕ) (E : List (ℕ × ℕ)) (v : ℕ) := (base V U E v).length + U.length

def candidates (V U : List ℕ) (E : List (ℕ × ℕ)) (v : ℕ) :=
  (List.range (5+(graphTests (V++U) E).length)).flatMap (cloneBlock (blocks V U E v) 0)

theorem base_eq (V U : List ℕ) (E : List (ℕ × ℕ)) (v : ℕ) :
    base V U E v = Logical.logicalProfile (graphTests (V++U) E) (adjacentTo E v)
      (true::List.replicate (ordinary V U) false) V := by
  simp [base,Logical.logicalProfile,vball]

theorem base_length (V U : List ℕ) (E : List (ℕ × ℕ)) (v : ℕ) :
    (base V U E v).length = ordinary V U + 1 + V.length := by simp [base] <;> omega

theorem positive (V U : List ℕ) (E : List (ℕ × ℕ)) (v : ℕ) :
    0 < blocks V U E v := by rw [blocks,base_length] <;> omega

theorem preferred_mem (V U : List ℕ) (E : List (ℕ × ℕ)) (v : ℕ) :
    0 ∈ candidates V U E v := by
  apply List.mem_flatMap.mpr
  exact ⟨0,List.mem_range.mpr (by omega),by simp [cloneBlock]⟩

theorem add_rows (V U : List ℕ) (E : List (ℕ × ℕ)) (k v : ℕ)
    (hl : Loopless E) (hn : (V++U).Nodup) :
    CCAV true scoreTest (graphElection V U E k v) ↔
      ∃ A : List ℕ, A.Sublist U ∧ A.length ≤ k ∧ avoidsNeighbors (V++A).toFinset E v := by
  let N := blocks V U E v
  let R := cloneBallots N 0 (base V U E v)
  let M := cloneBallots N (base V U E v).length (U.map (vball V U E v))
  let C := candidates V U E v
  have reg : Represents N R (base V U E v) := Represents.clones .. 
  have pool : Represents N M (U.map (vball V U E v)) := Represents.clones ..
  have win (A : List ℕ) (hA : A.Sublist U) (W : List (List ℕ))
      (hW : Represents N W (A.map (vball V U E v))) :
      scoreTest C.toFinset (R++W) 0 ↔ avoidsNeighbors (V++A).toFinset E v := by
    obtain ⟨rows,eq,hr⟩ := reg.append hW
    rw [eq]
    have sub : (V++A).Sublist (V++U) := (List.Sublist.refl V).append hA
    have hRows : rows.map Prod.fst = Logical.logicalProfile (graphTests (V++U) E)
        (adjacentTo E v) (true :: List.replicate (ordinary V U) false) (V++A) := by
      rw [hr,base_eq]; simp [Logical.logicalProfile,vball,List.append_assoc]
    exact score_iff_graph (V++U) E v (V++A) (ordinary V U) N rows hl (hn.sublist sub)
      (fun _ h => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp h)))
      (by have := hA.length_le; simp [ordinary] <;> omega) (positive ..) hRows
  change (0 ∈ C ∧ (if true then CompleteVotes C.toFinset (R++M) else _) ∧
    ∃ W, W.Sublist M ∧ W.length ≤ k ∧ scoreTest C.toFinset (R++W) 0) ↔ _
  constructor
  · rintro ⟨_,_,W,hW,budget,h⟩
    obtain ⟨L,hL,hRep⟩ := pool.decode hW
    obtain ⟨A,hA,rfl⟩ := List.sublist_map_iff.mp hL
    have len := hRep.len
    simp only [List.length_map] at len
    exact ⟨A,hA,by omega,(win _ hA W hRep).mp h⟩
  · rintro ⟨A,hA,budget,h⟩
    obtain ⟨W,hW,hRep⟩ := pool.encode (hA.map (vball V U E v))
    have len := hRep.len
    simp only [List.length_map] at len
    exact ⟨preferred_mem ..,graphElection_complete V U E k v,W,hW,by omega,(win _ hA W hRep).mpr h⟩

theorem del_rows (V : List ℕ) (E : List (ℕ × ℕ)) (k v : ℕ)
    (hl : Loopless E) (hn : V.Nodup) (hk : k ≤ V.length) :
    CCDV scoreTest (candidates V [] E v,cloneBallots (blocks V [] E v) 0 (base V [] E v),k,0) ↔
      ∃ A : List ℕ, A.Sublist V ∧ V.length ≤ A.length+k ∧ avoidsNeighbors A.toFinset E v := by
  let N := blocks V [] E v
  let R := cloneBallots N 0 (base V [] E v)
  let C := candidates V [] E v
  let n := ordinary V []
  let tests := graphTests (V++[]) E
  let ballot := vball V [] E v
  let S := true :: List.replicate n false
  have reg : Represents N R (Logical.logicalProfile tests (adjacentTo E v) S V) := by
    rw [← base_eq]; exact Represents.clones ..
  have total : R.length = n+1+V.length := by
    have h := reg.len; simp [Logical.logicalProfile,S] at h <;> omega
  have win (A : List ℕ) (hA : A.Sublist V) (W : List (List ℕ)) (j : ℕ)
      (enough : A.length ≤ j) (hRep : Represents N W
        (Logical.logicalProfile tests (adjacentTo E v) (true::List.replicate j false) A)) :
      scoreTest C.toFinset W 0 ↔ avoidsNeighbors A.toFinset E v := by
    obtain ⟨rows,rfl,hr⟩ := hRep
    exact score_iff_graph (V++[]) E v A j N rows hl (hn.sublist hA)
      (fun _ hu => by simp [hA.subset (List.mem_toFinset.mp hu)]) enough (positive ..) hr
  change (0 ∈ C ∧ CompleteVotes C.toFinset R ∧
    ∃ W, W.Sublist R ∧ R.length ≤ W.length+k ∧ scoreTest C.toFinset W 0) ↔ _
  constructor
  · rintro ⟨_,_,W,hW,budget,hyes⟩
    obtain ⟨L,hL,rep⟩ := reg.decode hW
    obtain ⟨X,Y,eq,hX,hY⟩ := List.sublist_append_iff.mp hL
    obtain ⟨T,hT,rfl⟩ := List.sublist_map_iff.mp hX
    obtain ⟨A,hA,rfl⟩ := List.sublist_map_iff.mp hY
    rw [eq] at rep
    have len := rep.len
    simp only [List.length_append,List.length_map] at len
    have hcap : T.length ≤ n+1 := hT.length_le.trans_eq (by simp [S])
    refine ⟨A,hA,by omega,?_⟩
    rcases List.sublist_cons_iff.mp hT with no | ⟨Z,rfl,hZ⟩
    · obtain ⟨j,_,rfl⟩ := List.sublist_replicate_iff.mp no
      obtain ⟨rows,rfl,hr⟩ := rep
      exact False.elim (no_special (V++[]) E v A j N rows
        (fun _ hu => by simp [hA.subset (List.mem_toFinset.mp hu)]) (positive ..) hr hyes)
    · obtain ⟨j,_,rfl⟩ := List.sublist_replicate_iff.mp hZ
      simp only [List.length_cons,List.length_replicate] at len
      have lower : A.length ≤ j := by
        have hAV := hA.length_le
        dsimp [n,ordinary] at total
        omega
      exact (win _ hA _ j lower rep).mp hyes
  · rintro ⟨A,hA,budget,hyes⟩
    have sub : (Logical.logicalProfile tests (adjacentTo E v) S A).Sublist
        (Logical.logicalProfile tests (adjacentTo E v) S V) := (List.Sublist.refl _).append (hA.map _)
    obtain ⟨W,hW,rep⟩ := reg.encode sub
    have len := rep.len
    simp [Logical.logicalProfile,S] at len
    have enough : A.length ≤ n := by have := hA.length_le; dsimp [n,ordinary] <;> omega
    have hcomplete := graphElection_complete V [] E k v
    change CompleteVotes C.toFinset (R++[]) at hcomplete
    rw [List.append_nil] at hcomplete
    exact ⟨preferred_mem ..,hcomplete,W,hW,by omega,(win _ hA _ n enough rep).mpr hyes⟩

end VHC.YoungControl.ControlRows


namespace VHC.YoungControl.GraphScores
open ControlRows

private theorem clean (V : List ℕ) : V.eraseDups.Nodup := by
  have aux (xs acc : List ℕ) (h : acc.Nodup) :
      (List.eraseDupsBy.loop (· == ·) xs acc).Nodup := by
    induction xs generalizing acc with
    | nil => simpa [List.eraseDupsBy.loop] using h
    | cons x xs ih =>
      cases he : acc.any (x == ·) with
      | true => simpa [List.eraseDupsBy.loop,he] using ih acc h
      | false =>
        have hx : x ∉ acc := by
          intro hm
          have eq : acc.any (x == ·) = true := List.any_eq_true.mpr ⟨x,hm,by simp⟩
          simp_all
        simpa [List.eraseDupsBy.loop,he] using ih (x::acc) (List.nodup_cons.mpr ⟨hx,h⟩)
  exact aux V [] (by simp)

private theorem clean_set (V : List ℕ) : V.eraseDups.toFinset = V.toFinset := by
  ext x; simp [List.mem_eraseDups]

private theorem choose (V : List ℕ) (I : Finset ℕ) (h : I ⊆ V.toFinset) :
    ∃ A : List ℕ, A.Sublist V ∧ A.toFinset = I := by
  refine ⟨V.filter (fun u => decide (u ∈ I)),List.filter_sublist,?_⟩
  ext u; simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun hu => ⟨List.mem_toFinset.mp (h hu),hu⟩⟩

theorem add (x : MemberAddInput) : ISMemberAdd x ↔ CCAV true scoreTest (graphAddElection x) := by
  obtain ⟨V,U,E,k,v⟩ := x
  by_cases valid : Loopless E ∧ v ∈ V
  · let old := V.eraseDups
    let pool := U.eraseDups.filter (fun u => !(old.contains u))
    have hold : old.toFinset = V.toFinset := clean_set V
    have hpool : pool.toFinset = U.toFinset \ V.toFinset := by
      ext u; simp [pool,old,List.mem_eraseDups]
    have hclean : (old++pool).Nodup := by
      refine List.nodup_append.mpr ⟨clean _,(clean _).filter _,?_⟩
      intro a ha b hb eq
      subst b
      simp [pool,ha] at hb
    have graphEq : graphAddElection (V,U,E,k,v) = graphElection old pool E k v := if_pos valid
    rw [graphEq,add_rows _ _ _ _ _ valid.1 hclean]
    constructor
    · rintro ⟨_,_,W,hW,hk,hm⟩
      have sub : W \ V.toFinset ⊆ pool.toFinset := by
        rw [hpool]; intro u hu
        obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hu
        exact Finset.mem_sdiff.mpr ⟨hW a,b⟩
      obtain ⟨A,hA,eq⟩ := choose pool _ sub
      have card := List.toFinset_card_of_nodup (((clean _).filter _).sublist hA)
      have le := Finset.card_le_card (Finset.sdiff_subset (s := W) (t := V.toFinset))
      have unionEq : (old++A).toFinset = V.toFinset ∪ W := by
        ext u; simp only [List.toFinset_append,hold,eq,Finset.mem_union,Finset.mem_sdiff]; tauto
      refine ⟨A,hA,?_,unionEq ▸ avoids_of_inMax hm⟩
      rw [eq] at card <;> omega
    · rintro ⟨A,hA,hk,hm⟩
      have sub : A.toFinset ⊆ pool.toFinset := fun _ h => List.mem_toFinset.mpr (hA.subset (List.mem_toFinset.mp h))
      rw [hpool] at sub
      have eq : (old++A).toFinset = V.toFinset ∪ A.toFinset := by simp [hold]
      rw [eq] at hm
      refine ⟨valid.1,valid.2,A.toFinset,fun _ hu => (Finset.mem_sdiff.mp (sub hu)).1,?_,?_⟩
      · rw [List.toFinset_card_of_nodup (((clean _).filter _).sublist hA)]; exact hk
      · exact (inMax_iff_avoids valid.1 (Finset.mem_union_left _ (List.mem_toFinset.mpr valid.2))).mpr hm
  · have eq : graphAddElection (V,U,E,k,v) = ([],[],[],0,0) := if_neg valid
    rw [eq]
    exact iff_of_false (fun h => valid ⟨h.1,h.2.1⟩) (fun h => List.not_mem_nil h.1)

theorem del (x : GraphDelInput) : ISMemberDelete x ↔ CCDV scoreTest (graphDelElection x) := by
  obtain ⟨V,E,k,v⟩ := x
  by_cases valid : Loopless E ∧ v ∈ V
  · let old := V.eraseDups
    have eq : graphDelElection (V,E,k,v) =
        (candidates old [] E v, cloneBallots (blocks old [] E v) 0 (base old [] E v), min k old.length,0) :=
      if_pos valid
    rw [eq,del_rows _ _ _ _ valid.1 (clean V) (Nat.min_le_right ..),deletion_iff_avoids]
    have hold : old.toFinset = V.toFinset := clean_set V
    have len : V.toFinset.card = old.length := hold ▸ List.toFinset_card_of_nodup (clean V)
    constructor
    · rintro ⟨_,_,D,hD,hk,hm⟩
      have sub : V.toFinset \ D ⊆ old.toFinset := hold ▸ Finset.sdiff_subset
      obtain ⟨A,hA,eq⟩ := choose old _ sub
      have card := List.toFinset_card_of_nodup ((clean V).sublist hA)
      rw [eq] at card
      have ct := Finset.card_sdiff_add_card_eq_card hD
      rw [card,len] at ct
      have bound : D.card ≤ min k old.length := le_min hk (ct ▸ Nat.le_add_left _ _)
      exact ⟨A,hA,le_trans ct.symm.le (Nat.add_le_add_left bound A.length),eq ▸ hm⟩
    · rintro ⟨A,hA,hk,hm⟩
      have sub : A.toFinset ⊆ V.toFinset := by
        rw [← hold]; exact fun _ h => List.mem_toFinset.mpr (hA.subset (List.mem_toFinset.mp h))
      refine ⟨valid.1,valid.2,V.toFinset \ A.toFinset,Finset.sdiff_subset,?_,?_⟩
      · have card := List.toFinset_card_of_nodup ((clean V).sublist hA)
        have ct := Finset.card_sdiff_add_card_eq_card sub
        rw [card,len] at ct
        have hcap : old.length ≤ A.length+k := le_trans hk (Nat.add_le_add_left (Nat.min_le_left ..) _)
        omega
      · rwa [Finset.sdiff_sdiff_eq_self sub]
  · have eq : graphDelElection (V,E,k,v) = ([],[],0,0) := if_neg valid
    rw [eq]
    exact iff_of_false (fun h => valid ⟨h.1,h.2.1⟩) (fun h => List.not_mem_nil h.1)

end VHC.YoungControl.GraphScores

open VHC VHC.YoungControl in
theorem solution : (∀ x, ISMemberAdd x ↔ CCAV true scoreTest (graphAddElection x)) ∧
    (∀ x, ISMemberDelete x ↔ CCDV scoreTest (graphDelElection x)) :=
  ⟨GraphScores.add,GraphScores.del⟩
