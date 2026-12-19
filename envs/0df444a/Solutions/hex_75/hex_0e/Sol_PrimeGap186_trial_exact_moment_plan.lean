-- Prove2me | solution 1 for PrimeGap186.trial_exact_moment_plan
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:12:38.980131+00:00
-- url     : https://prove2.me/submissions/1b0592b8-276a-4bc5-b44f-152a330c203f

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_36.hex_c5.Thm_PrimeGap186_trial_labelled_moment_split
import Theorems.hex_64.hex_ac.Thm_PrimeGap186_trial_moment_single_coordinate
open MeasureTheory Set PrimeGap186
namespace PrimeGap186.Circuit
abbrev Tag := ℕ × List ℕ
abbrev Term := ℕ × ℕ × ℕ
def scale (x : Tag) : ℕ := if x.2 = [] then 1 else x.1
def raw (x : Tag) : List (Tag × Tag) :=
  match x.2 with
  | [] => [((x.1-1,[]),(1,[]))]
  | e::s =>
    let splits := s.foldr (fun a (l : List (ℕ × List ℕ)) =>
      l.map (fun p => (p.1,a::p.2)) ++ l.map (fun p => (a+p.1,p.2))) [(0,[])]
    splits.map (fun p => ((1,[e+p.1]),(x.1-1,p.2)))
def unroll (tag : ℕ → Tag) (n : ℕ) (l : List Term) : List (Tag × Tag) :=
  l.flatMap (fun p => List.replicate (p.2.2/n) (tag p.1,tag p.2.1))
lemma collectRows (tag : ℕ → Tag) (n : ℕ) (l : List Term) (f : Tag × Tag → ℝ)
    (h : ∀ p ∈ l, p.2.2/n*n = p.2.2) :
    (n:ℝ) * ((unroll tag n l).map f).sum =
      ∑ i : Fin l.length, ((l.get i).2.2 : ℝ) * f (tag (l.get i).1,tag (l.get i).2.1) := by
  let g := fun p : Term => (p.2.2:ℝ) * f (tag p.1,tag p.2.1)
  have he : (l.map g).sum = ∑ i : Fin l.length, g (l.get i) := by
    calc
      _ = ((List.ofFn l.get).map g).sum := by rw [List.ofFn_get]
      _ = _ := by rw [List.map_ofFn,List.sum_ofFn];rfl
  change _ = ∑ i : Fin l.length, g (l.get i)
  rw [←he]
  clear he
  induction l with
  | nil => simp [unroll]
  | cons p l ih =>
    have hp : (n : ℝ)*((p.2.2/n : ℕ):ℝ) = p.2.2 := by
      rw [mul_comm,←Nat.cast_mul,h p (by simp)]
    have hi := ih (fun q hq => h q (by simp [hq]))
    unfold unroll at hi ⊢
    simp only [List.flatMap_cons,List.map_append,List.map_replicate,List.sum_append,
      List.sum_replicate,nsmul_eq_mul,List.map_cons,List.sum_cons,mul_add,hi,←mul_assoc,hp]
    rfl

lemma reverseRow (N d r : ℕ) (hr : r < N) (a : Fin N → ℝ)
    (M : ℕ → ℕ → Multiset ℕ → ℝ)
    (h1 : ∀ j : Fin N, M 1 j.val 0 = a j)
    (h : M (d+1) r 0 = ∑ j : Fin N with j.val ≤ r, a j * M d (r-j.val) 0) :
    M (d+1) r 0 = ∑ i ∈ Finset.range (r+1), M d i 0 * M 1 (r-i) 0 := by
  rw [h]
  refine Finset.sum_bij (fun j _ => r-j.val) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj he
    have := (Finset.mem_filter.mp hi).2
    have := (Finset.mem_filter.mp hj).2
    apply Fin.ext
    omega
  · intro i hi
    have := Finset.mem_range.mp hi
    exact ⟨⟨r-i,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp;omega⟩,by dsimp;omega⟩
  · intro j hj
    have := (Finset.mem_filter.mp hj).2
    rw [show r-(r-j.val) = j.val by omega,h1,mul_comm]
end PrimeGap186.Circuit
open PrimeGap186.Circuit

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem solution (N : ℕ) (a t : Fin N → ℝ) :
    let M := fun n => Nat.rec (motive := fun _ => ℕ → Multiset ℕ → ℝ)
        (fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0)
        (fun _ m r s => ∑ j : Fin N with j.val ≤ r, a j *
          (s.antidiagonal.map (fun p =>
            (p.1.map (fun v => t j ^ v)).prod * m (r - j.val) p.2)).sum) n
    let plan : List (List (ℕ × ℕ × ℕ)) := [
      [],
      [],
      [],
      [],
      [],
      [],
      [],
      [],
      [],
      [],
      [],
      [],
      [],
      [(0,0,1)],
      [(13,0,1)],
      [(14,0,1)],
      [(15,0,1)],
      [(16,0,1)],
      [(17,0,1)],
      [(18,0,1)],
      [(19,0,1)],
      [(20,0,1)],
      [(21,0,1)],
      [(22,0,1)],
      [(23,0,1)],
      [(24,0,1)],
      [(25,0,1)],
      [(26,0,1)],
      [(27,0,1)],
      [(28,0,1)],
      [(29,0,1)],
      [(30,0,1)],
      [(31,0,1)],
      [(32,0,1)],
      [(33,0,1)],
      [(34,0,1)],
      [(35,0,1)],
      [(36,0,1)],
      [(37,0,1)],
      [(38,0,1)],
      [(39,0,1)],
      [(40,0,1)],
      [(41,0,1)],
      [(42,0,1)],
      [(43,0,1)],
      [(44,0,1)],
      [(45,0,1)],
      [(46,0,1)],
      [(47,0,1)],
      [(48,0,1)],
      [(49,0,1)],
      [(50,0,1)],
      [(2,50,40)],
      [(3,50,40)],
      [(4,50,40)],
      [(5,50,40)],
      [(6,50,40)],
      [(2,49,39)],
      [(2,57,40), (4,50,40)],
      [(3,57,40), (5,50,40)],
      [(4,57,40), (6,50,40)],
      [(3,49,39)],
      [(3,61,40), (6,50,40)],
      [(2,48,38)],
      [(2,63,39), (4,49,39)],
      [(2,64,40), (4,57,80), (6,50,40)],
      [(5,57,40), (7,50,40)],
      [(6,57,40), (8,50,40)],
      [(3,64,40), (5,57,80), (7,50,40)],
      [(4,64,40), (6,57,80), (8,50,40)],
      [(3,63,39), (5,49,39)],
      [(3,70,40), (6,57,40), (5,61,40), (8,50,40)],
      [(2,47,37)],
      [(2,72,38), (4,48,38)],
      [(2,73,39), (4,63,78), (6,49,39)],
      [(2,74,40), (4,64,120), (6,57,120), (8,50,40)],
      [(4,61,40), (7,50,40)],
      [(5,61,40), (8,50,40)],
      [(6,61,40), (9,50,40)],
      [(4,70,40), (7,57,40), (6,61,40), (9,50,40)],
      [(3,48,38)],
      [(3,80,39), (6,49,39)],
      [(3,81,40), (6,61,80), (9,50,40)],
      [(3,74,40), (5,64,120), (7,57,120), (9,50,40)],
      [(4,49,39)],
      [(4,84,40), (8,50,40)],
      [(5,84,40), (9,50,40)],
      [(6,84,40), (10,50,40)],
      [(4,63,39), (6,49,39)],
      [(4,88,40), (8,57,40), (6,84,40), (10,50,40)],
      [(4,81,40), (7,61,80), (10,50,40)],
      [(4,74,40), (6,64,120), (8,57,120), (10,50,40)],
      [(5,49,39)],
      [(5,92,40), (10,50,40)],
      [(6,92,40), (11,50,40)],
      [(5,64,40), (7,57,80), (9,50,40)],
      [(5,70,40), (8,57,40), (7,61,40), (10,50,40)],
      [(5,88,40), (9,57,40), (7,84,40), (11,50,40)],
      [(5,81,40), (8,61,80), (11,50,40)],
      [(5,74,40), (7,64,120), (9,57,120), (11,50,40)],
      [(6,49,39)],
      [(6,100,40), (12,50,40)],
      [(6,64,40), (8,57,80), (10,50,40)],
      [(6,70,40), (9,57,40), (8,61,40), (11,50,40)],
      [(6,88,40), (10,57,40), (8,84,40), (12,50,40)],
      [(6,81,40), (9,61,80), (12,50,40)],
      [(6,74,40), (8,64,120), (10,57,120), (12,50,40)],
      [(3,73,39), (5,63,78), (7,49,39)],
      [(3,107,40), (6,64,40), (5,70,80), (8,57,80), (7,61,40), (10,50,40)],
      [(2,46,36)],
      [(2,109,37), (4,47,37)],
      [(2,110,38), (4,72,76), (6,48,38)],
      [(2,111,39), (4,73,117), (6,63,117), (8,49,39)],
      [(2,112,40), (4,74,160), (6,64,240), (8,57,160), (10,50,40)],
      [(4,107,40), (7,64,40), (6,70,80), (9,57,80), (8,61,40), (11,50,40)],
      [(3,72,38), (5,48,38)],
      [(3,115,39), (6,63,39), (5,80,39), (8,49,39)],
      [(3,116,40), (6,70,80), (9,57,40), (5,81,40), (8,61,80), (11,50,40)],
      [(3,112,40), (5,74,160), (7,64,240), (9,57,160), (11,50,40)],
      [(4,73,39), (6,63,78), (8,49,39)],
      [(4,119,40), (8,64,40), (6,88,80), (10,57,80), (8,84,40), (12,50,40)],
      [(4,116,40), (7,70,80), (10,57,40), (6,81,40), (9,61,80), (12,50,40)],
      [(4,112,40), (6,74,160), (8,64,240), (10,57,160), (12,50,40)],
      [(3,47,37)],
      [(3,123,38), (6,48,38)],
      [(3,124,39), (6,80,78), (9,49,39)],
      [(3,125,40), (6,81,120), (9,61,120), (12,50,40)],
      [(3,111,39), (5,73,117), (7,63,117), (9,49,39)],
      [(3,127,40), (6,74,40), (5,107,120), (8,64,120), (7,70,120), (10,57,120), (9,61,40), (12,50,40)],
      [(2,45,35)],
      [(2,129,36), (4,46,36)],
      [(2,130,37), (4,109,74), (6,47,37)],
      [(2,131,38), (4,110,114), (6,72,114), (8,48,38)],
      [(2,132,39), (4,111,156), (6,73,234), (8,63,156), (10,49,39)],
      [(2,133,40), (4,112,200), (6,74,400), (8,64,400), (10,57,200), (12,50,40)]]
    let labels : List (ℕ × List ℕ) := [
      (1,[]),
      (1,[1]),
      (1,[2]),
      (1,[3]),
      (1,[4]),
      (1,[5]),
      (1,[6]),
      (1,[7]),
      (1,[8]),
      (1,[9]),
      (1,[10]),
      (1,[11]),
      (1,[12]),
      (2,[]),
      (3,[]),
      (4,[]),
      (5,[]),
      (6,[]),
      (7,[]),
      (8,[]),
      (9,[]),
      (10,[]),
      (11,[]),
      (12,[]),
      (13,[]),
      (14,[]),
      (15,[]),
      (16,[]),
      (17,[]),
      (18,[]),
      (19,[]),
      (20,[]),
      (21,[]),
      (22,[]),
      (23,[]),
      (24,[]),
      (25,[]),
      (26,[]),
      (27,[]),
      (28,[]),
      (29,[]),
      (30,[]),
      (31,[]),
      (32,[]),
      (33,[]),
      (34,[]),
      (35,[]),
      (36,[]),
      (37,[]),
      (38,[]),
      (39,[]),
      (40,[]),
      (40,[2]),
      (40,[3]),
      (40,[4]),
      (40,[5]),
      (40,[6]),
      (39,[2]),
      (40,[2, 2]),
      (40,[3, 2]),
      (40,[4, 2]),
      (39,[3]),
      (40,[3, 3]),
      (38,[2]),
      (39,[2, 2]),
      (40,[2, 2, 2]),
      (40,[5, 2]),
      (40,[6, 2]),
      (40,[3, 2, 2]),
      (40,[4, 2, 2]),
      (39,[3, 2]),
      (40,[3, 3, 2]),
      (37,[2]),
      (38,[2, 2]),
      (39,[2, 2, 2]),
      (40,[2, 2, 2, 2]),
      (40,[4, 3]),
      (40,[5, 3]),
      (40,[6, 3]),
      (40,[4, 3, 2]),
      (38,[3]),
      (39,[3, 3]),
      (40,[3, 3, 3]),
      (40,[3, 2, 2, 2]),
      (39,[4]),
      (40,[4, 4]),
      (40,[5, 4]),
      (40,[6, 4]),
      (39,[4, 2]),
      (40,[4, 4, 2]),
      (40,[4, 3, 3]),
      (40,[4, 2, 2, 2]),
      (39,[5]),
      (40,[5, 5]),
      (40,[6, 5]),
      (40,[5, 2, 2]),
      (40,[5, 3, 2]),
      (40,[5, 4, 2]),
      (40,[5, 3, 3]),
      (40,[5, 2, 2, 2]),
      (39,[6]),
      (40,[6, 6]),
      (40,[6, 2, 2]),
      (40,[6, 3, 2]),
      (40,[6, 4, 2]),
      (40,[6, 3, 3]),
      (40,[6, 2, 2, 2]),
      (39,[3, 2, 2]),
      (40,[3, 3, 2, 2]),
      (36,[2]),
      (37,[2, 2]),
      (38,[2, 2, 2]),
      (39,[2, 2, 2, 2]),
      (40,[2, 2, 2, 2, 2]),
      (40,[4, 3, 2, 2]),
      (38,[3, 2]),
      (39,[3, 3, 2]),
      (40,[3, 3, 3, 2]),
      (40,[3, 2, 2, 2, 2]),
      (39,[4, 2, 2]),
      (40,[4, 4, 2, 2]),
      (40,[4, 3, 3, 2]),
      (40,[4, 2, 2, 2, 2]),
      (37,[3]),
      (38,[3, 3]),
      (39,[3, 3, 3]),
      (40,[3, 3, 3, 3]),
      (39,[3, 2, 2, 2]),
      (40,[3, 3, 2, 2, 2]),
      (35,[2]),
      (36,[2, 2]),
      (37,[2, 2, 2]),
      (38,[2, 2, 2, 2]),
      (39,[2, 2, 2, 2, 2]),
      (40,[2, 2, 2, 2, 2, 2])]
    let tag := fun i => labels.getD i (0,[])
    let X := fun k r => M (tag k).1 r (tag k).2
    ∀ k, 13 ≤ k → k < 135 → ∀ r < N,
      X k r = ∑ j : Fin (plan.getD k []).length,
        let e := (plan.getD k []).get j
        (e.2.2:ℝ) * ∑ i ∈ Finset.range (r+1), X e.1 i * X e.2.1 (r-i) := by
  intro M plan labels tag X
  have cert : ∀ i ∈ List.range 135, 13 ≤ i →
      2 ≤ (tag i).1 ∧
      (∀ p ∈ plan.getD i [], (p.2.2 / scale (tag i)) * scale (tag i) = p.2.2) ∧
      (raw (tag i)).Perm (unroll tag (scale (tag i)) (plan.getD i [])) := by
    unfold tag labels plan
    decide
  intro k hk hk' r hr
  let F := fun p : Tag × Tag => ∑ i ∈ Finset.range (r+1),
    M p.1.1 i p.1.2 * M p.2.1 (r-i) p.2.2
  have recEq (x : Tag) (hx : 2 ≤ x.1) :
      M x.1 r x.2 = (scale x:ℝ) * ((raw x).map F).sum := by
    rcases x with ⟨n,l⟩
    cases n with
    | zero => simp at hx
    | succ d =>
      cases l with
      | nil =>
        have h1 (j : Fin N) : M 1 j.val 0 = a j := by
          have g : M 1 j.val 0 = _ := trial_moment_single_coordinate N a t j 0
          simpa using g
        have h : M (d+1) r 0 = ∑ j : Fin N with j.val ≤ r, a j * M d (r-j.val) 0 := by
          simp [M]
        simpa [scale,raw,F] using reverseRow N d r hr a M h1 h
      | cons e s =>
        have g := trial_labelled_moment_split N d r e hr a t s
        simp only [scale,raw,List.cons_ne_nil,if_false,Nat.succ_sub_one,List.map_map,Function.comp_def]
        exact g
  obtain ⟨hd,hw,hperm⟩ := cert k (List.mem_range.mpr hk') hk
  unfold X
  rw [recEq (tag k) hd,(hperm.map F).sum_eq]
  exact collectRows tag (scale (tag k)) (plan.getD k []) F hw
