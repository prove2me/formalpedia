-- Prove2me | solution 1 for WOW109Minimum
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T21:13:46.558353+00:00
-- url     : https://prove2.me/submissions/55eb1877-f36e-4578-b920-164fb5cbb161

import Definitions.hex_df.hex_53.Def_Wall109Residue

/-!
# Minimum order of a counterexample to Written on the Wall II, conjecture 109

The known upper bound is the join of seven isolated vertices with two triangles.
See https://github.com/chelokot/wowii-109-counterexample and the statement in
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture109.lean

This independent formalization uses legal Havel–Hakimi traces on labelled
entries and disjoint independent colour classes. See Wall109.minimum109.
The proof of Wall109.small_order covers all vertex types and all such traces.
-/


namespace Wall109
open Finset
variable {α : Type} [DecidableEq α]

variable {V C : Finset α} {d e : α → ℕ} {r : ℕ} {x : α} {D : Finset α}

lemma dropSum (hx : x ∈ V) (sub : D ⊆ V.erase x) (size : D.card = d x)
    (lower : ∀ i ∈ V.erase x, d i = e i + if i ∈ D then 1 else 0) :
    ∑ i ∈ V, d i = (∑ i ∈ V.erase x, e i) + 2*d x := by
  rw [← add_sum_erase V d hx, sum_congr rfl lower, sum_add_distrib, ← sum_filter]
  have eq : ((V.erase x).filter (· ∈ D)) = D := by
    ext i
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun h => sub h
  simp only [eq, sum_const, smul_eq_mul, mul_one, size]
  omega

lemma estimates (h : HH V d r) :
    2*V.card ≤ (∑ i ∈ V, d i) + 2*r ∧
    4*V.card ≤ (∑ i ∈ V, d i) + 6*r ∧
    (V.Nonempty → 1 ≤ r) ∧
    (r = 1 → ∀ i ∈ V, V.card ≤ d i + 1) := by
  induction h with
  | @done V d z => exact ⟨by omega,by omega,fun he => card_pos.mpr he,by intros; omega⟩
  | @step V d e r x D hx pos mx sub size top lower next ih =>
    have ns := card_pos.mpr (show V.Nonempty from ⟨x,hx⟩)
    have nc := card_erase_of_mem hx
    have ds := dropSum hx sub size lower
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < D.card by omega)
    have yr := sub hy
    refine ⟨by omega, ?_, fun _ => ih.2.2.1 ⟨y,yr⟩, ?_⟩
    · by_cases s : 2 ≤ d x
      · omega
      have u : ∑ i ∈ V, d i ≤ ∑ _i ∈ V, 1 := sum_le_sum fun i hi => by
        have := mx i hi
        omega
      simp only [sum_const, smul_eq_mul, mul_one] at u
      omega
    · intro hr i hi
      have q := ih.2.2.2 hr y yr
      have l := lower y yr
      rw [if_pos hy] at l
      have z := mx y (mem_of_mem_erase yr)
      have eq : D = V.erase x := eq_of_subset_of_card_le sub (by omega)
      by_cases hix : i = x
      · subst i; omega
      have m := mem_erase.mpr ⟨hix,hi⟩
      have j := lower i m
      rw [eq, if_pos m] at j
      have := ih.2.2.2 hr i m
      omega

/-- The sum of the degrees on an arbitrary k-set cannot fall by more than
the maximum degree plus k-1 if we discard one member of the set. -/
lemma shrink (hx : x ∈ V) (mx : ∀ i ∈ V, d i ≤ d x)
    (lower : ∀ i ∈ V.erase x, d i = e i + if i ∈ D then 1 else 0)
    (hc : C ⊆ V) (hne : C.Nonempty) :
    ∃ B ⊆ V.erase x, C.card = B.card + 1 ∧
      ∑ i ∈ C, d i ≤ d x + (∑ i ∈ B, e i) + B.card := by
  obtain ⟨y,hy,hyx⟩ : ∃ y ∈ C, x ∉ C.erase y := by
    by_cases h : x ∈ C
    · exact ⟨x,h,notMem_erase _ _⟩
    obtain ⟨y,hy⟩ := hne
    exact ⟨y,hy,fun m => h (mem_of_mem_erase m)⟩
  have sub : C.erase y ⊆ V.erase x := by
    intro i hi
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,hc (mem_of_mem_erase hi)⟩
  refine ⟨_,sub,by have := card_pos.mpr hne; rw [card_erase_of_mem hy]; omega,?_⟩
  have h : ∑ i ∈ C.erase y, d i ≤ ∑ i ∈ C.erase y, (e i + 1) := by
    apply sum_le_sum
    intro i hi
    rw [lower i (sub hi)]
    split <;> omega
  rw [← add_sum_erase C d hy]
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h
  have := mx y (hc hy)
  omega

lemma potential (h : HH V d r) (hc : C ⊆ V) (u v : ℕ)
    (w : (u = 2 ∧ v = 2) ∨ (u = 4 ∧ v = 6)) :
    u * (V.card - C.card) + 2 * (∑ i ∈ C, d i) ≤
      (∑ i ∈ V, d i) + v*r + C.card * (C.card - 1) := by
  induction h generalizing C with
  | @done V d z =>
    rw [sum_eq_zero (fun i hi => z i (hc hi))]
    rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  | @step V d e r x D hx pos mx sub size top lower next ih =>
    rcases C.eq_empty_or_nonempty with h|h
    · subst C
      simp only [card_empty, Nat.sub_zero, sum_empty, mul_zero, add_zero, zero_mul]
      have := estimates (HH.step hx pos mx sub size top lower next)
      rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    obtain ⟨B,hb,cb,bd⟩ := shrink hx mx lower hc h
    have ind := ih hb
    have eq : V.card - C.card = (V.erase x).card - B.card := by
      rw [card_erase_of_mem hx]; omega
    have q : C.card * (C.card - 1) = B.card * (B.card - 1) + 2 * B.card := by
      rw [cb]
      cases B.card <;> simp; ring
    rw [eq,q,dropSum hx sub size lower]
    omega
end Wall109

namespace Wall109
open Finset
variable {α : Type} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
def links (A B : Finset α) := ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else (0 : ℕ)

omit [DecidableEq α] in
lemma flip (A B : Finset α) : links G A B = links G B A := by
  unfold links
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [G.adj_comm (u := j) (v := i)]

lemma partition {A B : Finset α} (hd : Disjoint A B) (C : Finset α) :
    links G (A ∪ B) C = links G A C + links G B C := sum_union hd

lemma decomp {A B : Finset α} (hd : Disjoint A B) :
    links G (A ∪ B) (A ∪ B) =
      links G A A + 2 * links G A B + links G B B := by
  rw [partition G hd, flip G A (A ∪ B), flip G B (A ∪ B), partition G hd, partition G hd,
    flip G B A]
  omega

lemma cliqueCount {C : Finset α} (cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) :
    links G C C = C.card * (C.card - 1) := by
  apply sum_const_nat
  intro x hx
  rw [← sum_filter]
  have eq : C.filter (fun y => G.Adj x y) = C.erase x := by
    ext y
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.2.ne.symm,h.1⟩,fun h => ⟨h.2,cl x hx y h.2 h.1.symm⟩⟩
  simp [eq,card_erase_of_mem hx]

lemma pairBound {C : Finset α} (cap : ∀ S ⊆ C, free G S → S.card ≤ 2) :
    2 * (C.card - 2) ≤ links G C C := by
  by_cases cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y
  · rw [cliqueCount G cl]
    by_cases h : 2 ≤ C.card
    · exact Nat.mul_le_mul h (by omega)
    simp [show C.card - 2 = 0 by omega]
  push Not at cl
  obtain ⟨x,hx,y,hy,ne,no⟩ := cl
  let P : Finset α := {x,y}
  have pc : P.card = 2 := by simp [P,ne]
  have ps : P ⊆ C := insert_subset hx (singleton_subset_iff.mpr hy)
  have off : ∀ z ∈ C \ P, G.Adj x z ∨ G.Adj y z := by
    intro z hz
    obtain ⟨hzC,hzp⟩ := mem_sdiff.mp hz
    by_contra! h
    have hc := cap (insert z P) (insert_subset hzC ps) (by
      intro i hi j hj
      simp only [P,mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
        first | exact G.loopless.irrefl _ | exact no | exact h.1 | exact h.2 |
          exact fun a => no a.symm | exact fun a => h.1 a.symm | exact fun a => h.2 a.symm)
    rw [card_insert_of_notMem hzp,pc] at hc
    omega
  have H : (C \ P).card ≤ links G (C \ P) P := by
    calc
      _ = ∑ _z ∈ C \ P, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro z hz
        simp only [P,sum_insert (by simpa using ne : x ∉ ({y} : Finset α)),sum_singleton]
        rcases off z hz with h|h
        · rw [if_pos h.symm]; omega
        · rw [if_pos h.symm]; omega
  have eq := decomp G (show Disjoint (C \ P) P from sdiff_disjoint)
  rw [sdiff_union_of_subset ps] at eq
  rw [card_sdiff_of_subset ps,pc] at H
  omega

variable [Fintype α]
omit [DecidableEq α] in
lemma degreeSum (A : Finset α) : ∑ i ∈ A, G.degree i = links G A univ := by
  apply sum_congr rfl
  intro i _
  rw [← G.card_neighborFinset_eq_degree i, G.neighborFinset_eq_filter, ← sum_filter]
  simp

lemma bound {A : Finset α} (ha : free G A) {r : ℕ} (h : HH univ (fun i => G.degree i) r)
    (u v : ℕ) (w : (u = 2 ∧ v = 2) ∨ (u = 4 ∧ v = 6)) :
    u*A.card + links G Aᶜ Aᶜ ≤ v*r + Aᶜ.card * (Aᶜ.card - 1) := by
  have hp := potential h (subset_univ Aᶜ) u v w
  have cp : A ∪ Aᶜ = univ := union_compl A
  have dis : Disjoint A Aᶜ := disjoint_compl_right
  have cnt := card_union_of_disjoint dis
  rw [cp] at cnt
  have z : links G A A = 0 := by
    exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg (ha x hx y hy)
  have f := decomp G dis
  rw [cp,z] at f
  have j := partition G dis Aᶜ
  rw [cp,flip G univ Aᶜ] at j
  rw [degreeSum,degreeSum,show (univ : Finset α).card - Aᶜ.card = A.card by omega] at hp
  omega

/-- B bounds the size of every induced bipartite graph, represented by
its two disjoint independent colour classes. Connectivity is unnecessary. -/
theorem small_order {A : Finset α} {r B : ℕ}
    (small : Fintype.card α ≤ 12) (ha : free G A)
    (cap : ∀ X Y : Finset α, Disjoint X Y → free G X → free G Y → X.card + Y.card ≤ B)
    (h : HH univ (fun i => G.degree i) r) : 3*A.card ≤ r + 2*B := by
  have size := card_union_of_disjoint (show Disjoint A Aᶜ from disjoint_compl_right)
  rw [union_compl,card_univ] at size
  have H (S : Finset α) (hs : S ⊆ Aᶜ) (f : free G S) : A.card + S.card ≤ B :=
    cap A S (Disjoint.mono_right hs disjoint_compl_right) ha f
  have base := H ∅ (empty_subset _) (by simp [free])
  rw [card_empty] at base
  by_cases cl : ∀ x ∈ Aᶜ, ∀ y ∈ Aᶜ, x ≠ y → G.Adj x y
  · have := bound G ha h 2 2 (Or.inl ⟨rfl,rfl⟩)
    rw [cliqueCount G cl] at this
    omega
  push Not at cl
  obtain ⟨x,hx,y,hy,ne,no⟩ := cl
  have plus := H {x,y} (insert_subset hx (singleton_subset_iff.mpr hy)) (by
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      first | exact G.loopless.irrefl _ | exact no | exact fun a => no a.symm)
  rw [card_insert_of_notMem (by simpa using ne : x ∉ ({y} : Finset α)),card_singleton] at plus
  have est := estimates h
  have one := est.2.2.1 ⟨x,mem_univ _⟩
  by_contra! fail
  have two : 2 ≤ r := by
    by_contra! lt
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < A.card by omega)
    have low := est.2.2.2 (by omega) z (mem_univ z)
    rw [card_univ] at low
    have le : G.neighborFinset z ⊆ Aᶜ := by
      intro i hi
      exact mem_compl.mpr (fun hi' => ha z hz i hi' ((G.mem_neighborFinset z i).mp hi))
    have bd := card_le_card le
    rw [G.card_neighborFinset_eq_degree] at bd
    omega
  have k : Aᶜ.card ≤ 5 := by omega
  have bd := bound G ha h 4 6 (Or.inr ⟨rfl,rfl⟩)
  have basic := bound G ha h 2 2 (Or.inl ⟨rfl,rfl⟩)
  by_cases sm : Aᶜ.card ≤ 3
  · have := Nat.mul_le_mul sm (show Aᶜ.card - 1 ≤ 2 by omega)
    omega
  have pairs := pairBound G (C := Aᶜ) (fun S hs f => by have := H S hs f; omega)
  by_cases four : Aᶜ.card = 4
  · rw [four] at basic pairs
    omega
  have eq : Aᶜ.card = 5 := by omega
  rw [eq] at pairs bd
  omega
end Wall109

namespace Wall109
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
def initial : Fin 13 → ℕ :=  fun i : Fin 13 => ([9,9,9,9,9,9,6,6,6,6,6,6,6] : List ℕ)[i.val]!
theorem trace13 : HH univ initial 2 := by
  refine HH.step (x := 0) (D := {1,2,3,4,5,6,7,8,9}) (e := fun i : Fin 13 => ([0,8,8,8,8,8,5,5,5,5,6,6,6] : List ℕ)[i.val]!) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try decide +kernel
  refine HH.step (x := 1) (D := {2,3,4,5,10,11,12,6}) (e := fun i : Fin 13 => ([0,0,7,7,7,7,4,5,5,5,5,5,5] : List ℕ)[i.val]!) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try decide +kernel
  refine HH.step (x := 2) (D := {3,4,5,7,8,9,10}) (e := fun i : Fin 13 => ([0,0,0,6,6,6,4,4,4,4,4,5,5] : List ℕ)[i.val]!) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try decide +kernel
  refine HH.step (x := 3) (D := {4,5,11,12,6,7}) (e := fun i : Fin 13 => ([0,0,0,0,5,5,3,3,4,4,4,4,4] : List ℕ)[i.val]!) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try decide +kernel
  refine HH.step (x := 4) (D := {5,8,9,10,11}) (e := fun i : Fin 13 => ([0,0,0,0,0,4,3,3,3,3,3,3,4] : List ℕ)[i.val]!) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try decide +kernel
  refine HH.step (x := 5) (D := {12,6,7,8}) (e := fun i : Fin 13 => ([0,0,0,0,0,0,2,2,2,3,3,3,3] : List ℕ)[i.val]!) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try decide +kernel
  refine HH.step (x := 9) (D := {10,11,12}) (e := fun i : Fin 13 => ([0,0,0,0,0,0,2,2,2,0,2,2,2] : List ℕ)[i.val]!) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try decide +kernel
  refine HH.step (x := 6) (D := {7,8}) (e := fun i : Fin 13 => ([0,0,0,0,0,0,0,1,1,0,2,2,2] : List ℕ)[i.val]!) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try decide +kernel
  refine HH.step (x := 10) (D := {11,12}) (e := fun i : Fin 13 => ([0,0,0,0,0,0,0,1,1,0,0,1,1] : List ℕ)[i.val]!) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try decide +kernel
  refine HH.step (x := 7) (D := {8}) (e := fun i : Fin 13 => ([0,0,0,0,0,0,0,0,0,0,0,1,1] : List ℕ)[i.val]!) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try decide +kernel
  refine HH.step (x := 11) (D := {12}) (e := fun i : Fin 13 => ([0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℕ)[i.val]!) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try decide +kernel
  exact HH.done (by decide +kernel)
end Wall109

namespace Wall109
open Finset SimpleGraph
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

/-- The known join of an independent 7-set with two disjoint triangles.
The triangles here occupy vertices 0 through 5. -/
def J : SimpleGraph (Fin 13) := SimpleGraph.fromRel fun i j =>
  (i.val < 6 ∧ 6 ≤ j.val) ∨ (i.val < 3 ∧ j.val < 3) ∨
    (3 ≤ i.val ∧ i.val < 6 ∧ 3 ≤ j.val ∧ j.val < 6)
instance : DecidableRel J.Adj := by unfold J; infer_instance

def A : Finset (Fin 13) := {6,7,8,9,10,11,12}
def L : Finset (Fin 13) := {0,1,2}
def R : Finset (Fin 13) := {3,4,5}

lemma connected : J.Connected := by
  have paths : ∀ i j, i = j ∨ J.Adj i j ∨ ∃ w, J.Adj i w ∧ J.Adj w j := by decide +kernel
  refine ⟨?_⟩
  intro i j
  rcases paths i j with rfl|a|⟨w,h,k⟩
  · exact Reachable.refl _
  · exact a.reachable
  · exact h.reachable.trans k.reachable

lemma traceJ : HH univ (fun i => J.degree i) 2 := by
  have eq : (fun i => J.degree i) = initial := by
    funext i
    rw [← J.card_neighborFinset_eq_degree i, J.neighborFinset_eq_filter]
    revert i
    decide +kernel
  rw [eq]
  exact trace13

lemma shape {S : Finset (Fin 13)} (f : free J S) : S ⊆ A ∨ S.card ≤ 2 := by
  by_cases h : S ⊆ A
  · exact Or.inl h
  right
  obtain ⟨i,hi,ho⟩ := Finset.not_subset.mp h
  have cross : ∀ x ∉ A, ∀ y ∈ A, J.Adj x y := by decide +kernel
  have parts : ∀ x ∉ A, x ∈ L ∨ x ∈ R := by decide +kernel
  have sub : S ⊆ (S ∩ L) ∪ (S ∩ R) := by
    intro x hx
    have n : x ∉ A := fun m => f i hi x hx (cross i ho x m)
    rcases parts x n with q|q
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,q⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx,q⟩)
  have aux (T : Finset (Fin 13)) (cl : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → J.Adj x y) :
      (S ∩ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨c,d⟩ := mem_inter.mp hy
    exact by_contra fun ne => f x a y c (cl x b y d ne)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (aux L (by decide +kernel)) (aux R (by decide +kernel))))

lemma capJ (X Y : Finset (Fin 13)) (hd : Disjoint X Y) (fx : free J X) (fy : free J Y) :
    X.card + Y.card ≤ 9 := by
  have ca : A.card = 7 := by decide +kernel
  rcases shape fx with x|x <;> rcases shape fy with y|y
  · have := card_le_card (union_subset x y)
    rw [card_union_of_disjoint hd] at this
    omega
  · have := card_le_card x; omega
  · have := card_le_card y; omega
  · omega

theorem minimum109 : IsLeast {n : ℕ | Bad n} 13 := by
  constructor
  · exact ⟨J,inferInstance,A,2,9,connected,by unfold free; decide +kernel,capJ,traceJ,
      by decide +kernel⟩
  intro n hn
  obtain ⟨G,dec,I,r,B,_,f,c,t,fail⟩ := hn
  by_contra! h
  have := small_order G (by rw [Fintype.card_fin]; omega) f c t
  omega
end Wall109

theorem solution : IsLeast {n : ℕ | Wall109.Bad n} 13 := by
  exact Wall109.minimum109
