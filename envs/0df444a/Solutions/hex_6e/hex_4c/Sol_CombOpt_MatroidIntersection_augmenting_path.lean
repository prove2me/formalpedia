-- Prove2me | solution 1 for CombOpt.MatroidIntersection.augmenting_path
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:37:54.061402+00:00
-- url     : https://prove2.me/submissions/7cacfca0-7dcb-420c-9b35-6a80c69ec732

import Mathlib
import Definitions.hex_2a.hex_12.Def_CombOpt_MatroidIntersection_Matroid
import Definitions.hex_da.hex_da.Def_CombOpt_MatroidIntersection_rank
import Definitions.hex_7d.hex_5e.Def_CombOpt_MatroidIntersection_auxArc
import Definitions.hex_4a.hex_69.Def_CombOpt_MatroidIntersection_IsDipath
import Definitions.hex_f6.hex_8f.Def_CombOpt_MatroidIntersection_IsChordless
import Definitions.hex_2b.hex_ac.Def_CombOpt_MatroidIntersection_innerElems
import Theorems.hex_c7.hex_1f.Thm_CombOpt_MatroidIntersection_circuit_unique
import Theorems.hex_e4.hex_07.Thm_CombOpt_MatroidIntersection_weak_duality
namespace MatAug

open CombOpt.MatroidIntersection EdmondsPartition.Main

variable {S : Type*} [Fintype S] [DecidableEq S]

lemma indep_empty (M : CombOpt.MatroidIntersection.Matroid S) : M.Indep ∅ := M.isMatroid.1

lemma indep_sub (M : CombOpt.MatroidIntersection.Matroid S) {J' J : Finset S} (h : J' ⊆ J)
    (hJ : M.Indep J) : M.Indep J' :=
  M.isMatroid.2.1 J' J h hJ

lemma exists_basis_ext (M : CombOpt.MatroidIntersection.Matroid S) {A J : Finset S}
    (hJA : J ⊆ A) (hJ : M.Indep J) : ∃ B, J ⊆ B ∧ IsMaxIndepIn M.Indep A B := by
  classical
  have hne : (A.powerset.filter (fun B => M.Indep B ∧ J ⊆ B)).Nonempty :=
    ⟨J, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hJA, hJ, le_refl _⟩⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hB
  refine ⟨B, hB.2.2, hB.1, hB.2.1, fun B' hBB' hB'A hB' => ?_⟩
  have := hmax B' (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hB'A, hB', hB.2.2.trans hBB'⟩)
  exact (Finset.eq_of_subset_of_card_le hBB' this).symm

lemma basis_card (M : CombOpt.MatroidIntersection.Matroid S) {A B : Finset S}
    (hB : IsMaxIndepIn M.Indep A B) : B.card = rank M.Indep A := by
  classical
  apply le_antisymm
  · unfold rank
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hB.1, hB⟩)
  · unfold rank
    apply Finset.sup_le
    intro B' hB'
    rw [Finset.mem_filter] at hB'
    exact le_of_eq (M.isMatroid.2.2 A B' B hB'.2 hB)

lemma exists_basis (M : CombOpt.MatroidIntersection.Matroid S) (A : Finset S) :
    ∃ B, IsMaxIndepIn M.Indep A B := by
  obtain ⟨B, -, hB⟩ := exists_basis_ext M (Finset.empty_subset A) (indep_empty M)
  exact ⟨B, hB⟩

lemma card_le_rank (M : CombOpt.MatroidIntersection.Matroid S) {A J : Finset S} (hJA : J ⊆ A)
    (hJ : M.Indep J) : J.card ≤ rank M.Indep A := by
  obtain ⟨B, hJB, hB⟩ := exists_basis_ext M hJA hJ
  rw [← basis_card M hB]; exact Finset.card_le_card hJB

lemma rank_le_card (M : CombOpt.MatroidIntersection.Matroid S) (A : Finset S) :
    rank M.Indep A ≤ A.card := by
  obtain ⟨B, hB⟩ := exists_basis M A
  rw [← basis_card M hB]; exact Finset.card_le_card hB.1

lemma rank_of_indep (M : CombOpt.MatroidIntersection.Matroid S) {X : Finset S}
    (h : M.Indep X) : rank M.Indep X = X.card :=
  le_antisymm (rank_le_card M X) (card_le_rank M (le_refl _) h)

lemma indep_of_card_le_rank (M : CombOpt.MatroidIntersection.Matroid S) {X : Finset S}
    (h : X.card ≤ rank M.Indep X) : M.Indep X := by
  obtain ⟨B, hB⟩ := exists_basis M X
  rw [← basis_card M hB] at h
  have := Finset.eq_of_subset_of_card_le hB.1 h
  rw [← this]; exact hB.2.1


local notation "Mat" => CombOpt.MatroidIntersection.Matroid
private lemma circuit_of_dep (M : Mat S) {B : Finset S} (dep : ¬ M.Indep B) : ∃ C ⊆ B, IsCircuit M.Indep C := by
  classical
  let A := B.powerset.filter (fun D => ¬ M.Indep D)
  have ok (D : Finset S) : D ∈ A ↔ D ⊆ B ∧ ¬ M.Indep D := by simp [A]
  obtain ⟨C,hc,small⟩ := Finset.exists_min_image A Finset.card ⟨B,(ok _).mpr ⟨le_refl _,dep⟩⟩
  obtain ⟨sub,bad⟩ := (ok _).mp hc
  refine ⟨C,sub,bad,fun D hd => ?_⟩; by_contra hh
  exact (Finset.card_lt_card hd).not_ge (small _ ((ok _).mpr ⟨hd.le.trans sub,hh⟩))
private lemma circuit_swap (M : Mat S) {J C : Finset S} {x y : S} (ij : M.Indep J) (hc : IsCircuit M.Indep C) (sub : C ⊆ insert x J) : y ∈ C ↔ M.Indep ((insert x J).erase y) := by
  constructor
  · intro hy; by_contra dep; obtain ⟨D,hd,cd⟩ := circuit_of_dep M dep
    obtain rfl := circuit_unique M J ij x C D hc cd sub (hd.trans (Finset.erase_subset _ _))
    exact (Finset.mem_erase.mp (hd hy)).1 rfl
  · intro hi; by_contra hy; exact hc.1 (indep_sub M (Finset.subset_erase.mpr ⟨sub,hy⟩) hi)
private lemma basis_part (M : Mat S) (A J : Finset S) (ij : M.Indep J) (closed : ∀ e ∈ A, e ∉ J → ¬ M.Indep (insert e J) ∧ ∀ f ∈ J, M.Indep ((insert e J).erase f) → f ∈ A) : (J ∩ A).card = rank M.Indep A := by
  apply basis_card M
  refine ⟨Finset.inter_subset_right,indep_sub M Finset.inter_subset_left ij,?_⟩
  intro B jb ba ib; apply Finset.Subset.antisymm _ jb; intro e he; apply Finset.mem_inter.mpr; refine ⟨?_,ba he⟩
  by_contra neg; obtain ⟨bad,sw⟩ := closed e (ba he) neg; obtain ⟨C,sub,hc⟩ := circuit_of_dep M bad
  apply hc.1 (indep_sub M (show C ⊆ B from ?_) ib); intro f hf
  rcases Finset.mem_insert.mp (sub hf) with h|h
  · exact h ▸ he
  · exact jb (Finset.mem_inter.mpr ⟨h,sw f h ((circuit_swap M ij hc sub).mp hf)⟩)
private def InCut (A : Finset S) (u : AuxNode S) := u = .r ∨ ∃ e ∈ A, u = .elem e
private lemma cut_rank (M N : Mat S) (J A : Finset S) (ij : M.Indep J) (ij' : N.Indep J) (closed : ∀ u v, auxArc M N J u v → InCut A u → InCut A v) : J.card = rank M.Indep A + rank N.Indep Aᶜ := by
  classical
  have mem (e : S) : InCut A (.elem e) ↔ e ∈ A := by simp [InCut]
  have no : ¬ InCut A .s := by simp [InCut]
  have h := basis_part M A J ij (by
    intro e ea ej; have bad : ¬ M.Indep (insert e J) := fun hh => no (closed _ _ (show auxArc M N J (.elem e) .s from ⟨ej,hh⟩) ((mem _).mpr ea))
    exact ⟨bad,fun f fj ex => (mem _).mp (closed _ _ (show auxArc M N J (.elem e) (.elem f) from Or.inl ⟨ej,fj,bad,ex⟩) ((mem _).mpr ea))⟩)
  have h' := basis_part N Aᶜ J ij' (by
    intro e ea ej; have out := Finset.mem_compl.mp ea
    have bad : ¬ N.Indep (insert e J) := fun hh => out ((mem _).mp (closed _ _ (show auxArc M N J .r (.elem e) from ⟨ej,hh⟩) (Or.inl rfl)))
    refine ⟨bad,fun f fj ex => Finset.mem_compl.mpr fun fa => out ((mem _).mp (closed _ _ (show auxArc M N J (.elem f) (.elem e) from Or.inr ⟨ej,fj,bad,ex⟩) ((mem _).mpr fa)))⟩)
  rw [← h,← h']; have eq : J ∩ Aᶜ = J \ A := by ext x; simp
  rw [eq]; exact (Finset.card_inter_add_card_sdiff J A).symm

private lemma closed_of_no (M N : Mat S) (J : Finset S) (no : ¬ ∃ P, IsDipath (auxArc M N J) P .r .s) : ∃ A : Finset S, ∀ u v, auxArc M N J u v → InCut A u → InCut A v := by
  classical
  let R (u : AuxNode S) := ∃ P, IsDipath (auxArc M N J) P .r u
  let A := Finset.univ.filter fun x => R (.elem x)
  have reach (u : AuxNode S) : InCut A u ↔ R u := by
    cases u with
    | r => exact ⟨fun _ => ⟨[.r],rfl,rfl,by simp⟩,fun _ => Or.inl rfl⟩
    | s => exact ⟨by simp [InCut],fun h => (no h).elim⟩
    | elem x => simp [InCut,A]
  refine ⟨A,fun u v arc cut => (reach _).mpr ?_⟩
  obtain ⟨P,hd,tl,ch⟩ := (reach _).mp cut
  refine ⟨P ++ [v],by simp [List.head?_append,hd],by simp, List.isChain_append.mpr ⟨ch,by simp,?_⟩⟩
  simpa [tl] using arc
private lemma shortest {V : Type*} {arc : V → V → Prop} {r s : V} (path : ∃ P, IsDipath arc P r s) : ∃ P, IsDipath arc P r s ∧ IsChordless arc P := by
  classical
  have existsLen : ∃ n : ℕ, ∃ P, IsDipath arc P r s ∧ P.length = n := by obtain ⟨P,h⟩ := path; exact ⟨_,P,h,rfl⟩
  obtain ⟨P,h,len⟩ := Nat.find_spec existsLen
  refine ⟨P,h,?_⟩; intro i j hi hj gap arcij
  let L := P.take (i+1); let R := P.drop j
  have ends : L.getLast? = some P[i] := by simp [L,List.getLast?_take,List.getElem?_eq_getElem hi]
  have starts : R.head? = some P[j] := by simp [R,List.getElem?_eq_getElem hj]
  have preChain : L.IsChain arc := (List.isChain_append.mp (show (P.take (i+1) ++ P.drop (i+1)).IsChain arc by simpa using h.2.2)).1
  have postChain : R.IsChain arc := (List.isChain_append.mp (show (P.take j ++ R).IsChain arc by simpa [R] using h.2.2)).2.1
  have newPath : IsDipath arc (L++R) r s := ⟨by simp [L,List.head?_append,List.head?_take,h.1],by simp [R,List.getLast?_append,List.getLast?_drop,not_le.mpr hj,h.2.1],List.isChain_append.mpr ⟨preChain,postChain,by simpa [ends,starts] using arcij⟩⟩
  have bound : Nat.find existsLen ≤ (L++R).length := Nat.find_min' existsLen ⟨_,newPath,rfl⟩
  rw [← len] at bound
  simp only [List.length_append,L,R,List.length_take,List.length_drop,Nat.min_eq_left (by omega : i+1 ≤ P.length)] at bound
  omega

open scoped symmDiff
private lemma chord_tail {V : Type*} {arc : V → V → Prop} {u : V} {P : List V} (h : IsChordless arc (u::P)) : IsChordless arc P := by
  intro i j hi hj gap; exact h (i+1) (j+1) (by simpa using hi) (by simpa using hj) (by omega)
private lemma chord_skip {V : Type*} {arc : V → V → Prop} {u v : V} {P : List V} (h : IsChordless arc (u::v::P)) {w : V} (mem : w ∈ P) : ¬ arc u w := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem; exact h 0 (j+2) (by simp) (by simpa using hj) (by omega)
private lemma simple_path {V : Type*} {arc : V → V → Prop} {P : List V} {a b : V} (path : IsDipath arc P a b) (h : IsChordless arc P) (stop : ∀ v, ¬ arc b v) : P.Nodup := by
  apply List.pairwise_iff_getElem.mpr; intro i j hi hj gap eq
  have chain := List.isChain_iff_getElem.mp path.2.2
  by_cases next : j+1 < P.length
  · exact h i (j+1) hi next (by omega) (eq ▸ chain j next)
  · have pos : i+1 < P.length := by omega
    have last : j = P.length-1 := by omega
    have term : P[j] = b := by have hh := path.2.1; rw [List.getLast?_eq_getElem?,← last,List.getElem?_eq_getElem hj] at hh; exact Option.some.inj hh
    exact stop _ ((eq.trans term) ▸ chain i pos)
private lemma inner_mem (P : List (AuxNode S)) (x : S) : x ∈ innerElems P ↔ AuxNode.elem x ∈ P := by
  induction P with
  | nil => simp [innerElems]
  | cons u P ih => cases u <;> simp_all [innerElems,List.filterMap_cons]
private lemma exchange_tail (M N : Mat S) (J : Finset S) (ij : M.Indep J) (x : S) (P : List (AuxNode S)) (out : x ∉ J) (ch : (AuxNode.elem x :: P).IsChain (auxArc M N J)) (last : (AuxNode.elem x :: P).getLast? = some .s) (cd : IsChordless (auxArc M N J) (.elem x :: P)) (nd : (AuxNode.elem x :: P).Nodup) : let Q := J ∆ innerElems (.elem x::P); M.Indep Q ∧ Q.card = J.card+1 := by
  classical
  cases P with
  | nil => simp at last
  | cons u tail =>
    obtain ⟨step,rest⟩ := List.isChain_cons_cons.mp ch
    cases u with
    | r => exact False.elim step
    | s =>
      cases tail with
      | nil => simpa [innerElems,Finset.symmDiff_eq_union (Finset.disjoint_singleton_right.mpr out),Finset.card_insert_of_notMem out] using (show M.Indep (insert x J) ∧ (insert x J).card = J.card+1 from ⟨step.2,Finset.card_insert_of_notMem out⟩)
      | cons z tail => have bad := (List.isChain_cons_cons.mp rest).1; cases z <;> exact False.elim bad
    | elem y =>
      obtain ⟨_,yj,dep,swap⟩ := step.resolve_right (fun h => out h.2.1)
      cases tail with
      | nil => simp at last
      | cons z tail =>
        obtain ⟨step',chain'⟩ := List.isChain_cons_cons.mp rest
        cases z with
        | r => exact False.elim step'
        | s => exact False.elim (step'.1 yj)
        | elem z =>
          have zout := (step'.resolve_left (fun h => h.1 yj)).1
          let L : List (AuxNode S) := .elem z :: tail
          let Q := J ∆ innerElems L
          have small : M.Indep Q ∧ Q.card = J.card+1 := exchange_tail M N J ij z tail zout chain' (by simpa [List.getLast?_cons_of_ne_nil] using last) (chord_tail (chord_tail cd)) (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
          have yL : y ∉ innerElems L := fun h => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 ((inner_mem _ _).mp h)
          have xL : x ∉ innerElems L := fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ ((inner_mem _ _).mp h))
          have xy : x ≠ y := by rintro rfl; exact out yj
          have yQ : y ∈ Q := Finset.mem_symmDiff.mpr (Or.inl ⟨yj,yL⟩)
          have xQ : x ∉ Q := by simp [Q,Finset.mem_symmDiff,out,xL]
          obtain ⟨C,sub,hc⟩ := circuit_of_dep M dep
          have cQ : C ⊆ insert x Q := by
            intro t ht; rcases Finset.mem_insert.mp (sub ht) with eq|tj
            · exact Finset.mem_insert.mpr (.inl eq)
            · apply Finset.mem_insert_of_mem; apply Finset.mem_symmDiff.mpr; apply Or.inl; refine ⟨tj,fun hit => ?_⟩
              have arc : auxArc M N J (.elem x) (.elem t) := Or.inl ⟨out,tj,dep,(circuit_swap M ij hc sub).mp ht⟩
              exact chord_skip cd ((inner_mem _ _).mp hit) arc
          have ind := (circuit_swap M small.1 hc cQ).mp ((circuit_swap M ij hc sub).mpr swap)
          have eq : J ∆ innerElems (.elem x :: .elem y :: L) = (insert x Q).erase y := by
            ext a; simp only [Finset.mem_symmDiff,Finset.mem_sdiff,inner_mem,List.mem_cons,AuxNode.elem.injEq,Finset.mem_erase,Finset.mem_insert,Q] at *; grind
          change M.Indep (J ∆ innerElems (.elem x :: .elem y :: L)) ∧ _; rw [eq]
          exact ⟨ind,by rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem yQ),Finset.card_insert_of_notMem xQ,Nat.add_sub_cancel,small.2]⟩
termination_by P.length

private def flipNode : AuxNode S → AuxNode S
  | .r => .s
  | .s => .r
  | .elem t => .elem t
private lemma flip_arc (M N : Mat S) (J : Finset S) (a b : AuxNode S) : auxArc N M J (flipNode a) (flipNode b) ↔ auxArc M N J b a := by cases a <;> cases b <;> simp [auxArc,flipNode,or_comm]
private lemma forward_ind (M N : Mat S) (J : Finset S) (ij : M.Indep J) (P : List (AuxNode S)) (path : IsDipath (auxArc M N J) P .r .s) (cd : IsChordless (auxArc M N J) P) : M.Indep (J ∆ innerElems P) ∧ (J ∆ innerElems P).card = J.card+1 := by
  have nd := simple_path path cd (by intro v; cases v <;> exact id)
  cases P with
  | nil => simp [IsDipath] at path
  | cons u P =>
    obtain rfl : u = .r := Option.some.inj path.1
    cases P with
    | nil => cases path.2.1
    | cons v P =>
      obtain ⟨arc,ch⟩ := List.isChain_cons_cons.mp path.2.2
      cases v with
      | r | s => exact False.elim arc
      | elem x => exact exchange_tail M N J ij x P arc.1 ch (by simpa [List.getLast?_cons_of_ne_nil] using path.2.1) (chord_tail cd) (List.nodup_cons.mp nd).2
private lemma augment (M N : Mat S) (J : Finset S) (ij : M.Indep J) (ij' : N.Indep J) (P : List (AuxNode S)) (path : IsDipath (auxArc M N J) P .r .s) (cd : IsChordless (auxArc M N J) P) : M.Indep (J ∆ innerElems P) ∧ N.Indep (J ∆ innerElems P) ∧ (J ∆ innerElems P).card = J.card+1 := by
  let Q := P.reverse.map flipNode
  have rev : IsDipath (auxArc N M J) Q .r .s := by
    refine ⟨by simp [Q,path.2.1,flipNode],by simp [Q,path.1,flipNode],?_⟩
    apply (List.isChain_map _).mpr; apply List.isChain_reverse.mpr; exact path.2.2.imp (fun a b h => (flip_arc M N J b a).mpr h)
  have chord : IsChordless (auxArc N M J) Q := by
    intro i j hi hj gap arc; simp only [Q,List.length_reverse,List.length_map] at hi hj
    simp only [Q,List.getElem_map,List.getElem_reverse] at arc
    apply cd _ _ (by omega) (by omega) (by omega) ((flip_arc M N J _ _).mp arc)
  have same : innerElems Q = innerElems P := by
    ext e; rw [inner_mem,inner_mem]; simp only [Q,List.mem_map,List.mem_reverse]; constructor
    · rintro ⟨t,ht,h⟩; cases t <;> simp_all [flipNode]
    · intro h; exact ⟨.elem e,h,rfl⟩
  obtain ⟨ok,num⟩ := forward_ind M N J ij P path cd; have other := (forward_ind N M J ij' Q rev chord).1; rw [same] at other; exact ⟨ok,other,num⟩
end MatAug
open CombOpt.MatroidIntersection
open scoped symmDiff

theorem solution {S : Type*} [Fintype S] [DecidableEq S] (M₁ M₂ : CombOpt.MatroidIntersection.Matroid S)
    (J : Finset S) (hJ₁ : M₁.Indep J) (hJ₂ : M₂.Indep J) :
    ((¬ ∃ P : List (AuxNode S), IsDipath (auxArc M₁ M₂ J) P .r .s) →
      (∀ J' : Finset S, M₁.Indep J' → M₂.Indep J' → J'.card ≤ J.card) ∧
      ∀ A : Finset S,
        (∀ u v : AuxNode S, auxArc M₁ M₂ J u v →
          (u = .r ∨ ∃ e ∈ A, u = .elem e) → (v = .r ∨ ∃ e ∈ A, v = .elem e)) →
        J.card = rank M₁.Indep A + rank M₂.Indep Aᶜ) ∧
    ((∃ P : List (AuxNode S), IsDipath (auxArc M₁ M₂ J) P .r .s) →
      (∃ J' : Finset S, M₁.Indep J' ∧ M₂.Indep J' ∧ J.card < J'.card) ∧
      ∀ P : List (AuxNode S), IsDipath (auxArc M₁ M₂ J) P .r .s →
        IsChordless (auxArc M₁ M₂ J) P →
        M₁.Indep (symmDiff J (innerElems P)) ∧ M₂.Indep (symmDiff J (innerElems P))) := by
  constructor
  · intro no; obtain ⟨A,closed⟩ := MatAug.closed_of_no M₁ M₂ J no
    exact ⟨fun B h₁ h₂ => (weak_duality M₁ M₂ B A h₁ h₂).trans_eq (MatAug.cut_rank M₁ M₂ J A hJ₁ hJ₂ closed).symm,fun B h => MatAug.cut_rank M₁ M₂ J B hJ₁ hJ₂ h⟩
  · intro yes; obtain ⟨P,path,cd⟩ := MatAug.shortest yes; obtain ⟨h₁,h₂,size⟩ := MatAug.augment M₁ M₂ J hJ₁ hJ₂ P path cd
    exact ⟨⟨_,h₁,h₂,by omega⟩,fun Q qpath qcd => by obtain ⟨i₁,i₂,_⟩ := MatAug.augment M₁ M₂ J hJ₁ hJ₂ Q qpath qcd; exact ⟨i₁,i₂⟩⟩
