-- Prove2me | solution 1 for TwinWidthI.BallGraph.twinWidth_induce_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T12:36:05.244764+00:00
-- url     : https://prove2.me/submissions/a9e6bb2f-965b-43bf-a701-484d95c6a85f

import Definitions.hex_a6.hex_18.Def_TwinWidthI_BallGraph_Setting
import Mathlib.Combinatorics.SimpleGraph.Maps

section
open Finset TwinWidthI.BoolWidth TwinWidthI.BallGraph
namespace InducedProof
variable {V : Type*} [Fintype V] [DecidableEq V]
private abbrev Part (V : Type*) [Fintype V] [DecidableEq V] := Finpartition (univ : Finset V)
private def trace (S A : Finset V) : Finset S := univ.filter (fun x => x.val ∈ A)
omit [Fintype V] in
@[simp] private lemma mem_trace {S A : Finset V} {x : S} : x ∈ trace S A ↔ x.val ∈ A := by
  simp [trace]
private def traces (S : Finset V) (F : Finset (Finset V)) := (F.image (trace S)).erase ∅
omit [Fintype V] in
private lemma traces_mem {S : Finset V} {F : Finset (Finset V)} {X : Finset S} :
    X ∈ traces S F ↔ X ≠ ∅ ∧ ∃ A ∈ F, trace S A = X := by simp [traces]
private def restrictP (S : Finset V) (P : Part V) : Part S := by
  apply Finpartition.ofExistsUnique (traces S P.parts) (fun _ _ => subset_univ _) _ (by simp [traces])
  intro x _
  obtain ⟨A,hA,hx⟩ := P.exists_mem (mem_univ x.val)
  have hx' : x ∈ trace S A := mem_trace.mpr hx
  refine ⟨trace S A, ⟨traces_mem.mpr ⟨nonempty_iff_ne_empty.mp ⟨x,hx'⟩,A,hA,rfl⟩, hx'⟩, ?_⟩
  rintro X ⟨hX,hxX⟩
  obtain ⟨_,B,hB,rfl⟩ := traces_mem.mp hX
  rw [P.eq_of_mem_parts hB hA (mem_trace.mp hxX) hx]
private lemma restrict_bot (S : Finset V) : restrictP S ⊥ = ⊥ := by
  ext X : 2
  change X ∈ traces S _ ↔ _
  rw [traces_mem,Finpartition.mem_bot_iff]
  constructor
  · rintro ⟨hne,A,hA,rfl⟩
    obtain ⟨v,_,rfl⟩ := Finpartition.mem_bot_iff.mp hA
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hne
    have e : x.val = v := mem_singleton.mp (mem_trace.mp hx)
    refine ⟨x,mem_univ _,?_⟩
    ext y
    simp only [mem_singleton,mem_trace]
    rw [← e, Subtype.ext_iff]
  · rintro ⟨x,_,rfl⟩
    refine ⟨singleton_ne_empty _,{x.val},Finpartition.mem_bot_iff.mpr ⟨_,mem_univ _,rfl⟩,?_⟩
    ext y
    simp only [mem_trace,mem_singleton,Subtype.ext_iff]
omit [Fintype V] in
private lemma traces_insert (S A : Finset V) (F : Finset (Finset V)) :
    traces S (insert A F) = if trace S A = ∅ then traces S F else insert (trace S A) (traces S F) := by
  ext X
  by_cases e : trace S A = ∅ <;> by_cases z : X = ∅ <;> simp_all [traces, and_or_left, eq_comm]
private lemma restrict_step (S : Finset V) {P Q : Part V} (h : IsMergeStep P Q) :
    restrictP S P = restrictP S Q ∨ IsMergeStep (restrictP S P) (restrictP S Q) := by
  obtain ⟨A,hA,B,hB,hab,hQ⟩ := h
  let F := (P.parts.erase A).erase B
  have hp : P.parts = insert A (insert B F) := by
    dsimp [F]; rw [insert_erase (mem_erase.mpr ⟨Ne.symm hab,hB⟩),insert_erase hA]
  have hu : trace S (A ∪ B) = trace S A ∪ trace S B := by ext; simp
  have p : (restrictP S P).parts = traces S (insert A (insert B F)) := congrArg (traces S) hp
  have q : (restrictP S Q).parts = traces S (insert (A ∪ B) F) := congrArg (traces S) hQ
  rw [traces_insert,traces_insert] at p
  rw [traces_insert,hu] at q
  by_cases ea : trace S A = ∅
  · left; apply Finpartition.ext; simpa [ea] using p.trans (by simpa [ea] using q.symm)
  by_cases eb : trace S B = ∅
  · left; apply Finpartition.ext; simpa [eb,ea] using p.trans (by simpa [eb,ea] using q.symm)
  have distinct {C D : Finset V} (hc : C ∈ P.parts) (hd : D ∈ P.parts)
      (hn : trace S C ≠ ∅) (he : trace S C = trace S D) : C = D := by
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
    exact P.eq_of_mem_parts hc hd (mem_trace.mp hx) (mem_trace.mp (he ▸ hx))
  have ab : trace S A ≠ trace S B := fun e => hab (distinct hA hB ea e)
  have outside {C : Finset V} (hc : C ∈ P.parts) (hn : trace S C ≠ ∅) (hout : C ∉ F) : trace S C ∉ traces S F := by
    intro h
    obtain ⟨_,D,hd,he⟩ := traces_mem.mp h
    have hd' := mem_erase.mp (mem_erase.mp hd).2
    exact hout (distinct hc hd'.2 hn he.symm ▸ hd)
  have na := outside hA ea (show A ∉ F by simp [F])
  have nb := outside hB eb (show B ∉ F by simp [F])
  simp [ea,eb] at p q
  right
  refine ⟨trace S A,by simp [p],trace S B,by simp [p],ab,?_⟩
  rw [q,p]
  simp [ab,na,nb]

open Classical in
private def DegreeBound {W : Type*} [Fintype W] [DecidableEq W]
    (R : Finset W → Finset W → Prop) (P : Part W) (t : ℕ) :=
  ∀ X ∈ P.parts, (P.parts.filter fun Y => Y ≠ X ∧ R X Y).card ≤ t
private lemma restrict_degree {S : Finset V} {P : Part V} {t : ℕ}
    {R : Finset V → Finset V → Prop} {T : Finset S → Finset S → Prop}
    (lift : ∀ A B, T (trace S A) (trace S B) → R A B) (h : DegreeBound R P t) :
    DegreeBound T (restrictP S P) t := by
  classical
  intro X hX
  obtain ⟨_,A,hA,rfl⟩ := traces_mem.mp hX
  let neighbors := P.parts.filter fun B => B ≠ A ∧ R A B
  apply le_trans (card_le_card (t := neighbors.image (trace S)) ?_) (card_image_le.trans (h A hA))
  intro Y hY
  obtain ⟨hY,ne,red⟩ := mem_filter.mp hY
  obtain ⟨_,B,hB,rfl⟩ := traces_mem.mp hY
  exact mem_image.mpr ⟨B,mem_filter.mpr ⟨hB,fun e => ne (congrArg (trace S) e),lift _ _ red⟩,rfl⟩

private def Chain {W : Type*} [Fintype W] [DecidableEq W] (D : Part W → Prop) (Q : Part W) :=
  ∃ (N : ℕ) (P : Fin (N+1) → Part W), P 0 = Q ∧ (P (Fin.last N)).parts.card ≤ 1 ∧
    (∀ i : Fin N, IsMergeStep (P i.castSucc) (P i.succ)) ∧ ∀ i, D (P i)
private lemma prepend {D : Part V → Prop} {P Q : Part V} (hm : P = Q ∨ IsMergeStep P Q)
    (hd : D P) (hq : Chain D Q) : Chain D P := by
  rcases hm with rfl | hm
  · exact hq
  obtain ⟨N,F,h0,hl,hs,hw⟩ := hq
  refine ⟨N+1, Fin.cons P F, rfl, hl, ?_, Fin.cases hd hw⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [h0] using hm
  · rw [Fin.castSucc_succ]; exact hs j
private lemma project_chain (S : Finset V) {D : Part V → Prop} {E : Part S → Prop}
    (hd : ∀ P, D P → E (restrictP S P)) {Q : Part V} (h : Chain D Q) : Chain E (restrictP S Q) := by
  obtain ⟨N,P,rfl,last,step,width⟩ := h
  induction N with
  | zero =>
    have hc : (restrictP S (P 0)).parts.card ≤ 1 :=
      (card_le_card (erase_subset _ _)).trans (card_image_le.trans last)
    exact ⟨0,fun _ => restrictP S (P 0),rfl,hc,Fin.elim0,fun _ => hd _ (width 0)⟩
  | succ n ih =>
    apply prepend (restrict_step S (step 0)) (hd _ (width 0))
    apply ih (fun i => P i.succ) last _ (fun i => width i.succ)
    intro i
    simpa only [Fin.castSucc_succ] using step i.succ
end InducedProof

open InducedProof

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (t : ℕ) :
    (TwinWidthI.BoolWidth.TwinWidthLE G t → TwinWidthI.BoolWidth.TwinWidthLE (G.induce (S : Set V)) t) ∧
    (RedTwinWidthLE G t → RedTwinWidthLE (G.induce (S : Set V)) t) := by
  classical
  constructor
  · intro h
    change Chain (fun P => IsDPartition _ P t) ⊥
    rw [← restrict_bot S]
    apply project_chain S (D := fun P => IsDPartition G P t) _ h
    intro P hp
    have bound : DegreeBound (fun A B => ¬Homogeneous G A B) P t := by
      intro X hX
      convert hp X hX using 1
      congr
    have result := restrict_degree (R := fun A B => ¬Homogeneous G A B) (S := S) (T := fun X Y => ¬Homogeneous (G.induce (S : Set V)) X Y) (t := t)
      (fun A B hbad hgood => hbad (by
        rcases hgood with all | none
        · exact Or.inl fun x hx y hy => all _ (mem_trace.mp hx) _ (mem_trace.mp hy)
        · exact Or.inr fun x hx y hy => none _ (mem_trace.mp hx) _ (mem_trace.mp hy))) bound
    intro X hX
    convert result X hX using 1
    congr
  · intro h
    change Chain (fun P => IsRedDPartition _ P t) ⊥
    rw [← restrict_bot S]
    apply project_chain S (D := fun P => IsRedDPartition G P t) _ h
    intro P hp
    apply restrict_degree (R := SomeEdge G) (T := SomeEdge (G.induce (S : Set V))) _ hp
    rintro A B ⟨x,hx,y,hy,hxy⟩
    exact ⟨x.val,mem_trace.mp hx,y.val,mem_trace.mp hy,hxy⟩
