-- Prove2me | solution 1 for FixedMachinePrec.annotated_intervals_with_separator_marks
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T12:59:53.190428+00:00
-- url     : https://prove2.me/submissions/bfe8ef26-6856-406a-bdeb-83cd2f722b70
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator
import Theorems.hex_ae.hex_31.Thm_FixedMachinePrec_recursive_marks_and_qualifier_groups
import Theorems.hex_82.hex_12.Thm_FixedMachinePrec_common_cutoff_spare_endpoint
import Theorems.hex_15.hex_06.Thm_FixedMachinePrec_spare_slot_group_bound
import Theorems.hex_56.hex_32.Thm_FixedMachinePrec_reverse_frame_family

open FixedMachinePrec

private theorem union_cost {N} (p : Fin N → Fin N → Prop) [DecidableRel p] (r : Fin N → ℕ) (m i j : ℕ) (l : List (Finset (Fin N))) (A : Finset (Fin N))
    (ha : A ∈ family p r m i) (hl : ∀ B ∈ l, B ∈ family p r m j) :
    l.foldl (· ∪ ·) A ∈ family p r m (i+l.length*j) := by
  induction l generalizing i A with
  | nil => simpa using ha
  | cons b l ih =>
    have hb := hl b (by simp)
    have h : A ∪ b ∈ family p r m (i+j) := by
      simp only [family,Finset.mem_filter,Finset.mem_univ,true_and] at ha hb ⊢
      obtain ⟨f,hf,lf,rfl⟩ := ha; obtain ⟨g,hg,lg,rfl⟩ := hb
      exact ⟨.union f g,⟨hf,hg⟩,Nat.add_le_add lf lg,rfl⟩
    simpa [Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (i+j) _ h (fun B hB => hl B (by simp [hB]))

theorem solution {N : ℕ} (m : ℕ) (prec : Fin N → Fin N → Prop) [DecidableRel prec] (hm : 3 ≤ m) (hp : IsStrictOrder' prec) (rank : Fin N → ℕ) (hr : IsTopoRank prec rank)
    (hf : ∃ S, IsFullSchedule prec m Finset.univ S)
    (walk : ∀ (p : Fin N → Fin N → Prop) [DecidableRel p], IsStrictOrder' p → ∀ U pri S,
      IsPriorityList p U pri → IsNormalized p m U pri S → ∀ k s, k < U.card → Separates p S (priorityPrefix pri k) s →
      ∃ t ≥ s, Separates p S (priorityPrefix pri k) t ∧ Separates p S (priorityPrefix pri (k+1)) t) :
let F := family prec rank m
    let atom := F 1
    ∃ D : Finset (Finset (Fin N)), (m < N → Finset.univ ∈ D) ∧
      (∀ V ∈ D, V = Finset.univ ∨ ∃ (τ : Fin N → ℕ) (a p q b : ℕ) (L : Finset (Fin N)),
          a ≤ p ∧ p < q ∧ q ≤ b ∧ (∀ x, x ∈ V ↔ p < τ x ∧ τ x < q) ∧
          ∃ Q ∈ F (3*m), ∃ P ∈ atom, ∃ B ∈ atom,
            (∀ x ∈ V, x ∈ Q ↔ x ∉ L) ∧ (∀ x ∈ V \ L, x ∈ P) ∧ (∀ x ∈ P, τ x < q) ∧
            (∀ x ∈ B, τ x ≤ p) ∧ (∀ x ∈ Q, τ x ≤ p → x ∈ B) ∧
          ∃ X ∈ atom, ∃ Y ∈ atom, ∃ Z ∈ atom,
            (∀ x ∈ V ∩ L, x ∈ X ∩ Y) ∧ (∀ x ∈ X, p < τ x) ∧ (∀ x ∈ Y, τ x < b) ∧
            (∀ x ∈ Z, q ≤ τ x) ∧
            ((∃ H ∈ F m, (∀ x, a < τ x → τ x < b → (x ∈ L ↔ x ∈ Y ∧ x ∉ H)) ∧
              (∀ x ∈ L, q ≤ τ x → x ∈ Z)) ∨
             ∃ A ∈ atom, ∃ R ∈ atom, ∃ C ∈ atom, ∃ v, q ≤ v ∧
              (∀ x, a < τ x → τ x < b → (x ∈ L ↔ x ∉ A ∧ x ∈ R)) ∧
              (∀ x ∈ C, v ≤ τ x) ∧ (∀ x ∈ L, v ≤ τ x → x ∈ C) ∧
              (∀ x ∈ L, q ≤ τ x → τ x < v → x ∈ Z))) ∧
      ∀ W ∈ D, m < W.card → ∃ S marks, IsFullSchedule prec m W S ∧ marks ≠ [] ∧
        marks.Pairwise (· < ·) ∧ (∀ t ∈ marks, 1 ≤ t ∧ t ≤ S.length) ∧
        (∀ t ∈ marks, ∃ (τ : Fin N → ℕ) (q : ℕ),
          ((∀ x, x ∈ slotsBetween S 0 t ↔ x ∈ W ∧ τ x < q) ∨
           (∀ x, x ∈ slotsBetween S 0 t ↔ x ∈ W ∧ q < τ x)) ∧
          ∃ P ∈ atom, ∃ Dq ∈ atom, ∃ wP ∈ atom, ∃ wD ∈ atom,
          (∀ x ∈ W, x ∈ P → τ x < q) ∧ (∀ x ∈ W, x ∈ Dq → q < τ x) ∧
          (∀ x ∈ W, x ∈ wP ↔ x ∈ P ∨ τ x = q) ∧ (∀ x ∈ W, x ∈ wD ↔ x ∈ Dq ∨ τ x = q) ∧
          ((∃ H ∈ F (m+1), (∀ x ∈ W, τ x < q → x ∉ H → x ∈ P) ∧
                   (∀ x ∈ W, q < τ x → x ∈ H → x ∈ Dq)) ∨
           ∃ H₀ ∈ atom, ∃ R ∈ atom, ∃ wV ∈ atom, ∃ v, q < v ∧
             (∀ x ∈ W, x ∈ wV → v ≤ τ x) ∧ (∀ x ∈ W, v ≤ τ x → x ∈ H₀ → x ∈ wV) ∧
             (∀ x ∈ W, τ x < q → x ∉ H₀ ∩ R → x ∈ P) ∧
             (∀ x ∈ W, q < τ x → τ x < v → x ∈ H₀ ∩ R → x ∈ Dq))) ∧
        ∀ A ∈ gaps S marks, A.Nonempty → (A ∈ D ∧ m < A.card ∧ A.card < W.card) ∨
          (A.card = m ∧ IsAntichainSet prec A)   := by
  classical
  let F := family prec rank m
  let layer := fun k => F k ∪ family (fun x y => prec y x) (fun x => N+1-rank x) m k
  let charged := fun (g : ℕ) => g ≤ 1 ∨ ∃ (p : Fin N → Fin N → Prop) (W L V Z : Finset (Fin N)) (G : Fin g → Finset (Fin N)),
      Z.card = m ∧ Z ⊆ W ∧ V ⊆ W ∧ (∀ i, ∃ x ∈ V, x ∈ G i ∧ x ∉ L) ∧
      (∀ x ∈ V \ L, ∃ y ∈ Z, p x y) ∧ (∀ i x, x ∈ G i → ∀ y, p x y → y ∈ G i) ∧
      (∀ i j, i ≠ j → Disjoint (G i ∩ W) (G j ∩ W)) ∧ (∃ e ∈ Z, ∀ x ∈ W \ L, ¬p x e)
  let grouped := fun h c (X : Finset (Fin N)) => ∃ head ∈ layer h, ∃ tail : List (Finset (Fin N)),
      charged (tail.length+1) ∧ (∀ A ∈ tail, A ∈ layer c) ∧ X = tail.foldl (· ∪ ·) head
  let atom := layer 1
  have lay (k) : layer k = F k := by simp [layer,F,reverse_frame_family prec rank hr]
  have width {g} (h : charged g) : g ≤ m-1 := by
    rcases h with small | ⟨p,W,L,V,Z,G,size,domain,inside,survive,reach,up,apart,spare⟩
    · omega
    · exact spare_slot_group_bound p W L V Z G size domain inside survive reach up apart spare
  have grouped_cost {h c X} (hg : grouped h c X) : X ∈ F (h+(m-2)*c) := by
    obtain ⟨a,ha,l,hw,hl,rfl⟩ := hg
    have bound := width hw
    have hl' (B) (hB : B ∈ l) : B ∈ F c := lay c ▸ hl B hB
    have cost := union_cost prec rank m h c l a (show a ∈ F h from lay h ▸ ha) hl'
    simp only [family,Finset.mem_filter,Finset.mem_univ,true_and,F] at cost ⊢
    obtain ⟨f,hv,hlv,he⟩ := cost
    exact ⟨f,hv,hlv.trans (Nat.add_le_add_left (Nat.mul_le_mul_right c (by omega)) _),he⟩
  have exactCost {X} (hx : grouped (m+4) 2 X) : X ∈ F (3*m) := by
    have eq : m+4+(m-2)*2=3*m := by omega
    simpa only [eq] using grouped_cost hx
  have flatCost {X} (hx : grouped 2 1 X) : X ∈ F m := by
    have eq : 2+(m-2)*1=m := by omega
    simpa only [eq] using grouped_cost hx
  have cutoffCost {H} (hH : ∃ P ∈ atom, ∃ carry, grouped 2 1 carry ∧ H=P \ carry) : H ∈ F (m+1) := by
    obtain ⟨P,ha,carry,hc,rfl⟩ := hH
    have hl : P ∈ F 1 := lay _ ▸ ha
    have hh := flatCost hc
    simp only [F,family,Finset.mem_filter,Finset.mem_univ,true_and] at hl hh ⊢
    obtain ⟨f,hf,lf,rfl⟩ := hl; obtain ⟨g,hg,lg,rfl⟩ := hh
    exact ⟨.inter f g.compl,⟨hf,hg⟩,show f.leaves+g.leaves ≤ m+1 by omega,by ext; simp [Formula.eval]⟩
  obtain ⟨D,root,nodes,step⟩ := recursive_marks_and_qualifier_groups m prec hm hp rank hr hf
    (fun p _ hp U pri S hl norm k s hk ext up => common_cutoff_spare_endpoint m p hp U pri hl S norm k s hk ext up)
  have atomEq : atom = F 1 := lay 1
  have inputAtom {A} (h : A ∈ atom) : A ∈ F 1 := atomEq ▸ h
  refine ⟨D,root,?_,?_⟩
  · intro V hv
    rcases nodes V hv with h | ⟨τ,a,p,q,b,L,hap,hpq,hqb,iv,Q,hQ,P,hP,B,hB,args,high,prior,weak,past,X,hX,Y,hY,Z,hZ,low,later,toB,atQ,side⟩
    · exact Or.inl h
    · refine Or.inr ⟨τ,a,p,q,b,L,hap,hpq,hqb,iv,Q,exactCost hQ,P,inputAtom hP,B,inputAtom hB,args,high,prior,weak,past,X,inputAtom hX,Y,inputAtom hY,Z,inputAtom hZ,low,later,toB,atQ,?_⟩
      rcases side with ⟨H,hH,rest⟩ | opp
      · exact Or.inl ⟨H,flatCost hH,rest⟩
      · right; change (∃ A ∈ atom, ∃ R ∈ atom, ∃ C ∈ atom, _) at opp; simpa only [atomEq] using opp
  · intro W hw big
    obtain ⟨s,ts,hs,hk,hi,hr,marks,gaps⟩ := step W hw big
    refine ⟨s,ts,hs,hk,hi,hr,?_,gaps⟩
    intro t ht
    obtain ⟨τ,q,ori,P,hP,Dq,hD,wP,hp',wD,hd,prior,later,wp,wd,side⟩ := marks t ht
    refine ⟨τ,q,ori,P,inputAtom hP,Dq,inputAtom hD,wP,inputAtom hp',wD,inputAtom hd,prior,later,wp,wd,?_⟩
    rcases side with ⟨H,hH,rest⟩|opp
    · exact Or.inl ⟨H,cutoffCost hH,rest⟩
    · right; change (∃ H₀ ∈ atom, ∃ R ∈ atom, ∃ wV ∈ atom, _) at opp; simpa only [atomEq] using opp
