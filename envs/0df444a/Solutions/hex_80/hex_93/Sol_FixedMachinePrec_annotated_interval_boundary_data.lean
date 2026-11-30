-- Prove2me | solution 1 for FixedMachinePrec.annotated_interval_boundary_data
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-11-27T09:58:30.480458+00:00
-- url     : https://prove2.me/submissions/f5a396a0-27aa-4787-ab8d-9412729b8bef
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator
import Theorems.hex_b5.hex_16.Thm_FixedMachinePrec_annotated_intervals_with_separator_marks

open FixedMachinePrec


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
        (∀ t ∈ marks, (∃ P ∈ atom, ∃ H ∈ F (m+1), ∃ B ∈ atom,
          slotsBetween S 0 t = W ∩ (P ∪ (H \ B))) ∨
          ∃ X ∈ F 5, slotsBetween S 0 t = W ∩ X) ∧
        ∀ A ∈ gaps S marks, A.Nonempty → (A ∈ D ∧ m < A.card ∧ A.card < W.card) ∨
          (A.card = m ∧ IsAntichainSet prec A)  := by
  classical
  let F := family prec rank m
  have repr {k X} : X ∈ F k ↔ ∃ f : Formula N, f.Valid m ∧ f.leaves ≤ k ∧ f.eval prec rank = X := by simp [F,family]
  have co {k X} (hx : X ∈ F k) : Finset.univ \ X ∈ F k := by obtain ⟨f,hv,hl,rfl⟩ := repr.mp hx;exact repr.mpr ⟨f.compl,hv,hl,rfl⟩
  have join {i j A B} (a : A ∈ F i) (b : B ∈ F j) : A ∪ B ∈ F (i+j) := by
    obtain ⟨f,hf,lf,rfl⟩ := repr.mp a; obtain ⟨g,hg,lg,rfl⟩ := repr.mp b
    exact repr.mpr ⟨.union f g,⟨hf,hg⟩,Nat.add_le_add lf lg,rfl⟩
  have meet {i j A B} (a : A ∈ F i) (b : B ∈ F j) : A ∩ B ∈ F (i+j) := by
    obtain ⟨f,hf,lf,rfl⟩ := repr.mp a; obtain ⟨g,hg,lg,rfl⟩ := repr.mp b
    exact repr.mpr ⟨.inter f g,⟨hf,hg⟩,Nat.add_le_add lf lg,rfl⟩
  have diff {i j A B} (a : A ∈ F i) (b : B ∈ F j) : A \ B ∈ F (i+j) := by
    obtain ⟨f,hf,lf,rfl⟩ := repr.mp a; obtain ⟨g,hg,lg,rfl⟩ := repr.mp b
    exact repr.mpr ⟨.inter f g.compl,⟨hf,hg⟩,Nat.add_le_add lf lg,by ext; simp [Formula.eval]⟩
  obtain ⟨D,hroot,nodes,step⟩ := annotated_intervals_with_separator_marks m prec hm hp rank hr hf walk
  refine ⟨D,hroot,nodes,?_⟩
  intro W hw big
  obtain ⟨s,marks,hs,hk,hi,hr,marksOK,gapsOK⟩ := step W hw big
  refine ⟨s,marks,hs,hk,hi,hr,?_,gapsOK⟩
  intro t ht
  obtain ⟨τ,q,orient,P,hP,Dq,hD,wP,hwp,wD,hwd,prior,later,wp,wd,side⟩ := marksOK t ht
  rcases side with ⟨H,hh,early,late⟩ | ⟨H₀,hh,R,hR,wV,hv,v,qv,future,center,early,late⟩
  · left
    rcases orient with forward | reverse
    · refine ⟨P,hP,H,hh,wD,hwd,?_⟩
      ext x;rw [forward]; simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
      by_cases hx : x ∈ W <;> simp [hx]; have := prior x hx;have := later x hx;have := wd x hx;have := early x hx;have := late x hx;grind
    · refine ⟨Dq,hD,_,co hh,wP,hwp,?_⟩
      ext x;rw [reverse];simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and]
      by_cases hx : x ∈ W <;> simp [hx]; have := prior x hx;have := later x hx;have := wp x hx;have := early x hx;have := late x hx;grind
  · right
    have facts (x) (hx : x ∈ W) := And.intro (prior x hx) (And.intro (later x hx) (And.intro (wp x hx) (And.intro (wd x hx) (And.intro (future x hx) (And.intro (center x hx) (And.intro (early x hx) (late x hx)))))))
    rcases orient with forward | reverse
    · refine ⟨_,join hP (diff (meet hh hR) (join hwd hv)),?_⟩
      ext x;rw [forward]; simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
      by_cases hx : x ∈ W <;> simp [hx]; have h := facts x hx; simp only [Finset.mem_inter] at h;grind
    · refine ⟨_,join (join hD hv) (diff (co (meet hh hR)) hwp),?_⟩
      ext x;rw [reverse]; simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and]
      by_cases hx : x ∈ W <;> simp [hx]; have h := facts x hx; simp only [Finset.mem_inter] at h;grind
