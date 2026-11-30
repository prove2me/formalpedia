-- Prove2me | solution 1 for FixedMachinePrec.localized_large_domain_certificates
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-11-27T09:55:00.638914+00:00
-- url     : https://prove2.me/submissions/49413d8c-d0a9-4988-91ce-21f164f0ac70
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Theorems.hex_80.hex_93.Thm_FixedMachinePrec_annotated_interval_boundary_data
import Theorems.hex_6c.hex_1f.Thm_FixedMachinePrec_common_cutoff_actual_walk

open FixedMachinePrec


theorem solution {N : ℕ} (m : ℕ) (prec : Fin N → Fin N → Prop) [DecidableRel prec] (hm : 3 ≤ m) (hp : IsStrictOrder' prec) (rank : Fin N → ℕ) (hr : IsTopoRank prec rank)
    (hf : ∃ S, IsFullSchedule prec m Finset.univ S) :
let F := family prec rank m
    let atom := F 1
    ∃ D : Finset (Finset (Fin N)), (m < N → Finset.univ ∈ D) ∧
      (∀ V ∈ D, V = Finset.univ ∨ ∃ Q ∈ F (3*m), ∃ P ∈ atom, ∃ B ∈ atom, ∃ L,
        V = ((Q ∩ P) \ B) ∪ L ∧
        ((∃ X ∈ atom, ∃ Y ∈ atom, ∃ Z ∈ atom, ∃ H ∈ F m, L = (X ∩ Y) \ (Z ∪ H)) ∨ L ∈ F 6)) ∧
      ∀ W ∈ D, m < W.card → ∃ S marks, IsFullSchedule prec m W S ∧ marks ≠ [] ∧
        marks.Pairwise (· < ·) ∧ (∀ t ∈ marks, 1 ≤ t ∧ t ≤ S.length) ∧
        (∀ t ∈ marks, (∃ P ∈ atom, ∃ H ∈ F (m+1), ∃ B ∈ atom,
          slotsBetween S 0 t = W ∩ (P ∪ (H \ B))) ∨
          ∃ X ∈ F 5, slotsBetween S 0 t = W ∩ X) ∧
        ∀ A ∈ gaps S marks, A.Nonempty → (A ∈ D ∧ m < A.card ∧ A.card < W.card) ∨
          (A.card = m ∧ IsAntichainSet prec A) := by
  classical
  let F := family prec rank m
  have repr {k X} : X ∈ F k ↔ ∃ f : Formula N, f.Valid m ∧ f.leaves ≤ k ∧ f.eval prec rank = X := by simp [F,family]
  have meet {i j A B} (a : A ∈ F i) (b : B ∈ F j) : A ∩ B ∈ F (i+j) := by
    obtain ⟨f,hf,lf,rfl⟩ := repr.mp a; obtain ⟨g,hg,lg,rfl⟩ := repr.mp b
    exact repr.mpr ⟨.inter f g,⟨hf,hg⟩,Nat.add_le_add lf lg,rfl⟩
  have diff {i j A B} (a : A ∈ F i) (b : B ∈ F j) : A \ B ∈ F (i+j) := by
    obtain ⟨f,hf,lf,rfl⟩ := repr.mp a; obtain ⟨g,hg,lg,rfl⟩ := repr.mp b
    exact repr.mpr ⟨.inter f g.compl,⟨hf,hg⟩,Nat.add_le_add lf lg,by ext; simp [Formula.eval]⟩
  obtain ⟨D,hroot,annot,steps⟩ := annotated_interval_boundary_data m prec hm hp rank hr hf (fun p _ hp U pri S hl hz k s hk hs => common_cutoff_actual_walk m p hp U pri hl S hz k s hk hs)
  refine ⟨D,hroot,?_,steps⟩
  intro V hv
  rcases annot V hv with root | ⟨τ,a,p,q,b,L,ap,pq,qb,interval,Q,hQ,P,hP,B,hB,inside,high,before,weak,past,X,hX,Y,hY,Z,hZ,low,after,byEnd,atQ,side⟩
  · exact Or.inl root
  have highEq : V \ L = (Q ∩ P) \ B := by
    ext x; simp only [Finset.mem_sdiff,Finset.mem_inter]; constructor
    · rintro ⟨hx,hn⟩
      exact ⟨⟨(inside x hx).mpr hn,high x (Finset.mem_sdiff.mpr ⟨hx,hn⟩)⟩,fun hh => ((interval x).mp hx).1.not_ge (weak x hh)⟩
    · rintro ⟨⟨hq,hp⟩,hn⟩
      have hx := (interval x).mpr ⟨lt_of_not_ge (fun h => hn (past x hq h)),before x hp⟩
      exact ⟨hx,(inside x hx).mp hq⟩
  refine Or.inr ⟨Q,hQ,P,hP,B,hB,V ∩ L,?_,?_⟩
  · rw [← highEq];ext; simp;tauto
  rcases side with ⟨H,hH,hcut,sep⟩ | ⟨A,hA,R,hR,C,hC,v,qv,hcut,atV,center,sep⟩
  · left;refine ⟨X,hX,Y,hY,Z,hZ,H,hH,?_⟩
    ext x; simp only [Finset.mem_inter,Finset.mem_sdiff,Finset.mem_union]; constructor
    · rintro ⟨hx,hl⟩
      obtain ⟨lx,rx⟩ := (interval x).mp hx
      exact ⟨Finset.mem_inter.mp (low x (Finset.mem_inter.mpr ⟨hx,hl⟩)),fun h => h.elim (fun hz => rx.not_ge (atQ _ hz)) ((hcut x (by omega) (by omega)).mp hl).2⟩
    · rintro ⟨⟨hx,hy⟩,hn⟩
      have lx := after x hx; have rx := byEnd x hy
      have hl := (hcut x (by omega) rx).mpr ⟨hy,fun h => hn (Or.inr h)⟩
      exact ⟨(interval x).mpr ⟨lx,lt_of_not_ge (fun h => hn (Or.inl (sep x hl h)))⟩,hl⟩
  · right
    have eq : V ∩ L = (((((X ∩ Y) \ A) ∩ R) \ C) \ Z) := by
      ext x; simp only [Finset.mem_sdiff,Finset.mem_inter]; constructor
      · rintro ⟨hx,hl⟩
        obtain ⟨lx,rx⟩ := (interval x).mp hx
        obtain ⟨ha,hr⟩ := (hcut x (by omega) (by omega)).mp hl
        exact ⟨⟨⟨⟨Finset.mem_inter.mp (low x (Finset.mem_inter.mpr ⟨hx,hl⟩)),ha⟩,hr⟩,fun hc => by have := atV x hc;omega⟩,fun hz => rx.not_ge (atQ x hz)⟩
      · rintro ⟨⟨⟨⟨⟨hx,hy⟩,ha⟩,hr⟩,nc⟩,nz⟩
        have lx := after x hx; have rx := byEnd x hy
        have hl := (hcut x (by omega) rx).mpr ⟨ha,hr⟩
        have xv := lt_of_not_ge (fun h => nc (center x hl h))
        exact ⟨(interval x).mpr ⟨lx,lt_of_not_ge (fun h => nz (sep x hl h xv))⟩,hl⟩
    rw [eq]; exact diff (diff (meet (diff (meet hX hY) hA) hR) hC) hZ
