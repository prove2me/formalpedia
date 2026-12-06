-- Prove2me | solution 1 for ssc_ham_boundary_downward
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:48.610568+00:00
-- url     : https://prove2.me/submissions/4c022c05-c499-465c-8af9-08752be02564

import Definitions.hex_0d.hex_25.Def_SscHamBoundaries

open Ssc Ssc.HamCuts

private theorem unionRelation {m n : ℕ} (src dst : Fin m → Fin n) (Q W : Finset (Fin m))
    (R : EdgeRelation (Fin n)) : joined (arcRelation src dst (Q∪W)) R =
      joined (arcRelation src dst W) (joined (arcRelation src dst Q) R) := by
  funext x y
  apply propext
  simp only [joined,arcRelation,Finset.mem_union]
  constructor
  · rintro (⟨i,hi,e⟩ | h)
    · rcases hi with h | h
      · exact Or.inr (Or.inl ⟨i,h,e⟩)
      · exact Or.inl ⟨i,h,e⟩
    · exact Or.inr (Or.inr h)
  · rintro (⟨i,hi,e⟩ | ⟨i,hi,e⟩ | h)
    · exact Or.inl ⟨i,Or.inr hi,e⟩
    · exact Or.inl ⟨i,Or.inl hi,e⟩
    · exact Or.inr h

private theorem imageRest {m n : ℕ} {f : Fin m → Fin n} {S T : Finset (Fin m)}
    (one : Set.InjOn f S) (sub : T⊆S) : Disjoint ((S\T).image f) (T.image f) := by
  apply Finset.disjoint_left.mpr
  rintro v hv ht
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp ht
  have eq : j=i := one (sub hj) (Finset.mem_sdiff.mp hi).1 he
  exact (Finset.mem_sdiff.mp hi).2 (eq ▸ hj)

private theorem gluedInj {m n : ℕ} (f : Fin m → Fin n) (Q W : Finset (Fin m))
    (a : Set.InjOn f Q) (b : Set.InjOn f W) (apart : Disjoint (Q.image f) (W.image f)) :
    Set.InjOn f (↑(Q∪W) : Set (Fin m)) := by
  intro i hi j hj eq
  have cross {i j} (iQ : i ∈ Q) (jW : j ∈ W) (h : f i=f j) : False :=
    (Finset.disjoint_left.mp apart) (Finset.mem_image_of_mem f iQ) (h ▸ Finset.mem_image_of_mem f jW)
  rcases Finset.mem_union.mp hi with iQ | iW <;> rcases Finset.mem_union.mp hj with jQ | jW
  · exact a iQ jQ eq
  · exact (cross iQ jW eq).elim
  · exact (cross jQ iW eq.symm).elim
  · exact b iW jW eq

theorem solution {m n : ℕ} (src dst : Fin m → Fin n) (root : Fin n) {G S T : Finset (Fin m)}
    (can : BoundaryMinimum src dst root G S) (sub : T⊆S) : BoundaryMinimum src dst root G T := by
  classical
  rcases can with ⟨⟨inG,so,di⟩,R,connected,best⟩
  let Q := S\T
  have qsub : Q⊆S := Finset.sdiff_subset
  have whole : Q∪T=S := Finset.sdiff_union_of_subset sub
  have dis : Disjoint Q T := Finset.sdiff_disjoint
  have su := imageRest so sub
  have du := imageRest di sub
  refine ⟨⟨sub.trans inG,so.mono sub,di.mono sub⟩,joined (arcRelation src dst Q) R,?_,?_⟩
  · rw [←unionRelation,whole]; exact connected
  · intro W valid ws wd cw
    rcases valid with ⟨wG,wo,wi⟩
    have qs : Disjoint (Q.image src) (W.image src) := by rw [ws]; exact su
    have qd : Disjoint (Q.image dst) (W.image dst) := by rw [wd]; exact du
    have distinct : Disjoint Q W := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (Finset.disjoint_left.mp qs) (Finset.mem_image_of_mem src hi) (Finset.mem_image_of_mem src hj)
    have valid' : Valid src dst G (Q∪W) :=
      ⟨Finset.union_subset (qsub.trans inG) wG,gluedInj src Q W (so.mono qsub) wo qs,gluedInj dst Q W (di.mono qsub) wi qd⟩
    have src' : (Q∪W).image src=S.image src := by rw [Finset.image_union,ws,←Finset.image_union,whole]
    have dst' : (Q∪W).image dst=S.image dst := by rw [Finset.image_union,wd,←Finset.image_union,whole]
    have full := best _ valid' src' dst' (by rw [unionRelation]; exact cw)
    rw [←whole,Finset.sum_union dis,Finset.sum_union distinct] at full
    exact Nat.le_of_add_le_add_left full
