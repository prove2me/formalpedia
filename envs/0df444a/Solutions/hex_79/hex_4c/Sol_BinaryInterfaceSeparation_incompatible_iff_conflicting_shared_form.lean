-- Prove2me | solution 1 for BinaryInterfaceSeparation.incompatible_iff_conflicting_shared_form
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:21:37.58793+00:00
-- url     : https://prove2.me/submissions/5b40bb23-ccb3-4721-ab1d-a6bb9c4fb3dd

import Definitions.hex_f6.hex_3b.Def_B66P0609
open BinaryInterfaceSeparation

theorem solution {X U V Y Z : Type} [AddCommGroup X] [AddCommGroup U] [AddCommGroup V] [AddCommGroup Y] [AddCommGroup Z]
    [Module BinaryInterfaceSeparation.K X] [Module BinaryInterfaceSeparation.K U] [Module BinaryInterfaceSeparation.K V] [Module BinaryInterfaceSeparation.K Y] [Module BinaryInterfaceSeparation.K Z]
    (A : X →ₗ[BinaryInterfaceSeparation.K] Y) (B : U →ₗ[BinaryInterfaceSeparation.K] Y) (C : X →ₗ[BinaryInterfaceSeparation.K] Z) (D : V →ₗ[BinaryInterfaceSeparation.K] Z) (a : Y) (b : Z)
    (ha : ∃ x, BinaryInterfaceSeparation.allows A B a x) (hb : ∃ x, BinaryInterfaceSeparation.allows C D b x) :
    (¬ ∃ x, BinaryInterfaceSeparation.allows A B a x ∧ BinaryInterfaceSeparation.allows C D b x) ↔
    ∃ (f : X →ₗ[BinaryInterfaceSeparation.K] BinaryInterfaceSeparation.K) (i j : BinaryInterfaceSeparation.K), f ≠ 0 ∧ i ≠ j ∧
      (∀ x, BinaryInterfaceSeparation.allows A B a x → f x = i) ∧ (∀ x, BinaryInterfaceSeparation.allows C D b x → f x = j) := by
  constructor
  · intro incompatible
    let L := joint A B C D
    have hnot : (a,b) ∉ LinearMap.range L := by
      rintro ⟨⟨x,u,v⟩,h⟩; exact incompatible ⟨x,⟨u,congrArg Prod.fst h⟩,⟨v,congrArg Prod.snd h⟩⟩
    obtain ⟨φ,hne,hbot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    let P := φ.comp (LinearMap.inl K Y Z)
    let Q := φ.comp (LinearMap.inr K Y Z)
    have splitφ (y : Y) (z : Z) : φ (y,z) = P y + Q z := by
      change φ (y,z) = φ (y,0) + φ (0,z); rw [← map_add]; simp
    have kill (x : X) (u : U) (v : V) : P (A x+B u) + Q (C x+D v) = 0 := by
      rw [← splitφ]; apply (Submodule.mem_bot K).mp; rw [← hbot]
      exact ⟨L (x,u,v),⟨(x,u,v),rfl⟩,rfl⟩
    have hP (u : U) : P (B u) = 0 := by simpa using kill 0 u 0
    have hQ (v : V) : Q (D v) = 0 := by simpa using kill 0 0 v
    have hX (x : X) : P (A x) + Q (C x) = 0 := by simpa using kill x 0 0
    let f := P.comp A
    have left (x : X) (hx : allows A B a x) : f x = P a := by
      obtain ⟨u,hu⟩ := hx; rw [← hu,map_add,hP,add_zero]; rfl
    have right (x : X) (hx : allows C D b x) : f x = -(Q b) := by
      obtain ⟨v,hv⟩ := hx; rw [← hv,map_add,hQ,add_zero]; exact eq_neg_of_add_eq_zero_left (hX x)
    have neq : P a ≠ -(Q b) := by
      intro h; apply hne; rw [splitφ,h,neg_add_cancel]
    refine ⟨f,P a,-(Q b),?_,neq,left,right⟩
    intro hz; obtain ⟨x,hx⟩ := ha; obtain ⟨y,hy⟩ := hb
    apply neq; rw [← left x hx,← right y hy,hz]; rfl
  · rintro ⟨f,i,j,_,hne,hl,hr⟩ ⟨x,ha',hb'⟩; exact hne ((hl x ha').symm.trans (hr x hb'))
