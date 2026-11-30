-- Prove2me | solution 1 for DisjointIPS.joint_source_degree_iff_one_block
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:23:57.909583+00:00
-- url     : https://prove2.me/submissions/9ea59170-d103-482a-b35d-950f35fc0b73

import Definitions.hex_a9.hex_39.Def_B66P0614
open DisjointIPS
open scoped TensorProduct

private theorem annihilator {F X I : Type} [Field F] (A : I → MvPolynomial X F) (d : Nat) (h : ¬ localCert A d) :
    ∃ f : MvPolynomial X F →ₗ[F] F, f 1 ≠ 0 ∧ ∀ v ∈ generators A d, f v = 0 := by
  let W := Submodule.span F (generators A d)
  obtain ⟨f,h1,hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (show (1:MvPolynomial X F) ∉ W from h) inferInstance
  refine ⟨f,h1,?_⟩; intro v hv; apply (Submodule.mem_bot F).mp; rw [← hker]
  exact ⟨v,Submodule.subset_span hv,rfl⟩

theorem solution {F X I Y J : Type} [Field F] (A : I → MvPolynomial X F) (B : J → MvPolynomial Y F) (d : Nat) :
    DisjointIPS.jointCert A B d ↔ DisjointIPS.localCert A d ∨ DisjointIPS.localCert B d := by
  classical
  let G := Submodule.span F (pairs A B d)
  constructor
  · intro h
    by_contra! neither
    obtain ⟨f,f1,f0⟩ := annihilator A d neither.1
    obtain ⟨g,g1,g0⟩ := annihilator B d neither.2
    let test := (TensorProduct.lid F F).toLinearMap.comp (TensorProduct.map f g)
    have pure (v : MvPolynomial X F) (z : MvPolynomial Y F) : test (v ⊗ₜ[F] z) = f v * g z := by simp [test]
    have kills : G ≤ LinearMap.ker test := by
      apply Submodule.span_le.mpr; rintro _ ⟨u,w,hd,hm,rfl⟩
      change test _ = 0; rw [pure]; rcases hm with l|r
      · rw [f0 _ ⟨u,by omega,l,rfl⟩,zero_mul]
      · rw [g0 _ ⟨w,by omega,r,rfl⟩,mul_zero]
    have impossible := kills (show _ ∈ G from h)
    change test ((1:MvPolynomial X F) ⊗ₜ[F] (1:MvPolynomial Y F))=0 at impossible
    exact (mul_ne_zero f1 g1) ((pure _ _).symm.trans impossible)
  · rintro (la|lb)
    · let inj := (TensorProduct.mk F (MvPolynomial X F) (MvPolynomial Y F)).flip (1:MvPolynomial Y F)
      have push : Submodule.span F (generators A d) ≤ G.comap inj := by
        apply Submodule.span_le.mpr; rintro _ ⟨w,wd,wm,rfl⟩
        apply Submodule.subset_span
        exact ⟨w,[],by simpa using wd,Or.inl wm,by simp [substWord,inj]⟩
      exact push la
    · let inj := TensorProduct.mk F (MvPolynomial X F) (MvPolynomial Y F) (1:MvPolynomial X F)
      have push : Submodule.span F (generators B d) ≤ G.comap inj := by
        apply Submodule.span_le.mpr; rintro _ ⟨w,wd,wm,rfl⟩
        apply Submodule.subset_span
        exact ⟨[],w,by simpa using wd,Or.inr wm,by simp [substWord,inj]⟩
      exact push lb
