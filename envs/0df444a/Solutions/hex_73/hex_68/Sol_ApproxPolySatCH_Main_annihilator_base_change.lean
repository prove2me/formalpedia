-- Prove2me | solution 1 for ApproxPolySatCH.Main.annihilator_base_change
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:32:46.184203+00:00
-- url     : https://prove2.me/submissions/442ffb10-6dc4-4d65-98f8-77889ffc4310

import Definitions.hex_ae.hex_0a.Def_ApproxPolySatCH_Main_ResultantLanguages

set_option autoImplicit false

open ApproxPolySatCH.Main

namespace P2M_73680719

/-- Coefficientwise application of an additive map. -/
noncomputable def proj {k K : Type} [Field k] [Field K] {σ : Type} (g : K →+ k)
    (P : MvPolynomial σ K) : MvPolynomial σ k :=
  AddMonoidAlgebra.map g P

theorem coeff_proj {k K : Type} [Field k] [Field K] {σ : Type} (g : K →+ k)
    (P : MvPolynomial σ K) (m : σ →₀ ℕ) :
    MvPolynomial.coeff m (proj g P) = g (MvPolynomial.coeff m P) := rfl

theorem proj_add {k K : Type} [Field k] [Field K] {σ : Type} (g : K →+ k)
    (P Q : MvPolynomial σ K) : proj g (P + Q) = proj g P + proj g Q := by
  ext m; simp [coeff_proj]

theorem proj_zero {k K : Type} [Field k] [Field K] {σ : Type} (g : K →+ k) :
    proj g (0 : MvPolynomial σ K) = 0 := by
  ext m; simp [coeff_proj]

theorem proj_C_mul_map {k K : Type} [Field k] [Field K] [Algebra k K] {σ : Type}
    (g : K →ₗ[k] k) (c : K) (q : MvPolynomial σ k) :
    proj g.toAddMonoidHom (MvPolynomial.C c * MvPolynomial.map (algebraMap k K) q) =
      MvPolynomial.C (g c) * q := by
  ext m
  rw [coeff_proj, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
  have : c * algebraMap k K (MvPolynomial.coeff m q) = MvPolynomial.coeff m q • c := by
    rw [Algebra.smul_def, mul_comm]
  simp only [LinearMap.toAddMonoidHom_coe]
  rw [this, map_smul, smul_eq_mul, mul_comm]

theorem proj_eval {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ}
    (g : K →ₗ[k] k) (f : Fin m → Poly k n) (P : MvPolynomial (Fin m) K) :
    proj g.toAddMonoidHom (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.map (algebraMap k K) (f i)) P) =
      MvPolynomial.eval₂Hom MvPolynomial.C f (proj g.toAddMonoidHom P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have h1 : proj g.toAddMonoidHom (MvPolynomial.monomial u a) =
        MvPolynomial.monomial u (g a) := by
      ext m'
      rw [coeff_proj, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      split_ifs <;> simp
    rw [h1]
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
    have h2 : (u.prod fun i e => (MvPolynomial.map (algebraMap k K) (f i)) ^ e) =
        MvPolynomial.map (algebraMap k K) (u.prod fun i e => f i ^ e) := by
      rw [map_finsuppProd]
      simp only [map_pow]
    rw [h2, proj_C_mul_map]
  | add p q hp hq =>
    rw [map_add, proj_add, hp, hq, proj_add, map_add]

theorem reconstruct {k K : Type} [Field k] [Field K] [Algebra k K] {σ : Type}
    (P : MvPolynomial σ K) :
    ∃ s : Finset (Module.Basis.ofVectorSpaceIndex k K),
      P = ∑ j ∈ s, MvPolynomial.C (Module.Basis.ofVectorSpace k K j) *
        MvPolynomial.map (algebraMap k K)
          (proj ((Module.Basis.ofVectorSpace k K).coord j).toAddMonoidHom P) := by
  classical
  set b := Module.Basis.ofVectorSpace k K with hb
  refine ⟨P.support.biUnion (fun m => (b.repr (MvPolynomial.coeff m P)).support), ?_⟩
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, coeff_proj,
    LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply]
  have hsub : (b.repr (MvPolynomial.coeff m P)).support ⊆
      P.support.biUnion (fun m => (b.repr (MvPolynomial.coeff m P)).support) := by
    by_cases hm : m ∈ P.support
    · exact Finset.subset_biUnion_of_mem (fun m => (b.repr (MvPolynomial.coeff m P)).support) hm
    · rw [MvPolynomial.notMem_support_iff.mp hm]; simp
  conv_lhs => rw [← b.linearCombination_repr (MvPolynomial.coeff m P)]
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [Algebra.smul_def]
    ring
  · intro j _; simp

end P2M_73680719

theorem solution {k : Type} [Field k] {n : ℕ}
    (f : Fin (n + 1) → Poly k n) (H : Poly k (n + 1))
    (hker : annihilator f = Ideal.span {H}) :
    annihilator (extendedSystem f) =
      Ideal.span {MvPolynomial.map (algebraMap k (Constants k)) H} := by
  apply le_antisymm
  · intro P hP
    unfold annihilator at hP
    rw [RingHom.mem_ker] at hP
    obtain ⟨s, hs⟩ := P2M_73680719.reconstruct (k := k) (K := Constants k) P
    rw [hs]
    apply Ideal.sum_mem
    intro j _
    apply Ideal.mul_mem_left
    have hj : P2M_73680719.proj ((Module.Basis.ofVectorSpace k (Constants k)).coord j).toAddMonoidHom P
        ∈ annihilator f := by
      unfold annihilator
      rw [RingHom.mem_ker, ← P2M_73680719.proj_eval]
      have h0 : MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i => MvPolynomial.map (algebraMap k (Constants k)) (f i)) P = 0 := hP
      rw [h0, P2M_73680719.proj_zero]
    rw [hker, Ideal.mem_span_singleton] at hj
    obtain ⟨q, hq⟩ := hj
    rw [Ideal.mem_span_singleton, hq, map_mul]
    exact dvd_mul_right _ _
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have hH : H ∈ annihilator f := by rw [hker]; exact Ideal.mem_span_singleton_self H
    unfold annihilator at hH ⊢
    rw [RingHom.mem_ker] at hH ⊢
    have key : MvPolynomial.eval₂Hom MvPolynomial.C (extendedSystem f)
        (MvPolynomial.map (algebraMap k (Constants k)) H) =
        MvPolynomial.map (algebraMap k (Constants k)) (MvPolynomial.eval₂Hom MvPolynomial.C f H) := by
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]
      rw [MvPolynomial.eval₂_comp_left, MvPolynomial.map_comp_C]
      rfl
    rw [key, hH, map_zero]

