-- Prove2me | solution 1 for WeldedTreeHard.lemma_2_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:14:31.11387+00:00
-- url     : https://prove2.me/submissions/d76a88fe-d5ad-42e5-aac7-69b2680e6447

import Mathlib
import Definitions.hex_f0.hex_86.Def_WeldedTreeHard_PermOracle

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

open WeldedTreeHard

private lemma clm_ext_ket {N : ℕ} (A B : Hil (InjDb N) →L[ℂ] Hil (InjDb N))
    (h : ∀ I, A (WeldedPath.ket I) = B (WeldedPath.ket I)) : A = B := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (InjDb N) ℂ).toBasis.ext
  intro I
  simpa [EuclideanSpace.basisFun_apply, WeldedPath.ket] using h I

private lemma ketBra_apply' {X : Type*} [Fintype X] (u v w : Hil X) :
    ketBra u v w = inner ℂ v w • u := by
  simp [ketBra]

private lemma inner_ket {X : Type*} [Fintype X] [DecidableEq X] (I J : X) :
    inner ℂ (WeldedPath.ket I) (WeldedPath.ket J) = if I = J then (1 : ℂ) else 0 := by
  simp [WeldedPath.ket, EuclideanSpace.inner_single_left]

private lemma diagProj_ket {X : Type*} [Fintype X] [DecidableEq X] (P : X → Prop)
    [DecidablePred P] (I : X) :
    diagProj P (WeldedPath.ket I) = if P I then WeldedPath.ket I else 0 := by
  unfold diagProj
  rw [ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply', inner_ket, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp

private lemma addPair_self {N : ℕ} (J : InjDb N) (x y : Fin N) (hJ : J x = none)
    (hy : J.symm y = none) : (J.addPair x y) x = some y := by
  unfold InjDb.addPair
  rw [dif_pos ⟨hJ, hy⟩]
  simp

private lemma plus_inner_ket {N : ℕ} (Ω : InjDb N → Finset (Fin N)) (x : Fin N)
    (hΩ : ∀ I : InjDb N, I x = none → (Ω I).Nonempty ∧ ∀ y ∈ Ω I, I.symm y = none)
    (J I : InjDb N) (hJ : J x = none) (hI : I x = none) :
    inner ℂ (plusOmega Ω J x) (WeldedPath.ket I) = 0 := by
  unfold plusOmega
  rw [inner_smul_left, sum_inner]
  have : ∀ y ∈ Ω J, inner ℂ (WeldedPath.ket (J.addPair x y)) (WeldedPath.ket I) = 0 := by
    intro y hy
    rw [inner_ket]
    have hne : J.addPair x y ≠ I := by
      intro h
      have h1 := addPair_self J x y hJ ((hΩ J hJ).2 y hy)
      rw [h, hI] at h1
      exact absurd h1 (by simp)
    simp [hne]
  rw [Finset.sum_eq_zero this, mul_zero]

private lemma insPlus_ket {N : ℕ} (Ω : InjDb N → Finset (Fin N)) (x : Fin N) (I : InjDb N) :
    insPlus Ω x (WeldedPath.ket I) = if I x = none then plusOmega Ω I x else 0 := by
  unfold insPlus
  rw [ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply', inner_ket, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp

private lemma adjoint_ketBra {X : Type*} [Fintype X] (u v : Hil X) :
    ContinuousLinearMap.adjoint (ketBra u v) = ketBra v u := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro a b
  rw [ketBra_apply', ketBra_apply', inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

private lemma insMinus_ket {N : ℕ} (Ω : InjDb N → Finset (Fin N)) (x : Fin N) (I : InjDb N) :
    insMinus Ω x (WeldedPath.ket I) =
      ∑ J ∈ Finset.univ.filter (fun J : InjDb N => J x = none),
        inner ℂ (plusOmega Ω J x) (WeldedPath.ket I) • WeldedPath.ket J := by
  unfold insMinus insPlus
  rw [map_sum, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [adjoint_ketBra, ketBra_apply']

private lemma pCF_sub_one_apply {X : Type*} [Fintype X] (a b w : Hil X) :
    (pCF a b - 1) w = -(inner ℂ a w • a) - inner ℂ b w • b + inner ℂ b w • a + inner ℂ a w • b := by
  unfold pCF
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply, ketBra_apply']
  abel

private lemma pC_ket {N : ℕ} (Ω : InjDb N → Finset (Fin N)) (x : Fin N) (I : InjDb N) :
    pCOmega Ω x (WeldedPath.ket I) = WeldedPath.ket I +
      ∑ J ∈ Finset.univ.filter (fun J : InjDb N => J x = none),
        (-(inner ℂ (plusOmega Ω J x) (WeldedPath.ket I) • plusOmega Ω J x)
          - inner ℂ (WeldedPath.ket J) (WeldedPath.ket I) • WeldedPath.ket J
          + inner ℂ (WeldedPath.ket J) (WeldedPath.ket I) • plusOmega Ω J x
          + inner ℂ (plusOmega Ω J x) (WeldedPath.ket I) • WeldedPath.ket J) := by
  unfold pCOmega
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [pCF_sub_one_apply]

theorem solution (N : ℕ) (Ω : InjDb N → Finset (Fin N)) (x : Fin N)
    (hΩ : ∀ I : InjDb N, I x = none → (Ω I).Nonempty ∧ ∀ y ∈ Ω I, I.symm y = none) :
    (pCOmega Ω x).comp (projNotIn x) = (insPlus Ω x).comp (projNotIn x) ∧
      (pCOmega Ω x).comp (projIn x) =
        (1 + insMinus Ω x - (insPlus Ω x).comp (insMinus Ω x)).comp (projIn x) := by
  refine ⟨?_, ?_⟩
  · apply clm_ext_ket
    intro I
    simp only [ContinuousLinearMap.comp_apply, projNotIn, diagProj_ket]
    by_cases hI : I x = none
    · rw [if_pos hI, insPlus_ket, if_pos hI, pC_ket]
      have h1 : ∀ J ∈ Finset.univ.filter (fun J : InjDb N => J x = none),
          (-(inner ℂ (plusOmega Ω J x) (WeldedPath.ket I) • plusOmega Ω J x)
            - inner ℂ (WeldedPath.ket J) (WeldedPath.ket I) • WeldedPath.ket J
            + inner ℂ (WeldedPath.ket J) (WeldedPath.ket I) • plusOmega Ω J x
            + inner ℂ (plusOmega Ω J x) (WeldedPath.ket I) • WeldedPath.ket J) =
          if J = I then plusOmega Ω J x - WeldedPath.ket J else 0 := by
        intro J hJ
        have hJx : J x = none := (Finset.mem_filter.mp hJ).2
        rw [plus_inner_ket Ω x hΩ J I hJx hI, inner_ket]
        split_ifs <;> simp <;> abel
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
      simp [hI]
    · rw [if_neg hI, map_zero, map_zero]
  · apply clm_ext_ket
    intro I
    simp only [ContinuousLinearMap.comp_apply, projIn, diagProj_ket]
    by_cases hI : (I x).isSome
    · rw [if_pos hI]
      have hIx : I x ≠ none := by
        intro h
        rw [h] at hI
        simp at hI
      rw [pC_ket]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.one_apply, ContinuousLinearMap.comp_apply, insMinus_ket, map_sum,
        map_smul]
      have h1 : ∀ J ∈ Finset.univ.filter (fun J : InjDb N => J x = none),
          (-(inner ℂ (plusOmega Ω J x) (WeldedPath.ket I) • plusOmega Ω J x)
            - inner ℂ (WeldedPath.ket J) (WeldedPath.ket I) • WeldedPath.ket J
            + inner ℂ (WeldedPath.ket J) (WeldedPath.ket I) • plusOmega Ω J x
            + inner ℂ (plusOmega Ω J x) (WeldedPath.ket I) • WeldedPath.ket J) =
          inner ℂ (plusOmega Ω J x) (WeldedPath.ket I) • WeldedPath.ket J -
            inner ℂ (plusOmega Ω J x) (WeldedPath.ket I) • plusOmega Ω J x := by
        intro J hJ
        have hJx : J x = none := (Finset.mem_filter.mp hJ).2
        have hne : J ≠ I := by
          intro h
          rw [h] at hJx
          exact hIx hJx
        rw [inner_ket, if_neg hne]
        simp only [zero_smul, sub_zero, add_zero]
        abel
      have h2 : ∀ J ∈ Finset.univ.filter (fun J : InjDb N => J x = none),
          inner ℂ (plusOmega Ω J x) (WeldedPath.ket I) • insPlus Ω x (WeldedPath.ket J) =
            inner ℂ (plusOmega Ω J x) (WeldedPath.ket I) • plusOmega Ω J x := by
        intro J hJ
        have hJx : J x = none := (Finset.mem_filter.mp hJ).2
        rw [insPlus_ket, if_pos hJx]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_sub_distrib]
      abel
    · rw [if_neg hI, map_zero, map_zero]
