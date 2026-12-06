-- Prove2me | solution 1 for NonAbelianDMNRG.Recursion.cg_sum_rule
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:04:58.887227+00:00
-- url     : https://prove2.me/submissions/64bcfa5b-7710-48b8-a369-95d62292f39d

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_e6.hex_ab.Def_NonAbelianDMNRG_Recursion_Multiplets
open Matrix
open scoped Kronecker

theorem ptl_conj_aux {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (A : Matrix a a ℂ) (hA : Aᴴ * A = 1) (B : Matrix b b ℂ) (X : Matrix (a × b) (a × b) ℂ) :
    WildeQIT.partialTraceLeft ((A ⊗ₖ B) * X * (A ⊗ₖ B)ᴴ) =
      B * WildeQIT.partialTraceLeft X * Bᴴ := by
  have hA' : ∀ j j' : a, ∑ i, A i j * star (A i j') = if j' = j then 1 else 0 := by
    intro j j'
    have := congrFun (congrFun hA j') j
    simp only [mul_apply, conjTranspose_apply, one_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  ext k l
  simp only [WildeQIT.partialTraceLeft, of_apply, mul_apply, conjTranspose_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, star_mul']
  calc _ = ∑ j', ∑ m', ∑ j, ∑ m, (∑ i, A i j * star (A i j')) *
        (B k m * X (j, m) (j', m') * star (B l m')) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = _ := by
        simp only [hA', ite_mul, one_mul, zero_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m' _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Fintype.sum_eq_single j' (fun j hj => by simp [Ne.symm hj])]
        simp

theorem ptl_trace_aux {a b : Type} [Fintype a] [Fintype b] (X : Matrix (a × b) (a × b) ℂ) :
    (WildeQIT.partialTraceLeft X).trace = X.trace := by
  simp only [WildeQIT.partialTraceLeft, trace, diag, of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem solution {G : Type} [Group G] {Lab : Type} (dim : Lab → ℕ)
    (π : (Q : Lab) → G →* Matrix.unitaryGroup (Fin (dim Q)) ℂ)
    (q Q Q' : Lab) (hirr : Representation.IsIrreducible (NonAbelianDMNRG.Recursion.labelRep dim π Q))
    (C : Matrix (Fin (dim q) × Fin (dim Q)) (Fin (dim Q')) ℂ)
    (hiso : Cᴴ * C = 1)
    (hint : ∀ g : G,
      ((π q g : Matrix (Fin (dim q)) (Fin (dim q)) ℂ) ⊗ₖ
          (π Q g : Matrix (Fin (dim Q)) (Fin (dim Q)) ℂ)) * C =
        C * (π Q' g : Matrix (Fin (dim Q')) (Fin (dim Q')) ℂ)) :
    WildeQIT.partialTraceLeft (C * Cᴴ) = ((dim Q' : ℂ) / (dim Q : ℂ)) • 1 := by
  set M := WildeQIT.partialTraceLeft (C * Cᴴ) with hM
  have hu1 : ∀ n (U : Matrix.unitaryGroup (Fin n) ℂ),
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * U = 1 := fun _ U =>
    Unitary.star_mul_self_of_mem U.2
  have hu2 : ∀ n (U : Matrix.unitaryGroup (Fin n) ℂ),
      (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := fun _ U =>
    Unitary.mul_star_self_of_mem U.2
  have hcomm : ∀ g : G, (π Q g : Matrix (Fin (dim Q)) (Fin (dim Q)) ℂ) * M =
      M * (π Q g : Matrix (Fin (dim Q)) (Fin (dim Q)) ℂ) := by
    intro g
    set A := (π q g : Matrix (Fin (dim q)) (Fin (dim q)) ℂ)
    set B := (π Q g : Matrix (Fin (dim Q)) (Fin (dim Q)) ℂ)
    set P := (π Q' g : Matrix (Fin (dim Q')) (Fin (dim Q')) ℂ)
    have hX : (A ⊗ₖ B) * (C * Cᴴ) * (A ⊗ₖ B)ᴴ = C * Cᴴ := by
      have e : (A ⊗ₖ B) * (C * Cᴴ) * (A ⊗ₖ B)ᴴ = ((A ⊗ₖ B) * C) * ((A ⊗ₖ B) * C)ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [e, hint g, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P, hu2, Matrix.one_mul]
    have hBM : B * M * Bᴴ = M := by
      rw [hM, ← ptl_conj_aux A (hu1 _ _) B, hX]
    calc B * M = B * M * (Bᴴ * B) := by rw [hu1, Matrix.mul_one]
      _ = M * B := by rw [← Matrix.mul_assoc, hBM]
  let f : Representation.IntertwiningMap (NonAbelianDMNRG.Recursion.labelRep dim π Q)
      (NonAbelianDMNRG.Recursion.labelRep dim π Q) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (Matrix.toLin' M) (fun g v => by
      change M *ᵥ ((π Q g : Matrix (Fin (dim Q)) (Fin (dim Q)) ℂ) *ᵥ v) =
        (π Q g : Matrix (Fin (dim Q)) (Fin (dim Q)) ℂ) *ᵥ (M *ᵥ v)
      rw [mulVec_mulVec, mulVec_mulVec, hcomm])
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := NonAbelianDMNRG.Recursion.labelRep dim π Q)).2 f
  have hMc : M = c • 1 := by
    apply Matrix.toLin'.injective
    have := congrArg Representation.IntertwiningMap.toLinearMap hc
    rw [LinearEquiv.map_smul, Matrix.toLin'_one]
    rw [Representation.IntertwiningMap.algebraMap_apply,
      Representation.IntertwiningMap.toLinearMap_smul] at this
    exact this.symm
  have hne : (dim Q : ℂ) ≠ 0 := by
    have hnt : Nontrivial (NonAbelianDMNRG.Recursion.labelRep dim π Q).asModule :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) _
    have : 0 < dim Q := by
      by_contra h0
      obtain ⟨x, y, hxy⟩ := hnt
      exact hxy (funext fun i => absurd i.2 (by omega))
    exact_mod_cast this.ne'
  have htr := congrArg Matrix.trace hMc
  rw [hM, ptl_trace_aux, trace_mul_comm, hiso] at htr
  simp at htr
  rw [hMc, htr, mul_div_cancel_right₀ _ hne]
