-- Prove2me | solution 1 for NonAbelianDMNRG.Recursion.eq_43
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:19:54.4984+00:00
-- url     : https://prove2.me/submissions/50d9b9c3-8118-483d-a476-24f7eb3783d7

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_e6.hex_ab.Def_NonAbelianDMNRG_Recursion_Multiplets
open Matrix
open scoped Kronecker

theorem eq43_block {G : Type} [Group G] {Lab : Type} [DecidableEq Lab] (dim : Lab → ℕ)
    (π : (Q : Lab) → G →* Matrix.unitaryGroup (Fin (dim Q)) ℂ)
    (hirr : ∀ Q : Lab, Representation.IsIrreducible (NonAbelianDMNRG.Recursion.labelRep dim π Q))
    (hineq : ∀ Q Q' : Lab, Q ≠ Q' →
      IsEmpty (Representation.Equiv (NonAbelianDMNRG.Recursion.labelRep dim π Q)
        (NonAbelianDMNRG.Recursion.labelRep dim π Q')))
    (Q Q' : Lab) (B : Matrix (Fin (dim Q)) (Fin (dim Q')) ℂ)
    (hB : ∀ g : G, (π Q g : Matrix (Fin (dim Q)) (Fin (dim Q)) ℂ) * B =
      B * (π Q' g : Matrix (Fin (dim Q')) (Fin (dim Q')) ℂ)) :
    ∃ c : ℂ, ∀ (m : Fin (dim Q)) (m' : Fin (dim Q')),
      B m m' = if Q = Q' ∧ m.val = m'.val then c else 0 := by
  let f : Representation.IntertwiningMap (NonAbelianDMNRG.Recursion.labelRep dim π Q')
      (NonAbelianDMNRG.Recursion.labelRep dim π Q) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (Matrix.toLin' B) (fun g v => by
      change B *ᵥ ((π Q' g : Matrix (Fin (dim Q')) (Fin (dim Q')) ℂ) *ᵥ v) =
        (π Q g : Matrix (Fin (dim Q)) (Fin (dim Q)) ℂ) *ᵥ (B *ᵥ v)
      rw [mulVec_mulVec, mulVec_mulVec, hB])
  by_cases hQ : Q = Q'
  · subst hQ
    have := hirr Q
    obtain ⟨c, hc⟩ :=
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
        (ρ := NonAbelianDMNRG.Recursion.labelRep dim π Q)).2 f
    have hBc : B = c • 1 := by
      apply Matrix.toLin'.injective
      have := congrArg Representation.IntertwiningMap.toLinearMap hc
      rw [LinearEquiv.map_smul, Matrix.toLin'_one]
      rw [Representation.IntertwiningMap.algebraMap_apply,
        Representation.IntertwiningMap.toLinearMap_smul] at this
      exact this.symm
    refine ⟨c, fun m m' => ?_⟩
    rw [hBc]
    simp [one_apply, Fin.val_inj]
  · have := hirr Q
    have := hirr Q'
    have := hineq Q' Q (Ne.symm hQ)
    have hf : f = 0 := Subsingleton.elim _ _
    have hB0 : B = 0 := by
      apply Matrix.toLin'.injective
      have := congrArg Representation.IntertwiningMap.toLinearMap hf
      rw [map_zero]
      exact this
    exact ⟨0, fun m m' => by simp [hB0, hQ]⟩

theorem solution {G : Type} [Group G] {Lab : Type} [DecidableEq Lab] (dim : Lab → ℕ)
    (π : (Q : Lab) → G →* Matrix.unitaryGroup (Fin (dim Q)) ℂ)
    (hirr : ∀ Q : Lab, Representation.IsIrreducible (NonAbelianDMNRG.Recursion.labelRep dim π Q))
    (hineq : ∀ Q Q' : Lab, Q ≠ Q' →
      IsEmpty (Representation.Equiv (NonAbelianDMNRG.Recursion.labelRep dim π Q)
        (NonAbelianDMNRG.Recursion.labelRep dim π Q')))
    {I : Type} [Fintype I] [DecidableEq I] (Qi : I → Lab)
    (X : Matrix (NonAbelianDMNRG.Recursion.Multiplets dim Qi)
      (NonAbelianDMNRG.Recursion.Multiplets dim Qi) ℂ)
    (hX : ∀ g : G, NonAbelianDMNRG.Recursion.multipletRep dim π Qi g * X *
      (NonAbelianDMNRG.Recursion.multipletRep dim π Qi g)ᴴ = X) :
    ∃ x : I → I → ℂ, ∀ (i j : I) (m : Fin (dim (Qi i))) (m' : Fin (dim (Qi j))),
      X ⟨i, m⟩ ⟨j, m'⟩ = if Qi i = Qi j ∧ m.val = m'.val then x i j else 0 := by
  have hu1 : ∀ n (U : Matrix.unitaryGroup (Fin n) ℂ),
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * U = 1 := fun _ U =>
    Unitary.star_mul_self_of_mem U.2
  have hcomm : ∀ g : G, NonAbelianDMNRG.Recursion.multipletRep dim π Qi g * X =
      X * NonAbelianDMNRG.Recursion.multipletRep dim π Qi g := by
    intro g
    have hV : (NonAbelianDMNRG.Recursion.multipletRep dim π Qi g)ᴴ *
        NonAbelianDMNRG.Recursion.multipletRep dim π Qi g = 1 := by
      simp only [NonAbelianDMNRG.Recursion.multipletRep, blockDiagonal'_conjTranspose,
        ← blockDiagonal'_mul, hu1]
      exact blockDiagonal'_one
    calc _ = NonAbelianDMNRG.Recursion.multipletRep dim π Qi g * X *
          ((NonAbelianDMNRG.Recursion.multipletRep dim π Qi g)ᴴ *
            NonAbelianDMNRG.Recursion.multipletRep dim π Qi g) := by rw [hV, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hX]
  have hblk : ∀ i j : I, ∃ c : ℂ, ∀ (m : Fin (dim (Qi i))) (m' : Fin (dim (Qi j))),
      X ⟨i, m⟩ ⟨j, m'⟩ = if Qi i = Qi j ∧ m.val = m'.val then c else 0 := by
    intro i j
    have hB : ∀ g : G, (π (Qi i) g : Matrix (Fin (dim (Qi i))) (Fin (dim (Qi i))) ℂ) *
        (Matrix.of fun m m' => X ⟨i, m⟩ ⟨j, m'⟩ : Matrix (Fin (dim (Qi i))) (Fin (dim (Qi j))) ℂ) =
        (Matrix.of fun m m' => X ⟨i, m⟩ ⟨j, m'⟩ : Matrix (Fin (dim (Qi i))) (Fin (dim (Qi j))) ℂ) *
          (π (Qi j) g : Matrix (Fin (dim (Qi j))) (Fin (dim (Qi j))) ℂ) := by
      intro g
      have hl : ∀ (A : (k : I) → Matrix (Fin (dim (Qi k))) (Fin (dim (Qi k))) ℂ)
          (Y : Matrix (NonAbelianDMNRG.Recursion.Multiplets dim Qi)
            (NonAbelianDMNRG.Recursion.Multiplets dim Qi) ℂ) (m : Fin (dim (Qi i)))
          (m' : Fin (dim (Qi j))),
          (blockDiagonal' A * Y) ⟨i, m⟩ ⟨j, m'⟩ = ∑ k, A i m k * Y ⟨i, k⟩ ⟨j, m'⟩ := by
        intro A Y m m'
        rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
        · simp [blockDiagonal'_apply]
        · intro b _ hb
          exact Finset.sum_eq_zero fun k _ => by simp [blockDiagonal'_apply, Ne.symm hb]
        · simp
      have hr : ∀ (A : (k : I) → Matrix (Fin (dim (Qi k))) (Fin (dim (Qi k))) ℂ)
          (Y : Matrix (NonAbelianDMNRG.Recursion.Multiplets dim Qi)
            (NonAbelianDMNRG.Recursion.Multiplets dim Qi) ℂ) (m : Fin (dim (Qi i)))
          (m' : Fin (dim (Qi j))),
          (Y * blockDiagonal' A) ⟨i, m⟩ ⟨j, m'⟩ = ∑ k, Y ⟨i, m⟩ ⟨j, k⟩ * A j k m' := by
        intro A Y m m'
        rw [mul_apply, Fintype.sum_sigma, Finset.sum_eq_single j]
        · simp [blockDiagonal'_apply]
        · intro b _ hb
          exact Finset.sum_eq_zero fun k _ => by simp [blockDiagonal'_apply, hb]
        · simp
      ext m m'
      have := congrFun (congrFun (hcomm g) ⟨i, m⟩) ⟨j, m'⟩
      simp only [NonAbelianDMNRG.Recursion.multipletRep] at this
      rw [hl, hr] at this
      simpa only [mul_apply, of_apply] using this
    obtain ⟨c, hc⟩ := eq43_block dim π hirr hineq (Qi i) (Qi j) _ hB
    exact ⟨c, fun m m' => by simpa using hc m m'⟩
  choose x hx using hblk
  exact ⟨x, hx⟩
