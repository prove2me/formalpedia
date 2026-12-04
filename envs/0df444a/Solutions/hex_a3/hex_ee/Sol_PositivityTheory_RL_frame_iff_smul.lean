-- Prove2me | solution 1 for PositivityTheory.RL.frame_iff_smul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:27:30.718484+00:00
-- url     : https://prove2.me/submissions/3d3099ff-38a4-4271-ab4f-af19d2b79b9e

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.RL
variable {R S : ℕ} {β : Type} [Fintype β] [DecidableEq β]
theorem solution {b : ℂ} {M : Matrix β β ℂ} {C : Matrix β (Ix R S) ℂ} (hC : IsFrame (b • M) C) {g : Matrix β β ℂ}
    {h : Mat R S} (hg : g * C = C * h) : gᵀ * M * g.map star = M ↔ hᴴ * Jm R S * h = Jm R S := by
  obtain ⟨hJ', C', hA⟩ := hC
  have hJ : Jm R S * Jm R S = 1 := by
    simp [Jm, Formalism.UG.Jpq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hJs : (Jm R S).map star = Jm R S := by
    simp [Jm, Formalism.UG.Jpq, Matrix.fromBlocks_map]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have mstar : ∀ {m n o : Type} [Fintype n] (P : Matrix m n ℂ) (Q : Matrix n o ℂ),
      (P * Q).map star = P.map star * Q.map star := fun P Q => Matrix.map_mul (f := starRingEnd ℂ)
  have hc1 : Fintype.card β ≤ Fintype.card (Ix R S) := by
    have := Matrix.rank_mul_le_left C C'
    rw [hA, Matrix.rank_one] at this
    exact this.trans (Matrix.rank_le_card_width C)
  have hc2 : Fintype.card (Ix R S) ≤ Fintype.card β := by
    have hu : IsUnit (Jm R S) := ⟨⟨Jm R S, Jm R S, hJ, hJ⟩, rfl⟩
    have := Matrix.rank_mul_le_left (Cᵀ * (b • M)) (C.map star)
    rw [hJ', Matrix.rank_of_isUnit _ hu] at this
    exact this.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))
  obtain e := Fintype.equivOfCardEq (le_antisymm hc1 hc2)
  have hA2 : C' * C = 1 := (Matrix.mul_eq_one_comm_of_equiv e).1 hA
  have ms : ∀ (P : Matrix β β ℂ) (Q : Matrix β (Ix R S) ℂ), (P * Q).map star = P.map star * Q.map star :=
    fun P Q => Matrix.map_mul (f := starRingEnd ℂ)
  have ms' : ∀ (P : Matrix β (Ix R S) ℂ) (Q : Mat R S), (P * Q).map star = P.map star * Q.map star :=
    fun P Q => Matrix.map_mul (f := starRingEnd ℂ)
  have key : Cᵀ * (b • (gᵀ * M * g.map star)) * C.map star = hᵀ * Jm R S * h.map star := by
    calc Cᵀ * (b • (gᵀ * M * g.map star)) * C.map star = b • ((g * C)ᵀ * M * (g * C).map star) := by
          rw [Matrix.transpose_mul, ms]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = b • ((C * h)ᵀ * M * (C * h).map star) := by rw [hg]
      _ = hᵀ * (Cᵀ * (b • M) * C.map star) * h.map star := by
          rw [Matrix.transpose_mul, ms']
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by rw [hJ']
  have hiff : hᴴ * Jm R S * h = Jm R S ↔ hᵀ * Jm R S * h.map star = Jm R S := by
    have cv : ∀ Y : Mat R S, (hᵀ * Y * h.map star).map star = hᴴ * Y.map star * h := by
      intro Y
      rw [mstar, mstar]
      congr 1
      ext i j
      simp
    have cv2 : ∀ Y : Mat R S, (hᴴ * Y * h).map star = hᵀ * Y.map star * h.map star := by
      intro Y
      rw [mstar, mstar]
      congr 1
      congr 1
      ext i j
      simp
    constructor
    · intro e
      have := congrArg (fun Y : Mat R S => Y.map star) e
      try simp only at this
      rw [cv2, hJs] at this
      exact this
    · intro e
      have := congrArg (fun Y : Mat R S => Y.map star) e
      try simp only at this
      rw [cv, hJs] at this
      exact this
  rw [hiff, ← key]
  constructor
  · intro e
    simpa only [e] using hJ'
  · intro e
    rw [← hJ'] at e
    have l1 : C'ᵀ * Cᵀ = 1 := by rw [← Matrix.transpose_mul, hA, Matrix.transpose_one]
    have l2 : C.map star * C'.map star = 1 := by
      rw [← mstar, hA]
      exact Matrix.map_one _ (star_zero _) (star_one _)
    have canc : ∀ Y : Matrix β β ℂ, C'ᵀ * (Cᵀ * Y * C.map star) * C'.map star = Y := by
      intro Y
      rw [← Matrix.mul_assoc C'ᵀ, ← Matrix.mul_assoc C'ᵀ, l1, Matrix.one_mul, Matrix.mul_assoc, l2, Matrix.mul_one]
    have e2 : b • (gᵀ * M * g.map star) = b • M := by
      rw [← canc (b • (gᵀ * M * g.map star)), e, canc]
    by_cases hb : b = 0
    · subst hb
      have h0 : Jm R S = 0 := by rw [← hJ']; simp
      have h1 : (1 : Mat R S) = 0 := by rw [← hJ, h0, zero_mul]
      have hC0 : C = 0 := by rw [← Matrix.mul_one C, h1, Matrix.mul_zero]
      have h1' : (1 : Matrix β β ℂ) = 0 := by rw [← hA, hC0, Matrix.zero_mul]
      rw [← Matrix.mul_one (gᵀ * M * g.map star), ← Matrix.mul_one M, h1', Matrix.mul_zero, Matrix.mul_zero]
    · exact smul_right_injective _ hb e2
