-- Prove2me | solution 1 for UpperTheory.V.WeylC.exists_irr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:24:31.931079+00:00
-- url     : https://prove2.me/submissions/afb24068-1561-4d3c-a094-eaead3387842

import Mathlib
import Definitions.hex_6a.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_FacApply
import Definitions.hex_5c.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_IrrSub
import Definitions.hex_58.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_QdetRect
import Definitions.hex_63.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_ExistsTens
import Theorems.hex_26.hex_07.Thm_UpperTheory_V_Weyl_irrSub
import Theorems.hex_7e.hex_b0.Thm_UpperTheory_V_Weyl_qdetRect
import Theorems.hex_2d.hex_68.Thm_UpperTheory_V_WeylC_eOf_conj
import Theorems.hex_56.hex_83.Thm_UpperTheory_V_WeylC_isReg_conj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh Topology
open UpperTheory UpperTheory.V UpperTheory.V.WeylC
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
theorem solution {D : ℕ} (hD : 0 < D) (ρ : GL (Fin a) (Cinf E) →* Matrix (Fin D) (Fin D) ℂ) (hρ : IsReg ρ) (s : ℂ → ℂ)
    (hs : ∀ τ u, Formalism.REAL.qdet (eOf ρ τ) u = s u • 1) :
    ∃ Ξ : AlgRep E a, Ξ.d ≤ D ∧ ∀ τ u, Formalism.REAL.qdet (eOf Ξ.mat τ) u = s u • 1 := by
  obtain ⟨d, A, B, ρ', h0, h1, hBA, h2, h3, h4⟩ := Weyl.irrSub _ D ρ hD
  have hρ' : IsReg ρ' := by
    have := isReg_conj hρ B A
    simpa only [← h2] using this
  refine ⟨⟨d, ρ', hρ', h0, h4⟩, h1, fun τ u => ?_⟩
  have h5 : ∀ i j, eOf ρ τ i j * A = A * eOf ρ' τ i j := fun i j => by
    have e1 := eOf_conj hρ (1 : Matrix (Fin D) (Fin D) ℂ) A τ i j
    have e2 := eOf_conj hρ' A (1 : Matrix (Fin d) (Fin d) ℂ) τ i j
    simp only [Matrix.one_mul, Matrix.mul_one, h3] at e1 e2
    rw [← e1, e2]
  have h6 := congrArg (B * ·) (Weyl.qdetRect a D d _ _ A h5 u)
  simp only [hs, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hBA] at h6
  exact h6.symm
