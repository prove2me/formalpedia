-- Prove2me | solution 1 for GlobalTheory.UnitaryCharpolyRootNorm.norm_root_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:13:04.706865+00:00
-- url     : https://prove2.me/submissions/3a447e2b-0119-4c37-a92e-5ea63d942a4b

import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_87.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRootOfUnitary
import Theorems.hex_ec.hex_ad.Thm_GlobalTheory_UnitaryCharpolyRootNorm_norm_root_of_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnitaryCharpolyRootNorm
open Matrix NumberField
theorem solution {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (γ : GlobalTheory.BCT.UE E n)
    (τ : E →+* ℂ) :
    ∀ z ∈ (Polynomial.map τ (Matrix.charpoly ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E))).roots,
      ‖z‖ = (1 : ℝ) := by
  intro z hz
  set g : Matrix (Fin n) (Fin n) E := ((γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) with hg
  have h : (Matrix.of fun i j => IsCMField.complexConj E (g j i)) * 1 * g = 1 := γ.2
  rw [mul_one] at h
  have hA : (g.map τ)ᴴ * g.map τ = 1 := by
    have e : (g.map τ)ᴴ = (Matrix.of fun i j => IsCMField.complexConj E (g j i)).map τ := by
      ext i j
      simp [IsCMField.complexEmbedding_complexConj]
    rw [e, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero τ) (map_one τ)]
  apply norm_root_of_unitary _ hA
  rw [Matrix.charpoly_map]
  exact Polynomial.isRoot_of_mem_roots hz
