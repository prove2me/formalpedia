-- Prove2me | solution 1 for GlobalTheory.Mem.DivInhab.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:57:20.946227+00:00
-- url     : https://prove2.me/submissions/86efbe75-5d2a-4325-8a4e-bdda5f5c98cf

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeEmbeddingMemUnitGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivInhab
open scoped MatrixOrder
namespace GlobalTheory.Mem.DivInhab
theorem _root_.solution {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) (hA : A.PosDef) :
    ∃ Y : Matrix κ κ ℂ, IsUnit Y.det ∧ (Y⁻¹)ᴴ * Y⁻¹ = A := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  have hB' : A = Bᴴ * B := by rw [hB, Matrix.star_eq_conjTranspose]
  have hdet : IsUnit B.det := by
    have h1 : A.det ≠ 0 := hA.det_pos.ne'
    rw [hB', Matrix.det_mul] at h1
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h1)
  refine ⟨B⁻¹, Matrix.isUnit_nonsing_inv_det _ hdet, ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv _ hdet, hB']
end GlobalTheory.Mem.DivInhab
