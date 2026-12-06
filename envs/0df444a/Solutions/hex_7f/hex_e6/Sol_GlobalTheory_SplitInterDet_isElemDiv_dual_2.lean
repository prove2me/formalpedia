-- Prove2me | solution 2 for GlobalTheory.SplitInterDet.isElemDiv_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T23:25:15.055002+00:00
-- url     : https://prove2.me/submissions/2055c8cd-c3f7-4702-b28d-f3a7b12423d3

import Mathlib
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GraphHeightLattice
import Definitions.hex_6d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetSplitPlaceLatticeIntersection
import Theorems.hex_14.hex_47.Thm_GlobalTheory_SplitInterDet_dualConj_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitInterDet
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.GraphHeightLattice
open Formalism.UG (GLint bc)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.SplitInterDet
theorem _root_.solution {x : GL (Fin n) (Fv F v)} {d : Fin n → (Fv F v)ˣ} (hd : IsElemDiv x d) :
    IsElemDiv (dualConj 1 x) fun i => (d i)⁻¹ := by
  unfold IsElemDiv at hd ⊢
  obtain ⟨k₁, hk₁, k₂, hk₂, hx⟩ := hd
  have hx' : x = k₁ * diagGL d * k₂ := Units.ext (by rw [hx]; rfl)
  refine ⟨dualConj 1 k₁, dualConj_mem hk₁, dualConj 1 k₂, dualConj_mem hk₂, ?_⟩
  have hD : (dualConj 1 (diagGL d)).1 = Matrix.diagonal fun i => (((d i)⁻¹ : (Fv F v)ˣ) : Fv F v) := by
    rw [dualConj_val]
    show (1 * Matrix.diagonal (fun i => (((d i)⁻¹ : (Fv F v)ˣ) : Fv F v)) * 1)ᵀ = _
    rw [Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_transpose]
  rw [hx', map_mul, map_mul, Units.val_mul, Units.val_mul, hD]
end GlobalTheory.SplitInterDet
