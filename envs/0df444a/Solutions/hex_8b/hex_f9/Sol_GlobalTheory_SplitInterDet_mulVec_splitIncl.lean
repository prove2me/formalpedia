-- Prove2me | solution 1 for GlobalTheory.SplitInterDet.mulVec_splitIncl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:59:11.003197+00:00
-- url     : https://prove2.me/submissions/5c3720b2-2f53-4ced-9dc0-1e4decafdbbd

import Mathlib
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GraphHeightLattice
import Definitions.hex_6d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetSplitPlaceLatticeIntersection
import Theorems.hex_07.hex_c3.Thm_GlobalTheory_AdelicU_splitIdem_mul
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
theorem solution (h : IsCMExt F E σ) (τ : E →ₐ[F] Fv F v) (M : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))
    (u : Fin n → Fv F v) : M *ᵥ splitIncl h τ u = splitIncl h τ (M.map (splitProj τ) *ᵥ u) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, splitIncl, Matrix.map_apply]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, mul_comm (M i j), splitIdem_mul, smul_smul, mul_comm (u j)]
