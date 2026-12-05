-- Prove2me | solution 1 for GlobalTheory.SplitInterDet.nnnorm_det_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:28:14.51673+00:00
-- url     : https://prove2.me/submissions/14bb32a4-244c-49be-ac05-7b34703537b3

import Mathlib
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GraphHeightLattice
import Definitions.hex_6d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetSplitPlaceLatticeIntersection
import Theorems.hex_03.hex_3a.Thm_GlobalTheory_SplitInterDet_mem_int_iff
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
theorem solution {M : Matrix (Fin n) (Fin n) (Fv F v)} (hM : ∀ i j, M i j ∈ v.adicCompletionIntegers F) :
    ‖M.det‖₊ ≤ 1 := by
  rw [← mem_int_iff]
  let N : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F).toSubring := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hN : M = N.map (v.adicCompletionIntegers F).toSubring.subtype := by ext i j; rfl
  rw [hN, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (N.det).2
