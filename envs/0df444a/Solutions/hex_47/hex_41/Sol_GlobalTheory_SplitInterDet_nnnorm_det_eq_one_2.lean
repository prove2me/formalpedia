-- Prove2me | solution 2 for GlobalTheory.SplitInterDet.nnnorm_det_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T23:25:18.340592+00:00
-- url     : https://prove2.me/submissions/3a97e70c-6a55-4402-ad47-5ea667159bb0

import Mathlib
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GraphHeightLattice
import Definitions.hex_6d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetSplitPlaceLatticeIntersection
import Theorems.hex_45.hex_cb.Thm_GlobalTheory_SplitInterDet_nnnorm_det_le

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
theorem _root_.solution {k : GL (Fin n) (Fv F v)}
    (hk : k ∈ GLint (Fin n) (v.adicCompletionIntegers F).toSubring) : ‖k.1.det‖₊ = 1 := by
  rw [mem_GLint_iff] at hk
  have h1 := nnnorm_det_le hk.1
  have h2 := nnnorm_det_le hk.2
  have h3 : ‖k.1.det‖₊ * ‖(k⁻¹).1.det‖₊ = 1 := by
    rw [← nnnorm_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one,
      nnnorm_one]
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = ‖k.1.det‖₊ * ‖(k⁻¹).1.det‖₊ := h3.symm
    _ ≤ ‖k.1.det‖₊ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ‖k.1.det‖₊ := mul_one _
end GlobalTheory.SplitInterDet
