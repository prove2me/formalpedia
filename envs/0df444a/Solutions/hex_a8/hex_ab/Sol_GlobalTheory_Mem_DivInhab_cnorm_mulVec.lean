-- Prove2me | solution 1 for GlobalTheory.Mem.DivInhab.cnorm_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:46:38.54414+00:00
-- url     : https://prove2.me/submissions/396a4885-1f3c-4b02-943d-5316b78c90fc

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
namespace GlobalTheory.Mem.DivInhab
theorem _root_.solution {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) (y : κ → ℂ) :
    Formalism.HermitianLatticesTheory.cnorm (M *ᵥ y) = Real.sqrt (star y ⬝ᵥ ((Mᴴ * M) *ᵥ y)).re := by
  unfold Formalism.HermitianLatticesTheory.cnorm
  congr 1
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
end GlobalTheory.Mem.DivInhab
