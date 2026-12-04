-- Prove2me | solution 1 for GlobalTheory.AmbNormTie.j_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:30:34.190928+00:00
-- url     : https://prove2.me/submissions/6b66c613-f038-4bd4-844b-234933060a1b

import Mathlib
import Definitions.hex_4a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrmOfPosDef
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_6f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefMapEmbeddingOfPositiveAtPlaceStatement
import Definitions.hex_1b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TargetMtOfAmbTie
import Definitions.hex_51.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormAtStandardFrameEqNormComplexForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.DIV Formalism.L2.Rows GlobalTheory.AmbCrd
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.AmbNormTie
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace GlobalTheory.AmbNormTie
theorem _root_.solution {σ : K →+* ℂ} {W : Type} [AddCommGroup W] [Module ℂ W] {n : ℕ}
    (j : (Fin n → K) →ₛₗ[σ] W) (x : Fin n → K) :
    j x = ∑ i, σ (x i) • j (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (x i) : Fin n → K) = x i • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, LinearMap.map_smulₛₗ]
end GlobalTheory.AmbNormTie
