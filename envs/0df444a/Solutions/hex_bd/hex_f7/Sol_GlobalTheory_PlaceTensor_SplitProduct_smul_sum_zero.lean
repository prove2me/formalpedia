-- Prove2me | solution 1 for GlobalTheory.PlaceTensor.SplitProduct.smul_sum_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:29:28.541758+00:00
-- url     : https://prove2.me/submissions/eaddb2c3-9567-445b-8bfb-3fe3c17bcce5

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_38.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SingleMulSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PlaceTensor GlobalTheory.PlaceTensor.SplitProduct
variable {D : D7}
namespace GlobalTheory.PlaceTensor.SplitProduct
theorem _root_.solution {m n : ℕ} {ι : Type} (s : Finset ι) (b : AE D) (c : ι → AE D) (u : ι → Mx D m n)
    (hu : ∀ j ∈ s, c j • u j = u j) (h : ∀ j ∈ s, b * c j = 0) : b • ∑ j ∈ s, u j = 0 := by
  rw [Finset.smul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← hu j hj, smul_smul, h j hj, zero_smul]
end GlobalTheory.PlaceTensor.SplitProduct
