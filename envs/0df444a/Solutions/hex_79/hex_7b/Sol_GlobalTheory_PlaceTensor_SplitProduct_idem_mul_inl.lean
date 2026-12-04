-- Prove2me | solution 1 for GlobalTheory.PlaceTensor.SplitProduct.idem_mul_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:29.056367+00:00
-- url     : https://prove2.me/submissions/d7f37eb8-3779-4aa9-8b6c-4f29c5f2f99a

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_38.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SingleMulSingle
import Theorems.hex_27.hex_cc.Thm_GlobalTheory_PlaceTensor_SplitProduct_single_mul_single
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem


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
theorem _root_.solution {p : Place D} {w : FinPl D} (h : p ≠ .inl w) : idem D p * idem D (.inl w) = 0 := by
  cases p with
  | inl u =>
    have hu : u ≠ w := fun e => h (by rw [e])
    show algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 (singleV D.host.F u 1)) *
      algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 (singleV D.host.F w 1)) = 0
    rw [← map_mul]
    convert map_zero (algebraMap (AF D.host.F) (AE D))
    exact Prod.ext (mul_zero _) (single_mul_single hu)
  | inr τ =>
    show algebraMap (AF D.host.F) (AE D) (pairA D.host.F (GlobalTheory.AutFunCompare.sgW (plTau D τ) 1) 0) *
      algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 (singleV D.host.F w 1)) = 0
    rw [← map_mul]
    convert map_zero (algebraMap (AF D.host.F) (AE D))
    exact Prod.ext (mul_zero _) (zero_mul _)
end GlobalTheory.PlaceTensor.SplitProduct
