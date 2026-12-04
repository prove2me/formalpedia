-- Prove2me | solution 1 for GlobalTheory.LatticeLocal.ev_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:18:49.508146+00:00
-- url     : https://prove2.me/submissions/0a124ea1-9aad-4686-8fe2-5034bbf7a8bb

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilMatrixComponentAtPlaceMemCompletedLattice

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
open GlobalTheory GlobalTheory.LatticeLocal
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.LatticeLocal
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) : evalV F v (singleV F v 1) = 1 := by
  classical
  show (singleV F v 1 : Af F) v = 1
  unfold singleV
  exact RestrictedProduct.single_eq_same _ v 1
end GlobalTheory.LatticeLocal
