-- Prove2me | solution 1 for GlobalTheory.UnipLevi.map_inv_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:22.92438+00:00
-- url     : https://prove2.me/submissions/6f436c38-ecb8-435a-881c-53ef9897b5f0

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_91.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_e1.hex_e7.Thm_GlobalTheory_AutFunCounterexample_gram_det_ne
import Theorems.hex_21.hex_3b.Thm_GlobalTheory_SmoothAutCheck_gram_det_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnipLevi
open Formalism.UG
variable {R : Type} [CommRing R]
namespace GlobalTheory.UnipLevi
theorem _root_.solution {D : D7} (V : HSp D) :
    (V.gram.map (incA D) : Matrix (Fin V.rank) (Fin V.rank) (AE D)) * V.gram⁻¹.map (incA D) = 1 ∧
      (V.gram⁻¹.map (incA D) : Matrix (Fin V.rank) (Fin V.rank) (AE D)) * V.gram.map (incA D) = 1 := by
  have hdet : IsUnit V.gram.det := (Formalism.L2.Theta.gram_det_ne V).isUnit
  constructor
  · rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.map_one _ (map_zero _) (map_one _)]
end GlobalTheory.UnipLevi
