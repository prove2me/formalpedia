-- Prove2me | solution 1 for GlobalTheory.GlEmbed.JR_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:01:17.948558+00:00
-- url     : https://prove2.me/submissions/033162b8-9a45-409a-8b35-9d9eadea2607

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_66.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GlEmbed
variable {D : D7}
namespace GlobalTheory.GlEmbed
theorem _root_.solution (S : HSp D) (h : IsUnit S.gram.det) :
    (S.gram⁻¹).map (incA D) * S.gram.map (incA D) = 1 := by
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ h, Matrix.map_one _ (map_zero _) (map_one _)]
end GlobalTheory.GlEmbed
