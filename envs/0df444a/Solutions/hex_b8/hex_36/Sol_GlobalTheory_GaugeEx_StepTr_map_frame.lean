-- Prove2me | solution 1 for GlobalTheory.GaugeEx.StepTr.map_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:24:15.058953+00:00
-- url     : https://prove2.me/submissions/15db9113-1551-4736-9f9d-ce0273abd909

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_08.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreProductChangeOfBasisStatement
import Definitions.hex_af.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemenStatement
import Definitions.hex_f4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupPointsEquivOfChangeOfBasisStatement
import Definitions.hex_57.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOneVectorStepCompatibleChangeOfBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.StepTr
namespace GlobalTheory.GaugeEx.StepTr
theorem _root_.solution {E S : Type} [CommRing E] [CommRing S] (φ : E →+* S) {n m : ℕ}
    {P : Matrix (Fin n) (Fin n) E} {Q : Matrix (Fin m) (Fin m) E} {B B₂ : Matrix (Fin n) (Fin m) E}
    (h : P * B₂ = B * Q) : P.map φ * B₂.map φ = B.map φ * Q.map φ := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, h]
end GlobalTheory.GaugeEx.StepTr
