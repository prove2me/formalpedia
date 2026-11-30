-- Prove2me | solution 1 for GlobalTheory.EuclidTransport.l2Transport_toLp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T14:49:20.641585+00:00
-- url     : https://prove2.me/submissions/ff7389e0-aa45-4643-94e5-2cb847a36e30

import Definitions.hex_65.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_MetaplecticRepresentation
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedLineDerivMemWeylAlg
import Definitions.hex_a6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsEqTransposeMulDiagonalMul
import Definitions.hex_6a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzL2EuclideanIdentification
import Theorems.hex_ac.hex_21.Thm_GlobalTheory_EuclidTransport_schwartzTransport_apply
import Theorems.hex_2e.hex_47.Thm_GlobalTheory_EuclidTransport_l2Transport_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Complex GlobalTheory.RealWeil
open scoped Real SchwartzMap ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.EuclidTransport
variable (l : Type) [Fintype l]
variable {l}
variable (l)
variable {l}
namespace GlobalTheory.EuclidTransport
theorem _root_.solution (φ : 𝓢(l → ℝ, ℂ)) : l2Transport l (φ.toLp 2) = (schwartzTransport l φ).toLp 2 := by
  rw [l2Transport_apply]
  have h4 : ((φ.toLp 2 : Lp ℂ 2 (volume : Measure (l → ℝ))) : (l → ℝ) → ℂ) =ᵐ[volume] (φ : (l → ℝ) → ℂ) :=
    φ.coeFn_toLp 2 volume
  have h5 : (((schwartzTransport l φ).toLp 2 : L2 l) : EuclideanSpace ℝ l → ℂ) =ᵐ[volume]
      (schwartzTransport l φ : EuclideanSpace ℝ l → ℂ) :=
    (schwartzTransport l φ).coeFn_toLp 2 volume
  refine Lp.ext (Filter.EventuallyEq.trans ?_ h5.symm)
  refine (Lp.coeFn_compMeasurePreserving _ (volume_preserving_ofLp' l)).trans ?_
  refine ((volume_preserving_ofLp' l).quasiMeasurePreserving.ae_eq_comp h4).trans ?_
  exact Filter.Eventually.of_forall fun x => (schwartzTransport_apply φ x).symm
end GlobalTheory.EuclidTransport
