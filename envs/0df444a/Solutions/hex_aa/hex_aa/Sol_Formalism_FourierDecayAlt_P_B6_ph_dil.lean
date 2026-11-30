-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.B6.ph_dil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T16:29:35.962064+00:00
-- url     : https://prove2.me/submissions/aadc924d-21e9-4d9f-8b88-27c74133fce9

import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_dd.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralZeroFrequencyInvariant
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_90.hex_5f.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnitaryEquivHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_B6_aDil_mem
import Theorems.hex_a8.hex_1d.Thm_Formalism_FourierDecayAlt_P_B6_aDil_inv_mem
import Theorems.hex_6f.hex_b0.Thm_Formalism_FourierDecayAlt_P_B6_sgs_dil
import Theorems.hex_97.hex_9e.Thm_Formalism_FourierDecayAlt_P_B6_rho_eq
import Theorems.hex_4e.hex_41.Thm_Formalism_FourierDecayAlt_P_B6_Sd_dil
import Theorems.hex_d6.hex_44.Thm_Formalism_FourierDecayAlt_P_B4_aDil_mem
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
variable {D : RealPlaceData k r Wp Wq} {Ξ : Mat k r → NNReal} {α : ℝ}
namespace Formalism.FourierDecayAlt.P.B6
theorem _root_.solution (H : Hyp D Ξ α) (A B : Mat k r → (Wq →L[ℂ] Wp)) {p : SS k r} (hp : D.inSS p) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    Ph D A B (dilation₂ (x, y) p) =
      Ph D (fun g => A (aDil k r x * g * (aDil k r y)⁻¹)) (fun g => B (aDil k r x * g * (aDil k r y)⁻¹)) p := by
  have hax := aDil_mem k r hx
  have hay := aDil_inv_mem k r hy
  have mpL : MeasurePreserving (lmulM (aDil k r x)) D.μG D.μG :=
    ⟨(BesselUnitaryEquiv.continuous_lmulM _).measurable, D.haarG.left _ hax⟩
  have mpR : MeasurePreserving (rmulF (aDil k r y)⁻¹) D.μG D.μG :=
    ⟨(continuous_right_multiplication_map _).measurable, D.haarG.right _ hay⟩
  have eL : MeasurableEmbedding (lmulM (k := k) (r := r) (aDil k r x)) :=
    (BesselUnitaryEquiv.lmulE _ (WeylGroupFacts.isUnit_of_uh hax)).measurableEmbedding
  have eR : MeasurableEmbedding (rmulF (aDil k r y)⁻¹) :=
    (rightMulMeasurableEquiv _ (WeylGroupFacts.isUnit_of_uh hay)).measurableEmbedding
  unfold Ph
  rw [← (mpR.comp mpL).integral_comp (eR.comp eL)]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  have e : (Matrix.of ((rmulF (aDil k r y)⁻¹ ∘ lmulM (aDil k r x)) g) : Mat k r) =
      aDil k r x * Matrix.of g * (aDil k r y)⁻¹ := rfl
  show hsInner (rho D (dilation₂ (x, y) p) A (Matrix.of ((rmulF (aDil k r y)⁻¹ ∘ lmulM (aDil k r x)) g)))
      (B (Matrix.of ((rmulF (aDil k r y)⁻¹ ∘ lmulM (aDil k r x)) g))) =
    hsInner (rho D p (fun g => A (aDil k r x * g * (aDil k r y)⁻¹)) (Matrix.of g))
      (B (aDil k r x * Matrix.of g * (aDil k r y)⁻¹))
  rw [e, rho_eq, rho_eq, sgs_dil H.dilUW D hp hx hy, Sd_dil]
end Formalism.FourierDecayAlt.P.B6
