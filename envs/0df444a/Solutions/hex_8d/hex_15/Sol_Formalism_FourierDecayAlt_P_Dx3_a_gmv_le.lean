-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx3.a_gmv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:54:11.687238+00:00
-- url     : https://prove2.me/submissions/4d3160db-c927-47ce-aa23-3c0b34bd60b8

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Definitions.hex_36.hex_34.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialMapProper
import Definitions.hex_d7.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SectionDecomposition
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Theorems.hex_8f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Dx3_entry_le_gN
import Theorems.hex_c5.hex_8c.Thm_Formalism_FourierDecayAlt_P_Dx3_a_mv_le
import Theorems.hex_1f.hex_ab.Thm_Formalism_FourierDecayAlt_P_Ux5_entry_le_gN
import Theorems.hex_92.hex_d8.Thm_Formalism_FourierDecayAlt_P_Ux6_entry_le_gN
import Theorems.hex_08.hex_6c.Thm_PI_PolynomialProperness_GN_entry_le_gN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx3
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Dx3
theorem _root_.solution (g : B.Mat k r) (v : Fin (2 * r + k + 1) → ℂ) (j : Fin (2 * r + k + 1)) :
    ‖(g *ᵥ v) j‖ ≤ B.gN g * ∑ l, ‖v l‖ := by
  calc ‖(g *ᵥ v) j‖ ≤ ∑ l, ‖g j l‖ * ‖v l‖ := a_mv_le g v j
    _ ≤ ∑ l, B.gN g * ‖v l‖ :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (entry_le_gN g j l) (norm_nonneg _)
    _ = B.gN g * ∑ l, ‖v l‖ := by rw [Finset.mul_sum]
end Formalism.FourierDecayAlt.P.Dx3
