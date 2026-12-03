-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.norm_SS_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:28:54.691348+00:00
-- url     : https://prove2.me/submissions/a8ba1839-bcda-4600-8008-379ffe3787ff

import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
import Theorems.hex_15.hex_d0.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_norm_le_gN
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Set Filter Topology Metric PI.PolynomialProperness
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
theorem _root_.solution (p : B.SS k r) (c : ℝ) (h1 : B.gN (Matrix.of p.1.1) ≤ c) (h2 : B.gN (Matrix.of p.1.2) ≤ c)
    (h3 : B.gN (Matrix.of p.2.1) ≤ c) (h4 : B.gN (Matrix.of p.2.2) ≤ c) : ‖p‖ ≤ c := by
  rw [norm_prod_le_iff, norm_prod_le_iff, norm_prod_le_iff]
  exact ⟨⟨(norm_le_gN _).trans h1, (norm_le_gN _).trans h2⟩, ⟨(norm_le_gN _).trans h3, (norm_le_gN _).trans h4⟩⟩
end Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
