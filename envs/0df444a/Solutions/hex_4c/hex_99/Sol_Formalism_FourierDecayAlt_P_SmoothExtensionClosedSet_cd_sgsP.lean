-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.cd_sgsP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:31:02.61195+00:00
-- url     : https://prove2.me/submissions/db3531dc-4f08-4baf-9a9c-a8b5ebc9f6f1

import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
import Theorems.hex_e0.hex_6e.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_cd_mm
import Theorems.hex_ea.hex_43.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_cd_hinvM
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp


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
variable {k r : ℕ}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
namespace Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
theorem _root_.solution : ContDiff ℝ n fun q : B.SS k r × Mt k r => sgsP q.1 q.2 := by
  have h11 : ContDiff ℝ n fun q : B.SS k r × Mt k r => q.1.1.1 := contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
  have h12 : ContDiff ℝ n fun q : B.SS k r × Mt k r => q.1.1.2 := contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
  have h21 : ContDiff ℝ n fun q : B.SS k r × Mt k r => q.1.2.1 := contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have h22 : ContDiff ℝ n fun q : B.SS k r × Mt k r => q.1.2.2 := contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have hg : ContDiff ℝ n fun q : B.SS k r × Mt k r => q.2 := contDiff_snd
  exact cd_mm (cd_mm (cd_mm (cd_mm (cd_hinvM h11) (cd_hinvM h12)) hg) h22) h21
end Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
