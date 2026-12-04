-- Prove2me | solution 1 for SiegelEisensteinSeries.Grp.diagCols_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:50:21.289122+00:00
-- url     : https://prove2.me/submissions/43f1b685-ce28-4506-a488-86a88a663b51

import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_52.hex_0b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_BlockTriangularFrames_SiegelParabolicEqStabiliserCols
import Theorems.hex_37.hex_3b.Thm_SiegelEisensteinSeries_Grp_frame_cols
import Theorems.hex_9b.hex_c4.Thm_SiegelEisensteinSeries_Grp_glA_coe_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open SiegelEisensteinSeries SiegelEisensteinSeries.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}
namespace SiegelEisensteinSeries.Grp
theorem _root_.solution {b : GL (Fin n ⊕ Fin n) E} {t0 : GL (Fin n) E}
    (hb : b.1.toCols₁ = (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) E) * (t0.1 : Matrix (Fin n) (Fin n) E)) :
    (diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E)) =
      incM F b.1 * iota1 (AE F E) n * (((glA (F := F) t0)⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) := by
  rw [frame_cols hb, Matrix.mul_assoc, glA_coe_inv, Matrix.mul_one]
end SiegelEisensteinSeries.Grp
