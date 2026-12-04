-- Prove2me | solution 1 for PositivityTheory.ThKF.PC.rank_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:14:39.91313+00:00
-- url     : https://prove2.me/submissions/697bad9d-ef24-4a18-838b-616f58a02adc

import Definitions.hex_f2.hex_7d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCountDef
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Definitions.hex_f7.hex_7a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.PC
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKF.PC
theorem _root_.solution {ι L : Type} [Fintype ι] [Finite L] : Module.rank ℂ (⨂[ℂ] _ : ι, MvPolynomial L ℂ) ≤ Cardinal.aleph0 := by
  have b := Basis.piTensorProduct fun _ : ι => MvPolynomial.basisMonomials L ℂ
  rw [← b.mk_eq_rank'']
  exact Cardinal.mk_le_aleph0
end PositivityTheory.ThKF.PC
