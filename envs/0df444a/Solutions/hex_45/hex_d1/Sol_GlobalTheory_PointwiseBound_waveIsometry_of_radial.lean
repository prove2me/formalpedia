-- Prove2me | solution 1 for GlobalTheory.PointwiseBound.waveIsometry_of_radial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:50:20.059815+00:00
-- url     : https://prove2.me/submissions/ec633ca7-8e83-4fcf-9af4-896af3746947

import Mathlib
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsometryOfBounded
import Definitions.hex_70.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PictureMemStableBounded
import Definitions.hex_f8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PlaneWaveBoundOfCompactPositivity
import Definitions.hex_a0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LiftBoundOfCompactPositivity
import Definitions.hex_30.hex_70.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PosAtOfCptCoefOfThmPActualCpt
import Definitions.hex_d8.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WaveIsometryOfRadial
import Theorems.hex_77.hex_b0.Thm_GlobalTheory_PointwiseBound_waveG_cptCoef
import Theorems.hex_28.hex_96.Thm_Formalism_FourierDecayAlt_P_PBL_exists_norm_bound_three_families
import Theorems.hex_ac.hex_92.Thm_GlobalTheory_WaveIsometry_isometry_of_bounded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PointwiseBound
noncomputable section
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.QuantumDeterminants
namespace GlobalTheory.PointwiseBound
theorem _root_.solution (hRad : JC.RadialModuleForm) : KB.VIsoCpt := by
  intro hP Wp Wq _ _ _ _ _ _ P p j hj w hw s x x' hx hx'
  refine ⟨waveG_cptCoef _ s w x hx, ?_⟩
  obtain ⟨ε, hε, a, b, -⟩ := PBL.exists_norm_bound_three_families (Bs := p.T.bs j) (x := x) (y := x') (z := x) hx hx' hx
  exact GlobalTheory.WaveIsometry.isometry_of_bounded hRad hP Wp Wq P p j hj w hw s x x' ε hε a b
    (fun e => (hx e).2.1) (fun e => (hx' e).2.1) (fun e => (waveG_cptCoef _ s w x' hx' e).2.1)
end GlobalTheory.PointwiseBound
