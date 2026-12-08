-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PullSch.continuous_lift_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:36:06.595485+00:00
-- url     : https://prove2.me/submissions/ebeba6d9-0290-46a5-b02e-5f078be058bd

import Mathlib
import Definitions.hex_09.hex_5e.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_PullSchLI
import Definitions.hex_57.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatIffMemAdelicMatrixSchwartzSpace
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_e8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullbackSchwartzLinearIndependent
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d0.hex_e1.Thm_GlobalTheory_Member_continuous_finPart
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PullSch
namespace GlobalTheory.CompanionTheory.PullSch
theorem _root_.solution (D : D7) {m n r : ℕ} (Dm : Mx D n r) (s : Af D.host.F ⊗[D.host.F] D.host.E → AE D)
    (hs : Continuous s) :
    Continuous (fun z : Matrix (Fin m) (Fin n) (Af D.host.F ⊗[D.host.F] D.host.E) => (z.map s * Dm).map (finPart D)) :=
  ((continuous_id.matrix_map hs).matrix_mul continuous_const).matrix_map (GlobalTheory.Member.continuous_finPart D)
end GlobalTheory.CompanionTheory.PullSch
