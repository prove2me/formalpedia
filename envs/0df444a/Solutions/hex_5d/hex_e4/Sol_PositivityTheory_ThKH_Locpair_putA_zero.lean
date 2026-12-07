-- Prove2me | solution 1 for PositivityTheory.ThKH.Locpair.putA_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:09:00.694477+00:00
-- url     : https://prove2.me/submissions/197cae5c-f28b-4c66-b58d-dde61c12724f

import Definitions.hex_5b.hex_79.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairAlg
import Definitions.hex_ec.hex_d0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictAd
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_2b.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_BoxFunMemSB
import Definitions.hex_fb.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairRep
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_EmbChart_compFin_tensAt
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_ed.hex_2d.Thm_GlobalTheory_EmbChart_tensAt_mul_right
import Theorems.hex_fe.hex_ce.Thm_GlobalTheory_EmbChart_tensAt_tmul
import Theorems.hex_f2.hex_d2.Thm_PositivityTheory_ThKH_Locrep_putA_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locpair
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK PositivityTheory.ThKH.Locrep
open MeasureTheory
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right tensAt tensAt_tmul compFin_tensAt tensAt_mul_right)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
variable {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
omit [Fintype κ]
namespace PositivityTheory.ThKH.Locpair
theorem _root_.solution (x : κ → AF F) : putA v x 0 = (1 - atPlace v (1 : Fv F v)) • x := by
  funext i
  rw [putA_apply, Pi.zero_apply, map_zero, add_zero, Pi.smul_apply, smul_eq_mul, sub_mul, one_mul]
end PositivityTheory.ThKH.Locpair
