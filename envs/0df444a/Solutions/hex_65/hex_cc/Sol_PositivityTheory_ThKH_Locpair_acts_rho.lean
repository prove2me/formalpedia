-- Prove2me | solution 1 for PositivityTheory.ThKH.Locpair.acts_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:10:10.277484+00:00
-- url     : https://prove2.me/submissions/933648c0-ed3f-4a3c-a4f7-58e390bd035c

import Definitions.hex_fb.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairRep
import Definitions.hex_ea.hex_9e.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locpair
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_ed.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_SvN_acts_schr
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_EmbChart_compFin_tensAt
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_ed.hex_2d.Thm_GlobalTheory_EmbChart_tensAt_mul_right
import Theorems.hex_fe.hex_ce.Thm_GlobalTheory_EmbChart_tensAt_tmul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_83.hex_16.Thm_PositivityTheory_ThKH_Locpair_acts_schr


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
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right tensAt tensAt_tmul compFin_tensAt tensAt_mul_right)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {α β κ ν : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ] [Fintype ν] [DecidableEq ν]
  {ψ : AddChar (AF F) ℂ} {JA : Matrix α α (AE F E)} {JB : Matrix β β (AE F E)} {JAv : Matrix α α (Ev E v)}
  {JBv : Matrix β β (Ev E v)} {co : Darboux (symp (R := AF F) (cA σ) (-1) JA JB) κ}
  {dv : Darboux (symp (R := Fv F v) (cV σ v) (-1) JAv JBv) κ}
omit [DecidableEq α] [DecidableEq β]
namespace PositivityTheory.ThKH.Locpair
theorem _root_.solution (h : IsLocD co dv) (ψ : AddChar (AF F) ℂ) {u : Matrix α β (AE F E)} (hu : At (evFin F v) u)
    (φ : (κ → Fv F v) → ℂ) :
    Acts (evFin F v) (co.rho ψ u) φ (dv.rho (GlobalTheory.VacAny.psiV ψ v) (u.map (compFin F E v)) φ) := by
  rw [Darboux.rho, Darboux.rho, h]
  exact acts_schr ψ (fun a ha => by rw [← map_smul, hu a ha, map_zero]) φ
end PositivityTheory.ThKH.Locpair
