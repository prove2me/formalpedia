-- Prove2me | solution 1 for PositivityTheory.ThKH.Locrep.Sop_PA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:25:02.533556+00:00
-- url     : https://prove2.me/submissions/7bb8017d-4424-431c-bc04-46fc936880e2

import Definitions.hex_5e.hex_62.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocrepSB
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchrodingerTensorEqLocalOfSupportedAt
import Definitions.hex_4c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationThetaEquivariance
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_bc.hex_eb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocrepAd
import Theorems.hex_dc.hex_b5.Thm_PositivityTheory_ThKH_Locrep_evA_inA
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_d2.hex_e1.Thm_PositivityTheory_ThKH_Locrep_Pm_Pm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locrep
open scoped Matrix
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right)
variable {F : Type} [Field F] [NumberField F] {κ : Type} (v : Pl F)
variable [Fintype κ]
omit [Fintype κ]
namespace PositivityTheory.ThKH.Locrep
theorem _root_.solution (T : Module.End ℂ ((κ → AF F) → ℂ)) (φ φ₁ : (κ → Fv F v) → ℂ) (y y₁ : κ → Fv F v)
    (Ψ : (κ → AF F) → ℂ) : Sop v T φ y (PA v φ₁ y₁ Ψ) = PA v φ₁ y (T (PA v φ y₁ Ψ)) := by
  funext x
  change T (PA v φ (evA κ v x) (PA v φ₁ y₁ Ψ)) (putA v x y) = _
  rw [Pm_Pm (evA_inA v), map_smul]
  rfl
end PositivityTheory.ThKH.Locrep
