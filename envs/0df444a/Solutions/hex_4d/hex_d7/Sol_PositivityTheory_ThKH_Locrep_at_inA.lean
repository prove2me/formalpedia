-- Prove2me | solution 1 for PositivityTheory.ThKH.Locrep.at_inA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:20:48.50816+00:00
-- url     : https://prove2.me/submissions/b6fafc08-f92b-444f-8b17-477aefc1dc3e

import Definitions.hex_5e.hex_62.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocrepSB
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchrodingerTensorEqLocalOfSupportedAt
import Definitions.hex_4c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationThetaEquivariance
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_bc.hex_eb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocrepAd
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_47.hex_e4.Thm_GlobalTheory_VacAny_at_atPlace
import Theorems.hex_52.hex_99.Thm_GlobalTheory_VacAny_at_pi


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
namespace PositivityTheory.ThKH.Locrep
theorem _root_.solution (y : κ → Fv F v) : At (evFin F v) (inA κ v y) :=
  GlobalTheory.VacAny.at_pi fun i => GlobalTheory.VacAny.at_atPlace (y i)
end PositivityTheory.ThKH.Locrep
