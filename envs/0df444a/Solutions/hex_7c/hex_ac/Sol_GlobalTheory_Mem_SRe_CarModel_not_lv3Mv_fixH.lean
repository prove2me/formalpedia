-- Prove2me | solution 1 for GlobalTheory.Mem.SRe.CarModel.not_lv3Mv_fixH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:26:44.00634+00:00
-- url     : https://prove2.me/submissions/5d78a738-7fd0-4580-a8e3-50b8e29d7ac2

import Mathlib
import Definitions.hex_65.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_UpLReStage
import Definitions.hex_b8.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfMulJ0Decoration
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_ee.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSameFOfDiv
import Definitions.hex_2a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpectralComparisonTransportedDivisionLatticeChan
import Definitions.hex_cd.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotLv3MvFixH
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fa.hex_9e.Thm_Formalism_G0_AllButLESmithP_down
import Theorems.hex_ab.hex_b3.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_down
import Theorems.hex_25.hex_38.Thm_Formalism_L2_DIV_QLocJoint_div
import Theorems.hex_a1.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_div
import Theorems.hex_ad.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_down
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.SRe.CarModel
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.DIV Formalism.MainNotions Formalism.L2.Forms NumberField
  IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.R3.Tr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T}
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.SRe.CarModel
theorem _root_.solution {𝒮 : Slots} {Z : w.Lt} (l : Lv3 𝒮 K w Z) : ¬ LevelThreeCondition (fixH 𝒮 (Z.V.div.h B.u₀)) := fun H => by
  obtain ⟨l', -⟩ := H K B f T w Z { l with rx := (l.rx, ⟨rfl⟩) } Z.S (fun u => (Z.V.div.Nu u).L) fun _ => Z.V.div.h B.u₀ + 1
  have : Z.V.div.h B.u₀ + 1 = Z.V.div.h B.u₀ := l'.rx.2.down
  linarith
end GlobalTheory.Mem.SRe.CarModel
