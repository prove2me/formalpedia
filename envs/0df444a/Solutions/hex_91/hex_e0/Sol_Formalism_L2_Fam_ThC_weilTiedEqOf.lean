-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.weilTiedEqOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:31:43.513595+00:00
-- url     : https://prove2.me/submissions/629cea67-8c87-4ea4-9260-fc103a123636

import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP
import Definitions.hex_5d.hex_33.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilEq
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_9f.hex_10.Def_Formalism_LocalToGlobal_BesselHermitianTheta_BesselUnipotentSubgroup
import Definitions.hex_63.hex_eb.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaC
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_ac.hex_fe.Thm_Formalism_L2_Fam_ThC_thC_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.Inhab
variable {D : D7}
attribute [instance] Free.fjAdd Free.fjMod
variable {ψ : AddChar (AF D.host.F) ℂ}
variable (G : FormGaps D) (P : PerGaps ψ) (hE : ExpU D) (Om : WeilC ψ) (c : ChrIn D) (f : Free Om)
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (hS : SpSig D) (hW : WittLow D) (hψ : IsStdChar D ψ (-1)) :
    WeilCompatibleEquivariance (weilCompatibilityOf G P hE Om c f hS hW hψ) where
  evS_range := fun _ _ _ => Subtype.range_coe
  om_heis := fun V W χ χ' _ b d => (Om.weil V W χ χ' ⟨b, d⟩).Heisenberg₂
  om_aut := fun V W χ χ' _ b d => (Om.weil V W χ χ' ⟨b, d⟩).aut
  om_cont := fun V W χ χ' _ b d => (Om.weil V W χ χ' ⟨b, d⟩).cont
  om_unit := fun V W χ χ' _ b d => (Om.weil V W χ χ' ⟨b, d⟩).unit
  om_split := fun V W χ χ' _ b d => (Om.weil V W χ χ' ⟨b, d⟩).split
  om_tw := ⟨fun V W χ χ' ν h => Om.twW_up V W χ χ' ν h.le, fun V W χ χ' ν h => Om.twV_up V W χ χ' ν h.le⟩
  th := fun V W χ χ' _ b d hV μ 𝓕 hp Φ F h => thC_apply G Om f.petF ⟨b, d⟩ hV hp Φ F h
end Formalism.L2.Fam.ThC
