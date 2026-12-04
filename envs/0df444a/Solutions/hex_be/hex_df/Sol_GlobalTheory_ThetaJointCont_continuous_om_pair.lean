-- Prove2me | solution 1 for GlobalTheory.ThetaJointCont.continuous_om_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:40:17.714507+00:00
-- url     : https://prove2.me/submissions/fcbc5266-5716-4c6e-b656-8243b242be17

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_12.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrientedWeilDatumOfAdelicWeilRepTheta
import Definitions.hex_a5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsWeilOnSwap
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuous
import Theorems.hex_db.hex_6a.Thm_GlobalTheory_ThetaJointCont_continuous_om_oriented
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_4a.hex_63.Thm_GlobalTheory_Mem_Th_mem_ThS
import Theorems.hex_d6.hex_3b.Thm_GlobalTheory_Mem_WeilOriented_exists_isWeilDatumO
import Theorems.hex_e8.hex_bd.Thm_GlobalTheory_Mem_WeilSwap_exists_isWeilOn_swap
import Theorems.hex_58.hex_6d.Thm_GlobalTheory_OrientedCoord_continuous_coord_symm
import Theorems.hex_43.hex_6f.Thm_GlobalTheory_OrientedCoord_isThetaFunO_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
open GlobalTheory GlobalTheory.ThetaJointCont
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis GlobalTheory.ThetaGrowth
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {χS χT : (Formalism.L2.Theta.AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
open GlobalTheory.Mem.Th
namespace GlobalTheory.ThetaJointCont
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {V W : HSp D} {χ χ' : IdC D}
    {om : GA D V × GA D W →* Module.End ℂ (ThS ψ V W)} (ha : admitted V W χ χ') (hw : IsWeilOn ψ V W χ χ' om)
    (Φ : ThS ψ V W) : Continuous fun q : (GA D V × GA D W) × WA V W => (om q.1 Φ).1 q.2 := by
  have small : ∀ {V W : HSp D} {χ χ' : IdC D} {om : GA D V × GA D W →* Module.End ℂ (ThS ψ V W)}, admitted V W χ χ' →
      V.rank < W.rank → IsWeilOn ψ V W χ χ' om → ∀ Φ : ThS ψ V W,
      Continuous fun q : (GA D V × GA D W) × WA V W => (om q.1 Φ).1 q.2 := by
    intro V W χ χ' om ha hr hw Φ
    obtain ⟨omO, hO, e⟩ := GlobalTheory.Mem.WeilOriented.exists_isWeilDatumO D ψ hψ V W χ χ' om ha hr hw
    have h := (continuous_om_oriented hO ((GlobalTheory.OrientedCoord.isThetaFunO_coord V W hr.le ψ _).2 (mem_ThS.1 Φ.2))).comp
      (continuous_fst.prodMk ((GlobalTheory.OrientedCoord.continuous_coord_symm V W).comp continuous_snd))
    refine h.congr fun q => (congrFun (e q.1 Φ) _).trans ?_
    exact congrArg (om q.1 Φ).1 ((GlobalTheory.OrientedCoord.coord V W).apply_symm_apply q.2)
  rcases ha.1.lt_or_gt with hr | hr
  · exact small ha hr hw Φ
  · obtain ⟨om', hw', e⟩ := GlobalTheory.Mem.WeilSwap.exists_isWeilOn_swap D ψ hψ V W χ χ' om ha.1 hw
    have h := (small ⟨ha.1.symm, ha.2.2.1, ha.2.1, ha.2.2.2.2, ha.2.2.2.1⟩ hr hw' (GlobalTheory.Mem.WeilSwap.trEquiv ψ ha.1 Φ)).comp
      ((continuous_swap.comp continuous_fst).prodMk
        (continuous_snd.matrix_transpose : Continuous fun q : (GA D V × GA D W) × WA V W => q.2.transpose))
    exact h.congr fun q => e q.1.1 q.1.2 Φ _ (fun _ => rfl) q.2
end GlobalTheory.ThetaJointCont
