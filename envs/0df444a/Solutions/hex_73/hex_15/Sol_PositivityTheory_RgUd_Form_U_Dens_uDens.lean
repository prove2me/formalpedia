-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Dens.uDens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:30:08.364187+00:00
-- url     : https://prove2.me/submissions/12df5fc7-b8b6-4385-b0b5-979689ef266f

import Definitions.hex_6e.hex_4c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_StepForm
import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_38.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryDensity_UDens
import Theorems.hex_f6.hex_d2.Thm_P2M_PositivityTheory_RgUd_Form_LeviSmoothness_stab_stab__36d0313ca4d7
import Theorems.hex_4d.hex_b0.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_Ex_dens_exists_of
import Theorems.hex_77.hex_82.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_avg_selfadj
import Theorems.hex_d5.hex_a8.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_mir_dens_mir
import Theorems.hex_90.hex_0c.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_props_dens_kills
import Theorems.hex_e6.hex_52.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_props_dens_psd
import Theorems.hex_bb.hex_51.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_props_dens_rad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Dens
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
namespace PositivityTheory.RgUd.Form.U.Dens
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : UDens k := by
  intro ψ hψ hψ1 m N hN V _ _ π hπ s B hB A₀ hA₀
  have hL : Lv ψ hN π s B := ⟨hψ, hψ1, hπ, hB.1, hB.2.1, hB.2.2⟩
  obtain ⟨B', hD, -⟩ := Ex.dens_exists_of hL (fun ξ A hA v w => alg.avg_selfadj hL ξ hA v w)
    (fun K hK _ hA₀ => stab.stab' hL K hK hA₀) hA₀
  exact ⟨B', hD, props.dens_psd hL hA₀ hD, props.dens_kills hL hA₀ hD, mir.dens_mir hL hA₀ hD,
    fun v hv => props.dens_rad hL hA₀ hD v hv⟩
end PositivityTheory.RgUd.Form.U.Dens
