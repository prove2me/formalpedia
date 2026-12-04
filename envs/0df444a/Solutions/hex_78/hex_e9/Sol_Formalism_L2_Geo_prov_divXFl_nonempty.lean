-- Prove2me | solution 1 for Formalism.L2.Geo.prov_divXFl_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:12:30.292736+00:00
-- url     : https://prove2.me/submissions/60236893-7a69-4d16-b9e9-62a59de8f017

import Definitions.hex_a4.hex_54.Def_Formalism_LocalToGlobal_LatticeGeometry_ShimuraSheafOfIndefiniteSubspace
import Definitions.hex_49.hex_c8.Def_Formalism_LocalToGlobal_LatticeGeometry_InhabLoc
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_LatticeGeometry_LevPrPrime
import Definitions.hex_d4.hex_53.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsB
import Definitions.hex_7c.hex_a7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitsPowSurjective
import Definitions.hex_d8.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlLBridge
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Theorems.hex_d1.hex_2e.Thm_Formalism_L2_Geo_curveHTDom_fl
import Theorems.hex_3e.hex_27.Thm_Formalism_L2_Geo_recN_dat
import Theorems.hex_5d.hex_2f.Thm_Formalism_L2_Geo_recJ_dat
import Theorems.hex_3c.hex_5b.Thm_Formalism_L2_Geo_shimXFl_congr
import Theorems.hex_cc.hex_df.Thm_Formalism_L2_Geo_tiedX_fl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.DIV.Inh Formalism.MainNotions.DIV.Inh.LocalProvisionModel
open Formalism Formalism.L2 Formalism.L2.Geo
variable (D : D7)
variable (jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ))
variable (X0 : DivX D)
namespace Formalism.L2.Geo
theorem _root_.solution : Nonempty (IntegralModelsLocalData.Prov D (divXFl D jC X0)) := by
  classical
  let I := {ij : ℕ × ℕ // ∃ w : Dat D Unit, w.Indef ∧ w.N = ij.1 ∧ w.j = ij.2}
  let dat : I → Dat D Unit := fun i => Classical.choose i.2
  have hI : ∀ i, (dat i).Indef := fun i => (Classical.choose_spec i.2).1
  refine ⟨settingVarietiesOverData (divXFl D jC X0) I dat hI (fun w => shimUFl D jC w) (fun S κ hS => ?_)⟩
  let w := (shimuraDatumOfSetting (divXFl D jC X0) S κ hS).1
  have hw : w.Indef := (shimuraDatumOfSetting (divXFl D jC X0) S κ hS).2
  have hwS : w.S = S := rfl
  let i : I := ⟨(w.N, w.j), w, hw, rfl, rfl⟩
  refine ⟨i, ?_⟩
  have hs := Classical.choose_spec i.2
  have eN : recN D S = recN D (dat i).S := by rw [← hwS, recN_dat, recN_dat]; exact hs.2.1.symm
  have eJ : recJ D S = recJ D (dat i).S := by rw [← hwS, recJ_dat D w hw, recJ_dat D _ hs.1]; exact hs.2.2.symm
  have e : (divXFl D jC X0).shv S κ = (divXFl D jC X0).shv (dat i).S (dat i).κ :=
    shimXFl_congr D jC _ _ _ _ eN eJ
  rw [e]
  exact ⟨tieOf (divXFl D jC X0) _ (prime_of_mem_image D) _ (tiedX_fl D jC X0).shv
    (fun w _ => curveHTDom_fl D jC w) I dat hI i⟩
end Formalism.L2.Geo
