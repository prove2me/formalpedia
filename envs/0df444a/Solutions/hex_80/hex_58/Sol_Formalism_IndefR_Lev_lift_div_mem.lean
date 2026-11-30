-- Prove2me | solution 1 for Formalism.IndefR.Lev.lift_div_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:26:31.889861+00:00
-- url     : https://prove2.me/submissions/096c7606-e2e1-4718-bd1d-f7b8834f15e3

import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Theorems.hex_76.hex_b7.Thm_Formalism_IndefR_Lev_mem_levA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank}
namespace Formalism.IndefR.Lev
theorem _root_.solution {g0 : Formalism.L2.DIV.G0 L.Pg L.r} {κ κ' : GA D V} (hκ : IsLevelLift V β L g0 κ)
    (hκ' : IsLevelLift V β L g0 κ') : κ⁻¹ * κ' ∈ levG V β (flag1L L) := by
  obtain ⟨h1, h2, h3⟩ := hκ
  obtain ⟨h1', h2', h3'⟩ := hκ'
  refine mem_levA.mpr ⟨(GfC V).mul_mem ((GfC V).inv_mem h1) h1', ?_⟩
  rw [map_mul, map_inv]
  have hi : (finE V κ)⁻¹ ∈ Formalism.L2.DIV.parLev D.sp.cm V.gram β L :=
    (Formalism.L2.DIV.parLev D.sp.cm V.gram β L).inv_mem h2
  have hr : Formalism.L2.DIV.rTup β L ((finE V κ)⁻¹ * finE V κ') = 1 := by
    rw [Formalism.L2.DIV.rTup_mul hi h2', Formalism.L2.DIV.rTup_inv h2, h3, h3', inv_mul_cancel]
  show (finE V κ)⁻¹ * finE V κ' ∈ Formalism.L2.DIV.parLev D.sp.cm V.gram β (flag1L L) ∧
    Formalism.L2.DIV.rTup β (flag1L L) ((finE V κ)⁻¹ * finE V κ') ∈ (flag1L L).P.H
  exact ⟨(Formalism.L2.DIV.parLev D.sp.cm V.gram β L).mul_mem hi h2', Subgroup.mem_bot.mpr hr⟩
end Formalism.IndefR.Lev
