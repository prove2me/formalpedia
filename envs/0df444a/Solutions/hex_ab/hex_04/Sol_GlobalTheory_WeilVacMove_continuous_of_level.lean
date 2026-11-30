-- Prove2me | solution 1 for GlobalTheory.WeilVacMove.continuous_of_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:00:08.894203+00:00
-- url     : https://prove2.me/submissions/5500b04b-99e0-44a2-907f-432510c9f1fb

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanish
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Theorems.hex_d6.hex_3a.Thm_GlobalTheory_WeilVacMove_continuous_symplOH
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_c2.hex_be.Thm_GlobalTheory_FockCompare_Chart_continuous_iota
import Theorems.hex_2f.hex_1e.Thm_GlobalTheory_FockCompare_Chart_pi_iota
import Theorems.hex_b0.hex_43.Thm_GlobalTheory_FockCompare_ThetaCont_infPart_eq_zero
import Theorems.hex_bd.hex_7f.Thm_P2M_GlobalTheory_FockCompare_continuous_pi__ec9aeee47d9b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.WeilVacMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
namespace GlobalTheory.WeilVacMove
theorem _root_.solution (h : Chart θ σ) (hψ : Continuous ψ) (f : WO S T → ℂ)
    (hU : ∃ U : AddSubgroup (WO S T), IsOpen (U : Set (WO S T)) ∧
      ∀ u ∈ U, u.map (infPart D) = 0 → heisO ψ S T u f = f)
    (hs : Sm (iotaW σ T S) f) : Continuous f := by
  obtain ⟨U, hUo, hU⟩ := hU
  haveI : IsTopologicalAddGroup (AE D) := IsTopologicalRing.to_topologicalAddGroup
  haveI : IsTopologicalAddGroup (WA T S) := Pi.topologicalAddGroup
  haveI : ContinuousSub (WA T S) := IsTopologicalAddGroup.to_continuousSub
  refine continuous_iff_continuousAt.2 fun w => ?_
  let x : WA T S → RW T S := fun w' => piW θ T S (w' - w)
  let a : WA T S → WA T S := fun w' => w + iotaW σ T S (x w')
  let u : WA T S → WA T S := fun w' => w' - a w'
  have hx : Continuous x := (continuous_pi' h.inf T S).comp (continuous_id.sub continuous_const)
  have ha : Continuous a := continuous_const.add ((h.continuous_iota T S).comp hx)
  have hu : Continuous u := continuous_id.sub ha
  have huw : u w = 0 := by
    show w - (w + iotaW σ T S (piW θ T S (w - w))) = 0
    rw [sub_self, AddMonoidHom.map_zero, AddMonoidHom.map_zero, add_zero, sub_self]
  have hinf : ∀ w', (u w').map (infPart D) = 0 := by
    intro w'
    have hp : piW θ T S (u w') = 0 := by
      show piW θ T S (w' - (w + iotaW σ T S (piW θ T S (w' - w)))) = 0
      rw [← sub_sub, AddMonoidHom.map_sub, h.pi_iota, sub_self]
    ext i j
    exact ThetaCont.infPart_eq_zero h _ fun τ => congrFun (congrFun (congrFun hp τ) i) j
  have hg : Continuous fun w' => ψ (-symplOH S T (a w') (u w')) * f (a w') :=
    (hψ.comp (continuous_symplOH S T ha hu).neg).mul ((hs w).continuous.comp hx)
  have hev : ∀ᶠ w' in 𝓝 w, u w' ∈ U :=
    hu.continuousAt.preimage_mem_nhds (hUo.mem_nhds (by rw [huw]; exact U.zero_mem))
  refine hg.continuousAt.congr (hev.mono fun w' hw' => ?_)
  have e := congrFun (hU _ hw' (hinf w')) (a w')
  have e2 : a w' + u w' = w' := add_sub_cancel _ _
  show ψ (-symplOH S T (a w') (u w')) * f (a w') = f w'
  rw [← e]
  show _ * (ψ (symplOH S T (a w') (u w')) * f (a w' + u w')) = _
  rw [e2, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul]
end GlobalTheory.WeilVacMove
