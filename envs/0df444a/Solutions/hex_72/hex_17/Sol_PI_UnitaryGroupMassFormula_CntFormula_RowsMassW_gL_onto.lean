-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.gL_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:22:46.252713+00:00
-- url     : https://prove2.me/submissions/679daa59-1c2f-45e3-b40d-04548d670feb

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Theorems.hex_4d.hex_5f.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_xc_mem_X
import Theorems.hex_cf.hex_7b.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_yc_mem_span
import Theorems.hex_f3.hex_f4.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_yc_of_span
import Theorems.hex_a6.hex_8b.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_iotaL_of_perpf
import Theorems.hex_50.hex_c9.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gL_X
import Theorems.hex_58.hex_4f.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gL_perpf
import Theorems.hex_95.hex_75.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gL_span
import Theorems.hex_22.hex_ef.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_yc_mem
import Theorems.hex_1a.hex_ef.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_perp_sub_xc
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V} {f f' : Fin D.R.rS → (VS D).V}
    (hs : IsSplitF F0 Λ f) (hs' : IsSplitF F0 Λ' f')
    (hu : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ) (hu' : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ')
    (hX : ∀ x, x ∈ F0.X → (x ∈ Λ ↔ x ∈ Λ'))
    (σ : WbQ D F0 ≃ₗ[D.host.E] WbQ D F0) (hM : Formalism.HermitianLatticesTheory.gmap σ (Mof D F0 Λ) = Mof D F0 Λ') :
    ∀ v' ∈ Λ', ∃ v ∈ Λ, gL (σ : WbQ D F0 →ₗ[D.host.E] WbQ D F0) hs.1 hs'.1 v = v' := by
  intro v' hv'
  obtain ⟨x, u, y, hxΛ, hxX, huΛ, hue, huf, hyΛ, hyS, rfl⟩ := hs'.2.2 v' hv'

  have gx : gL (σ : WbQ D F0 →ₗ[D.host.E] WbQ D F0) hs.1 hs'.1 x = x := gL_X _ hs.1 hs'.1 hxX

  have hyc : ycL F0 f y ∈ Λ := yc_mem hs hu' hu (fun x hx hxX => (hX x hxX).1 hx) hyΛ
  have gy : gL (σ : WbQ D F0 →ₗ[D.host.E] WbQ D F0) hs.1 hs'.1 (ycL F0 f y) = y := by
    rw [gL_span _ hs.1 hs'.1 (yc_mem_span y)]
    have : ycL F0 f' (ycL F0 f y) = ycL F0 f' y := by
      rw [ycL_apply F0 f' (ycL F0 f y), ycL_apply F0 f' y]
      exact Finset.sum_congr rfl (fun b _ => by rw [hT_e_yc hs.1])
    rw [this, yc_of_span hs'.1 hyS]

  have hm' : (Submodule.Quotient.mk ⟨u, mem_perp_of F0 hue⟩ : WbQ D F0) ∈ Mof D F0 Λ' :=
    Submodule.mem_map.2 ⟨⟨u, mem_perp_of F0 hue⟩, huΛ, rfl⟩
  rw [← hM] at hm'
  obtain ⟨m, hm, hmσ⟩ := Submodule.mem_map.1 hm'
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hm
  have hwΛ : (w : (VS D).V) ∈ Λ := hw
  obtain ⟨hu0Λ, hu0e, hu0f⟩ := perp_sub_xc hs hwΛ w.2
  have hmk : ((nX D F0).mkQ.restrictScalars (𝓞 D.host.E)) w =
      (Submodule.Quotient.mk ⟨w.1 - xcL F0 f w.1, mem_perp_of F0 hu0e⟩ : WbQ D F0) := by
    show (Submodule.Quotient.mk w : WbQ D F0) = _
    rw [Submodule.Quotient.eq]
    show w.1 - (w.1 - xcL F0 f w.1) ∈ F0.X
    rw [sub_sub_cancel]
    exact xc_mem_X _
  have gu : gL (σ : WbQ D F0 →ₗ[D.host.E] WbQ D F0) hs.1 hs'.1 (w.1 - xcL F0 f w.1) = u := by
    rw [gL_perpf _ hs.1 hs'.1 hu0e hu0f]
    have h1 : (σ : WbQ D F0 →ₗ[D.host.E] WbQ D F0)
        (Submodule.Quotient.mk ⟨w.1 - xcL F0 f w.1, mem_perp_of F0 hu0e⟩) =
        Submodule.Quotient.mk ⟨u, mem_perp_of F0 hue⟩ := by
      rw [← hmk]
      exact hmσ
    rw [h1, iotaL_of_perpf hs'.1 _ huf]
  have hxΛ' : x ∈ Λ := (hX x hxX).2 hxΛ
  refine ⟨x + (w.1 - xcL F0 f w.1) + ycL F0 f y,
    Submodule.add_mem _ (Submodule.add_mem _ hxΛ' hu0Λ) hyc, ?_⟩
  rw [map_add, map_add, gx, gu, gy]
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
