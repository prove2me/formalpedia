-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gp_Mfix_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:47:40.152199+00:00
-- url     : https://prove2.me/submissions/b256286c-24e2-409c-8767-b700eecf68eb

import Mathlib
import Definitions.hex_ba.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixLeU
import Definitions.hex_2e.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixMapLoc
import Theorems.hex_9c.hex_4f.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_maps_X
import Theorems.hex_1a.hex_09.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_autLam_maps
import Theorems.hex_e0.hex_90.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_mem_XLam
import Theorems.hex_30.hex_75.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_nlam_z_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
set_option linter.style.haveILetI false
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
  IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution {F : LFlag S r T} (hl : IsLift Λ F) {n : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ F) :
    ∀ v ∈ gpMfix Λ F, n v ∈ gpMfix Λ F := by
  have h : gpMfix Λ F ≤ (gpMfix Λ F).comap (fO n) := by
    refine Submodule.span_le.2 ?_
    rintro w (hw | hw)
    · obtain ⟨h1, h2⟩ := mem_XLam.1 hw
      exact Submodule.subset_span (Set.mem_union_left _ (mem_XLam.2 ⟨autLam_maps hn.1 h1, nlam_maps_X hn _ h2⟩))
    · rw [Set.mem_singleton_iff] at hw
      rw [hw, hl.2]
      show n F.fl.z ∈ gpMfix Λ F
      have h1 : F.fl.z ∈ gpMfix Λ F := by
        refine Submodule.subset_span (Set.mem_union_right _ ?_)
        rw [Set.mem_singleton_iff, hl.2]
      have h2 : n F.fl.z - F.fl.z ∈ gpMfix Λ F :=
        Submodule.subset_span (Set.mem_union_left _ (nlam_z_sub hn hl.1))
      have := Submodule.add_mem _ h2 h1
      rwa [sub_add_cancel] at this
  exact fun v hv => h hv
end PI.TermAttrConst.UnitaryGroupMassFormula
