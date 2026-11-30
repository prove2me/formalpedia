-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.good_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:39:04.750413+00:00
-- url     : https://prove2.me/submissions/05b81390-d233-4371-be22-b5f23954cbed

import Mathlib
import Definitions.hex_f7.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFDefs
import Definitions.hex_b7.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnipotentIntegralPreservesLattice
import Theorems.hex_7f.hex_d1.Thm_PI_UnitaryGroupMassFormula_CntFormula_fr_act
import Theorems.hex_57.hex_5d.Thm_PI_UnitaryGroupMassFormula_CntFormula_unipotentIntegral_fixes_flag
import Theorems.hex_73.hex_a2.Thm_PI_UnitaryGroupMassFormula_CntFormula_unipotentIntegral_isometry
import Theorems.hex_19.hex_cb.Thm_PI_UnitaryGroupMassFormula_CntFormula_unipotentIntegral_preserves_lattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution (D : Formalism.BasicNotions.D7) {T : D.host.E} (T' : D.host.E) (F0 : FlagG (VS D) D.R.rS T)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (Z : MatZ D) {x : (Fin D.R.rS → (VS D).V) × (VS D).V}
    (hx : Good D T' F0 Λ Z x) {n : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hn : n ∈ N0 F0 Λ) :
    Good D T' F0 Λ Z (act D n x) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨fun b => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [fr_act]
    exact unipotentIntegral_preserves_lattice D F0 Λ hn (h1 b)
  · rw [fr_act, ← unipotentIntegral_fixes_flag D F0 Λ hn a]
    unfold brS
    rw [unipotentIntegral_isometry D F0 Λ hn]
    have h2' := h2 a b
    unfold brS at h2'
    exact h2'
  · rw [fr_act, fr_act, unipotentIntegral_isometry D F0 Λ hn]
    exact h3 a b
end PI.UnitaryGroupMassFormula.CntFormula
