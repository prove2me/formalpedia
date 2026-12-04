-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviFramePf.lf_inAt_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:43:47.843069+00:00
-- url     : https://prove2.me/submissions/50b01358-8a50-4d83-919d-32a07ca48b08

import Mathlib
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_e4.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviFrame
import Theorems.hex_cb.hex_b2.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_mL_smul
import Theorems.hex_59.hex_ab.Thm_Formalism_L2_SG_Pf_NormSteps_LeviFramePf_lf_coprime_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NormSteps.LeviFramePf
open Formalism.L2.SG.Pf.unitaryCongruence
variable {I : AutInst} {g : ℕ} {ε : I.E ⊗[I.F] Af I.F}
namespace Formalism.L2.SG.Pf.NormSteps.LeviFramePf
theorem _root_.solution (hεO : ε ∈ IntAf I.F I.E)
    (hU : ∀ s ∈ IntAf I.F I.E, ∃ s' ∈ IntAf I.F I.E, ε * ((1 + (g : I.E ⊗[I.F] Af I.F) * s) * s') = ε)
    {x : VA I} (h : InAt I g g x) : ε • x ∈ mL I g := by
  obtain ⟨c, hc, hcx⟩ := h
  obtain ⟨t, ht, hε⟩ := lf_coprime_unit hU hc
  have hx : ε • x = (ε * t) • ((c : I.E ⊗[I.F] Af I.F) • x) := by
    rw [smul_smul]
    conv_lhs => rw [← hε]
    congr 1
    ring
  rw [hx]
  exact lf_mL_smul I g (mul_mem hεO ht) hcx
end Formalism.L2.SG.Pf.NormSteps.LeviFramePf
