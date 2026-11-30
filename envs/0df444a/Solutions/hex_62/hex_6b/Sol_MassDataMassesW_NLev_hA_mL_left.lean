-- Prove2me | solution 1 for MassDataMassesW.NLev.hA_mL_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:34:36.019264+00:00
-- url     : https://prove2.me/submissions/f20b771d-7e99-4966-a999-e3ef66f33b31

import Mathlib
import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_a9.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SigROneTmul
import Theorems.hex_c9.hex_22.Thm_MassDataMassesW_NLev_hA_add_left
import Theorems.hex_5b.hex_90.Thm_MassDataMassesW_NLev_hA_zero_left
import Theorems.hex_49.hex_7d.Thm_MassDataMassesW_NLev_hA_smul_left
import Theorems.hex_20.hex_ff.Thm_MassDataMassesW_NLev_hA_nat_left
import Theorems.hex_de.hex_d4.Thm_MassDataMassesW_NLev_sigR_int
import Theorems.hex_3b.hex_26.Thm_MassDataMassesW_NLev_hA_int
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open Matrix
open MassDataMassesW MassDataMassesW.NLev
variable (I : AutInst)
namespace MassDataMassesW.NLev
theorem _root_.solution (m : ℕ) : ∀ v ∈ mL I m, ∀ w ∈ I.Lf, ZMod' I m (hA I v w) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    intro w hw
    exact ⟨hA I y w, hA_int I y hy w hw, hA_nat_left I y w m⟩
  | zero => intro w _; exact ⟨0, zero_mem _, by rw [hA_zero_left, mul_zero]⟩
  | add x y _ _ hx hy =>
    intro w hw
    obtain ⟨t, ht, he⟩ := hx w hw
    obtain ⟨t', ht', he'⟩ := hy w hw
    exact ⟨t + t', add_mem ht ht', by rw [hA_add_left, he, he', mul_add]⟩
  | smul r x _ hx =>
    intro w hw
    obtain ⟨t, ht, he⟩ := hx w hw
    refine ⟨Formalism.UG.sigR I.cm.sig (Af I.F) r * t, mul_mem (sigR_int I r.2) ht, ?_⟩
    show hA I ((r : I.E ⊗[I.F] Af I.F) • x) w = _
    rw [hA_smul_left, he]; ring
end MassDataMassesW.NLev
