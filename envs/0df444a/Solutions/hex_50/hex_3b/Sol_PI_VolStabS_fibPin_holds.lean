-- Prove2me | solution 1 for PI.VolStabS.fibPin_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:42:36.968485+00:00
-- url     : https://prove2.me/submissions/33b96467-9eaa-44ba-84a0-fd87c41126f1

import Mathlib
import Definitions.hex_8f.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProd
import Definitions.hex_05.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SWeqOm
import Definitions.hex_93.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibUniq
import Definitions.hex_ed.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibV
import Definitions.hex_08.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocExOf
import Theorems.hex_a3.hex_c7.Thm_PI_VolStabS_FibUniq_fib_eq_tens
import Theorems.hex_7c.hex_80.Thm_PI_VolStabS_TensAllW_lip_field
import Theorems.hex_4d.hex_36.Thm_PI_VolStabS_isOpen_units_Ainf
import Theorems.hex_37.hex_50.Thm_PI_VolStabS_isOpen_units_Fv
import Theorems.hex_f8.hex_b7.Thm_PI_VolStabS_lip_ainf
import Theorems.hex_bb.hex_2e.Thm_PI_VolStabS_locallyCompact_Fv
import Theorems.hex_e2.hex_45.Thm_PI_VolStabS_secondCountable_Fv
import Theorems.hex_1e.hex_81.Thm_PI_VolStabS_sigma_invol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct
namespace PI.VolStabS
theorem _root_.solution : FibPin := by
  intro F E _ _ _ _ _ σ hE M J hJ _ha _hc a _ha1 _ha2 X0 hT _hdet ψ _hψ
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hE.2.2.1]; norm_num)
  have hσ : ∀ x, σ (σ x) = x := sigma_invol σ hE.2.2.2
  refine ⟨fun μinf hμinf νinf hνinf fib1 fib2 hf1 hf2 Φinf _ _ => ?_,
    fun v μv hμv νv hνv fib1 fib2 hf1 hf2 Φv _ => ?_⟩
  · have := hμinf.1
    have := hνinf.1
    rw [FibUniq.fib_eq_tens σ hσ J hJ.1 a (Ainf F) (isOpen_units_Ainf F) (lip_ainf F)
      μinf νinf fib1 fib2 hf1 hf2]
  · have := secondCountable_Fv F v
    have := locallyCompact_Fv F v
    have := hμv.1
    have := hνv.1
    rw [FibUniq.fib_eq_tens σ hσ J hJ.1 a (Fv F v) (isOpen_units_Fv F v) (TensAllW.lip_field _)
      μv νv fib1 fib2 hf1 hf2]
end PI.VolStabS
