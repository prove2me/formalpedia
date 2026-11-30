-- Prove2me | solution 1 for PI.VolStabSW.TopoMeas.measurable_adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:28:12.863875+00:00
-- url     : https://prove2.me/submissions/4c0539a5-eaaf-43e7-bb2e-a839c2278215

import Mathlib
import Definitions.hex_4c.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoAF
import Definitions.hex_62.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_MeasOrbSt
import Definitions.hex_2c.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_PosNear
import Definitions.hex_eb.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoMeas
import Theorems.hex_a6.hex_52.Thm_PI_VolStabSW_TopoMeas_measurable_finprod
import Theorems.hex_5e.hex_4d.Thm_PI_VolStabSW_TopoMeas_continuous_projV
import Theorems.hex_1f.hex_3a.Thm_PI_VolStabSW_PositiveNearLattice_continuous_projFin
import Theorems.hex_fe.hex_cd.Thm_PI_VolStabSW_PositiveNearLattice_continuous_projInf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW PI.VolStabSW.TopoMeas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Filter Topology PI.VolFromSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
namespace PI.VolStabSW.TopoMeas
theorem _root_.solution {M a : ℕ} (Φ : (Fin a → Fin M → AF F ⊗[F] E) → ℂ) (hΦ : IsAdm F E Φ) :
    Measurable Φ := by
  obtain ⟨d, b, Φinf, Φf, Φv, hc, -, ⟨hSB, -, hprod⟩, hIF⟩ := hΦ
  have e1 : Φ = fun X => Φinf (projInf X) * Φf (projFin X) := funext hIF
  have e2 : Φf = fun Y => ∏ᶠ v, Φv v (projV v Y) := funext hprod
  have hf : Measurable Φf := by
    rw [e2]
    exact measurable_finprod _ fun v =>
      ((hSB v).1.continuous.comp (continuous_projV b v)).measurable
  rw [e1]
  exact ((hc.comp (PI.VolStabSW.PositiveNearLattice.continuous_projInf b)).measurable).mul
    (hf.comp (PI.VolStabSW.PositiveNearLattice.continuous_projFin b).measurable)
end PI.VolStabSW.TopoMeas
