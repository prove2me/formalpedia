-- Prove2me | solution 1 for CompanionTheory.D.Upq.Sm.smoothCyc_of_lowSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:20:57.051614+00:00
-- url     : https://prove2.me/submissions/59d01f06-5c97-474a-8ec5-c767661d4f8f

import Mathlib
import Definitions.hex_36.hex_bc.Def_Formalism_PeriodIntegrals_LowCyc
import Definitions.hex_e4.hex_bd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LowSmooth
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Definitions.hex_be.hex_03.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_IntegralMemOfIsClosed
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Theorems.hex_ae.hex_bf.Thm_CompanionTheory_D_Upq_Sm_cyc_of_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Sm
open PI.UpqRep
namespace CompanionTheory.D.Upq.Sm
theorem _root_.solution (hL : PI.LowSmooth) : PI.SmoothCyc :=
  fun k r ε lam H _ _ _ σ w hlam hσ hw =>
    cyc_of_smooth k r ε lam H σ w hσ
      (by
        obtain ⟨P, -, h1, -⟩ := hw
        intro h0
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1)
      (hL k r ε lam H σ w hlam hσ hw)
end CompanionTheory.D.Upq.Sm
