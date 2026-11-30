-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsRedKerA.natCast_mem_wc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:15:48.571079+00:00
-- url     : https://prove2.me/submissions/91fa458a-b856-4bd0-a2de-3451511b1651

import Mathlib
import Definitions.hex_1c.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RedBasicsPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_af.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKerA
import Theorems.hex_93.hex_a8.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_mem_wc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsRedKerA
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst)
namespace Formalism.L2.SG.Pf.AllRowsRedKerA
theorem _root_.solution {w : HeightOneSpectrum (𝓞 I.E)} {p : ℕ} (h : (p : 𝓞 I.E) ∈ w.asIdeal) :
    (p : 𝓞 I.E) ∈ (wc I w).asIdeal := by
  rw [mem_wc, map_natCast]
  exact h
end Formalism.L2.SG.Pf.AllRowsRedKerA
