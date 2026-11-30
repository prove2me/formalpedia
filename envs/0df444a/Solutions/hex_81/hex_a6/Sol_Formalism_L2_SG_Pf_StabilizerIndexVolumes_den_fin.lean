-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.den_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:26:44.383708+00:00
-- url     : https://prove2.me/submissions/ac91f8bd-17bc-4d15-a256-2bd02f75e615

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bf.hex_16.Def_Lemmata_GeneralBFactThirdVersion_Imports
import Definitions.hex_16.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_NatSmulMem
import Theorems.hex_52.hex_23.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_intE_nat_mul
import Theorems.hex_c2.hex_e8.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_den_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution {ι : Type*} [Fintype ι] (x : ι → E) : ∃ m : ℕ, m ≠ 0 ∧ ∀ i, IntE ((m : E) * x i) := by
  classical
  choose m hm hx using fun i => den_exists (x i)
  refine ⟨∏ i, m i, Finset.prod_ne_zero_iff.mpr (fun i _ => hm i), fun i => ?_⟩
  have : ((∏ j, m j : ℕ) : E) * x i = ((∏ j ∈ Finset.univ.erase i, m j : ℕ) : E) * ((m i : E) * x i) := by
    rw [← Finset.mul_prod_erase Finset.univ m (Finset.mem_univ i)]
    push_cast; ring
  rw [this]
  exact intE_nat_mul _ (hx i)
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
