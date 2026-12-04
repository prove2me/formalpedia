-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.HNL.inN_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:27:58.10795+00:00
-- url     : https://prove2.me/submissions/0631319b-7aee-41b2-9ad1-8fa4e453f192

import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Theorems.hex_36.hex_8a.Thm_Formalism_L2_SG_Pf_WFL_HNL_mulVec_mem_of
import Theorems.hex_22.hex_8e.Thm_Formalism_L2_SG_Pf_WFL_HNL_mul_sub_one_mulVec
import Theorems.hex_42.hex_d0.Thm_Formalism_L2_SG_PoincareInHH_Cut_mul_sub_one_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf.WFL.HNL
variable {n r : ℕ} {ε : Fin n → Bool} {e : Fin r → Fin n → ℂ} {z : Fin n → ℂ}
namespace Formalism.L2.SG.Pf.WFL.HNL
theorem _root_.solution {A B : Matrix (Fin n) (Fin n) ℂ} (hA : InN ε e z A) (hB : InN ε e z B) :
    InN ε e z (A * B) := by
  obtain ⟨⟨hA1, hA2⟩, hA3⟩ := hA
  obtain ⟨⟨hB1, hB2⟩, hB3⟩ := hB
  refine ⟨⟨fun a => ?_, ?_⟩, fun y hy => ?_⟩ <;> rw [mul_sub_one_mulVec]
  · exact add_mem (mulVec_mem_of hA1 _ (hB1 a)) (hA1 a)
  · exact add_mem (mulVec_mem_of hA1 _ hB2) hA2
  · exact add_mem (mulVec_mem_of hA1 _ (hB3 y hy)) (hA3 y hy)
end Formalism.L2.SG.Pf.WFL.HNL
