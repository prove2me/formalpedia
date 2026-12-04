-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.HNL.inN_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:39:18.289386+00:00
-- url     : https://prove2.me/submissions/b7ae231b-94b1-441f-9d35-20b52b3ee171

import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Theorems.hex_13.hex_16.Thm_Formalism_L2_SG_Pf_WFL_HNL_inv_mulVec_mem_of
import Theorems.hex_48.hex_59.Thm_Formalism_L2_SG_Pf_WFL_HNL_inv_sub_one_mulVec
import Theorems.hex_e9.hex_d7.Thm_Formalism_L2_SG_PoincareInHH_Cut_inv_sub_one_mulVec
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
theorem _root_.solution {A Ai : Matrix (Fin n) (Fin n) ℂ} (h1 : A * Ai = 1) (h2 : Ai * A = 1) (hA : InN ε e z A) :
    InN ε e z Ai := by
  obtain ⟨⟨hA1, hA2⟩, hA3⟩ := hA
  refine ⟨⟨fun a => ?_, ?_⟩, fun y hy => ?_⟩ <;> rw [inv_sub_one_mulVec h2] <;> refine neg_mem ?_
  · exact inv_mulVec_mem_of h1 h2 hA1 _ (hA1 a)
  · exact inv_mulVec_mem_of h1 h2 hA1 _ hA2
  · exact inv_mulVec_mem_of h1 h2 hA1 _ (hA3 y hy)
end Formalism.L2.SG.Pf.WFL.HNL
