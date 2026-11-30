-- Prove2me | solution 1 for Formalism.L2.SG.Pf.unitaryCongruence.cong_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:01:41.559383+00:00
-- url     : https://prove2.me/submissions/9dd84093-88f5-4208-846c-e483b9922239

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Theorems.hex_e3.hex_49.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_inv
import Theorems.hex_e4.hex_47.Thm_Formalism_L2_SG_Pf_unitaryCongruence_inv_id
import Theorems.hex_57.hex_3d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SR
import Theorems.hex_14.hex_1c.Thm_Formalism_L2_SG_Pf_unitaryCongruence_inv_e
import Theorems.hex_f4.hex_13.Thm_Formalism_L2_SG_Pf_unitaryCongruence_inv_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst) (g : ℕ) {r k : ℕ} (e0 : Fin r → VA I) (z0 : VA I) (bw : Fin k → VA I)
namespace Formalism.L2.SG.Pf.unitaryCongruence
theorem _root_.solution {x : I.Gf} (hx : x ∈ I.Kset) (hcx : K2cong I g e0 z0 bw x) :
    K2cong I g e0 z0 bw x⁻¹ := by
  unfold K2cong at hcx ⊢
  obtain ⟨h1, h2, h3⟩ := hcx
  refine ⟨inv_e I g e0 hx h1, ?_, inv_b I g e0 bw hx h1 h3⟩
  show _ ∈ Mo I g _
  rw [inv_id]
  exact neg_mem (SR I g e0 (K_inv I hx) (inv_e I g e0 hx h1) _ h2)
end Formalism.L2.SG.Pf.unitaryCongruence
