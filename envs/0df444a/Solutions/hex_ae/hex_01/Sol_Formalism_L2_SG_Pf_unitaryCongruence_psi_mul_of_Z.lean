-- Prove2me | solution 1 for Formalism.L2.SG.Pf.unitaryCongruence.psi_mul_of_Z
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:15:02.601893+00:00
-- url     : https://prove2.me/submissions/17b397f8-fdb6-4b25-9d42-66caee066d58

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Theorems.hex_cf.hex_72.Thm_Formalism_L2_SG_Pf_unitaryCongruence_divN_add
import Theorems.hex_5e.hex_04.Thm_Formalism_L2_SG_Pf_unitaryCongruence_psi_Z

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
variable (I : AutInst) (g : ℕ)
variable {ψ : I.E ⊗[I.F] Af I.F → ℂ} (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y)
  (hint : ∀ x ∈ IntAf I.F I.E, ψ x = 1)
include hadd hint
namespace Formalism.L2.SG.Pf.unitaryCongruence
theorem _root_.solution (hg : g ≠ 0) {a b c : I.E ⊗[I.F] Af I.F} (h : ZMod' I g (c - a - b)) :
    ψ (divN I g c) = ψ (divN I g a) * ψ (divN I g b) := by
  have e : divN I g c = divN I g (c - a - b) + divN I g a + divN I g b := by
    rw [← divN_add, ← divN_add]
    congr 1
    abel
  rw [e, hadd, hadd, psi_Z I g hadd hint hg h, one_mul]
end Formalism.L2.SG.Pf.unitaryCongruence
