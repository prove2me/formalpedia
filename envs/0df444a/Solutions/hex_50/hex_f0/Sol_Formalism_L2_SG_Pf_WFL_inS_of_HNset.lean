-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.inS_of_HNset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:57:58.93123+00:00
-- url     : https://prove2.me/submissions/ca6e7ea6-82e0-48bc-a6ac-aba8452669c7

import Mathlib
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Theorems.hex_d0.hex_a5.Thm_Formalism_L2_SG_Pf_WFL_inS_mul
import Theorems.hex_34.hex_cc.Thm_Formalism_L2_SG_Pf_WFL_HNset_iff
import Theorems.hex_92.hex_2c.Thm_Formalism_L2_SG_Pf_WFL_uMat_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open scoped InnerProductSpace
set_option linter.unusedSimpArgs false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
variable {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
  {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution (hF : IsFrameJ ε e f wf z0) {zB z : Fin (2 * r + k + 1) → ℂ} (hz : Qm e f wf z0 *ᵥ zB = z)
    (hzB : ∀ i : Fin (2 * r + k + 1), i.val < r ∨ r + k < i.val → zB i = 0) (hz0 : ∃ t : ℂ, z0 = t • z)
    {s : Formalism.REAL.UJ ε} (hs : s ∈ HNset ε e f wf z0 zB) : InS e z (uMat s) := by
  obtain ⟨h, n, rfl, he, -, hzz, hn⟩ := (HNset_iff hF hz hzB hz0 s).1 hs
  rw [uMat_mul]; exact inS_mul he hzz hn
end Formalism.L2.SG.Pf.WFL
