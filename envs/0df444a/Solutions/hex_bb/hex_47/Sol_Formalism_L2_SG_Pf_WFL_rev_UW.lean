-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.rev_UW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:21:44.669545+00:00
-- url     : https://prove2.me/submissions/f14bbca9-261a-4143-921a-68bfbac27931

import Mathlib
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Theorems.hex_8b.hex_ff.Thm_Formalism_L2_SG_Pf_WFL_Qi_e
import Theorems.hex_74.hex_ab.Thm_Formalism_L2_SG_Pf_WFL_Qi_f
import Theorems.hex_f5.hex_58.Thm_Formalism_L2_SG_Pf_WFL_Qi_mul_Qm
import Theorems.hex_55.hex_f0.Thm_Formalism_L2_SG_Pf_WFL_Qm_mulVec_bvec
import Theorems.hex_13.hex_5a.Thm_Formalism_L2_SG_Pf_WFL_colQ_eI
import Theorems.hex_45.hex_22.Thm_Formalism_L2_SG_Pf_WFL_colQ_esI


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
    {h : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hh : h ∈ UWset k r zB) :
    (∀ a, (Qm e f wf z0 * h * Qi ε e f wf z0) *ᵥ e a = e a) ∧
    (∀ a, (Qm e f wf z0 * h * Qi ε e f wf z0) *ᵥ f a = f a) ∧
    (Qm e f wf z0 * h * Qi ε e f wf z0) *ᵥ z = z := by
  obtain ⟨-, hfix, hzB⟩ := hh
  have hQz : Qi ε e f wf z0 *ᵥ z = zB := by rw [← hz, Matrix.mulVec_mulVec, Qi_mul_Qm hF, Matrix.one_mulVec]
  refine ⟨fun a => ?_, fun a => ?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Qi_e hF, (hfix a).1, Qm_mulVec_bvec, colQ_eI]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Qi_f hF, (hfix a).2, Qm_mulVec_bvec, colQ_esI]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQz, hzB, hz]
end Formalism.L2.SG.Pf.WFL
