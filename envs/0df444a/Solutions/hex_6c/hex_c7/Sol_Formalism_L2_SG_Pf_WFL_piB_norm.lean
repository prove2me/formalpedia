-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.piB_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:47:32.975418+00:00
-- url     : https://prove2.me/submissions/5743d58f-e037-4812-80d2-60e9d6a8923f

import Mathlib
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
import Definitions.hex_99.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLUnit
import Theorems.hex_0e.hex_56.Thm_Formalism_L2_SG_Pf_WFL_piB_mat_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.L2.SG.SplitPrimeNormLemmas
open scoped InnerProductSpace
set_option linter.unusedSimpArgs false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
variable {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
  {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution (hF : IsFrameJ ε e f wf z0) {T : ℝ} (hT : 0 < T) {u : Fin k → ℝ}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {πl : Matrix (Fin k) (Fin k) ℂ → (V →L[ℂ] V)}
    (hπ : IsHCTypeU k u πl) {h : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hh : h ∈ UWset k r (zBv k r T)) (x : V) : ‖piB ε e f wf z0 πl h x‖ = ‖x‖ := by
  unfold piB
  exact hπ.2.2.1.2.1 _ (piB_mat_unitary hF hT hh) x
end Formalism.L2.SG.Pf.WFL
