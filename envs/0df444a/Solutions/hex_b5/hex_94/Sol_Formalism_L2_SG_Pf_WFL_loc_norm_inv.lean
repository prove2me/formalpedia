-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.loc_norm_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:20:22.190139+00:00
-- url     : https://prove2.me/submissions/f5551e26-6706-4f24-87d8-7fa1deabcc0f

import Mathlib
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
import Definitions.hex_99.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLUnit
import Theorems.hex_6c.hex_c7.Thm_Formalism_L2_SG_Pf_WFL_piB_norm
import Theorems.hex_aa.hex_8c.Thm_Formalism_L2_SG_Pf_WFL_psiR_norm
import Theorems.hex_fa.hex_48.Thm_Formalism_L2_SG_Pf_psiR_norm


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
  {wf : Fin k → Fin (2 * r + k + 1) → ℂ}
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution {T : ℝ} (hT : 0 < T) {z : Fin (2 * r + k + 1) → ℂ} (hF : IsFrameJ ε e f wf (z0v T z))
    {gg : ℕ} {u : Fin k → ℝ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {πl : Matrix (Fin k) (Fin k) ℂ → (V →L[ℂ] V)} (hπ : IsHCTypeU k u πl) {W : Formalism.REAL.UJ ε → V}
    (hW : ∀ s x : Formalism.REAL.UJ ε, ∀ h ∈ UWset k r (zBv k r T), ∀ m ∈ Nset k r,
      Qi ε e f wf (z0v T z) * uMat s * Qm e f wf (z0v T z) = h * m →
      W (s * x) = psiR ε gg e f z (uMat s) • piB ε e f wf (z0v T z) πl h (W x))
    {s : Formalism.REAL.UJ ε} (hs : s ∈ HNset ε e f wf (z0v T z) (zBv k r T)) (y : Formalism.REAL.UJ ε) :
    ‖W (s * y)‖ = ‖W y‖ := by
  unfold HNset at hs
  obtain ⟨h, hh, m, hm, hhm⟩ := hs
  rw [hW s y h hh m hm hhm, norm_smul, psiR_norm, one_mul]
  exact piB_norm hF hT hπ hh (W y)
end Formalism.L2.SG.Pf.WFL
