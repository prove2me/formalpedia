-- Prove2me | solution 1 for PI.AmpOrbQuot.theta_norm_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:35:10.73339+00:00
-- url     : https://prove2.me/submissions/5ddaa78c-be63-4ce6-b7d4-153f3a2991c5

import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
import Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet
import Theorems.hex_85.hex_b1.Thm_PI_AmpOrbQuot_theta_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology Set
open scoped ENNReal
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
variable (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (μR : Measure (Mt k r)) (K : ℕ → Set (Mt k r))
variable {g μR K}
namespace PI.AmpOrbQuot
theorem _root_.solution (hg : g ∈ UH (Hpk k r)) (hμ : IsHaarOn (RStab k r g) μR) (hK : ∀ m, IsClosed (K m))
    {m : ℕ} {y : PairSp k r} (hm : y ∈ Eset g μR K m) :
    ∫⁻ a, theta g μR K (stabAct g (Matrix.of a)⁻¹ y) ∂μR =
      ∫⁻ a, (K m).indicator 1 (nInv g a y) * (Phi g μR K m y)⁻¹ ∂μR := by
  have hae : ∀ᵐ a ∂μR, Matrix.of a ∈ RStab k r g := ae_iff.mpr hμ.2.2.1
  apply lintegral_congr_ae
  filter_upwards [hae] with a ha
  exact theta_at hg hμ hK hm ha
end PI.AmpOrbQuot
