-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.GermRateSplit.isCompact_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:50:08.63787+00:00
-- url     : https://prove2.me/submissions/8617e5f3-4916-4763-9021-f7086495ceda

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_b8.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactRoots
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRateSplit
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Formalism.FourierDecayAlt.P.GermRateSplit
theorem _root_.solution (n : ℕ) (hn : 0 < n) (K : Set ℂ) (hK : IsCompact K) :
    IsCompact {z : ℂ | z ^ n ∈ K} := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage (continuous_pow n)) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨max 1 R, fun z hz => ?_⟩
  have h1 : ‖z ^ n‖ ≤ R := hR _ hz
  rw [norm_pow] at h1
  by_cases hz1 : ‖z‖ ≤ 1
  · exact le_trans hz1 (le_max_left _ _)
  · push Not at hz1
    have : ‖z‖ ≤ ‖z‖ ^ n := by
      calc ‖z‖ = ‖z‖ ^ 1 := (pow_one _).symm
        _ ≤ ‖z‖ ^ n := pow_le_pow_right₀ hz1.le hn
    exact le_trans (le_trans this h1) (le_max_right _ _)
end Formalism.FourierDecayAlt.P.GermRateSplit
