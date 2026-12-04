-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TBBx5.mn_pick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:05:53.113931+00:00
-- url     : https://prove2.me/submissions/bbaf4cd0-f11e-49a0-8315-8c1f3f49b87a

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_81.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftDegreeLemmas
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal ComplexOrder
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.TBBx5
theorem _root_.solution (Λ x L E₁ E₂ : ℝ) (K : ℕ) (hx : 0 ≤ x) (h₁ : L ≤ E₁)
    (h₂ : 0 < x → x ^ K * L ≤ Λ ^ K * E₂) :
    L ≤ TBB.mn Λ K x * E₁ ∨ L ≤ TBB.mn Λ K x * E₂ := by
  unfold TBB.mn
  by_cases hx0 : x = 0
  · left
    rw [if_pos hx0, one_mul]
    exact h₁
  · rw [if_neg hx0]
    have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    by_cases hm : 1 ≤ (Λ / x) ^ K
    · left
      rw [min_eq_left hm, one_mul]
      exact h₁
    · right
      push_neg at hm
      rw [min_eq_right hm.le]
      have h2 := h₂ hxpos
      have hxK : 0 < x ^ K := pow_pos hxpos K
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hxK]
      linarith [h2]
end Formalism.FourierDecayAlt.P.TBBx5
