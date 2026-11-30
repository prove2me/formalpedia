-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrCap.dOp_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:07:00.588137+00:00
-- url     : https://prove2.me/submissions/bc3673f7-97da-4fea-bb71-f44d0a6c74e2

import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Definitions.hex_48.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowKAllPos
import Theorems.hex_de.hex_cd.Thm_Formalism_FourierDecayAlt_P_QrCap_lie_sum
import Theorems.hex_da.hex_a5.Thm_Formalism_FourierDecayAlt_P_LieListProducts_lie_smul
import Theorems.hex_ae.hex_02.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_dOp_zero
import Theorems.hex_01.hex_0f.Thm_Formalism_FourierDecayAlt_P_differential_operator_linear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.QrCap
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (W →L[ℂ] W)}
namespace Formalism.FourierDecayAlt.P.QrCap
theorem _root_.solution (hR : IsRepW k r z π) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (X : ι → Mx k r)
    (hX : ∀ i, InLieW k r z (X i)) : dOp π (∑ i ∈ s, ((c i : ℝ) : ℂ) • X i) = ∑ i ∈ s, c i • dOp π (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SkewHermitianParts.dOp_zero π
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (differential_operator_linear W k r z π hR _ _ (LieBracketMultiplication.lie_smul (hX a) (c a)) (lie_sum s c X hX)).1,
      (differential_operator_linear W k r z π hR _ _ (hX a) (hX a)).2 (c a), ih]
end Formalism.FourierDecayAlt.P.QrCap
