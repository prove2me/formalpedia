-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TBBx4.normAt_fpm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:15:22.709221+00:00
-- url     : https://prove2.me/submissions/d61c1866-5700-4e31-95d5-fda7444a1ba4

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_45.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TriangleInequalityAtPlace
import Definitions.hex_ad.hex_b6.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorSumCounterexample
import Definitions.hex_04.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularityAtPlaceOfSubadditive
import Theorems.hex_64.hex_7f.Thm_Formalism_FourierDecayAlt_P_TBBx4_vec_Gpow
import Theorems.hex_47.hex_6e.Thm_Formalism_FourierDecayAlt_P_TBBx4_normAt_of_pts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx4
open MeasureTheory Filter Topology Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB
open scoped ENNReal ComplexConjugate
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
namespace Formalism.FourierDecayAlt.P.TBBx4
theorem _root_.solution (p : KB.Pl P Wp Wq) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp))
    (Ap Am : B.Mat P.k P.r → (Wq →L[ℂ] Wq)) (ApPt AmPt : C.LPt → (Wq →L[ℂ] Wq)) (b : ℝ) (n₀ p₀ : ℕ)
    (hAp : ∀ γ, D.IsLocPt γ (P.r + 1) → 0 < Gp p γ →
      p.V (fun g => (f g).comp (Ap g)) γ = (p.V f γ).comp (ApPt γ))
    (hAm : ∀ γ, D.IsLocPt γ (P.r + 1) → 0 < Gp p γ →
      p.V (fun g => (f g).comp (Am g)) γ = (p.V f γ).comp (AmPt γ))
    (hlow : ∀ γ, D.IsLocPt γ (P.r + 1) → 0 < Gp p γ → ∀ v : Wq,
      ‖v‖ ^ 2 ≤ (3 * b) ^ (2 * n₀) * (Tq p / Gp p γ) ^ n₀ *
        (‖(ContinuousLinearMap.adjoint (ApPt γ)) v‖ ^ 2 + ‖(ContinuousLinearMap.adjoint (AmPt γ)) v‖ ^ 2))
    (hnp : ∀ γ, D.IsLocPt γ (P.r + 1) → 0 < Gp p γ → ‖ApPt γ‖ ^ 2 ≤ (Gp p γ / Tq p) ^ n₀)
    (hnm : ∀ γ, D.IsLocPt γ (P.r + 1) → 0 < Gp p γ → ‖AmPt γ‖ ^ 2 ≤ (Gp p γ / Tq p) ^ n₀) :
    NormAt p f (fpm p f Ap p₀) (fpm p f Am p₀) b n₀ p₀ := by
  exact normAt_of_pts p f _ _ ApPt AmPt b n₀ p₀
    (fun γ hγ hG => (vec_Gpow p (fun g => (f g).comp (Ap g)) p₀ hγ hG).trans (by rw [hAp γ hγ hG]))
    (fun γ hγ hG => (vec_Gpow p (fun g => (f g).comp (Am g)) p₀ hγ hG).trans (by rw [hAm γ hγ hG]))
    hlow hnp hnm
end Formalism.FourierDecayAlt.P.TBBx4
