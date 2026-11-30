-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.end_ext_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:42:43.99841+00:00
-- url     : https://prove2.me/submissions/5a9694f0-3444-446a-abe1-366689a05bcd

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.Qx5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution {A B : Module.End ℂ (RadSp k r z z' π π')}
    (h : ∀ (Φ : RadSp k r z z' π π') (x : (Fin r → ℂ) × Mx k r), x ∈ DomR k r z z' →
      (A Φ : Fn k r (Wq →L[ℂ] Wp)) x.1 x.2 = (B Φ : Fn k r (Wq →L[ℂ] Wp)) x.1 x.2) : A = B := by
  refine LinearMap.ext fun Φ => Subtype.ext (funext fun c => funext fun g => ?_)
  by_cases hx : (c, g) ∈ DomR k r z z'
  · exact h Φ (c, g) hx
  · rw [(A Φ).2.1 (c, g) hx, (B Φ).2.1 (c, g) hx]
end Formalism.FourierDecayAlt.P.NFx4
