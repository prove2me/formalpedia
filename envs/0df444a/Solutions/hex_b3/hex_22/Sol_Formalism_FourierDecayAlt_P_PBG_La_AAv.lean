-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.La_AAv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:36:05.135556+00:00
-- url     : https://prove2.me/submissions/31f21439-a67a-45f6-bd6e-def27e431fbd

import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_94.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstExpansionIdentity
import Definitions.hex_c2.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondExpansionIdentity
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseIndexConstantInjective
import Theorems.hex_23.hex_d1.Thm_Formalism_FourierDecayAlt_P_PBG_AAvop_loc
import Theorems.hex_dd.hex_a5.Thm_Formalism_FourierDecayAlt_P_PBG_lowering_operator_level_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Q.Mx k r)}
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (hD : IsOpen D) (K : Q.Mx k r → E) (hK : Q.SmoothLev k r 0 D K) (x₁ : Q.Mx k r)
    (hx₁ : x₁ ∈ Q.Glev k r 0 ∩ D) (m : ℕ) (hm : m ≤ r) (ell : ℂ) :
    La hD K hK x₁ (C3.AAv k r (E0 hD) (y0 x₁) m hm ell) = C3.AAvop k r m hm ell K x₁ := by
  show (((C3.AAv k r (E0 hD) (y0 x₁) m hm ell) (vK hD K hK)) : Q.Mx k r → E) x₁ = _
  rw [← lowering_operator_level_zero hD m hm ell (vK hD K hK) x₁ hx₁]
  exact AAvop_loc hD m hm ell _ K (fun x hx => cut_of_mem K hx) x₁ hx₁
end Formalism.FourierDecayAlt.P.PBG
