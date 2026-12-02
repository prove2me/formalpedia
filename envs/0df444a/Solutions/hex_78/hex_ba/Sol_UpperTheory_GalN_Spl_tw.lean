-- Prove2me | solution 1 for UpperTheory.GalN.Spl.tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:39:24.107996+00:00
-- url     : https://prove2.me/submissions/f74185f2-de85-4783-9bed-66c374183dd4

import Definitions.hex_32.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_GaloisStatementWeakOfFull
import Definitions.hex_45.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AdmissibleTemperedUnramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At UpperTheory.Lit.Car
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
variable {N A}
namespace UpperTheory.GalN
namespace Spl
theorem _root_.solution {w : PlE H} {c : G H.E N.Om → ℂ} {t : ℕ} {y : A.LP w} (h : Spl N A c t y) (s : ℝ) :
    Spl N A c t (A.lpTw y s) := by
  obtain ⟨a, b, e, d, m, k⟩ := h
  exact ⟨A.lpTw a s, A.lpTw b s, by rw [e, A.lpTw_sum], by rw [A.lpDim_tw, d], (A.monomial_twist_iff _ _).2 m,
    fun σ hσ => by rw [A.inePol_tw _ _ σ hσ, k σ hσ]⟩
end Spl
end UpperTheory.GalN
