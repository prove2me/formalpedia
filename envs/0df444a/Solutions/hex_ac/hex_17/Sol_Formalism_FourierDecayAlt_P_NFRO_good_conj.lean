-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRO.good_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:52:25.809693+00:00
-- url     : https://prove2.me/submissions/5f54a282-abd2-4def-ab2d-30b5e4ced311

import Definitions.hex_99.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmulRApply
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_9e.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NfRadOrder0OfRadRed
import Theorems.hex_6b.hex_3a.Thm_Formalism_FourierDecayAlt_P_NFRO_mulZ_const
import Theorems.hex_42.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx2_ec
import Theorems.hex_38.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx4_ec
import Theorems.hex_40.hex_b8.Thm_Formalism_FourierDecayAlt_P_NFx4_dZ_dZb_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx4
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
  {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable (T : Module.End ℂ (RadSp k r z z' π π')) (a b : ℂ)
variable {T a b}
namespace Formalism.FourierDecayAlt.P.NFRO
theorem _root_.solution (hb : ∀ Φ Ψ : RadSp k r z z' π π', (Ψ : Fn k r (Wq →L[ℂ] Wp)) = mulZ k r z z' (starRingEnd ℂ) (Φ : Fn k r (Wq →L[ℂ] Wp)) →
        (T Ψ : Fn k r (Wq →L[ℂ] Wp)) = mulZ k r z z' (starRingEnd ℂ) (T Φ : Fn k r (Wq →L[ℂ] Wp)) + b • (Φ : Fn k r (Wq →L[ℂ] Wp))) :
    Good T a b (starRingEnd ℂ) := by
  have ec : (⇑(starRingEnd ℂ) : ℂ → ℂ) = ⇑(Complex.conjCLE : ℂ ≃L[ℝ] ℂ) := by
    funext w
    simp
  refine ⟨by rw [ec]; exact Complex.conjCLE.contDiff.contDiffOn, fun Φ Ψ h => ?_⟩
  rw [hb Φ Ψ h]
  have hd : ∀ ζ, dZ (starRingEnd ℂ) ζ = 0 ∧ dZb (starRingEnd ℂ) ζ = 1 := fun ζ =>
    dZ_dZb_of (fun v => by rw [ec, ContinuousLinearEquiv.fderiv]; simp)
  have e : (fun ζ => a * dZ (starRingEnd ℂ) ζ + b * dZb (starRingEnd ℂ) ζ) = fun _ => b := by
    funext ζ
    simp [(hd ζ).1, (hd ζ).2]
  rw [e, mulZ_const b Φ.2]
end Formalism.FourierDecayAlt.P.NFRO
