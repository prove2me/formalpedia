-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRO.good_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:40:04.203504+00:00
-- url     : https://prove2.me/submissions/64ac0f5a-1267-4ce9-b706-a87922c65cff

import Definitions.hex_99.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmulRApply
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_9e.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NfRadOrder0OfRadRed
import Theorems.hex_6b.hex_3a.Thm_Formalism_FourierDecayAlt_P_NFRO_mulZ_const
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
theorem _root_.solution (c : ℂ) : Good T a b (fun _ => c) := by
  refine ⟨contDiffOn_const, fun Φ Ψ h => ?_⟩
  have hΨ : Ψ = c • Φ := Subtype.ext (by rw [h, mulZ_const c Φ.2]; rfl)
  have e : (fun ζ => a * dZ (fun _ : ℂ => c) ζ + b * dZb (fun _ : ℂ => c) ζ) = fun _ => (0 : ℂ) := by
    funext ζ
    simp [dZ, dZb]
  rw [hΨ, map_smul, e, mulZ_const c (T Φ).2, mulZ_const 0 Φ.2, zero_smul, add_zero]
  rfl
end Formalism.FourierDecayAlt.P.NFRO
