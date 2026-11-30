-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRO.zeta_muZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:26:33.565493+00:00
-- url     : https://prove2.me/submissions/deea88aa-087f-4434-a3cd-dd46ce318f1d

import Definitions.hex_99.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmulRApply
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_9e.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NfRadOrder0OfRadRed
import Theorems.hex_51.hex_68.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_emb_mulVec_jV
import Theorems.hex_90.hex_af.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_jV
import Theorems.hex_77.hex_43.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_jV_wbPart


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
namespace Formalism.FourierDecayAlt.P.NFRO
theorem _root_.solution (hB : RadBase k r z z' μsec π π') {ζ : ℂ} (hζ : Tz k r z * Tz k r z' < Complex.normSq ζ) :
    zetaL k r z z' (Fin.last r) (muZ k r μsec ζ) = ζ := by
  have hz : inWb k r z := hB.2.1
  have hz' : inWb k r z' := hB.2.2.1
  have hS := (hB.2.2.2.2.2.1.2 ζ hζ).2
  have e1 : fvec k r z (Fin.last r) = z := by simp [fvec]
  have e2 : fvec k r z' (Fin.last r) = z' := by simp [fvec]
  unfold zetaL muZ
  rw [e1, e2, ← TwoByOneBlock.jV_wbPart hz, ← TwoByOneBlock.jV_wbPart hz', TwoByOneBlock.emb_mulVec_jV, TwoByOneBlock.herm_jV]
  exact hS
end Formalism.FourierDecayAlt.P.NFRO
