-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.jet_tL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:28:36.883162+00:00
-- url     : https://prove2.me/submissions/0f27ba50-5226-4887-b4a7-c60e9da90aa0

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_21.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx4_jet_smul
import Theorems.hex_ee.hex_35.Thm_Formalism_FourierDecayAlt_P_NFx4_jet_neg
import Theorems.hex_4c.hex_a4.Thm_Formalism_FourierDecayAlt_P_NFx4_jet_sum
import Theorems.hex_f5.hex_83.Thm_Formalism_FourierDecayAlt_P_NFx4_jet_ite
import Theorems.hex_ff.hex_ba.Thm_Formalism_FourierDecayAlt_P_NFx4_jet_qminor
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id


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
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
  {U : Set ℂ} (z z' : Fin (2 * r + k + 1) → ℂ)
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (hD : IsOpen D) (hU : IsOpen U) (hDU : ∀ g ∈ D, zetaL k r z z' i g ∈ U)
    {h : Mx k r → E} (hh : SmoothLev k r i D h) {g : Mx k r} (hg : g ∈ Glev k r i ∩ D) (Y : ℂ) (p q : Fin 2) :
    JetT U (zetaL k r z z' i g) (fun f => tL k r z z' i Y p q (fun y => f (zetaL k r z z' i y) • h y) g) := by
  have jq := fun {t : ℕ} (a b : Fin t → Fin (mdim k r i)) (u : ℂ) => jet_qminor z z' hD hU hDU hh hg a b u
  fin_cases p <;> fin_cases q
  · exact jq id id _
  · exact jet_neg (jet_sum _ fun i' _ => jet_sum _ fun j' _ => jet_smul (jq _ _ _) _)
  · exact jet_neg (jet_sum _ fun i' _ => jet_sum _ fun j' _ => jet_smul (jq _ _ _) _)
  · exact jet_neg (jet_sum _ fun i₁ _ => jet_sum _ fun i₂ _ => jet_sum _ fun j₁ _ => jet_sum _ fun j₂ _ =>
      jet_ite (jet_smul (jq _ _ _) _) _)
end Formalism.FourierDecayAlt.P.NFx4
