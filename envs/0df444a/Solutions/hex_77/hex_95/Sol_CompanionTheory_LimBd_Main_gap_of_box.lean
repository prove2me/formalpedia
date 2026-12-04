-- Prove2me | solution 1 for CompanionTheory.LimBd.Main.gap_of_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:06:48.155483+00:00
-- url     : https://prove2.me/submissions/34110e34-88bf-43f4-b470-23334255c9da

import Definitions.hex_0a.hex_93.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_ZuckDualTOfZuckDual
import Definitions.hex_69.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPf
import Definitions.hex_5c.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPfKFin
import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_03.hex_49.Thm_Formalism_FourierDecayAlt_P_A6x9_hb2
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.LimBd CompanionTheory.LimBd.Main
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP PI.UpqRep Matrix
open scoped InnerProductSpace
namespace CompanionTheory.LimBd.Main
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {lam μ : Fin n → ℝ} {c h h₀ : ℝ} (hμ : μ ∈ Box lam c)
    (hg : PI.ZuckTensor.GapAtLeast ε lam h) (hh : h₀ + 2 * c ≤ h) : PI.ZuckTensor.GapAtLeast ε μ h₀ := by
  intro a b hab
  have h1 := hg a b hab
  obtain ⟨ha1, ha2⟩ := abs_le.mp (hμ a)
  obtain ⟨hb1, hb2⟩ := abs_le.mp (hμ b)
  rcases abs_cases (lam a - lam b) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases (μ a - μ b) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith
end CompanionTheory.LimBd.Main
