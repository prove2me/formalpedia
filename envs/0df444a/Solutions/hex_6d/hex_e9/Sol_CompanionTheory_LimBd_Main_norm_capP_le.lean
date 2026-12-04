-- Prove2me | solution 1 for CompanionTheory.LimBd.Main.norm_capP_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:06:54.504778+00:00
-- url     : https://prove2.me/submissions/01498ae8-b48f-4f1e-ba1d-866bac90e1eb

import Definitions.hex_0a.hex_93.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_ZuckDualTOfZuckDual
import Definitions.hex_69.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPf
import Definitions.hex_5c.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPfKFin
import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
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
theorem _root_.solution {n : ℕ} {lam μ : Fin n → ℝ} {c : ℝ} (h : μ ∈ Box lam c) (y : ℝ) :
    ‖Formalism.QuantumDeterminants.capP (fun s => (μ s : ℂ)) (y : ℂ)‖ ≤ PStar lam c y := by
  unfold Formalism.QuantumDeterminants.capP PStar
  rw [norm_prod]
  refine Finset.prod_le_prod (fun s _ => norm_nonneg _) fun s _ => ?_
  have e : (y : ℂ) + (μ s : ℂ) = ((y + μ s : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨h1, h2⟩ := abs_le.mp (h s)
  rcases abs_cases (y + μ s) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases (y + lam s) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> linarith
end CompanionTheory.LimBd.Main
