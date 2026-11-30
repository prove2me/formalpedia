-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.nabs_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:04:37.541136+00:00
-- url     : https://prove2.me/submissions/4ac4f22c-9bff-4c20-b903-3955ad17ddaf

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution (L : LevelData A r) :
    L.nabs * (L.ζ * L.ζb * L.GGi) = L.ζ * L.ζb * L.GGi * L.nabs + L.TT • (L.ζ * L.GGi * L.GGi) := by
  have hz : L.ζb * L.ζ = L.ζ * L.ζb := L.fns_comm _ (by simp) _ (by simp)
  have hone : L.GG * L.GGi * L.GGi = L.GGi := by rw [L.GG_GGi, one_mul]
  calc L.nabs * (L.ζ * L.ζb * L.GGi) = L.nabs * L.ζ * L.ζb * L.GGi := by simp only [mul_assoc]
    _ = L.ζ * (L.nabs * L.ζb) * L.GGi := by rw [L.nabs_ζ]; simp only [mul_assoc]
    _ = L.ζ * (L.ζb * L.nabs - 1) * L.GGi := by rw [L.nabs_ζb]
    _ = L.ζ * L.ζb * (L.nabs * L.GGi) - L.ζ * (L.GG * L.GGi * L.GGi) := by rw [hone]; noncomm_ring
    _ = L.ζ * L.ζb * (L.GGi * L.nabs + L.ζ * L.GGi * L.GGi) - L.ζ * (L.GG * L.GGi * L.GGi) := by
          rw [L.nabs_GGi]
    _ = L.ζ * L.ζb * L.GGi * L.nabs + (L.ζ * (L.ζb * L.ζ) - L.ζ * L.GG) * L.GGi * L.GGi := by noncomm_ring
    _ = L.ζ * L.ζb * L.GGi * L.nabs + L.ζ * algebraMap ℂ A L.TT * L.GGi * L.GGi := by
          rw [hz, L.GG_def]; noncomm_ring
    _ = L.ζ * L.ζb * L.GGi * L.nabs + L.TT • (L.ζ * L.GGi * L.GGi) := by
          rw [← Algebra.commutes, ← Algebra.smul_def, smul_mul_assoc, smul_mul_assoc]
end Formalism.FourierDecayAlt.P.TLA.M2
