-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.xi_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:45:45.544182+00:00
-- url     : https://prove2.me/submissions/22cc80ef-270f-4ffa-ad21-d75f5c5baff7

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
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution {L : LevelData A r} {st : Start A} (h : IsLevelStart L st) {Y : ℂ} (hY : Y ∈ st.inv) {g : A}
    (hg : Commute (st.x Y) g) : Commute (st.xi Y) g := by
  obtain ⟨h1, h2⟩ := h.x_xi Y hY
  show st.xi Y * g = g * st.xi Y
  calc st.xi Y * g = st.xi Y * g * (st.x Y * st.xi Y) := by rw [h1, mul_one]
    _ = st.xi Y * (st.x Y * g) * st.xi Y := by rw [hg.eq]; simp only [mul_assoc]
    _ = st.xi Y * st.x Y * g * st.xi Y := by simp only [mul_assoc]
    _ = g * st.xi Y := by rw [h2, one_mul]
end Formalism.FourierDecayAlt.P.TLA.M2
