-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.star_fns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:06:05.183915+00:00
-- url     : https://prove2.me/submissions/9a1ec61f-678a-478f-a73f-562d3dd5d305

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
theorem _root_.solution (L : LevelData A r) (hL : IsStarLevel L) :
    star L.ζ = L.ζb ∧ star L.ζb = L.ζ ∧ star L.ζi = L.ζbi ∧ star L.ζbi = L.ζi ∧ star L.GG = L.GG ∧
      star L.GGi = L.GGi := by
  unfold IsStarLevel at hL
  obtain ⟨h1, -, h3⟩ := hL
  have h2 : star L.ζb = L.ζ := by rw [← h1, star_star]
  have h4 : star L.ζi = L.ζbi := by
    calc star L.ζi = star L.ζi * (L.ζb * L.ζbi) := by rw [L.ζb_ζbi, mul_one]
      _ = star (L.ζ * L.ζi) * L.ζbi := by rw [star_mul, h1, mul_assoc]
      _ = L.ζbi := by rw [L.ζ_ζi, star_one, one_mul]
  have h5 : star L.ζbi = L.ζi := by rw [← h4, star_star]
  have h6 : star L.GG = L.GG := by
    rw [L.GG_def, star_sub, star_mul, h1, h2, ← algebraMap_star_comm, h3]
  have h7 : star L.GGi = L.GGi := by
    calc star L.GGi = star L.GGi * (L.GG * L.GGi) := by rw [L.GG_GGi, mul_one]
      _ = star (L.GG * L.GGi) * L.GGi := by rw [star_mul, h6, mul_assoc]
      _ = L.GGi := by rw [L.GG_GGi, star_one, one_mul]
  exact ⟨h1, h2, h4, h5, h6, h7⟩
end Formalism.FourierDecayAlt.P.TLA.M2
