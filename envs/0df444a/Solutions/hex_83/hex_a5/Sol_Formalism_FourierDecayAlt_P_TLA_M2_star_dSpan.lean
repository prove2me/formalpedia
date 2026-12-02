-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.star_dSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:35:57.242059+00:00
-- url     : https://prove2.me/submissions/80cfcf26-8c40-4151-8697-7425909d1529

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_b2.hex_63.Thm_Formalism_FourierDecayAlt_P_TLA_M2_kMat_smul
import Theorems.hex_37.hex_f4.Thm_Formalism_FourierDecayAlt_P_TLA_M2_kMat_star
import Theorems.hex_fe.hex_99.Thm_Formalism_FourierDecayAlt_P_TLA_M2_io_comm_kMat
import Theorems.hex_02.hex_9e.Thm_Formalism_FourierDecayAlt_P_TLA_M2_swap3
import Theorems.hex_4b.hex_56.Thm_Formalism_FourierDecayAlt_P_TLA_M2_dSpan_le
import Theorems.hex_34.hex_ba.Thm_Formalism_FourierDecayAlt_P_TLA_M2_g1
import Theorems.hex_94.hex_99.Thm_Formalism_FourierDecayAlt_P_TLA_M2_g2
import Theorems.hex_45.hex_38.Thm_Formalism_FourierDecayAlt_P_TLA_M2_g3
import Theorems.hex_33.hex_f3.Thm_Formalism_FourierDecayAlt_P_TLA_M2_star_kapL
import Theorems.hex_3a.hex_66.Thm_Formalism_FourierDecayAlt_P_TLA_M2_star_tz
import Theorems.hex_d4.hex_c3.Thm_Formalism_FourierDecayAlt_P_TLA_M2_cz_phi
import Theorems.hex_9f.hex_f0.Thm_Formalism_FourierDecayAlt_P_TLA_M2_cz_tau
import Theorems.hex_2d.hex_54.Thm_Formalism_FourierDecayAlt_P_TLA_M2_comm_phi_tau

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
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {S : Type} [Fintype S]
  [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution {L : LevelData A r} {st : Start A} (hL : IsStarLevel L) (h : IsLevelStart L st)
    {X0 M : SlopeTestRemainingChoices S A} (hM : M ∈ dSpan st X0 (kapL L) (tz L)) :
    star M ∈ dSpan st (star X0) (io (L.ζ * L.ζbi * L.GGi)) (io (L.TT • L.ζi)) := by
  refine dSpan_le (T := dSpan st (star X0) (io (L.ζ * L.ζbi * L.GGi)) (io (L.TT • L.ζi))) star
    (fun a b => star_add a b) (fun z a => ⟨star z, star_smul z a⟩) ?_ ?_ ?_ hM
  · intro α β γ hα hβ hγ
    have e : star (α * (X0 * β - β * X0) * γ) =
        ((-1 : ℂ) • star γ) * (star X0 * star β - star β * star X0) * star α := by
      simp only [star_mul, star_sub, neg_one_smul]
      noncomm_ring
    rw [e]
    exact g1 (kMat_smul (-1) (kMat_star h hγ)) (kMat_star h hβ) (kMat_star h hα)
  · intro γ hγ
    have hc : Commute (io (L.ζ * L.ζbi * L.GGi) : SlopeTestRemainingChoices S A) (star γ) := io_comm_kMat (kMat_star h hγ) (cz_phi h)
    rw [star_mul, star_kapL L hL, ← hc.eq]
    exact g2 (kMat_star h hγ)
  · intro γ hγ
    have hc : Commute (io (L.ζ * L.ζbi * L.GGi) : SlopeTestRemainingChoices S A) (star γ) := io_comm_kMat (kMat_star h hγ) (cz_phi h)
    have hd : Commute (io (L.TT • L.ζi) : SlopeTestRemainingChoices S A) (star γ) := io_comm_kMat (kMat_star h hγ) (cz_tau h)
    rw [star_mul, star_mul, star_kapL L hL, star_tz L hL, swap3 hc hd (comm_phi_tau L)]
    exact g3 (kMat_star h hγ)
end Formalism.FourierDecayAlt.P.TLA.M2
