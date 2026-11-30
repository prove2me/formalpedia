-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CanonicalFiltration_defect_sup_inf_4c8adb470736
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:18:51.538434+00:00
-- url     : https://prove2.me/submissions/318cbd50-019b-4745-978e-ece96f0bedf1

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
import Theorems.hex_8a.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_sup_add_rank_inf_8b63ce31379a
import Theorems.hex_da.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_normDegree_sup_inf_3bcc7279bdfa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)
namespace GroundTheory.Heights₂.Heights.CanonicalFiltration
theorem _root_.solution (hsub : DegreeSupInf.Statement) (s : ℝ) (A B : Submodule (𝓞 K) E.carrier) :
    (E.normDegree A - s * E.rank A) + (E.normDegree B - s * E.rank B) ≤
      (E.normDegree (A ⊔ B) - s * E.rank (A ⊔ B)) + (E.normDegree (A ⊓ B) - s * E.rank (A ⊓ B)) := by
  have h1 := normDegree_sup_inf E hsub A B
  have hr : ((E.rank (A ⊔ B) : ℕ) : ℝ) + E.rank (A ⊓ B) = E.rank A + E.rank B := by
    exact_mod_cast rank_sup_add_rank_inf E A B
  have h2 : s * (E.rank (A ⊔ B) : ℝ) + s * E.rank (A ⊓ B) = s * E.rank A + s * E.rank B := by
    rw [← mul_add, ← mul_add, hr]
  linarith
end GroundTheory.Heights₂.Heights.CanonicalFiltration
