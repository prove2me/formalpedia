-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.Grat_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:07:22.802321+00:00
-- url     : https://prove2.me/submissions/cd685790-9caa-4382-ad02-cd431ac923bd

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_80.hex_66.Thm_Formalism_MainNotions_BesselShellMomentBounds_alf_pos
import Theorems.hex_c7.hex_1d.Thm_Formalism_MainNotions_BesselShellMomentBounds_GPoint_loc
import Theorems.hex_ca.hex_d1.Thm_Formalism_MainNotions_BesselShellMomentBounds_exists_rep_of_orbSq
import Theorems.hex_cd.hex_42.Thm_Formalism_MainNotions_BesselShellMomentBounds_GPoint_nonneg_of_rep
import Theorems.hex_6c.hex_3e.Thm_Formalism_MainNotions_S_Pv_Frames_GPoint_turnPt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution {Ch Cg dist : ℝ} {T T' : ℕ} {b : ℝ} (X : BData D Ch Cg T T' b dist) (γ : Point D.host.E (D.R.rS + 1))
    (hJ : JSqRot D X γ ≠ 0) (v : D.what₂.Tau) :
    0 ≤ Gpt (T : ℝ) (T' : ℝ) (ptLoc D v γ) ∧
    0 ≤ Complex.normSq (plEmb D v (leadMinorK (ptMat γ) (D.R.rS + 1) le_rfl)) -
        (T : ℝ) * (T' : ℝ) * Complex.normSq (plEmb D v (leadMinorK (ptMat γ) D.R.rS (Nat.le_succ _))) := by
  have h1 : orbSq (X.L v) (X.f v) (turnPt (ptLoc D v γ)) ≠ 0 := Finset.prod_ne_zero_iff.1 hJ v (Finset.mem_univ v)
  obtain ⟨g, hg⟩ := exists_rep_of_orbSq _ _ _ h1
  have h2 := GPoint_nonneg_of_rep _ _ g hg
  rw [GPoint_turnPt] at h2
  rw [(X.hT v).1, (X.hT v).2] at h2
  refine ⟨h2, ?_⟩
  rw [GPoint_loc] at h2
  have hc : 0 < ((∏ i : Fin D.R.rS, alf D i) ^ 2) ^ 2 := by
    have := Finset.prod_pos (s := Finset.univ) (fun (i : Fin D.R.rS) _ => alf_pos D i)
    positivity
  exact nonneg_of_mul_nonneg_right h2 hc
end Formalism.MainNotions.BesselShellMomentBounds
