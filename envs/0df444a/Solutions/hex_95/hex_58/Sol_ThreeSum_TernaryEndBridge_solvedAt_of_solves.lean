-- Prove2me | solution 1 for ThreeSum.TernaryEndBridge.solvedAt_of_solves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:05:46.339242+00:00
-- url     : https://prove2.me/submissions/e5de805b-8ea8-4ff3-9eea-11f3914ea91d

import Definitions.hex_4d.hex_d0.Def_Submission_ThreeSumApsp_RunningTimes_Sec3_Theorem22_ThreeSumLayout
import Definitions.hex_22.hex_a0.Def_Submission_ThreeSumApsp_RunningTimes_FromClaims_Bounds
import Definitions.hex_6e.hex_c4.Def_Submission_ThreeSumApsp_Statements_Exponents
import Definitions.hex_5d.hex_51.Def_Submission_ThreeSum_TernaryEndBridge
import Theorems.hex_5e.hex_35.Thm_ThreeSum_TernaryEndBridge_realized_of_solves
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Definitions.hex_6d.hex_0b.Def_WeightedCache3SUM_Alias_b08943e3ece6cc44
import Theorems.hex_e2.hex_bb.Thm_ThreeSumApsp_Spec_length_affL
import Theorems.hex_3f.hex_9b.Thm_ThreeSumApsp_Spec_length_subMat
import Theorems.hex_f8.hex_06.Thm_ThreeSumApsp_WordRam_effects_cons
import Theorems.hex_41.hex_fd.Thm_ThreeSumApsp_WordRam_effects_nil
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSumApsp.Spec.length_affL
attribute [local simp] ThreeSumApsp.Spec.length_subMat
attribute [local simp] ThreeSumApsp.WordRam.effects_cons
attribute [local simp] ThreeSumApsp.WordRam.effects_nil



set_option autoImplicit false
open ThreeSum ThreeSum.TernaryEndBridge
open Light
noncomputable section
namespace ThreeSum.TernaryEndBridge
theorem _root_.solution {κ : ℕ} {P : Program} {p : ℕ}
    {T : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need} {a : ℝ}
    (hs : Solves s3Task P p T need) (hp : PolyNeed need)
    (ht : ∀ᶠ n : ℕ in Filter.atTop,
      timeUpTo T n ((n : ℝ) ^ (κ : ℝ)) ≤ (n : ℝ) ^ a) :
    ThreeSumApsp.WordRam.SolvedInTimeAt EndStatement.ThreeSum κ a 0 := by
  apply ThreeSumApsp.FromClaims.solvedAt_of_realized
    (timeUpTo T) κ (realized_of_solves hs hp) (C := 1)
  simpa only [pow_zero, mul_one, one_mul] using ht
end ThreeSum.TernaryEndBridge
