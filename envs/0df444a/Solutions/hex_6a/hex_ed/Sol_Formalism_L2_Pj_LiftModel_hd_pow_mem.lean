-- Prove2me | solution 1 for Formalism.L2.Pj.LiftModel.hd_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:42:49.248266+00:00
-- url     : https://prove2.me/submissions/27a7f7a2-5b73-4fe7-8465-2ee46d5cf6e8

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec
import Theorems.hex_9f.hex_58.Thm_Formalism_L2_Pj_LiftModel_low_zero_left
import Theorems.hex_c0.hex_f2.Thm_Formalism_L2_Pj_LiftModel_low_add
import Theorems.hex_48.hex_e0.Thm_Formalism_L2_Pj_LiftModel_low_mul
import Theorems.hex_5c.hex_67.Thm_Formalism_L2_Pj_LiftModel_low_one
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la} {hs : ∀ ζ, SecPt ζ (y ζ)} {g0 : B.Cusp j wF} {T : ℕ}
open Formalism.L2.Pj.LiftModel
variable (M : LiftModel G la y hs g0 T)
namespace Formalism.L2.Pj.LiftModel
theorem _root_.solution (n : ℕ) {z : M.Λ} (hz : z ∈ M.I ^ n) : M.Low n z := by
  induction n generalizing z with
  | zero => exact M.low_zero_left z
  | succ n ih =>
    rw [pow_succ] at hz
    exact Submodule.mul_induction_on hz (fun a ha b hb => M.low_mul (ih ha) (M.low_one hb))
      (fun x y hx hy => M.low_add hx hy)
end Formalism.L2.Pj.LiftModel
