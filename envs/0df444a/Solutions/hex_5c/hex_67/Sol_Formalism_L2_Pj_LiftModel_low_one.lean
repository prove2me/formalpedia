-- Prove2me | solution 1 for Formalism.L2.Pj.LiftModel.low_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:10:03.69552+00:00
-- url     : https://prove2.me/submissions/5027d821-d8a7-4d4e-b8f4-24ad2c710fd3

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec
import Theorems.hex_9f.hex_58.Thm_Formalism_L2_Pj_LiftModel_low_zero_left
import Theorems.hex_c0.hex_f2.Thm_Formalism_L2_Pj_LiftModel_low_add
import Theorems.hex_48.hex_e0.Thm_Formalism_L2_Pj_LiftModel_low_mul
import Theorems.hex_68.hex_77.Thm_Formalism_L2_Pj_LiftModel_low_gen
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
theorem _root_.solution {z : M.Λ} (hz : z ∈ M.I) : M.Low 1 z := by
  unfold LiftModel.I at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact M.low_gen i
  | zero => exact fun β => by rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => exact M.low_add hx hy
  | smul a x _ hx =>
    have := M.low_mul (M.low_zero_left a) hx
    rwa [zero_add] at this
end Formalism.L2.Pj.LiftModel
