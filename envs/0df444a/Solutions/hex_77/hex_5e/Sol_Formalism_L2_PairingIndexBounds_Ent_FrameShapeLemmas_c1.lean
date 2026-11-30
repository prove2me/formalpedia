-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.FrameShapeLemmas.c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:33:11.305454+00:00
-- url     : https://prove2.me/submissions/f5b811b6-766a-4ef3-98f5-e55d8395be6f

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_8a.hex_0d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_XShape
import Theorems.hex_36.hex_fb.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameShapeLemmas_shape_even
import Theorems.hex_82.hex_2b.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameShapeLemmas_shape_odd
import Theorems.hex_31.hex_51.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameShapeLemmas_hlamS
import Theorems.hex_18.hex_a8.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameShapeLemmas_not_even_of_odd
import Theorems.hex_e6.hex_df.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameShapeLemmas_even_of_not_odd
import Theorems.hex_fe.hex_65.Thm_Formalism_L2_G_Pend_nuv_low
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_G_Pend_nuv_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.FrameShapeLemmas
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.L2.PairingIndexBounds.Ent.FrameShapeLemmas
theorem _root_.solution (j : ℕ) (b : BX X) : nuM X j b = nuS X j b := by
  funext t
  unfold nuS muX cX eX
  cases j with
  | zero =>
    show nuOf (lamAt (X.G.P.lam0 b.1) b.2) (Fin.cast (rankJ X 0).symm t) = _
    unfold lamAt
    split_ifs with h1 h2 h2
    · exact absurd h1 (not_even_of_odd h2)
    · exact shape_even _ _ (rankJ X 0) _ (X.G.P.dom b.1 b.2) (X.nuv b.1 1 b.2) _ (fun i => nuv_low X 0 b.1 b.2 i.val i.isLt)
        (nuv_nonneg X b.1 0 b.2) t
    · exact shape_odd _ _ (rankJ X 0) _ (X.G.P.dom b.1 b.2) (X.nuv b.1 1 b.2) _ (fun i => nuv_low X 0 b.1 b.2 i.val i.isLt)
        (nuv_nonneg X b.1 0 b.2) t
    · exact absurd (even_of_not_odd h2) h1
  | succ j =>
    show nuOf (lamAt ((X.Fl.Pj (j + 1)).lam0 b.1) b.2) (Fin.cast (rankJ X (j + 1)).symm t) = _
    unfold lamAt
    split_ifs with h1 h2 h2
    · exact absurd h1 (not_even_of_odd h2)
    · exact shape_even _ _ (rankJ X (j + 1)) _ (X.Fl.domJ (j + 1) b.1 b.2) (X.nuv b.1 (j + 1 + 1) b.2) _
        (hlamS X j b.1 b.2 (j + 1) (by omega)) (nuv_nonneg X b.1 (j + 1) b.2) t
    · exact shape_odd _ _ (rankJ X (j + 1)) _ (X.Fl.domJ (j + 1) b.1 b.2) (X.nuv b.1 (j + 1 + 1) b.2) _
        (hlamS X j b.1 b.2 (j + 1) (by omega)) (nuv_nonneg X b.1 (j + 1) b.2) t
    · exact absurd (even_of_not_odd h2) h1
end Formalism.L2.PairingIndexBounds.Ent.FrameShapeLemmas
