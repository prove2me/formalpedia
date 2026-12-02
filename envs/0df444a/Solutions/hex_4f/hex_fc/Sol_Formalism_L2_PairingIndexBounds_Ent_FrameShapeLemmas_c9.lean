-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.FrameShapeLemmas.c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:03:25.443903+00:00
-- url     : https://prove2.me/submissions/b64bc6a0-93a4-45bd-b4f7-e393b882b89f

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_8a.hex_0d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_XShape
import Theorems.hex_31.hex_51.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameShapeLemmas_hlamS
import Theorems.hex_e6.hex_df.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameShapeLemmas_even_of_not_odd
import Theorems.hex_4d.hex_75.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameShapeLemmas_nuv_top
import Theorems.hex_f9.hex_96.Thm_Formalism_L2_G_Pend_numE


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
theorem _root_.solution (j : ℕ) (b : BX X) (h : ¬ IsOddPos b.2) :
    (eX X j b : ℤ) = eJ X j b.1 b.2 + X.w b.1 (j + 1) b.2 ∧ eJ X (j + 1) b.1 b.2 = -X.w b.1 (j + 1) b.2 := by
  obtain ⟨h1, h2⟩ := numE X j b.1 b.2 h
  refine ⟨?_, ?_⟩
  · unfold eX
    rw [Int.toNat_of_nonneg h1, h2]
  · have h3 := hlamS X j b.1 b.2 j le_rfl (Fin.last _)
    have h4 : X.nuv b.1 (j + 1) b.2 ((Fin.last (X.G.P.m + (j + 1) * (X.Fl.t + 1))).val + 1) = 0 := by
      have := nuv_top X j b.1 b.2
      rw [Fin.val_last]
      have e : X.G.P.m + (j + 1) * (X.Fl.t + 1) + 1 = NN X.G.P.m X.t (j + 1) := by
        show _ = X.G.P.m + 1 + (j + 1) * (X.Fl.t + 1)
        omega
      rw [e]; exact this
    rw [h4] at h3
    have h5 : eJ X (j + 1) b.1 b.2 =
        liftWt X.Fl.t X.G.P.m (X.G.P.lam0 b.1 b.2) (fun i => X.Fl.w b.1 i b.2) (j + 1) (Fin.last _) := by
      show lamAt _ b.2 _ = _
      unfold lamAt
      rw [if_pos (even_of_not_odd h)]
      rfl
    rw [h5]
    have h6 : X.w b.1 (j + 1) b.2 = X.Fl.w b.1 (j + 1) b.2 := rfl
    linarith
end Formalism.L2.PairingIndexBounds.Ent.FrameShapeLemmas
