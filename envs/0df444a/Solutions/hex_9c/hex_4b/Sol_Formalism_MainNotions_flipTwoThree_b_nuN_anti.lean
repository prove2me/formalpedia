-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_nuN_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:33:34.333657+00:00
-- url     : https://prove2.me/submissions/a918a86b-5100-47fc-b402-581eb2cb905c

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_e0.hex_de.Thm_Formalism_MainNotions_flipTwoThree_b_lam_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) {j : ℕ} (hj : j < D.R.m) : Antitone (nuN D u τ j) := by
  intro i i' hii
  unfold nuN
  apply Int.toNat_le_toNat
  apply Int.floor_mono
  unfold nuLift
  have h := ((D.fm u).lam j τ).anti hii
  have h1 := b_lam_eq D u j hj.le τ i
  have h2 := b_lam_eq D u j hj.le τ i'
  have h3 : ((((D.fm u).lam j τ).w i' : ℤ) : ℚ) ≤ (((D.fm u).lam j τ).w i : ℤ) := by exact_mod_cast h
  rw [h1, h2] at h3
  linarith
end Formalism.MainNotions.flipTwoThree
