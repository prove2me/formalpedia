-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.jet_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:04:38.408992+00:00
-- url     : https://prove2.me/submissions/22074452-1ea8-4f33-bb3b-ded03f3f738d

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_00.hex_fe.Thm_Formalism_FourierDecayAlt_P_NFx4_jet_add
import Theorems.hex_8e.hex_d1.Thm_P2M_Formalism_FourierDecayAlt_P_NFx4_jet_zero__9c31fe4bf055

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {U : Set ℂ}
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ζ0 : ℂ}
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution {κ : Type*} (s : Finset κ) {Λ : κ → (ℂ → ℂ) → E} (h : ∀ j ∈ s, JetT U ζ0 (Λ j)) :
    JetT U ζ0 (fun f => ∑ j ∈ s, Λ j f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (jet_zero' (U := U) (ζ0 := ζ0) (E := E))
  | insert j s hj ih =>
    have := jet_add (h j (by simp)) (ih fun l hl => h l (by simp [hl]))
    simpa only [Finset.sum_insert hj] using this
end Formalism.FourierDecayAlt.P.NFx4
