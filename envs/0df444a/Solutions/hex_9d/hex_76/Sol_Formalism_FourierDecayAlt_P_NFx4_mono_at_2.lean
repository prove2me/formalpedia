-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.mono_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:06:58.395951+00:00
-- url     : https://prove2.me/submissions/81192e13-6321-4614-bccd-c96b516743ec

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_31.hex_95.Thm_Formalism_FourierDecayAlt_P_NFx4_mono_self
import Theorems.hex_56.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_wn_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.Qx5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (ζ0 : ℂ) (j l : ℕ) :
    mono ζ0 j l ζ0 = (if j = 0 ∧ l = 0 then 1 else 0) ∧
      dZ (mono ζ0 j l) ζ0 = (if j = 1 ∧ l = 0 then 1 else 0) ∧
      dZb (mono ζ0 j l) ζ0 = (if j = 0 ∧ l = 1 then 1 else 0) := by
  have h1 := wn_mono ζ0 j l 1 0
  have h2 := wn_mono ζ0 j l 0 1
  simp only [wn, Function.iterate_one, Function.iterate_zero, id_eq] at h1 h2
  refine ⟨mono_self ζ0 j l, ?_, ?_⟩
  · rw [h1]
    by_cases hj : j = 1 ∧ l = 0
    · obtain ⟨rfl, rfl⟩ := hj; simp
    · rw [if_neg (by rintro ⟨⟩; exact hj ⟨rfl, rfl⟩), if_neg hj]
  · rw [h2]
    by_cases hj : j = 0 ∧ l = 1
    · obtain ⟨rfl, rfl⟩ := hj; simp
    · rw [if_neg (by rintro ⟨⟩; exact hj ⟨rfl, rfl⟩), if_neg hj]
end Formalism.FourierDecayAlt.P.NFx4
