-- Prove2me | solution 1 for PI.VolNzeroOne.W.row_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T11:04:14.459439+00:00
-- url     : https://prove2.me/submissions/595dbbdc-a89e-47c9-b466-9e3f4ec8fec6

import Mathlib
import Definitions.hex_a2.hex_42.Def_Formalism_PeriodIntegrals_VolNzeroOne
import Definitions.hex_df.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NilpotentVolumeOne_LinearIndependentFrameWithNormal
import Theorems.hex_06.hex_93.Thm_PI_VolNzeroOne_W_tupH_e
import Theorems.hex_27.hex_71.Thm_PI_VolNzeroOne_W_tupH_alt
import Theorems.hex_e5.hex_b2.Thm_PI_VolNzeroOne_W_tupH_f
import Theorems.hex_0c.hex_e4.Thm_PI_VolNzeroOne_W_iz_ne_ie
import Theorems.hex_6f.hex_82.Thm_PI_VolNzeroOne_W_if_ne_ie
import Theorems.hex_4f.hex_29.Thm_PI_VolNzeroOne_W_ie_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolNzeroOne PI.VolNzeroOne.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {M r : ℕ} (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E) (P : Frame E M r) (T : F)
namespace PI.VolNzeroOne.W
theorem _root_.solution (hP : P.IsStd σ J T)
    (hT1 : ∀ i j, σ (gramE σ J (tupH P) j i) = gramE σ J (tupH P) i j) (a : Fin r) :
    ∀ j, gramE σ J (tupH P) (Fin.natAdd (r + 1) a) j =
      if j = Fin.castAdd r (Fin.castSucc a) then 1 else 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hP
  intro j
  induction j using Fin.addCases with
  | left k =>
    induction k using Fin.lastCases with
    | last =>
      simp only [gramE, tupH_alt, tupH_f]
      rw [h5 a, if_neg (iz_ne_ie a)]
    | cast c =>
      rw [← hT1]
      simp only [gramE, tupH_e, tupH_f]
      rw [h3 c a]
      by_cases hca : c = a
      · subst hca
        simp
      · rw [if_neg hca, if_neg (fun h => hca (ie_inj h)), map_zero]
  | right b =>
    simp only [gramE, tupH_f]
    rw [h2 a b, if_neg (if_ne_ie b a)]
end PI.VolNzeroOne.W
