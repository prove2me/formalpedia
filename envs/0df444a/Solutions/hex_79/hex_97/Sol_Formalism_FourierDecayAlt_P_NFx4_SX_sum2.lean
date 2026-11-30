-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.sum2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:52:55.129989+00:00
-- url     : https://prove2.me/submissions/25415517-267a-4fbf-a37a-bd23f4eb6606

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution {X : Type*} [AddCommMonoid X] (s : Finset ℕ) (F : ℕ → ℕ → X) {j l : ℕ} (hj : j ∈ s) (hl : l ∈ s)
    (hjl : j ≠ l) (h0 : ∀ m ∈ s, ∀ i ∈ s, ¬ ((i = j ∧ m = l) ∨ (i = l ∧ m = j)) → F i m = 0) :
    ∑ m ∈ s, ∑ i ∈ s, F i m = F j l + F l j := by
  rw [← Finset.add_sum_erase s _ hl, ← Finset.add_sum_erase (s.erase l) _ (Finset.mem_erase.2 ⟨hjl, hj⟩)]
  rw [Finset.sum_eq_single_of_mem j hj (fun i hi hij => h0 l hl i hi (by tauto)),
    Finset.sum_eq_single_of_mem l hl (fun i hi hil => h0 j hj i hi (by tauto))]
  rw [Finset.sum_eq_zero (fun m hm => Finset.sum_eq_zero fun i hi => h0 m (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase hm)) i hi (by
      simp only [Finset.mem_erase] at hm; tauto))]
  rw [add_zero]
end Formalism.FourierDecayAlt.P.NFx4.SX
