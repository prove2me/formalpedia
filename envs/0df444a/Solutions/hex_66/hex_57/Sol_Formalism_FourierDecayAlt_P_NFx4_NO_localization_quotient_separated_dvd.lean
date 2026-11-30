-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.localization_quotient_separated_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:59:23.392147+00:00
-- url     : https://prove2.me/submissions/83155379-519e-43af-8e9f-d455eb6d0f5f

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_72.hex_f3.Thm_Formalism_FourierDecayAlt_P_Mx3_rho_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution (P : M.Par) (hP : P.OK) {ρ σ : M.Ty P} {i : ℕ} (hi : i ∈ Finset.Icc 1 (P.k - 1))
    (hlt : M.rho P σ i < M.rho P ρ i)
    (hmin : ∀ m ∈ Finset.Icc 1 (P.k - 1), m < i → M.rho P ρ m = M.rho P σ m) :
    M.xC P ρ (-(M.rho P ρ i : ℂ)) ≠ M.xC P σ (-(M.rho P ρ i : ℂ)) := by
  have h0 : M.xC P ρ (-(M.rho P ρ i : ℂ)) = 0 := by
    unfold M.xC
    exact Finset.prod_eq_zero hi (by ring)
  have h1 : M.xC P σ (-(M.rho P ρ i : ℂ)) ≠ 0 := by
    unfold M.xC
    refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
    have hne : M.rho P σ j ≠ M.rho P ρ i := by
      rcases lt_trichotomy j i with h | h | h
      · rw [← hmin j hj h]
        exact ne_of_gt (Mx3.rho_inj P hP ρ j i hj hi h)
      · subst h; exact ne_of_lt hlt
      · have := Mx3.rho_inj P hP σ i j hi hj h
        exact ne_of_lt (lt_trans this hlt)
    intro h0
    apply hne
    have : ((M.rho P σ j : ℝ) : ℂ) = ((M.rho P ρ i : ℝ) : ℂ) := by linear_combination h0
    exact_mod_cast this
  rw [h0]
  exact fun h => h1 h.symm
end Formalism.FourierDecayAlt.P.NFx4.NO
