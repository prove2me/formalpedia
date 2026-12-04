-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Family.mem_vanIdeal_of_X_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:00:53.530115+00:00
-- url     : https://prove2.me/submissions/98a909e7-cef0-40bf-be16-b9ee4d39e045

import Mathlib
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_dd.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsForm
import Definitions.hex_7a.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartVanishingKillsFormMulPow
import Definitions.hex_85.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedImmersionPullbackKernelSup
import Definitions.hex_25.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningSectionHomogeneousForm
import Definitions.hex_1b.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningVanishingIdealSystem
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_CompanionTheory_GE_Family_killsForm_of_X_pow_mul
import Theorems.hex_d9.hex_37.Thm_GlobalTheory_CompanionTheory_GE_Family_homogeneousComponent_X_pow_mul
import Theorems.hex_d7.hex_eb.Thm_GlobalTheory_CompanionTheory_GE_mem_vanIdeal_iff_killsForm
import Theorems.hex_c3.hex_0b.Thm_GlobalTheory_CompanionTheory_GE_vanIdeal_homog
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
open GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Family
variable {R : Type} [CommRing R] {N : ℕ}
namespace GlobalTheory.CompanionTheory.GE.Family
theorem _root_.solution {Y : Scheme.{0}} (φ : Y ⟶ PSpace R N)
    (f : MvPolynomial (Fin (N + 1)) R) (h : ∀ k, ∃ m : ℕ, X k ^ m * f ∈ vanIdeal φ) :
    f ∈ vanIdeal φ := by
  rw [← sum_homogeneousComponent f]
  refine Ideal.sum_mem _ fun d _ => ?_
  refine (GlobalTheory.CompanionTheory.GE.mem_vanIdeal_iff_killsForm φ d _ (homogeneousComponent_isHomogeneous d f)).2
    (killsForm_of_X_pow_mul φ _ fun k => ?_)
  obtain ⟨m, hm⟩ := h k
  exact ⟨m, homogeneousComponent_X_pow_mul k m d f ▸ vanIdeal_homog φ (m + d) _ hm⟩
end GlobalTheory.CompanionTheory.GE.Family
