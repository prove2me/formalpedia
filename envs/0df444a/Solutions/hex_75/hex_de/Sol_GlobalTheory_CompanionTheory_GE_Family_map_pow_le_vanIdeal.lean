-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Family.map_pow_le_vanIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:09:36.344842+00:00
-- url     : https://prove2.me/submissions/8a74ddd2-5aa5-4ece-95a5-06f628de6372

import Mathlib
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_dd.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsForm
import Definitions.hex_7a.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartVanishingKillsFormMulPow
import Definitions.hex_85.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedImmersionPullbackKernelSup
import Definitions.hex_25.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningSectionHomogeneousForm
import Definitions.hex_1b.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningVanishingIdealSystem
import Theorems.hex_4d.hex_7e.Thm_GlobalTheory_CompanionTheory_GE_Family_killsForm_comp
import Theorems.hex_d7.hex_eb.Thm_GlobalTheory_CompanionTheory_GE_mem_vanIdeal_iff_killsForm
import Theorems.hex_11.hex_38.Thm_P2M_GlobalTheory_CompanionTheory_GE_ker_thick__chart_796f573e0da6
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
theorem _root_.solution {Y : Scheme.{0}} (I : Ideal R) (e : ℕ)
    (a : Y ⟶ (thickObj R I e (PO R N)).left) :
    (I ^ (e + 1)).map (C : R →+* MvPolynomial (Fin (N + 1)) R) ≤ vanIdeal (a ≫ thickι R I N e) := by
  rw [Ideal.map_le_iff_le_comap]
  intro r hr
  refine (GlobalTheory.CompanionTheory.GE.mem_vanIdeal_iff_killsForm _ 0 (C r) (isHomogeneous_C _ r)).2 (killsForm_comp a _ fun k => ?_)
  have h := (GlobalTheory.CompanionTheory.GE.ker_thickι_chart I N e k).2 0 (C r) (isHomogeneous_C _ r) (Ideal.mem_map_of_mem _ hr)
  rw [Scheme.Hom.ker_apply] at h
  exact h
end GlobalTheory.CompanionTheory.GE.Family
