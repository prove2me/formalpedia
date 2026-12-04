-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Family.killsForm_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:53:20.311492+00:00
-- url     : https://prove2.me/submissions/3e4a8b27-9106-45fb-ac3b-788df2afde82

import Mathlib
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_dd.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsForm
import Definitions.hex_7a.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartVanishingKillsFormMulPow
import Definitions.hex_85.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedImmersionPullbackKernelSup
import Definitions.hex_25.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningSectionHomogeneousForm
import Definitions.hex_1b.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningVanishingIdealSystem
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
theorem _root_.solution {Y Z : Scheme.{0}} (g : Z ⟶ Y) (φ : Y ⟶ PSpace R N) {n : ℕ}
    {f : MvPolynomial (Fin (N + 1)) R} {hf : f.IsHomogeneous n} (h : KillsForm φ n f hf) :
    KillsForm (g ≫ φ) n f hf := by
  intro k
  have := h k
  rw [Scheme.Hom.comp_app]
  change (g.app _).hom ((φ.app _).hom _) = 0
  rw [this, map_zero]
end GlobalTheory.CompanionTheory.GE.Family
