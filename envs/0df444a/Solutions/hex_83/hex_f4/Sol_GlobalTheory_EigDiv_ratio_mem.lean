-- Prove2me | solution 1 for GlobalTheory.EigDiv.ratio_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T03:31:08.899386+00:00
-- url     : https://prove2.me/submissions/e0cdbf64-0aed-4b75-9737-70f69fdd09e5

import Mathlib
import Definitions.hex_c5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapGeSubKapBase
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_8e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameCoordinatesLocallyConstantUpToUnitsStatement
import Definitions.hex_24.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSpacePullbackEigenDeterminantDivisorEqGradedStatement
import Definitions.hex_25.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierDivisorDetLieEigenpartsToroidal
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_1e.hex_c5.Thm_GlobalTheory_LevelUnique_move
import Theorems.hex_f6.hex_b8.Thm_GlobalTheory_ShFam_Descent_Chart_move
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigDiv
theorem _root_.solution {K : Type} [Field K] (S : Subgroup Kˣ) {ι : Type} [Fintype ι] (u v w : ι → Kˣ)
    (h : ∀ τ, (v τ : K) = w τ * u τ) (hw : ∀ τ, w τ ∈ S) (a : ι → ℤ) :
    (∏ τ, u τ ^ (-a τ)) / (∏ τ, v τ ^ (-a τ)) ∈ S := by
  have hv : v = fun τ => w τ * u τ := funext fun τ => Units.ext (by simp [h τ])
  subst hv
  simp only [mul_zpow, Finset.prod_mul_distrib]
  rw [show (∏ τ, u τ ^ (-a τ)) / ((∏ τ, w τ ^ (-a τ)) * ∏ τ, u τ ^ (-a τ)) =
      (∏ τ, w τ ^ (-a τ))⁻¹ from div_mul_cancel_right _ _]
  exact S.inv_mem (S.prod_mem fun τ _ => S.zpow_mem (hw τ) _)
