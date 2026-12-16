-- Prove2me | solution 1 for GlobalTheory.HSApp.VanishingBound.keySec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:59:29.882865+00:00
-- url     : https://prove2.me/submissions/7c26e20a-38d3-4df8-9666-5695035602d3

import Mathlib
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_19.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportedRuleOfFlagComponentSectionStatement
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerTriangularTwoBlockMulWeylTwoBlockEqTransvec
import Definitions.hex_b6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSecReadingDecreasingIntegerExponentsStatement
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyKeySecOfFamily
import Definitions.hex_88.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalPtMemMaximalIdeal
import Definitions.hex_d4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourierJacobiConstantTermEqZeroOfFlowLineStatement
import Definitions.hex_20.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLaurentArcDegeneratingOnModelConvergenceStatement
import Definitions.hex_23.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCuspOfVanishOn
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Definitions.hex_18.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanBdLeSpace
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_3e.hex_ad.Thm_GlobalTheory_KeyCover_nonempty_keySec_of_family
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop
open GlobalTheory.AllWt (Psi wtOf cuspOn latOn normOn petOn GoodOn GoodW bergOn framesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
open GlobalTheory GlobalTheory.HSApp GlobalTheory.HSApp.VanishingBound
namespace GlobalTheory.HSApp.VanishingBound
theorem _root_.solution (D : D7) (T : Core D) (j : ℕ) (Y : Deep T j) (e : ℕ) (o : ℝ) (hY : Y.Good e o)
    (σ : Y.d.c₂.F →+* ℂ) (hσ : GoodEmb Y.d.c₂ σ) : Nonempty (GlobalTheory.ShFam.KeySec Y.d.Xo₂ Y.d.c₂) := by
  obtain ⟨hr, -, -, -, -, g, ee, F, -⟩ := hY.unf σ hσ
  have h1 : 1 ≤ D.R.r := by
    have := D.R.two_le_m
    unfold Formalism.BasicNotions.Ranks.r
    omega
  exact GlobalTheory.KeyCover.nonempty_keySec_of_family _ _ _ _ _ _ σ hσ ee F (by omega) hY.geo
end GlobalTheory.HSApp.VanishingBound
