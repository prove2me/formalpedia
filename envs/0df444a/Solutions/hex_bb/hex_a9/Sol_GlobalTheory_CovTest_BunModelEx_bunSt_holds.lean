-- Prove2me | solution 1 for GlobalTheory.CovTest.BunModelEx.bunSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T03:44:09.312487+00:00
-- url     : https://prove2.me/submissions/4965d4db-da91-4739-aeb7-0f1d0066a020

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_19.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleExistsArithmeticVarietyAltBis
import Definitions.hex_3a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalMetrizedBundleFlagPullbackStatement
import Definitions.hex_f5.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleStatementOfPrismatic
import Theorems.hex_a1.hex_95.Thm_GlobalTheory_CovTest_BunModelEx_dim_sum
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_0b.hex_07.Thm_GlobalTheory_CuspFrom_Vanish_FrameBC_at
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_0a.hex_f0.Thm_GlobalTheory_T_exists_normal_isFlagBundle_isArithVar
import Theorems.hex_b2.hex_04.Thm_GlobalTheory_T_toroidal_metrized_bundle_flag_pullback
import Theorems.hex_08.hex_5b.Thm_GlobalTheory_TriangularFrames_IsTriangular_isVB
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt
open GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB
open scoped Classical
open GlobalTheory GlobalTheory.CovTest GlobalTheory.CovTest.BunModelEx
namespace GlobalTheory.CovTest.BunModelEx
theorem _root_.solution : Hypotheses2 → HypothesesH → RegularAlteration → ScholzeWeinsteinB → BunSt := by
  intro h1 h2 h3 h4 D O hO B hB R hR c
  obtain ⟨Bs, hBs, q, ar, nB, E, h, H, hBC⟩ := GlobalTheory.T.toroidal_metrized_bundle_flag_pullback h1 h2 h3 h4 D O hO B hB R hR c
  obtain ⟨Y, hY, π, fl, univ, arY, nY⟩ :=
    GlobalTheory.T.exists_normal_isFlagBundle_isArithVar (𝓞 D.what₂.LL) Bs q _ ar nB (D.what₂.Tau × Bool) E (rkB D.what₂.Tau O.N O.j) fun a => (h a).isVB
  rw [dim_sum O c] at arY
  obtain ⟨G, hG, j, πG, pb, hf, hs, φ, φs, hind⟩ := hBC Y hY π fl univ arY nY
  exact ⟨BunModel.mk (@Cover.mk _ _ (O.var c) Y _ (π ≫ q) arY nY G _ j πG pb _ _ φ φs) Bs q ar π rfl E h H fl univ hind⟩
end GlobalTheory.CovTest.BunModelEx
