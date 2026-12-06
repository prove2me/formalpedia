-- Prove2me | solution 1 for GlobalTheory.ChartSmooth.smooth_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:24:26.316421+00:00
-- url     : https://prove2.me/submissions/0ce4b3d4-8145-4e77-a8a9-e88b72800e58

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_12.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicChartSmooth
import Theorems.hex_c0.hex_1e.Thm_GlobalTheory_ChartSmooth_smooth_of_etale
import Theorems.hex_8a.hex_eb.Thm_GlobalTheory_AmpleLocal_IsLoc_affine
import Theorems.hex_2e.hex_2b.Thm_GlobalTheory_Retract_etale
import Theorems.hex_df.hex_46.Thm_GlobalTheory_Segre_IsWideProduct_affine
import Theorems.hex_59.hex_08.Thm_GlobalTheory_Serre_IsTensor_etale
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.ChartSmooth
namespace GlobalTheory.ChartSmooth
theorem _root_.solution (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) (σ : k →+* ℂ) (D : ℕ)
    (c : AlgChart p σ D) : SmoothOfRelativeDimension D (c.U.ι ≫ p) :=
  smooth_of_etale p c.affine c.x c.etale
end GlobalTheory.ChartSmooth
